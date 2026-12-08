//! The engine's calls run on a thread with a large stack (crash of 2026-12-07, issue 1473).
//!
//! The engine lays out the document tree by recursion: each level of element nesting uses
//! about 26 KiB of stack in the Lean-generated C (measured on Linux x86-64, 2026-12-07:
//! depth 32 needs 943 KiB to 959 KiB, depth 48 1.36 MB; the engine refuses a document deeper
//! than 60 to 64 levels). The iOS main thread has 1 MiB of stack and a secondary thread
//! 512 KiB, so a page of about 35 levels (the Guardian home page) overflowed the main thread
//! (`EXC_BAD_ACCESS`, "Could not determine thread index for stack guard region"). The desktop
//! hosts call the engine on threads with 8 MiB or more.
//!
//! Each thread that calls the engine gets one companion thread with `ENGINE_STACK_BYTES` of
//! stack, made at its first call; the caller waits for the answer, so the calls of one caller
//! stay in order and the engine sees the same sequence of calls as before. The companion ends
//! when its caller thread ends (the main thread's companion lives as long as the process).
//! The companion registers itself with the Lean runtime (`lean_initialize_thread`).
//!
//! The caller of `run` still waits: on a large page the main thread was busy for the whole
//! layout (iOS logged "Blown CA Fence Hang", 1,008 ms, 4 s before the crash). Since 2026-12-08
//! the iOS host in browser mode runs its whole frame loop on a thread made by `spawn` and the
//! main thread does not wait (`async_loop`, https://github.com/danbri/factoidal-core/issues/1505,
//! the main thread waits for engine layout); `run` stays for the calls of other threads.

use std::cell::{Cell, RefCell};
use std::sync::mpsc;

/// The stack of an engine thread: 64 MiB, as the Lean task threads of BubblePopView
/// (`lean_internal_set_thread_stack_size` in `BubblePopView.m`). Address space only: pages are
/// given when they are touched.
pub const ENGINE_STACK_BYTES: usize = 64 << 20;

type Job = Box<dyn FnOnce() + Send + 'static>;

struct Companion {
    jobs: Option<mpsc::Sender<Job>>,
    thread: Option<std::thread::JoinHandle<()>>,
}

impl Drop for Companion {
    fn drop(&mut self) {
        // The companion ends when its queue closes.
        self.jobs.take();
        if let Some(thread) = self.thread.take() {
            let _ = thread.join();
        }
    }
}

thread_local! {
    static COMPANION: RefCell<Option<Companion>> = const { RefCell::new(None) };
    static ON_ENGINE_THREAD: Cell<bool> = const { Cell::new(false) };
}

#[cfg(not(test))]
unsafe extern "C" {
    fn lean_initialize_thread();
    fn lean_finalize_thread();
}
#[cfg(test)]
unsafe fn lean_initialize_thread() {}
#[cfg(test)]
unsafe fn lean_finalize_thread() {}

/// The kernel thread id of the last engine thread made (0 before one): the Android host puts it in
/// its performance hint session (`bpk_view_engine_tid`).
static ENGINE_TID: std::sync::atomic::AtomicI32 = std::sync::atomic::AtomicI32::new(0);

/// The thread id of the last engine thread made, 0 before one.
pub fn engine_tid() -> i32 {
    ENGINE_TID.load(std::sync::atomic::Ordering::Relaxed)
}

#[cfg(any(target_os = "linux", target_os = "android"))]
mod sched {
    unsafe extern "C" {
        fn gettid() -> i32;
        fn getpriority(which: i32, who: u32) -> i32;
        fn setpriority(which: i32, who: u32, prio: i32) -> i32;
    }
    #[cfg(not(target_os = "android"))]
    unsafe extern "C" {
        fn __errno_location() -> *mut i32;
    }
    #[cfg(target_os = "android")]
    unsafe extern "C" {
        #[link_name = "__errno"]
        fn errno_android() -> *mut i32;
    }
    const PRIO_PROCESS: i32 = 0;
    pub fn tid() -> i32 {
        // SAFETY: gettid has no preconditions.
        unsafe { gettid() }
    }
    /// The nice value of thread `tid`, or None.
    pub fn nice_of(tid: i32) -> Option<i32> {
        // getpriority may answer -1 for a nice of -1: errno tells them apart.
        unsafe {
            #[cfg(target_os = "android")]
            let errno = errno_android();
            #[cfg(not(target_os = "android"))]
            let errno = __errno_location();
            *errno = 0;
            let nice = getpriority(PRIO_PROCESS, tid as u32);
            (nice != -1 || *errno == 0).then_some(nice)
        }
    }
    /// Sets the nice value of the calling thread; true when the kernel took it.
    pub fn set_own_nice(nice: i32) -> bool {
        // SAFETY: PRIO_PROCESS with a thread id changes that thread only (Linux).
        unsafe { setpriority(PRIO_PROCESS, gettid() as u32, nice) == 0 }
    }
}

fn start() -> std::io::Result<Companion> {
    let (jobs, queue) = mpsc::channel::<Job>();
    // The engine thread runs at the caller's priority. The Android render thread runs at
    // THREAD_PRIORITY_URGENT_DISPLAY and is in a performance hint session, but it only waits for
    // this thread; at normal priority the engine ran on a slow core at a low clock: the first
    // presentation turn of the second start of the moto g06 took 4.4 s against 0.5 s on the first
    // start, when a pipeline compile on another thread kept the clocks up (2026-12-08, issue 1495).
    #[cfg(any(target_os = "linux", target_os = "android"))]
    let caller_nice = sched::nice_of(sched::tid());
    let thread = std::thread::Builder::new()
        .name("bubblepop-engine".into())
        .stack_size(ENGINE_STACK_BYTES)
        .spawn(move || {
            #[cfg(any(target_os = "linux", target_os = "android"))]
            {
                ENGINE_TID.store(sched::tid(), std::sync::atomic::Ordering::Relaxed);
                if let Some(nice) = caller_nice.filter(|n| *n < 0) {
                    let took = sched::set_own_nice(nice);
                    eprintln!("{{\"bubblepopEngineThread\":{{\"tid\":{},\"nice\":{nice},\"set\":{took}}}}}", sched::tid());
                }
            }
            ON_ENGINE_THREAD.with(|on| on.set(true));
            // SAFETY: the Lean runtime is initialised before the first engine call.
            unsafe { lean_initialize_thread() };
            for job in queue {
                job();
            }
            // SAFETY: matches the initialisation above, on the same thread.
            unsafe { lean_finalize_thread() };
        })?;
    Ok(Companion { jobs: Some(jobs), thread: Some(thread) })
}

/// Starts a thread with `ENGINE_STACK_BYTES` of stack that is an engine thread itself: engine
/// calls made on it (`run`) run at once, with no companion and no wait. The frame loop of the
/// asynchronous host runs on such a thread (`async_loop`, issue 1505). The thread registers
/// itself with the Lean runtime as the companion threads do.
pub fn spawn<F: FnOnce() + Send + 'static>(name: &str, body: F) -> std::io::Result<std::thread::JoinHandle<()>> {
    std::thread::Builder::new()
        .name(name.into())
        .stack_size(ENGINE_STACK_BYTES)
        .spawn(move || {
            ON_ENGINE_THREAD.with(|on| on.set(true));
            // SAFETY: the Lean runtime is initialised before the first engine call.
            unsafe { lean_initialize_thread() };
            body();
            // SAFETY: matches the initialisation above, on the same thread.
            unsafe { lean_finalize_thread() };
        })
}

/// Runs `work` on the calling thread's engine thread and gives its answer. On an engine thread
/// it runs at once. If the engine thread cannot be made, it runs on the caller (as before).
pub fn run<T: Send>(work: impl FnOnce() -> T + Send) -> T {
    if ON_ENGINE_THREAD.with(Cell::get) {
        return work();
    }
    let (answer, reply) = mpsc::sync_channel::<std::thread::Result<T>>(1);
    let job: Box<dyn FnOnce() + Send + '_> = Box::new(move || {
        let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(work));
        let _ = answer.send(outcome);
    });
    // SAFETY: this function does not return before the job has run or has been dropped
    // (`reply.recv` below waits for one of the two), so nothing the job borrows ends first.
    let job: Job = unsafe { std::mem::transmute::<Box<dyn FnOnce() + Send + '_>, Job>(job) };
    let sent = COMPANION.with(|cell| {
        let mut cell = cell.borrow_mut();
        if cell.is_none() {
            match start() {
                Ok(companion) => *cell = Some(companion),
                Err(error) => {
                    eprintln!("{}", serde_json::json!({"bubblepopEngineThread":"refused",
                        "error":error.to_string(),"stackBytes":ENGINE_STACK_BYTES}));
                    return Err(job);
                }
            }
        }
        let jobs = cell.as_ref().and_then(|companion| companion.jobs.as_ref());
        match jobs {
            Some(jobs) => jobs.send(job).map_err(|error| error.0),
            None => Err(job),
        }
    });
    if let Err(job) = sent {
        job();
    }
    match reply.recv() {
        Ok(Ok(value)) => value,
        Ok(Err(panic)) => std::panic::resume_unwind(panic),
        Err(_) => panic!("the engine thread ended with no answer"),
    }
}

/// A raw pointer that crosses to the engine thread; the caller waits for the call.
#[derive(Clone, Copy)]
pub struct Sent<T>(pub T);
// SAFETY: used only for pointers of a call that the sending thread waits for (`run`).
unsafe impl<T> Send for Sent<T> {}

#[cfg(test)]
mod tests {
    use super::*;

    /// Uses more stack than the iOS main thread has (1 MiB), then answers.
    fn deep(n: u32) -> u64 {
        let pad = std::hint::black_box([n as u8; 4096]);
        if n == 0 { u64::from(pad[0]) } else { deep(n - 1) + u64::from(pad[1]) }
    }

    #[test]
    fn a_deep_call_runs_on_the_large_stack_from_a_small_thread() {
        // A caller with 512 KiB (an iOS secondary thread) runs 2,000 frames of 4 KiB (8 MB).
        let answer = std::thread::Builder::new().stack_size(512 << 10)
            .spawn(|| run(|| deep(2000))).unwrap().join().unwrap();
        assert_eq!(answer, (1..=2000u64).map(|n| n % 256).sum::<u64>());
    }

    #[test]
    fn calls_borrow_the_callers_data_keep_order_and_nest() {
        let mut seen = Vec::new();
        for i in 0..5 {
            let caller = std::thread::current().id();
            let (here, inner) = run(|| (std::thread::current().id(), run(|| i * 2)));
            assert_ne!(here, caller);
            seen.push(inner);
        }
        assert_eq!(seen, [0, 2, 4, 6, 8]);
        let text = String::from("borrowed");
        assert_eq!(run(|| text.len()), 8);
    }

    #[test]
    fn a_spawned_engine_thread_runs_engine_calls_in_place() {
        let handle = spawn("t", || {
            let here = std::thread::current().id();
            assert_eq!(run(|| std::thread::current().id()), here);
            assert_eq!(run(|| deep(2000)), (1..=2000u64).map(|n| n % 256).sum::<u64>());
        }).unwrap();
        handle.join().unwrap();
    }

    #[test]
    fn a_panic_on_the_engine_thread_reaches_the_caller_and_the_thread_stays() {
        let outcome = std::panic::catch_unwind(|| run(|| -> u32 { panic!("engine") }));
        assert!(outcome.is_err());
        assert_eq!(run(|| 7), 7);
    }
}
