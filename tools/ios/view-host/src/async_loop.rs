//! A frame loop that the UI thread never waits for (https://github.com/danbri/factoidal-core/issues/1505,
//! the main thread waits for engine layout).
//!
//! Until 2026-12-08 the iOS host called the engine from the UIKit main thread (since 2026-12-07
//! through a companion thread with a large stack, `engine_thread::run`, which the caller waits
//! for). A long layout then held the main thread: iOS logged a "Blown CA Fence Hang" of 1,008 ms
//! on the Guardian home page, and touches waited behind it. The Android host has had its own
//! render thread from the start (`FoafnautActivity`, a Looper thread with 64 MiB of stack).
//!
//! This module gives any host the shape of the Android host in Rust: one render thread with
//! `ENGINE_STACK_BYTES` of stack owns the loop (`Target`); the UI thread posts messages to it and
//! reads a small shared state. A call from the UI thread holds one mutex for a copy or a swap and
//! never waits for engine work.
//!
//! - Ticks: the UI thread gives the facts of each display tick (`tick`). When the render thread is
//!   still in an earlier tick, the facts are kept and no second tick is queued: that display tick
//!   gives no new frame (counted as `ticksBusy`). Every tick that runs uses the newest facts.
//! - Input: each input is a message in the same queue as the ticks, so the loop sees inputs and
//!   ticks in the order the UI thread posted them, as before.
//! - Answers: the bits of the last finished message (keyboard focus, host action waiting, keep
//!   ticking) and a copy of the last address field state (for UITextInput) are in the shared
//!   state. The UI thread reads them at its next tick; UIKit text input sees an edit one frame
//!   later than with the waiting host.
//! - Records: once a second the render thread prints `{"bubblepopMain":{...}}` with the longest
//!   UI thread call (`mainBlockedMsMax`), the longest message on the render thread, the longest
//!   wait of a message in the queue, and the counts of ticks run and ticks the render thread was
//!   busy for.
//!
//! The loop's decisions do not change: the render thread runs the same `frame_loop` calls that the
//! Android host makes, and the engine decides as before. Generic over `Target` so that the queue,
//! the coalescing and the idle rule are tested on Linux with no engine (`tests` below).

use std::sync::mpsc;
use std::sync::{Arc, Mutex};
use std::time::Instant;

/// The bits of the answers (`frame_loop` LOOP_*).
pub const TICK_AGAIN: u32 = 1;
pub const PRESENTED: u32 = 2;
pub const KEYBOARD: u32 = 8;
pub const HOST_ACTION: u32 = 16;
/// Bit of `Async::tick`'s answer: the copy of the address field changed since the last read.
pub const FIELD_CHANGED: u32 = 32;

/// The facts of one display tick.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct TickFacts {
    pub now: f64,
    pub target: f64,
    pub width_units: f64,
    pub height_units: f64,
    pub screen_scale: f64,
    /// Why the tick was posted (`frame_policy::idle_ended_record`); set by `Async::tick`.
    pub wake: &'static str,
}

/// The loop that the render thread owns.
pub trait Target {
    type Input: Send + 'static;
    /// One display tick: the bits of `frame_loop::bpk_loop_tick`.
    fn tick(&mut self, facts: &TickFacts) -> u32;
    /// One input: the bits of the input functions of `frame_loop`.
    fn input(&mut self, input: Self::Input) -> u32;
    /// The address field state for UITextInput (JSON), or None when there is no browser chrome.
    fn field(&mut self) -> Option<String> {
        None
    }
    /// The kind of an input for the records (`input:KIND`).
    fn input_name(_input: &Self::Input) -> &'static str {
        "input"
    }
    /// The host action that waits (JSON), taken once.
    fn host_action(&mut self) -> Option<String> {
        None
    }
}

enum Message<I> {
    Tick,
    Input(I, Instant),
    Stop,
}

#[derive(Default)]
struct Stats {
    main_calls: u64,
    main_blocked_ms_max: f64,
    ticks_run: u64,
    ticks_busy: u64,
    inputs: u64,
    message_ms_max: f64,
    queue_wait_ms_max: f64,
    presented: u64,
    /// Ticks posted, by reason (`wake_reason`).
    wake_first: u64,
    wake_input: u64,
    wake_again: u64,
    wake_display: u64,
}

#[derive(Default)]
struct Shared {
    facts: TickFacts,
    /// A tick message is queued or running.
    tick_in_flight: bool,
    /// Bits of the last finished tick or input (TICK_AGAIN, KEYBOARD).
    last_bits: u32,
    /// Inputs posted that the render thread has not finished yet.
    inputs_pending: u64,
    /// A frame was presented since the UI thread last read the answer.
    presented: bool,
    field: Option<String>,
    field_version: u64,
    field_read: u64,
    host_action: Option<String>,
    /// The record name of the last input finished since the last tick was posted (`input:KIND`).
    input_since_tick: Option<&'static str>,
    /// Ticks posted since the start.
    ticks_posted: u64,
    stats: Stats,
    stopped: bool,
}

/// The UI thread's handle.
pub struct Async<I: Send + 'static> {
    shared: Arc<Mutex<Shared>>,
    queue: mpsc::Sender<Message<I>>,
    thread: Option<std::thread::JoinHandle<()>>,
}

fn ms(since: Instant) -> f64 {
    since.elapsed().as_secs_f64() * 1000.0
}

impl<I: Send + 'static> Async<I> {
    /// Starts the render thread; `make` runs on it and gives the loop (so that the loop's state is
    /// made and kept on the render thread). `record` takes the line of each second.
    pub fn start<T, M, R>(make: M, record: R) -> std::io::Result<Self>
    where
        T: Target<Input = I>,
        M: FnOnce() -> Option<T> + Send + 'static,
        R: Fn(String) + Send + 'static,
    {
        let shared = Arc::new(Mutex::new(Shared::default()));
        let (queue, messages) = mpsc::channel::<Message<I>>();
        let inner = shared.clone();
        let thread = crate::engine_thread::spawn("bubblepop-render", move || {
            let Some(mut target) = make() else {
                inner.lock().unwrap().stopped = true;
                return;
            };
            run(&mut target, &inner, &messages, &record);
        })?;
        Ok(Self { shared, queue, thread: Some(thread) })
    }

    fn with<T>(&self, body: impl FnOnce(&mut Shared) -> T) -> T {
        let start = Instant::now();
        let mut shared = self.shared.lock().unwrap();
        let answer = body(&mut shared);
        let took = ms(start);
        shared.stats.main_calls += 1;
        if took > shared.stats.main_blocked_ms_max {
            shared.stats.main_blocked_ms_max = took;
        }
        answer
    }

    /// One display tick. Answers: TICK_AGAIN while the loop has work (keep the display link on),
    /// PRESENTED when a frame was presented since the last call, KEYBOARD when the address field
    /// has the focus, HOST_ACTION when an action waits (`take_host_action`), FIELD_CHANGED when
    /// the copy of the address field changed (`field`).
    pub fn tick(&self, facts: TickFacts) -> u32 {
        let post = self.with(|s| {
            let posted_wake = s.facts.wake;
            s.facts = facts;
            if s.tick_in_flight {
                // The queued tick keeps the reason it was posted for.
                s.facts.wake = posted_wake;
                s.stats.ticks_busy += 1;
                false
            } else {
                s.facts.wake = wake_reason(s);
                match s.facts.wake {
                    "first" => s.stats.wake_first += 1,
                    "again" => s.stats.wake_again += 1,
                    "display" => s.stats.wake_display += 1,
                    _ => s.stats.wake_input += 1,
                }
                s.ticks_posted += 1;
                s.input_since_tick = None;
                s.tick_in_flight = true;
                true
            }
        });
        if post && self.queue.send(Message::Tick).is_err() {
            self.with(|s| s.tick_in_flight = false);
        }
        self.with(|s| {
            let mut bits = s.last_bits & KEYBOARD;
            if s.tick_in_flight || s.inputs_pending > 0 || s.last_bits & TICK_AGAIN != 0 {
                bits |= TICK_AGAIN;
            }
            if std::mem::take(&mut s.presented) {
                bits |= PRESENTED;
            }
            if s.host_action.is_some() {
                bits |= HOST_ACTION;
            }
            if s.field_version != s.field_read {
                bits |= FIELD_CHANGED;
            }
            if s.stopped {
                bits &= !TICK_AGAIN;
            }
            bits
        })
    }

    /// Posts one input. Answers TICK_AGAIN (the display link must run to show its result).
    pub fn input(&self, input: I) -> u32 {
        let sent = self.with(|s| {
            s.inputs_pending += 1;
            true
        });
        if sent && self.queue.send(Message::Input(input, Instant::now())).is_err() {
            self.with(|s| s.inputs_pending -= 1);
            return 0;
        }
        TICK_AGAIN
    }

    /// The last copy of the address field (and marks it read).
    pub fn field(&self) -> Option<String> {
        self.with(|s| {
            s.field_read = s.field_version;
            s.field.clone()
        })
    }

    /// The host action that waits, taken once.
    pub fn take_host_action(&self) -> Option<String> {
        self.with(|s| s.host_action.take())
    }
}

impl<I: Send + 'static> Drop for Async<I> {
    fn drop(&mut self) {
        let _ = self.queue.send(Message::Stop);
        if let Some(thread) = self.thread.take() {
            let _ = thread.join();
        }
    }
}

/// Why the tick that is posted now comes: the first tick, an input finished since the last tick,
/// the last tick asked for one more, else only because the display link ran.
fn wake_reason(s: &Shared) -> &'static str {
    if s.ticks_posted == 0 {
        "first"
    } else if let Some(name) = s.input_since_tick {
        name
    } else if s.last_bits & TICK_AGAIN != 0 {
        "again"
    } else {
        "display"
    }
}

fn publish<T: Target>(target: &mut T, shared: &Mutex<Shared>, bits: u32) {
    let field = target.field();
    let action = if bits & HOST_ACTION != 0 { target.host_action() } else { None };
    let mut s = shared.lock().unwrap();
    s.last_bits = bits;
    if bits & PRESENTED != 0 {
        s.presented = true;
        s.stats.presented += 1;
    }
    if field != s.field {
        s.field = field;
        s.field_version += 1;
    }
    if action.is_some() {
        s.host_action = action;
    }
}

fn run<T: Target, R: Fn(String)>(target: &mut T, shared: &Mutex<Shared>, messages: &mpsc::Receiver<Message<T::Input>>,
    record: &R) {
    let mut period = Instant::now();
    for message in messages {
        let start = Instant::now();
        match message {
            Message::Stop => break,
            Message::Tick => {
                let facts = shared.lock().unwrap().facts;
                let bits = target.tick(&facts);
                publish(target, shared, bits);
                let mut s = shared.lock().unwrap();
                s.tick_in_flight = false;
                s.stats.ticks_run += 1;
            }
            Message::Input(input, posted) => {
                let waited = start.duration_since(posted).as_secs_f64() * 1000.0;
                let name = T::input_name(&input);
                let bits = target.input(input);
                // An input's answer does not say whether the loop keeps ticking: keep the last
                // tick's TICK_AGAIN, and ask for one more tick to show the input's result.
                publish(target, shared, bits | TICK_AGAIN);
                let mut s = shared.lock().unwrap();
                s.inputs_pending = s.inputs_pending.saturating_sub(1);
                s.input_since_tick = Some(name);
                s.stats.inputs += 1;
                if waited > s.stats.queue_wait_ms_max {
                    s.stats.queue_wait_ms_max = waited;
                }
            }
        }
        let took = ms(start);
        let mut s = shared.lock().unwrap();
        if took > s.stats.message_ms_max {
            s.stats.message_ms_max = took;
        }
        if period.elapsed().as_secs_f64() >= 1.0 {
            let st = std::mem::take(&mut s.stats);
            drop(s);
            period = Instant::now();
            let r = |v: f64| (v * 10.0).round() / 10.0;
            record(serde_json::json!({"bubblepopMain":{"mainCalls":st.main_calls,
                "mainBlockedMsMax":r(st.main_blocked_ms_max),"ticksRun":st.ticks_run,"ticksBusy":st.ticks_busy,
                "inputs":st.inputs,"presented":st.presented,"renderMessageMsMax":r(st.message_ms_max),
                "inputQueueWaitMsMax":r(st.queue_wait_ms_max),
                "wakes":{"first":st.wake_first,"input":st.wake_input,"again":st.wake_again,
                    "display":st.wake_display}}}).to_string());
        }
    }
    shared.lock().unwrap().stopped = true;
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::time::Duration;

    /// A loop whose tick takes `tick_ms` and records what it saw.
    struct Fake {
        log: Arc<Mutex<Vec<String>>>,
        tick_ms: u64,
        again: bool,
        gate: Arc<AtomicBool>,
    }

    impl Target for Fake {
        type Input = u32;
        fn tick(&mut self, facts: &TickFacts) -> u32 {
            while self.gate.load(Ordering::SeqCst) {
                std::thread::sleep(Duration::from_millis(1));
            }
            std::thread::sleep(Duration::from_millis(self.tick_ms));
            self.log.lock().unwrap().push(format!("tick {}", facts.now));
            PRESENTED | if self.again { TICK_AGAIN } else { 0 }
        }
        fn input(&mut self, input: u32) -> u32 {
            self.log.lock().unwrap().push(format!("input {input}"));
            if input == 7 { KEYBOARD | HOST_ACTION } else { 0 }
        }
        fn field(&mut self) -> Option<String> {
            Some(format!("{}", self.log.lock().unwrap().len()))
        }
        fn host_action(&mut self) -> Option<String> {
            Some("{\"copy\":\"x\"}".into())
        }
    }

    fn start(tick_ms: u64, again: bool) -> (Async<u32>, Arc<Mutex<Vec<String>>>, Arc<AtomicBool>) {
        let log = Arc::new(Mutex::new(Vec::new()));
        let gate = Arc::new(AtomicBool::new(false));
        let (l, g) = (log.clone(), gate.clone());
        let a = Async::start(move || Some(Fake { log: l, tick_ms, again, gate: g }), |_| {}).unwrap();
        (a, log, gate)
    }

    fn facts(now: f64) -> TickFacts {
        TickFacts { now, target: now, width_units: 10.0, height_units: 10.0, screen_scale: 1.0, wake: "" }
    }

    fn settle(a: &Async<u32>) {
        for _ in 0..2000 {
            let s = a.shared.lock().unwrap();
            if !s.tick_in_flight && s.inputs_pending == 0 {
                return;
            }
            drop(s);
            std::thread::sleep(Duration::from_millis(1));
        }
        panic!("the render thread did not finish");
    }

    #[test]
    fn the_ui_thread_does_not_wait_for_a_long_tick() {
        let (a, log, _) = start(300, true);
        let t0 = Instant::now();
        a.tick(facts(1.0));
        let busy = a.tick(facts(2.0));
        a.input(3);
        assert!(t0.elapsed() < Duration::from_millis(100), "the UI thread waited");
        assert_ne!(busy & TICK_AGAIN, 0);
        settle(&a);
        // the second tick came while the first was queued or ran: one tick only (with the facts
        // that were newest when it started), and the input runs after it
        let log = log.lock().unwrap().clone();
        assert_eq!(log.len(), 2);
        assert!(log[0].starts_with("tick "), "{log:?}");
        assert_eq!(log[1], "input 3");
        assert!(a.shared.lock().unwrap().stats.ticks_busy >= 1);
    }

    #[test]
    fn inputs_and_ticks_keep_the_posted_order_and_a_tick_takes_the_newest_facts() {
        let (a, log, gate) = start(0, false);
        gate.store(true, Ordering::SeqCst);
        a.input(1);
        a.tick(facts(5.0));
        a.input(2);
        a.tick(facts(6.0));
        a.input(3);
        gate.store(false, Ordering::SeqCst);
        settle(&a);
        assert_eq!(*log.lock().unwrap(), ["input 1", "tick 6", "input 2", "input 3"]);
    }

    #[test]
    fn the_loop_stops_ticking_when_the_target_says_so_and_wakes_on_input() {
        let (a, _log, _) = start(0, false);
        a.tick(facts(1.0));
        settle(&a);
        let idle = a.tick(facts(2.0));
        settle(&a);
        let idle2 = a.tick(facts(3.0));
        // the tick just posted is in flight, so the answer keeps ticking until it ends
        settle(&a);
        assert_ne!(idle & PRESENTED, 0);
        let _ = idle2;
        let after = a.with(|s| s.last_bits);
        assert_eq!(after & TICK_AGAIN, 0);
        assert_ne!(a.input(4) & TICK_AGAIN, 0);
        settle(&a);
        assert_ne!(a.shared.lock().unwrap().last_bits & TICK_AGAIN, 0, "an input asks for one more tick");
    }

    #[test]
    fn keyboard_host_action_and_field_come_back_through_the_shared_state() {
        let (a, _log, _) = start(0, false);
        a.input(7);
        settle(&a);
        let bits = a.tick(facts(1.0));
        assert_ne!(bits & KEYBOARD, 0);
        assert_ne!(bits & HOST_ACTION, 0);
        assert_ne!(bits & FIELD_CHANGED, 0);
        assert_eq!(a.take_host_action().as_deref(), Some("{\"copy\":\"x\"}"));
        assert!(a.field().is_some());
        assert_eq!(a.take_host_action(), None);
    }

    #[test]
    fn a_target_that_is_not_made_stops_the_loop() {
        let a: Async<u32> = Async::start(|| None::<Fake>, |_| {}).unwrap();
        for _ in 0..1000 {
            if a.shared.lock().unwrap().stopped {
                break;
            }
            std::thread::sleep(Duration::from_millis(1));
        }
        assert_eq!(a.tick(facts(1.0)) & TICK_AGAIN, 0);
    }
}
