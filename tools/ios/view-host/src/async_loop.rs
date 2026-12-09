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
    /// The input changes what is drawn, so a tick follows it. An input that only gives facts to
    /// the loop (the device facts of each second) answers false: it posts no tick (issue 1553).
    fn input_needs_tick(_input: &Self::Input) -> bool {
        true
    }
    /// Seconds from now to the time at which the loop must tick with no input and no display
    /// tick (a pod sync or a feed fetch, issue 1553), or None.
    fn next_wake(&mut self) -> Option<f64> {
        None
    }
    /// The clock of `TickFacts::now` (the display link's clock), in seconds.
    fn clock(&mut self) -> f64 {
        static ORIGIN: std::sync::OnceLock<Instant> = std::sync::OnceLock::new();
        ORIGIN.get_or_init(Instant::now).elapsed().as_secs_f64()
    }
    /// Merges `next` into `prev`, an input posted earlier that the render thread has not taken
    /// yet, when the two can be one (two pointer moves, two pan steps); answers `next` back when
    /// they cannot. Issue 1553: on the iPhone each touch move cost the render thread about 50 ms
    /// (an engine touch turn), so 20 moves a second waited 55 to 84 ms each and ticks waited
    /// behind them; a pointer move that a newer one replaces before it runs is not needed
    /// (browsers coalesce pointer moves to one for each frame, Pointer Events 3 "coalesced events").
    fn merge(_prev: &mut Self::Input, next: Self::Input) -> Option<Self::Input> {
        Some(next)
    }
    /// The host action that waits (JSON), taken once.
    fn host_action(&mut self) -> Option<String> {
        None
    }
}

/// One posted input, in a slot that a later input may still merge into until the render thread
/// takes it (`Target::merge`).
type Slot<I> = Arc<Mutex<Option<I>>>;

enum Message<I> {
    Tick,
    Input(Slot<I>, Instant),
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
    wake_size: u64,
    /// Ticks the render thread made itself at `Target::next_wake` (the display link was off).
    wake_timer: u64,
    /// Inputs merged into an input that was still queued (`Target::merge`).
    inputs_merged: u64,
    /// Display ticks that posted no tick (`frame_policy::post_tick` false).
    ticks_not_posted: u64,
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
    /// A tick is wanted at the next display tick (`frame_policy::post_tick`): the last tick
    /// answered TICK_AGAIN, or an input that needs a frame was posted.
    wanted: bool,
    /// The view size and scale of the last tick posted.
    posted_size: Option<(f64, f64, f64)>,
    /// When the UI thread last posted a tick.
    ui_posted: Option<Instant>,
    /// The message the render thread works on now and when it started it (`tick:WAKE`,
    /// `input:KIND`, `timer`), for the stall record; and whether the stall was reported.
    busy: Option<(Instant, &'static str)>,
    busy_reported: bool,
    /// The record name of the last input posted since the last tick was posted (`input:KIND`).
    input_since_tick: Option<&'static str>,
    /// Ticks posted since the start.
    ticks_posted: u64,
    stats: Stats,
    stopped: bool,
}

/// The UI thread's handle.
pub struct Async<I: Send + 'static> {
    shared: Arc<Mutex<Shared>>,
    /// `Target::input_name` and `Target::input_needs_tick` of the loop.
    describe: fn(&I) -> (&'static str, bool),
    merge: fn(&mut I, I) -> Option<I>,
    /// The slot of the input posted last: a newer input may merge into it while it is queued.
    last_slot: Mutex<Option<Slot<I>>>,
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
        let shared = Arc::new(Mutex::new(Shared { wanted: true, ..Shared::default() }));
        let (queue, messages) = mpsc::channel::<Message<I>>();
        let inner = shared.clone();
        let thread = crate::engine_thread::spawn("bubblepop-render", move || {
            let Some(mut target) = make() else {
                inner.lock().unwrap().stopped = true;
                return;
            };
            run(&mut target, &inner, &messages, &record);
        })?;
        let describe: fn(&I) -> (&'static str, bool) = |input| (T::input_name(input), T::input_needs_tick(input));
        Ok(Self { shared, describe, merge: T::merge, last_slot: Mutex::new(None), queue, thread: Some(thread) })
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

    /// One display tick. It posts an engine tick only when one is wanted (`frame_policy::post_tick`).
    /// Answers: TICK_AGAIN while the loop has work (keep the display link on),
    /// PRESENTED when a frame was presented since the last call, KEYBOARD when the address field
    /// has the focus, HOST_ACTION when an action waits (`take_host_action`), FIELD_CHANGED when
    /// the copy of the address field changed (`field`).
    pub fn tick(&self, facts: TickFacts) -> u32 {
        if let Some(line) = self.with(|s| stall_record(s, Instant::now())) {
            eprintln!("{line}");
        }
        let post = self.with(|s| {
            let posted_wake = s.facts.wake;
            s.facts = facts;
            // The queued tick keeps the reason it was posted for.
            s.facts.wake = posted_wake;
            let size = (facts.width_units, facts.height_units, facts.screen_scale);
            let size_changed = s.posted_size != Some(size);
            if s.tick_in_flight {
                s.stats.ticks_busy += 1;
                return false;
            }
            if !crate::frame_policy::post_tick(false, s.wanted, size_changed) {
                s.stats.ticks_not_posted += 1;
                return false;
            }
            s.facts.wake = wake_reason(s, size_changed);
            match s.facts.wake {
                "first" => s.stats.wake_first += 1,
                "again" => s.stats.wake_again += 1,
                "size" => s.stats.wake_size += 1,
                _ => s.stats.wake_input += 1,
            }
            s.ticks_posted += 1;
            s.input_since_tick = None;
            s.wanted = false;
            s.posted_size = Some(size);
            s.ui_posted = Some(Instant::now());
            s.tick_in_flight = true;
            true
        });
        if post && self.queue.send(Message::Tick).is_err() {
            self.with(|s| s.tick_in_flight = false);
        }
        self.with(|s| {
            let mut bits = s.last_bits & KEYBOARD;
            if crate::frame_policy::link_stays_on(s.tick_in_flight, s.inputs_pending, s.wanted) {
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

    /// Posts one input. Answers TICK_AGAIN (the display link must run to show its result). An
    /// input that needs a frame makes a tick wanted now, so that the next display tick posts it
    /// behind the input in the queue.
    pub fn input(&self, input: I) -> u32 {
        let (name, needs_tick) = (self.describe)(&input);
        let mut last = self.last_slot.lock().unwrap();
        let mut input = Some(input);
        if let Some(slot) = last.as_ref() {
            let mut queued = slot.lock().unwrap();
            if let Some(prev) = queued.as_mut() {
                input = (self.merge)(prev, input.take().expect("an input"));
            }
        }
        let Some(input) = input else {
            // Merged into the queued input: no new message.
            self.with(|s| {
                s.stats.inputs_merged += 1;
                if needs_tick {
                    s.wanted = true;
                    s.input_since_tick = Some(name);
                }
            });
            return TICK_AGAIN;
        };
        self.with(|s| {
            s.inputs_pending += 1;
            if needs_tick {
                s.wanted = true;
                s.input_since_tick = Some(name);
            }
        });
        let slot: Slot<I> = Arc::new(Mutex::new(Some(input)));
        *last = Some(slot.clone());
        if self.queue.send(Message::Input(slot, Instant::now())).is_err() {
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

/// Why the tick that is posted now comes: the first tick, an input posted since the last tick,
/// the last tick asked for one more, else a new view size or scale.
fn wake_reason(s: &Shared, size_changed: bool) -> &'static str {
    if s.ticks_posted == 0 {
        "first"
    } else if let Some(name) = s.input_since_tick {
        name
    } else if s.wanted {
        "again"
    } else if size_changed {
        "size"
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

/// A render thread message longer than this is reported by the UI thread while it runs
/// (`bubblepopRenderBusy`), so that a log shows a render thread that does not answer and what it
/// works on (issue 1553: with `-BubblePopTrace 1` the records stopped after 0.6 s; cause unknown).
const STALL: std::time::Duration = std::time::Duration::from_secs(2);

/// The stall record, once for each long message.
fn stall_record(s: &mut Shared, now: Instant) -> Option<String> {
    let (since, doing) = s.busy?;
    let ms = now.duration_since(since).as_secs_f64() * 1000.0;
    if s.busy_reported || ms < STALL.as_secs_f64() * 1000.0 {
        return None;
    }
    s.busy_reported = true;
    Some(format!("{{\"bubblepopRenderBusy\":{{\"ms\":{ms:.0},\"doing\":\"{doing}\"}}}}"))
}

/// Marks the start (Some) or the end (None) of a render thread message; at the end of a long one,
/// its record (`bubblepopRenderBusyEnded`).
fn mark_busy(shared: &Mutex<Shared>, doing: Option<&'static str>) -> Option<String> {
    let mut s = shared.lock().unwrap();
    let now = Instant::now();
    let ended = match (doing, s.busy) {
        (None, Some((since, what))) if now.duration_since(since) >= STALL => Some(format!(
            "{{\"bubblepopRenderBusyEnded\":{{\"ms\":{:.0},\"doing\":\"{what}\"}}}}",
            now.duration_since(since).as_secs_f64() * 1000.0)),
        _ => None,
    };
    s.busy = doing.map(|d| (now, d));
    s.busy_reported = false;
    ended
}

/// A timer tick is made only when the UI thread posted no tick for this long (its display link
/// is off); else the display ticks poll.
const UI_QUIET: std::time::Duration = std::time::Duration::from_millis(100);
/// The interval of timer ticks while a timer tick answers TICK_AGAIN.
const TIMER_FRAME: std::time::Duration = std::time::Duration::from_micros(16_667);

/// Whether the render thread may tick by itself now (issue 1553): no tick is queued, the UI
/// thread gave the view size once, and its display link is off. Else the time to ask again.
fn timer_tick_allowed(s: &Shared, now: Instant) -> Result<(), Instant> {
    if s.tick_in_flight || s.posted_size.is_none() {
        return Err(now + UI_QUIET);
    }
    match s.ui_posted {
        Some(at) if now.duration_since(at) < UI_QUIET => Err(at + UI_QUIET),
        _ => Ok(()),
    }
}

fn run<T: Target, R: Fn(String)>(target: &mut T, shared: &Mutex<Shared>, messages: &mpsc::Receiver<Message<T::Input>>,
    record: &R) {
    let mut period = Instant::now();
    // The time of the next timer tick, and whether the last timer tick asked for one more.
    let mut deadline: Option<Instant> = None;
    let mut timer_again = false;
    loop {
        let message = match deadline {
            None => match messages.recv() {
                Ok(message) => Some(message),
                Err(_) => break,
            },
            Some(at) => match messages.recv_timeout(at.saturating_duration_since(Instant::now())) {
                Ok(message) => Some(message),
                Err(mpsc::RecvTimeoutError::Timeout) => None,
                Err(mpsc::RecvTimeoutError::Disconnected) => break,
            },
        };
        let start = Instant::now();
        match message {
            None => {
                let allowed = timer_tick_allowed(&shared.lock().unwrap(), start);
                if let Err(retry) = allowed {
                    deadline = Some(retry);
                    continue;
                }
                let mut facts = shared.lock().unwrap().facts;
                mark_busy(shared, Some("timer"));
                let now = target.clock();
                facts.now = now;
                facts.target = now + TIMER_FRAME.as_secs_f64();
                facts.wake = "timer";
                let bits = target.tick(&facts);
                publish(target, shared, bits);
                timer_again = bits & TICK_AGAIN != 0;
                let mut s = shared.lock().unwrap();
                if timer_again {
                    s.wanted = true;
                }
                s.facts.wake = "timer";
                s.stats.ticks_run += 1;
                s.stats.wake_timer += 1;
            }
            Some(Message::Stop) => break,
            Some(Message::Tick) => {
                timer_again = false;
                let wake = shared.lock().unwrap().facts.wake;
                mark_busy(shared, Some(if wake == "first" { "tick:first" } else { "tick" }));
                let facts = shared.lock().unwrap().facts;
                let bits = target.tick(&facts);
                publish(target, shared, bits);
                let mut s = shared.lock().unwrap();
                s.tick_in_flight = false;
                if bits & TICK_AGAIN != 0 {
                    s.wanted = true;
                }
                s.stats.ticks_run += 1;
            }
            Some(Message::Input(slot, posted)) => {
                let waited = start.duration_since(posted).as_secs_f64() * 1000.0;
                // Taken under the slot's lock: no input merges into it after this.
                let input = slot.lock().unwrap().take();
                let bits = match input {
                    Some(input) => {
                        mark_busy(shared, Some(T::input_name(&input)));
                        target.input(input)
                    }
                    None => 0,
                };
                // An input's answer does not say whether the loop keeps ticking: `wanted` (set
                // when the input was posted) asks for the tick that shows its result.
                publish(target, shared, bits & !TICK_AGAIN);
                let mut s = shared.lock().unwrap();
                s.inputs_pending = s.inputs_pending.saturating_sub(1);
                s.stats.inputs += 1;
                if waited > s.stats.queue_wait_ms_max {
                    s.stats.queue_wait_ms_max = waited;
                }
            }
        }
        if let Some(line) = mark_busy(shared, None) {
            record(line);
        }
        // A timer tick that asked for more runs again a frame later (the display link may be off);
        // else the loop's next background time.
        deadline = if timer_again {
            Some(Instant::now() + TIMER_FRAME)
        } else {
            target.next_wake().map(|seconds| Instant::now() + std::time::Duration::from_secs_f64(seconds.min(86_400.0)))
        };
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
                    "size":st.wake_size,"timer":st.wake_timer},"ticksNotPosted":st.ticks_not_posted,"inputsMerged":st.inputs_merged}}).to_string());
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
        /// The answers of `next_wake`, last first (empty: None).
        wakes: Arc<Mutex<Vec<f64>>>,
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
        fn input_needs_tick(input: &u32) -> bool {
            *input != 9
        }
        fn merge(prev: &mut u32, next: u32) -> Option<u32> {
            // 50..59: moves; a newer move replaces a queued one
            if (50..60).contains(prev) && (50..60).contains(&next) {
                *prev = next;
                None
            } else {
                Some(next)
            }
        }
        fn next_wake(&mut self) -> Option<f64> {
            self.wakes.lock().unwrap().pop()
        }
    }

    fn start(tick_ms: u64, again: bool) -> (Async<u32>, Arc<Mutex<Vec<String>>>, Arc<AtomicBool>) {
        let log = Arc::new(Mutex::new(Vec::new()));
        let gate = Arc::new(AtomicBool::new(false));
        let (l, g) = (log.clone(), gate.clone());
        let a = Async::start(move || Some(Fake { log: l, tick_ms, again, gate: g, wakes: Arc::default() }), |_| {}).unwrap();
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
        assert!(a.shared.lock().unwrap().wanted, "an input asks for one more tick");
    }

    /// The display link as `BubblePopView.m` (`asyncTick:`) runs it: one display tick each
    /// `period_ms`, paused when the answer has no TICK_AGAIN. Answers the display ticks made.
    fn display_link(a: &Async<u32>, first: f64, period_ms: u64, max: u32) -> u32 {
        for n in 0..max {
            let bits = a.tick(facts(first));
            if bits & TICK_AGAIN == 0 {
                return n + 1;
            }
            std::thread::sleep(Duration::from_millis(period_ms));
        }
        max
    }

    fn engine_ticks(log: &Arc<Mutex<Vec<String>>>) -> usize {
        log.lock().unwrap().iter().filter(|l| l.starts_with("tick ")).count()
    }

    /// Issue 1553 (iPhone 17 Pro, new tab page at rest): the loop says stop after each tick, but
    /// each display tick posted a new tick and kept the link on while it was queued. Here the
    /// engine tick takes 2 ms and the display ticks come each 5 ms, so the UI thread always reads
    /// the answer before the tick ends: with the earlier rule the link never paused (50 ticks).
    #[test]
    fn a_loop_at_rest_makes_one_tick_and_the_display_link_pauses() {
        let (a, log, _) = start(2, false);
        let display_ticks = display_link(&a, 1.0, 5, 50);
        assert!(display_ticks <= 3, "the display link did not pause: {display_ticks} display ticks");
        assert_eq!(engine_ticks(&log), 1, "one engine tick, the first");
        // The host wakes the link (layoutSubviews, a surface change) with nothing new: no tick.
        let again = display_link(&a, 1.0, 5, 50);
        assert_eq!(again, 1, "a wake with nothing to do pauses at the first display tick");
        assert_eq!(engine_ticks(&log), 1);
        assert!(a.shared.lock().unwrap().stats.ticks_not_posted >= 1);
    }

    #[test]
    fn a_new_size_an_input_and_a_tick_again_post_ticks() {
        let (a, log, _) = start(0, false);
        display_link(&a, 1.0, 2, 50);
        settle(&a);
        assert_eq!(engine_ticks(&log), 1);
        // a new size
        let mut f = facts(2.0);
        f.width_units = 20.0;
        a.tick(f);
        settle(&a);
        assert_eq!(engine_ticks(&log), 2);
        assert_eq!(a.shared.lock().unwrap().facts.wake, "size");
        a.tick(f);
        settle(&a);
        assert_eq!(engine_ticks(&log), 2, "the same size again: no tick");
        // an input that needs a frame: the next display tick posts a tick behind it
        a.input(4);
        a.tick(f);
        settle(&a);
        assert_eq!(engine_ticks(&log), 3);
        assert_eq!(a.shared.lock().unwrap().facts.wake, "input");
        // facts only (the device facts of each second): no tick
        a.input(9);
        settle(&a);
        assert_eq!(a.tick(f) & TICK_AGAIN, 0);
        settle(&a);
        assert_eq!(engine_ticks(&log), 3, "a facts-only input posts no tick");
    }

    /// Issue 1553 (iPhone, build 11ec7ae4bf): with no empty ticks, nothing polled the pod sync
    /// and the feed fetches. A loop at rest whose target gives a wake time ticks once at that time,
    /// with no input and no display tick, and then rests.
    #[test]
    fn a_due_background_job_runs_with_no_input() {
        let log = Arc::new(Mutex::new(Vec::new()));
        let wakes = Arc::new(Mutex::new(Vec::new()));
        let (l, w) = (log.clone(), wakes.clone());
        let a = Async::start(move || Some(Fake { log: l, tick_ms: 0, again: false, gate: Arc::default(), wakes: w }),
            |_| {}).unwrap();
        // the first tick: then the pod load is due at once, and a feed check 0.3 s later
        wakes.lock().unwrap().extend([0.3, 0.0]);
        assert!(display_link(&a, 1.0, 5, 50) <= 3);
        assert_eq!(engine_ticks(&log), 1);
        std::thread::sleep(Duration::from_millis(250));
        assert_eq!(engine_ticks(&log), 2, "the due pod load: one timer tick after the UI went quiet");
        assert_eq!(a.shared.lock().unwrap().facts.wake, "timer");
        std::thread::sleep(Duration::from_millis(450));
        assert_eq!(engine_ticks(&log), 3, "the due feed check: one more timer tick");
        std::thread::sleep(Duration::from_millis(300));
        assert_eq!(engine_ticks(&log), 3, "nothing due: no tick");
        assert_eq!(a.shared.lock().unwrap().stats.wake_timer, 2);
    }

    /// Issue 1553, second regression: the first tick answered no TICK_AGAIN and gave a retry time
    /// (a render call that failed at start). The loop tries again with no input and no display
    /// tick, and the frame comes.
    #[test]
    fn a_failed_first_tick_is_tried_again_with_no_input() {
        let log = Arc::new(Mutex::new(Vec::new()));
        let wakes = Arc::new(Mutex::new(vec![0.05]));
        let (l, w) = (log.clone(), wakes.clone());
        let a = Async::start(move || Some(Fake { log: l, tick_ms: 0, again: false, gate: Arc::default(), wakes: w }),
            |_| {}).unwrap();
        display_link(&a, 1.0, 5, 50);
        std::thread::sleep(Duration::from_millis(300));
        assert_eq!(engine_ticks(&log), 2, "the retry ran");
        assert_ne!(a.shared.lock().unwrap().stats.presented, 0);
    }

    /// Issue 1553: moves posted while the render thread is busy merge into the queued move, so the
    /// render thread runs the newest one once; a move after another kind of input is not merged
    /// across it, and the order of kinds stays.
    #[test]
    fn queued_moves_merge_and_keep_the_order_of_other_inputs() {
        let (a, log, gate) = start(0, false);
        gate.store(true, Ordering::SeqCst);
        a.tick(facts(1.0)); // the render thread waits in this tick
        std::thread::sleep(Duration::from_millis(20));
        a.input(2); // down
        for m in 50..56 {
            a.input(m);
        }
        a.input(3); // up
        a.input(57);
        gate.store(false, Ordering::SeqCst);
        settle(&a);
        let log = log.lock().unwrap().clone();
        assert_eq!(log[1..], ["input 2", "input 55", "input 3", "input 57"], "{log:?}");
        assert_eq!(a.shared.lock().unwrap().stats.inputs_merged, 5);
        assert_eq!(a.shared.lock().unwrap().inputs_pending, 0);
    }

    #[test]
    fn a_long_render_message_is_reported_once_while_it_runs() {
        let start = Instant::now();
        let mut s = Shared { busy: Some((start, "tick:first")), ..Shared::default() };
        assert_eq!(stall_record(&mut s, start + Duration::from_millis(500)), None);
        let line = stall_record(&mut s, start + Duration::from_millis(2500)).unwrap();
        assert_eq!(line, "{\"bubblepopRenderBusy\":{\"ms\":2500,\"doing\":\"tick:first\"}}");
        assert_eq!(stall_record(&mut s, start + Duration::from_millis(3000)), None, "once");
        let shared = Mutex::new(Shared { busy: Some((Instant::now() - Duration::from_secs(3), "input:touch")),
            ..Shared::default() });
        assert!(mark_busy(&shared, None).unwrap().contains("\"doing\":\"input:touch\""));
        assert!(mark_busy(&shared, Some("timer")).is_none());
    }

    #[test]
    fn no_timer_tick_while_the_display_link_runs() {
        let s = Shared { posted_size: Some((1.0, 1.0, 1.0)), ui_posted: Some(Instant::now()), ..Shared::default() };
        assert!(timer_tick_allowed(&s, Instant::now()).is_err());
        let quiet = Instant::now() + UI_QUIET;
        assert!(timer_tick_allowed(&s, quiet).is_ok());
        let busy = Shared { tick_in_flight: true, ..s };
        assert!(timer_tick_allowed(&busy, quiet).is_err());
        assert!(timer_tick_allowed(&Shared::default(), quiet).is_err(), "no view size yet");
    }

    #[test]
    fn a_target_that_asks_for_more_keeps_ticking() {
        let (a, log, _) = start(0, true);
        for n in 0..5 {
            let bits = a.tick(facts(f64::from(n)));
            assert_ne!(bits & TICK_AGAIN, 0);
            settle(&a);
        }
        assert_eq!(engine_ticks(&log), 5);
        assert_eq!(a.shared.lock().unwrap().facts.wake, "again");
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
