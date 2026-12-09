//! The frame loop of a BubblePopView host in Rust (https://github.com/danbri/factoidal-core/issues/1495,
//! Foafnaut for Android): one call per display tick (`bpk_loop_tick`) and one per input.
//!
//! It does what `drawFrame`, `displayFrame:`, `pollNavigation`, the touch methods and the pan
//! handler of `tools/ios/BubblePopView.m` do, with the rules of `frame_policy.rs`: document
//! start, presentation and network turns, the skip rule, the render request with the fields of
//! the iOS host, the scale rule, flings, navigation, the record each second. It moves facts and
//! bytes; every browser decision stays in Lean, behind the `bpk_view_*` functions that it calls.
//!
//! The Android host uses it (`tools/android/jni-host`). The iOS host keeps its Objective-C loop
//! until it moves here too (issue 1495, record section 3).

use std::ffi::{CStr, CString, c_char, c_void};

use serde_json::{Value, json};

use crate::frame_policy::{self as policy, Activity, DeviceFacts, FrameFacts, FramePolicy, Period, ProcessFacts};
use crate::ViewHost;
use crate::browser_host::{self, PageKey};

/// `kBubblePopStepsPerMs` of the iOS host: the instruction budget of a script turn per ms.
const STEPS_PER_MS: u32 = 7000;
/// The answer bits of `bpk_loop_tick` and of the input functions.
pub const LOOP_TICK_AGAIN: u32 = 1;
pub const LOOP_PRESENTED: u32 = 2;
pub const LOOP_SKIPPED: u32 = 4;
pub const LOOP_KEYBOARD: u32 = 8;
pub const LOOP_HOST_ACTION: u32 = 16;
/// The bits of `bpk_view_input` that this loop reads (`lib.rs`).
const INPUT_CONSUMED: u32 = 1;
const INPUT_ADDRESS_FOCUSED: u32 = 2;
const INPUT_NAVIGATED: u32 = 4;
const INPUT_REDRAW: u32 = 8;
const INPUT_LOADING: u32 = 64;
const INPUT_HOST_ACTION: u32 = 256;
const INPUT_BACKGROUND: u32 = 512;
/// The USB HID usage of the A key and the Command bit of a key's modifiers (`bpk_view_input`
/// kind 16; UIKit's `selectAll:` sends the same, BubblePopView.m `editKey:`).
const HID_KEY_A: i32 = 4;
const MODIFIER_COMMAND: u32 = 2;
/// The bits of `bpk_view_fling_step`.
const FLING_MOVED: u32 = 1;
const FLING_RUNNING: u32 = 2;
/// Touch kinds (`BubblePopTouch.h`).
pub const TOUCH_DOWN: u32 = 2;
pub const TOUCH_MOVE: u32 = 3;
pub const TOUCH_UP: u32 = 4;
pub const TOUCH_CANCEL: u32 = 14;

unsafe extern "C" {
    fn web_render_free(pointer: *mut c_void);
}

/// The loop state of one view. It holds the view by pointer: destroy the loop first.
pub struct FrameLoop {
    view: *mut ViewHost,
    document: CString,
    url: CString,
    bundled: Option<CString>,
    browser: bool,
    permit_audio: u8,
    platform: &'static str,
    started: bool,
    session: bool,
    full_turn_sent: bool,
    script_start_view_ms: u64,
    script_initial_clock: u64,
    script_clock: u64,
    script_wake: Option<u64>,
    network_pending: bool,
    /// A pod sync or a feed fetch runs (`INPUT_BACKGROUND` of the last pod poll).
    background: bool,
    /// The host wakes the loop with a timer (`next_wake`; the async host): a running sync or fetch
    /// then does not keep the display link on, the timer polls it (issue 1553).
    timer_wake: bool,
    /// When the loop must tick again for a pod sync or a feed fetch (`policy::background_wake`),
    /// on the clock of `now`.
    background_at: Option<f64>,
    /// When a host with a timer tries again after a failed render call (`policy::RETRY_SECONDS`).
    retry_at: Option<f64>,
    /// When the loop must tick again for a script wake that is too far ahead to keep the display
    /// link on (`policy::script_wake_plan`), on the clock of `now`.
    script_wake_at: Option<f64>,
    navigation_loading: bool,
    /// The display link time of the last pod poll (seconds).
    pod_polled: f64,
    flinging: bool,
    animated: Option<Value>,
    commands: Option<Value>,
    animated_gen: u64,
    commands_gen: u64,
    turn_this_tick: bool,
    policy: FramePolicy,
    /// The scale rule: 0 off (full resolution), else the zoom unit the engine may lower to.
    animation_zoom_unit: u32,
    fixed_scale: f64,
    origin: f64,
    last_view_ms: u64,
    last_scale: f64,
    last_size: (u32, u32),
    pending_drain: bool,
    period: Period,
    /// The start of the open period (a copy, so that a frame of a period younger than 1 s does
    /// not read /proc).
    period_start: f64,
    idle: bool,
    /// `now_seconds` and the process CPU ms when the loop went idle (for `bubblepopIdleEnded`).
    idle_since: f64,
    idle_cpu_ms: f64,
    /// The frame trace (`bpk_view_set_trace`): records for each render call and script turn.
    trace: bool,
    trace_frame: u64,
    /// `now_seconds` at create: the origin of the trace times (`created` restarts at a navigation).
    trace_origin: f64,
    /// Why the current tick came (`policy::idle_ended_record`); the async host sets it before
    /// each tick (`note_wake`), a host that calls `bpk_loop_tick` directly leaves "host".
    wake: &'static str,
    device: DeviceFacts,
    host_action: bool,
    /// Split lines printed (`split_line`).
    split_lines: u32,
    /// `now_seconds` when the loop was made, and at the start of the last tick's work.
    created: f64,
    last_tick_start: f64,
    /// The parts of the current tick outside the render call (ms), for `split_line`.
    tick: TickSplit,
    /// Sums from the loop's creation to the first presented frame; printed once then
    /// (`bubblepopStartup`), and None after that.
    startup: Option<Startup>,
    /// `bpk_view_prepare_gpu` was called (once, at the first tick).
    gpu_prepared: bool,
    /// The page's focused text control, from the last script turn (`textEntry`: `type`); None
    /// when the focus is not in a text control. The keyboard shows while it is set, and keys go
    /// to the page (issue https://github.com/danbri/factoidal-core/issues/1473).
    page_text: Option<Value>,
    /// A form that the page submitted (a turn's `navigate`), routed after the turn.
    page_form: Option<Value>,
    /// The person hid the keyboard (Escape, the iOS hide-keyboard button) while a page control
    /// had the focus; the next touch shows it again.
    page_text_hidden: bool,
    /// Text events sent since the last presented frame (`bubblepopText`), and the time of the
    /// first of them, for `bubblepopTextShown`.
    text_events: u32,
    text_first: f64,
}

/// The parts of one tick outside the render call, in ms.
#[derive(Clone, Copy, Default)]
struct TickSplit {
    /// From the display tick (vsync time given by the host) to the start of the work; negative or
    /// absurd values (another clock) are kept out of the records.
    lag: f64,
    /// Since the start of the previous tick.
    gap: f64,
    /// Document start or resize start (the engine session and the page's first script run).
    start: f64,
    /// The script presentation turn and the network turn.
    presentation: f64,
    network: f64,
}

/// Startup phases (ms), from `bpk_loop_create` to the first presented frame (issue 1495: on the
/// moto g06 the first frame of a second start took 5.35 s, of which the render call was 0.35 s).
#[derive(Clone, Copy, Default)]
struct Startup {
    first_tick_after_create: f64,
    document_start: f64,
    presentation: f64,
    network: f64,
    render: f64,
    ticks: u32,
    renders: u32,
    skipped: u32,
}

fn text(pointer: *const c_char) -> Option<String> {
    if pointer.is_null() {
        return None;
    }
    unsafe { CStr::from_ptr(pointer) }.to_str().ok().map(str::to_owned)
}

fn cstring(text: String) -> CString {
    CString::new(text.replace('\0', "")).unwrap_or_default()
}

/// Takes a reply of a `bpk_view_*` function as JSON and frees it with `free`.
fn take_json(reply: *mut c_char, free: unsafe extern "C" fn(*mut c_void)) -> Option<Value> {
    if reply.is_null() {
        return None;
    }
    let value = serde_json::from_slice(unsafe { CStr::from_ptr(reply) }.to_bytes()).ok();
    unsafe { free(reply.cast()) };
    value
}

unsafe extern "C" fn runtime_free(pointer: *mut c_void) {
    unsafe { crate::bpk_view_runtime_free(pointer) }
}

unsafe extern "C" fn engine_free(pointer: *mut c_void) {
    unsafe { web_render_free(pointer) }
}

/// The clock of the platform's frame times. Linux and Android: CLOCK_MONOTONIC (1), the clock of
/// Choreographer's `frameTimeNanos`. Apple: CLOCK_UPTIME_RAW (8), the clock of
/// `CACurrentMediaTime` and of `CADisplayLink.timestamp` (`mach_absolute_time`). Until 2026-12-08
/// this was 1 on every platform; on Darwin 1 is no clock, `clock_gettime` failed, and every time
/// of the loop read 0 (issue 1505: the iOS host moved onto this loop).
#[cfg(target_vendor = "apple")]
const MONOTONIC_CLOCK: i32 = 8;
#[cfg(not(target_vendor = "apple"))]
const MONOTONIC_CLOCK: i32 = 1;
/// CLOCK_PROCESS_CPUTIME_ID: 2 on Linux and Android, 12 on Apple platforms.
#[cfg(target_vendor = "apple")]
const PROCESS_CPU_CLOCK: i32 = 12;
#[cfg(not(target_vendor = "apple"))]
const PROCESS_CPU_CLOCK: i32 = 2;

/// A monotonic time in seconds (the same clock as the platform's frame times on Linux and
/// Android: CLOCK_MONOTONIC).
fn now_seconds() -> f64 {
    #[repr(C)]
    struct Timespec { sec: i64, nsec: i64 }
    unsafe extern "C" { fn clock_gettime(clock: i32, out: *mut Timespec) -> i32; }
    let mut t = Timespec { sec: 0, nsec: 0 };
    if unsafe { clock_gettime(MONOTONIC_CLOCK, &mut t) } != 0 {
        return 0.0;
    }
    t.sec as f64 + t.nsec as f64 / 1.0e9
}

/// CPU time of the process (user and system), in ms (`PROCESS_CPU_CLOCK`).
fn process_cpu_ms() -> f64 {
    #[repr(C)]
    struct Timespec { sec: i64, nsec: i64 }
    unsafe extern "C" { fn clock_gettime(clock: i32, out: *mut Timespec) -> i32; }
    let mut t = Timespec { sec: 0, nsec: 0 };
    if unsafe { clock_gettime(PROCESS_CPU_CLOCK, &mut t) } != 0 {
        return 0.0;
    }
    t.sec as f64 * 1000.0 + t.nsec as f64 / 1.0e6
}

fn process_facts() -> ProcessFacts {
    let (rss_mb, rss_peak_mb, threads) = std::fs::read_to_string("/proc/self/status")
        .map(|text| policy::parse_proc_status(&text)).unwrap_or((0.0, 0.0, 0));
    ProcessFacts { cpu_ms: process_cpu_ms(), rss_mb, rss_peak_mb, threads }
}

/// The trace line of a turn that asks for a later turn (`nextWake`), with the engine's facts that
/// decide it (`WebScripts.turnAnswerOf`: the loop not idle, the first timer, an animation frame
/// request, a pointer move that waits, audio). `source` is the first match: "timer" (the first
/// timer is due at `nextWake`), "frame" (animation frame callbacks wait), "now" (due at the
/// turn's own clock: the loop has tasks, or a move or the compositor asks), else "other".
/// None when the turn asks for no later turn. Issue 1553.
fn turn_wake_record(turn: &Value) -> Option<String> {
    let wake = turn.get("nextWake").and_then(Value::as_u64)?;
    let clock = turn.get("clock").and_then(Value::as_u64).unwrap_or(0);
    let next_timer = turn.get("nextTimer").and_then(Value::as_u64);
    let frames = turn.get("frames").and_then(Value::as_u64).unwrap_or(0);
    let source = if next_timer == Some(wake) {
        "timer"
    } else if frames > 0 {
        "frame"
    } else if wake <= clock {
        "now"
    } else {
        "other"
    };
    Some(json!({"bubblepopTurnWake":{"source":source,"nextWake":wake,"clock":clock,
        "timers":turn.get("timers"),"nextTimer":next_timer,"frames":frames,"quiet":turn.get("quiet"),
        "changed":turn.get("changed"),"animated":turn.get("animated").and_then(Value::as_array).map(Vec::len),
        "audio":turn.get("audio").and_then(Value::as_object).map(|a| a.len())}}).to_string())
}

#[cfg(test)]
mod wake_tests {
    use super::*;

    #[test]
    fn the_wake_record_names_its_source() {
        let timer = json!({"nextWake":500,"clock":100,"timers":1,"nextTimer":500,"frames":0});
        assert!(turn_wake_record(&timer).unwrap().contains("\"source\":\"timer\""));
        let frame = json!({"nextWake":116,"clock":100,"timers":0,"frames":2});
        assert!(turn_wake_record(&frame).unwrap().contains("\"source\":\"frame\""));
        let now = json!({"nextWake":100,"clock":100,"timers":0,"frames":0});
        assert!(turn_wake_record(&now).unwrap().contains("\"source\":\"now\""));
        assert_eq!(turn_wake_record(&json!({"nextWake":null,"clock":5})), None);
    }
}

impl FrameLoop {
    fn view(&mut self) -> &mut ViewHost {
        // SAFETY: the host gives a live view at create and destroys the loop before the view.
        unsafe { &mut *self.view }
    }

    fn view_ms(&mut self, now: f64) -> u64 {
        self.last_view_ms = policy::view_time_ms(self.origin, now, self.last_view_ms);
        self.last_view_ms
    }

    fn page_ms(&self, view_ms: u64) -> u64 {
        policy::page_time_ms(view_ms, self.script_start_view_ms, self.script_initial_clock)
    }

    fn take_turn(&mut self, turn: &Value, full: bool) {
        self.policy.needs_render = true;
        // Page WebGPU and WebGL commands (issue 1311): replayed on the view's device before the
        // frame that draws them. A view with no GPU yet drops them (its page has no adapter
        // until the GPU exists: the start request says `gpuReplay` for every document).
        if let Some((page, commands)) = bubblepop_native_core::runtime::turn_page_gpu(turn) {
            let view = self.view();
            let owner = view.session.id();
            match view.gpu.as_mut() {
                Some(gpu) => {
                    let reads = gpu.replay_page_gpu(&owner, page, &commands);
                    if !reads.is_empty() {
                        // readbacks to Lean (`gpuRead`) are not wired in this host yet
                        eprintln!("{}", json!({"pageGpuReadsDropped": reads.len(), "page": page}));
                    }
                }
                None => eprintln!("{}", json!({"pageGpuDropped": commands.len(), "page": page})),
            }
        }
        // Every turn says where the focus is: `textEntry` is present only while the focused
        // element is a text control or an editing host (`WebScripts.textEntryFields`).
        self.page_text = turn.get("textEntry").filter(|t| t.is_object()).cloned();
        // The same fact for the engine's edit commands (Paste, Select All; issue 1578).
        let text_entry = self.page_text.is_some();
        if let Some(view) = self.view().browser.as_mut() {
            view.browser.page_text_entry = text_entry;
        }
        if self.page_text.is_none() {
            self.page_text_hidden = false;
        }
        if let Some(nav) = turn.get("navigate").filter(|n| n.is_object()) {
            self.page_form = Some(nav.clone());
        }
        self.script_wake = turn.get("nextWake").and_then(Value::as_u64);
        self.script_clock = turn.get("clock").and_then(Value::as_u64).unwrap_or(0);
        if let Some(animated) = turn.get("animated") {
            if self.animated.as_ref() != Some(animated) {
                self.animated = Some(animated.clone());
                self.animated_gen += 1;
            }
        }
        if full || turn.get("changed").and_then(Value::as_bool) == Some(true) {
            let commands = turn.get("commands").cloned();
            if commands != self.commands {
                self.commands = commands;
                self.commands_gen += 1;
            }
        }
        if let Some(logs) = turn.get("logs").and_then(Value::as_array) {
            for line in logs {
                eprintln!("{}", json!({"bubblepopLog":{"l":line}}));
            }
        }
    }

    fn install_start(&mut self, start: &Value, view_ms: u64) {
        self.script_start_view_ms = view_ms;
        self.session = start.get("session").is_some();
        self.script_initial_clock = start.get("clock").and_then(Value::as_u64).unwrap_or(0);
        self.full_turn_sent = false;
        self.take_turn(start, true);
    }

    fn start_document(&mut self, now: f64, width: u32, height: u32, zoom: u32) {
        self.started = true;
        let view = self.view;
        if let (Some(name), true) = (self.bundled.as_ref(), self.url.as_bytes().is_empty()) {
            unsafe { crate::bpk_view_set_bundled_name(&mut *view, name.as_ptr()) };
        }
        let reply = unsafe {
            crate::bpk_view_document_start(&mut *view, self.document.as_ptr(), self.url.as_ptr(),
                width, height, zoom, STEPS_PER_MS, self.permit_audio)
        };
        match take_json(reply, runtime_free) {
            Some(start) if start.get("error").is_some() => {
                eprintln!("{}", json!({"bubblepopRuntime": start["error"]}));
            }
            Some(start) => {
                let view_ms = self.view_ms(now);
                self.install_start(&start, view_ms);
            }
            None => {}
        }
    }

    fn resize_document(&mut self, now: f64, width: u32, height: u32, zoom: u32) {
        let view = self.view;
        if self.session || unsafe { crate::bpk_view_needs_runtime_resize(&mut *view, width, height, zoom) } == 0 {
            return;
        }
        let reply = unsafe {
            crate::bpk_view_resize_start(&mut *view, self.document.as_ptr(), width, height, zoom, self.permit_audio)
        };
        if let Some(start) = take_json(reply, runtime_free) {
            if start.get("error").is_some() {
                eprintln!("{}", json!({"bubblepopRuntime": start["error"]}));
            } else {
                let view_ms = self.view_ms(now);
                self.install_start(&start, view_ms);
            }
        }
    }

    fn presentation_turn(&mut self, turn_ms: u64, width: u32, height: u32, zoom: u32) {
        let elapsed = self.page_ms(turn_ms);
        if !self.session || (self.full_turn_sent && self.script_wake.is_none_or(|wake| elapsed < wake)) {
            return;
        }
        let advance = elapsed.saturating_sub(self.script_clock);
        let full = !self.full_turn_sent;
        let view = self.view;
        let turn_started = now_seconds();
        let reply = unsafe {
            crate::bpk_view_script_presentation(&mut *view, advance, u8::from(full), width, height, zoom)
        };
        self.period.turns += 1;
        if self.trace {
            let now = now_seconds();
            eprintln!("{}", policy::script_trace_record((now - self.trace_origin) * 1000.0, "presentation",
                (now - turn_started) * 1000.0, advance));
        }
        if let Some(turn) = take_json(reply, engine_free) {
            if self.trace {
                // Why the engine asks for the next turn (issue 1553: on the iPhone the new tab
                // page at rest had a presentation turn in every frame): the engine's own facts.
                if let Some(line) = turn_wake_record(&turn) {
                    eprintln!("{line}");
                }
            }
            self.full_turn_sent = true;
            self.turn_this_tick = true;
            self.take_turn(&turn, full);
            self.follow_page_form();
        } else {
            // No answer (the view host wrote the reason): try again later, not at the next tick.
            // A wake that was due stayed due, and the loop made a failed turn at every display
            // tick (issue https://github.com/danbri/factoidal-core/issues/1553).
            let retry = policy::failed_turn_wake(elapsed);
            eprintln!("{}", json!({"bubblepopTurnFailed":{"full":full,"pageMs":elapsed,
                "wake":self.script_wake,"retryMs":retry}}));
            self.script_wake = Some(retry);
        }
    }

    fn network_turn(&mut self, turn_ms: u64, width: u32, height: u32, zoom: u32) {
        if !self.session {
            self.network_pending = false;
            return;
        }
        let advance = self.page_ms(turn_ms).saturating_sub(self.script_clock);
        let mut pending = 0u8;
        let view = self.view;
        let reply = unsafe {
            crate::bpk_view_script_network(&mut *view, advance, width, height, zoom, &mut pending)
        };
        self.network_pending = pending != 0;
        match take_json(reply, runtime_free) {
            Some(turn) if turn.get("error").is_some() => {
                eprintln!("{}", json!({"bubblepopRuntime": turn["error"]}));
            }
            Some(turn) if turn.is_object() => {
                self.turn_this_tick = true;
                self.take_turn(&turn, false);
                self.follow_page_form();
            }
            _ => {}
        }
    }

    /// The document that a navigation committed replaces the old one; the next tick starts it.
    fn take_navigated(&mut self) {
        let next = take_json(unsafe { crate::bpk_view_document(self.view()) }, runtime_free);
        let (Some(source), Some(url)) = (
            next.as_ref().and_then(|n| n.get("source")).and_then(Value::as_str),
            next.as_ref().and_then(|n| n.get("url")).and_then(Value::as_str),
        ) else {
            eprintln!("{}", json!({"bubblepopRuntime":"the navigation gave no document"}));
            return;
        };
        self.document = cstring(source.to_owned());
        self.url = cstring(url.to_owned());
        self.started = false;
        self.session = false;
        self.network_pending = false;
        self.script_wake = None;
        self.script_initial_clock = 0;
        self.script_clock = 0;
        self.script_start_view_ms = 0;
        self.animated = None;
        self.commands = None;
        self.animated_gen += 1;
        self.commands_gen += 1;
        self.full_turn_sent = false;
        self.page_text = None;
        self.page_form = None;
        self.policy.reset_document();
        // A new document: its own startup line, from the commit to its first presented frame.
        self.startup = Some(Startup::default());
        self.created = now_seconds();
    }

    /// The bits of `bpk_view_input` (or of a menu choice) as loop state; the answer bits.
    fn take_browser_bits(&mut self, bits: u32) -> u32 {
        self.note_browser_bits(bits);
        self.wake_bits()
    }

    /// The state part of `take_browser_bits`, for a caller that does not answer the bits: the
    /// host action flag stays set, and the tick answers it (`LOOP_HOST_ACTION`). Before, such a
    /// caller called `take_browser_bits` and dropped its answer, which cleared the flag: the pod
    /// token that Settings saved (a page form, `follow_page_form`) never reached the app, so the
    /// Keychain did not keep it and Settings showed "Not set" after a restart (2026-12-09).
    fn note_browser_bits(&mut self, bits: u32) {
        if bits & INPUT_LOADING != 0 {
            self.navigation_loading = true;
            eprintln!("{{\"bubblepopNavigation\":\"loading\"}}");
        }
        if bits & INPUT_NAVIGATED != 0 {
            self.take_navigated();
        }
        if bits & (INPUT_REDRAW | INPUT_NAVIGATED | INPUT_LOADING) != 0 {
            self.policy.needs_render = true;
        }
        if bits & INPUT_HOST_ACTION != 0 {
            self.host_action = true;
        }
        self.page_text_edit();
    }

    /// A row of the edit menu of the page's focused text control (issue 1518; `WebShell.pageEditRows`):
    /// Paste asks the app for the pasteboard (host action `{"paste":"page"}`; the text comes back
    /// through `bpk_loop_paste`), Select All is the Command-A key for the control.
    fn page_text_edit(&mut self) {
        let Some(edit) = self.view().page_text_edit.take() else { return };
        if self.page_text.is_none() {
            return;
        }
        let started = now_seconds();
        match edit {
            "paste" => {
                self.view().host_action = Some(json!({"paste":"page"}));
                self.host_action = true;
            }
            "selectAll" => {
                if let PageKey::Send(fields) = browser_host::page_key(browser_host::KEY, HID_KEY_A, MODIFIER_COMMAND) {
                    self.page_key(&fields);
                    self.text_event("page", "key", 1, started);
                }
            }
            _ => {}
        }
    }

    fn wake_bits(&mut self) -> u32 {
        let mut out = LOOP_TICK_AGAIN;
        if self.keyboard_wanted() {
            out |= LOOP_KEYBOARD;
        }
        if std::mem::take(&mut self.host_action) {
            out |= LOOP_HOST_ACTION;
        }
        out
    }

    /// The soft keyboard is for a control of the page: a script turn said that a text control
    /// has the focus, and the person did not hide the keyboard since.
    fn page_keyboard(&self) -> bool {
        self.page_text.is_some() && !self.page_text_hidden
    }

    /// The keyboard bit of every answer (`policy::keyboard_wanted`).
    fn keyboard_wanted(&mut self) -> bool {
        let address = self.browser && crate::bpk_view_address_focused(self.view()) != 0;
        policy::keyboard_wanted(self.browser, self.page_text.is_some(), self.page_text_hidden, address)
    }

    /// One `bubblepopText` record (no text content) and the start of its shown-time count.
    fn text_event(&mut self, route: &str, kind: &str, len: usize, started: f64) {
        let done = now_seconds();
        eprintln!("{}", policy::text_record(route, kind, len, (done - started) * 1000.0));
        if self.text_events == 0 {
            self.text_first = started;
        }
        self.text_events += 1;
    }

    /// Routes a form that the last turns submitted (`bpk_view_page_form`), after the turns: a
    /// navigation replaces the document that gave them.
    fn follow_page_form(&mut self) {
        let Some(nav) = self.page_form.take() else { return };
        if !self.browser {
            return;
        }
        let nav = cstring(nav.to_string());
        let bits = unsafe { crate::bpk_view_page_form(self.view(), nav.as_ptr()) };
        eprintln!("{}", json!({"bubblepopPageForm":{"bits":bits}}));
        self.note_browser_bits(bits);
    }

    /// A key for the page's focused text control (`bpk_view_page_key`): `key` has `text`, or
    /// `mac` and `modifiers`.
    fn page_key(&mut self, key: &Value) {
        let (width, height) = self.last_size;
        let zoom = policy::zoom_unit(self.last_scale);
        let encoded = cstring(key.to_string());
        let reply = unsafe { crate::bpk_view_page_key(self.view(), encoded.as_ptr(), width, height, zoom) };
        match take_json(reply, runtime_free) {
            Some(turn) if turn.get("error").is_some() => {
                eprintln!("{}", json!({"bubblepopRuntime": turn["error"]}));
            }
            Some(turn) if turn.is_object() => {
                self.turn_this_tick = true;
                self.take_turn(&turn, false);
            }
            _ => {}
        }
        self.follow_page_form();
    }

    fn poll_navigation(&mut self) {
        let bits = unsafe { crate::bpk_view_poll_navigation(self.view()) };
        self.navigation_loading = bits & INPUT_LOADING != 0;
        if !self.navigation_loading {
            eprintln!("{}", json!({"bubblepopNavigation":"end","bits":bits}));
        }
        if bits & INPUT_NAVIGATED != 0 {
            self.take_navigated();
        }
        if bits & (INPUT_REDRAW | INPUT_NAVIGATED) != 0 {
            self.policy.needs_render = true;
        }
    }

    fn submit_touch(&mut self, event: Option<&Value>, now: f64) {
        let (width, height) = self.last_size;
        let zoom = policy::zoom_unit(self.last_scale);
        let encoded = event.map(|e| cstring(e.to_string()));
        let admitted = self.view_ms(now);
        let html = if self.session { std::ptr::null() } else { self.document.as_ptr() };
        let view = self.view;
        let reply = unsafe {
            crate::bpk_view_touch(&mut *view, html, encoded.as_ref().map_or(std::ptr::null(), |e| e.as_ptr()),
                width, height, zoom, self.permit_audio)
        };
        let Some(answer) = take_json(reply, runtime_free) else { return };
        if let Some(error) = answer.get("error") {
            eprintln!("{}", json!({"bubblepopRuntime": error}));
            return;
        }
        let Some(receipts) = answer.as_array() else { return };
        for receipt in receipts.clone() {
            if let Some(start) = receipt.get("start") {
                let after = start.get("afterMs").and_then(Value::as_u64).unwrap_or(0);
                self.install_start(&start["turn"], admitted.saturating_add(after));
            }
            if let Some(turn) = receipt.get("turn") {
                self.take_turn(turn, false);
            }
            if let Some(problem) = receipt.get("error") {
                eprintln!("{}", json!({"bubblepopTouch":{"error":problem}}));
            }
        }
        self.follow_page_form();
    }

    fn record(&mut self, now: f64) {
        if !self.period.open() {
            return;
        }
        if now - self.period_start < 1.0 {
            return;
        }
        let (w, h) = self.last_size;
        let facts = process_facts();
        if let Some(line) = self.period.record(now, &facts, &self.device, w, h, self.last_scale, self.platform) {
            eprintln!("{line}");
            self.period_start = now;
        }
    }

    fn tick(&mut self, surface: *mut c_void, now: f64, target: f64, width_units: f64, height_units: f64,
        screen_scale: f64) -> u32 {
        let tick_start = now_seconds();
        self.tick = TickSplit { lag: (tick_start - now) * 1000.0, ..TickSplit::default() };
        if self.last_tick_start > 0.0 {
            self.tick.gap = (tick_start - self.last_tick_start) * 1000.0;
        }
        if let Some(s) = self.startup.as_mut() {
            if s.ticks == 0 {
                s.first_tick_after_create = (tick_start - self.created) * 1000.0;
            }
            s.ticks += 1;
        }
        if !self.period.open() {
            self.period.begin(now, process_cpu_ms());
            self.period_start = now;
        }
        if self.idle {
            self.idle = false;
            eprintln!("{}", policy::idle_ended_record(tick_start, tick_start - self.idle_since,
                process_cpu_ms() - self.idle_cpu_ms, self.wake));
        }
        self.period.ticks += 1;
        self.period.lag(self.tick.lag);
        if self.last_tick_start > 0.0 {
            self.period.tick_gap(self.tick.gap);
        }
        self.last_tick_start = tick_start;
        if self.navigation_loading {
            self.poll_navigation();
        }
        // The pod sync (issue 1500) and the feeds of the new tab page: at most every 500 ms; Lean
        // says when a sync or a fetch is due.
        if self.browser && now - self.pod_polled >= 0.5 {
            self.pod_polled = now;
            // A sync ended (REDRAW), or the new tab page was made again with new feed items
            // (NAVIGATED: take it as after a navigation).
            let bits = unsafe { crate::bpk_view_poll_pod(self.view()) };
            self.background = bits & INPUT_BACKGROUND != 0;
            if bits & INPUT_NAVIGATED != 0 {
                self.take_navigated();
            }
            if bits & (INPUT_REDRAW | INPUT_NAVIGATED) != 0 {
                self.policy.needs_render = true;
            }
        }
        let scale = policy::render_scale(self.fixed_scale, self.animation_zoom_unit,
            self.policy.next_zoom_unit, screen_scale);
        let zoom = policy::zoom_unit(scale);
        let width = policy::pixels(width_units, scale);
        let height = policy::pixels(height_units, scale);
        self.last_scale = scale;
        if self.flinging {
            let bits = crate::bpk_view_fling_step(self.view(), target, zoom);
            if bits & FLING_MOVED != 0 {
                self.policy.needs_render = true;
            }
            if bits & FLING_RUNNING == 0 {
                self.flinging = false;
                self.policy.needs_render = true;
            }
        }
        self.turn_this_tick = false;
        let turn_ms = self.view_ms(now);
        let time = turn_ms;
        let frame_start = now_seconds();
        if !self.gpu_prepared {
            // The device and the pipeline compile start before the document start, so the
            // driver compiles while the page's scripts run (`bpk_view_prepare_gpu`).
            self.gpu_prepared = true;
            unsafe { crate::bpk_view_prepare_gpu(&mut *self.view, surface, width, height) };
        }
        if self.started {
            self.resize_document(now, width, height, zoom);
        } else {
            self.start_document(now, width, height, zoom);
        }
        let started_at = now_seconds();
        self.presentation_turn(turn_ms, width, height, zoom);
        let presented_at = now_seconds();
        self.network_turn(turn_ms, width, height, zoom);
        let turns_end = now_seconds();
        self.tick.start = (started_at - frame_start) * 1000.0;
        self.tick.presentation = (presented_at - started_at) * 1000.0;
        self.tick.network = (turns_end - presented_at) * 1000.0;
        self.period.turns_took((turns_end - frame_start) * 1000.0);
        if let Some(s) = self.startup.as_mut() {
            s.document_start += self.tick.start;
            s.presentation += self.tick.presentation;
            s.network += self.tick.network;
        }
        self.last_size = (width, height);
        let facts = FrameFacts { width, height, animated: self.animated_gen, commands: self.commands_gen,
            turn_this_tick: self.turn_this_tick };
        if self.policy.skip(&facts) {
            self.period.skipped += 1;
            if let Some(s) = self.startup.as_mut() {
                s.skipped += 1;
            }
            self.record(now);
            return self.after_tick(false, false, false, false, now, true);
        }
        let scale_rule = self.animation_zoom_unit != 0 && self.fixed_scale == 0.0;
        let mut request = json!({"cpu":false,"nativeAnimation":true,"layoutSections":true,
            "animationTime":time,"checks":false,"zoomUnit":zoom});
        if let Some(animated) = &self.animated { request["animated"] = animated.clone(); }
        if let Some(commands) = &self.commands { request["commands"] = commands.clone(); }
        if scale_rule {
            request["screenZoomUnit"] = json!(policy::zoom_unit(screen_scale));
            request["animationZoomUnit"] = json!(self.animation_zoom_unit);
        }
        if self.session {
            request["timelineMs"] = json!(self.page_ms(time));
        }
        let encoded = cstring(request.to_string());
        let mut native_animation = 0u8;
        let render_start = now_seconds();
        let view = self.view;
        let result = unsafe {
            crate::bpk_view_render(&mut *view, surface, self.document.as_ptr(), encoded.as_ptr(),
                width, height, scale, &mut native_animation)
        };
        let end = now_seconds();
        self.period.renders += 1;
        if let Some(s) = self.startup.as_mut() {
            s.renders += 1;
            s.render += (end - render_start) * 1000.0;
        }
        self.split_line(result, (end - frame_start) * 1000.0, (end - render_start) * 1000.0);
        if self.trace {
            let page_clock = if self.session { self.page_ms(time) } else { 0 };
            eprintln!("{}", policy::frame_trace_record((end - self.trace_origin) * 1000.0, self.trace_frame,
                (end - frame_start) * 1000.0, (end - render_start) * 1000.0,
                self.tick.start + self.tick.presentation + self.tick.network, page_clock, result, scale,
                (now - self.trace_origin) * 1000.0));
            self.trace_frame += 1;
        }
        if result == 2 {
            self.period.composite_same += 1;
        } else {
            self.period.frame((end - frame_start) * 1000.0, (end - render_start) * 1000.0);
        }
        let next_zoom = if scale_rule { unsafe { crate::bpk_view_next_zoom_unit(self.view()) } } else { 0 };
        let after = self.policy.after_render(&facts, result, native_animation != 0, zoom, scale_rule, next_zoom);
        if result < 0 {
            eprintln!("{}", json!({"bubblepopRender":{"result":result}}));
            self.retry_at = Some(now + policy::RETRY_SECONDS);
        } else {
            self.retry_at = None;
        }
        let first_shown = after.shown && !(self.origin > 0.0);
        if after.shown {
            self.startup_line(end);
        }
        if after.shown {
            unsafe { crate::bpk_view_presented(&mut *view) };
            if !(self.origin > 0.0) {
                self.origin = now_seconds();
            }
        }
        if first_shown {
            // A start page asked for a measured run (`bpk_view_set_start_page`): after the first
            // frame, as a person's navigation would come.
            let bits = crate::take_start_navigation(unsafe { &mut *self.view });
            if bits != 0 {
                self.note_browser_bits(bits);
            }
        }
        if first_shown || self.pending_drain {
            self.pending_drain = false;
            self.submit_touch(None, now);
        }
        self.record(now);
        self.after_tick(after.shown, after.rendered, native_animation != 0, after.rescale, now, false)
    }

    /// One line with the time split of a render call (`bpk_view_timing`) for the first frame and
    /// for each frame of 100 ms or longer: engine call, decode, plan (pipelines are made here),
    /// upload, acquire, encode, submit, present. The record of each second has only the totals;
    /// this line says which stage a slow frame spent its time in (issue 1495, moto g06).
    fn split_line(&mut self, result: i32, frame_ms: f64, render_ms: f64) {
        if self.split_lines > 0 && frame_ms < 100.0 {
            return;
        }
        self.split_lines += 1;
        let mut t = [0.0f64; 8];
        let view = self.view;
        let n = unsafe { crate::bpk_view_timing(&*view, t.as_mut_ptr(), 8) } as usize;
        let names = ["engine", "decode", "plan", "upload", "acquire", "encode", "submit", "present"];
        let mut split = serde_json::Map::new();
        for (name, value) in names.iter().zip(t.iter()).take(n) {
            split.insert((*name).into(), json!((value * 10.0).round() / 10.0));
        }
        let r = |v: f64| if v.is_finite() { json!((v * 10.0).round() / 10.0) } else { Value::Null };
        let lag = if (0.0..=10_000.0).contains(&self.tick.lag) { r(self.tick.lag) } else { Value::Null };
        eprintln!("{}", json!({"bubblepopFrameSplit":{"result":result,
            "frameMs":(frame_ms * 10.0).round() / 10.0, "renderMs":(render_ms * 10.0).round() / 10.0,
            "ms":split, "tick":{"lag":lag, "gap":r(self.tick.gap), "documentStart":r(self.tick.start),
            "presentation":r(self.tick.presentation), "network":r(self.tick.network)}}}));
    }

    /// One `bubblepopStartup` line at the first presented frame: ms from `bpk_loop_create` to
    /// the first tick (the host's surface and first vsync), the document start, the script
    /// turns, the render calls (pipelines compiled, fonts prepared) and the total.
    fn startup_line(&mut self, end: f64) {
        let Some(s) = self.startup.take() else { return };
        let r = |v: f64| (v * 10.0).round() / 10.0;
        // The cache state of this start: "empty" (first start after an install or update: the
        // driver compiles), "warm" (a cache file was read), "none" (no pipeline cache: Metal).
        let read = unsafe { (*self.view).gpu.as_ref().and_then(|gpu| gpu.pipeline_cache_read) };
        let cache = match read { Some(0) => "empty", Some(_) => "warm", None => "none" };
        eprintln!("{}", json!({"bubblepopStartup":{"side":"engine",
            "firstFrameMs":r((end - self.created) * 1000.0), "pipelineCache":cache,
            "pipelineCacheBytes":read, "totalMs":r((end - self.created) * 1000.0), "firstTickAfterCreateMs":r(s.first_tick_after_create),
            "documentStartMs":r(s.document_start), "presentationMs":r(s.presentation),
            "networkMs":r(s.network), "renderMs":r(s.render), "ticks":s.ticks, "renders":s.renders,
            "skipped":s.skipped}}));
    }

    fn after_tick(&mut self, shown: bool, rendered: bool, native_animation: bool, rescale: bool, now: f64,
        skipped: bool) -> u32 {
        let pulled = self.browser && crate::bpk_view_pulled(self.view()) != 0 && !self.flinging;
        if pulled {
            self.policy.needs_render = true;
        }
        // A script wake near enough keeps the display link on; a later one is a timer tick.
        let view_now = self.view_ms(now);
        let page_now = if self.session { self.page_ms(view_now) } else { 0 };
        let (script_soon, script_at) = policy::script_wake_plan(self.script_wake, page_now, now);
        self.script_wake_at = script_at;
        let mut activity = Activity {
            needs_render: self.policy.needs_render, navigation_loading: self.navigation_loading,
            flinging: self.flinging, network_pending: self.network_pending, pulled,
            rendered, native_animation, script_wake: script_soon, rescale,
            background: self.background && !self.timer_wake,
            // No presented frame of this document yet (`startup` is taken at the first one).
            starting: self.startup.is_some(),
        };
        let background = if self.browser {
            let (busy, due_in_ms) = crate::background_due(unsafe { &*self.view });
            policy::background_wake(now, self.pod_polled, busy, due_in_ms)
        } else {
            None
        };
        self.background_at = policy::earlier(policy::earlier(background, self.retry_at), self.script_wake_at);
        if skipped {
            activity = policy::skipped_activity(self.policy.last_render_ok(), script_soon, activity);
        }
        let mut bits = 0;
        if shown { bits |= LOOP_PRESENTED; }
        if !rendered && !shown { bits |= LOOP_SKIPPED; }
        if policy::keep_ticking(&activity) {
            bits |= LOOP_TICK_AGAIN;
        } else if !self.idle {
            self.idle = true;
            self.idle_since = now_seconds();
            self.idle_cpu_ms = process_cpu_ms();
            let line = self.period.idle(now, self.idle_cpu_ms, self.idle_since, self.wake);
            eprintln!("{line}");
        }
        self.wake = "host";
        if self.keyboard_wanted() {
            bits |= LOOP_KEYBOARD;
        }
        if shown && self.text_events > 0 {
            eprintln!("{}", policy::text_shown_record(self.text_events, (now_seconds() - self.text_first) * 1000.0));
            self.text_events = 0;
        }
        if std::mem::take(&mut self.host_action) {
            bits |= LOOP_HOST_ACTION;
        }
        bits
    }
}

/// Makes the loop of `view`. `html` and `url`: the first document (an empty url and a
/// `bundled_name` for a bundled page: its address is then `foafnaut://app/NAME`); `browser` not
/// 0 turns the engine-drawn browser chrome on; `permit_audio` 1 only for a bundled page of our
/// own app (CLAUDE.md, 2026-12-03); `platform` names the host in the records ("android").
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn bpk_loop_create(view: *mut ViewHost, html: *const c_char, url: *const c_char,
    bundled_name: *const c_char, browser: u32, permit_audio: u32, layers: u32) -> *mut FrameLoop {
    if view.is_null() {
        return std::ptr::null_mut();
    }
    let host = unsafe { &mut *view };
    unsafe { crate::bpk_view_set_browser(host, browser) };
    unsafe { crate::bpk_view_set_layers(host, layers) };
    let platform = if cfg!(target_os = "android") { "android" } else if cfg!(target_os = "ios") { "ios" } else { "test" };
    if host.trace {
        eprintln!("{{\"bubblepopTraceLoop\":{{\"on\":true}}}}");
    }
    Box::into_raw(Box::new(FrameLoop {
        view,
        document: cstring(text(html).unwrap_or_default()),
        url: cstring(text(url).unwrap_or_default()),
        bundled: text(bundled_name).filter(|n| !n.is_empty()).map(cstring),
        browser: browser != 0,
        permit_audio: u8::from(permit_audio != 0),
        platform,
        started: false,
        session: false,
        full_turn_sent: false,
        script_start_view_ms: 0,
        script_initial_clock: 0,
        script_clock: 0,
        script_wake: None,
        network_pending: false,
        background: false,
        timer_wake: false,
        background_at: None,
        retry_at: None,
        script_wake_at: None,
        navigation_loading: false,
        pod_polled: f64::NEG_INFINITY,
        flinging: false,
        animated: None,
        commands: None,
        animated_gen: 0,
        commands_gen: 0,
        turn_this_tick: false,
        policy: FramePolicy::starting(),
        // The iOS default with layers: full resolution (kDefaultAnimationScaleWithLayers 0);
        // without layers the rule starts at scale 2.
        animation_zoom_unit: if layers != 0 { 0 } else { 200 },
        fixed_scale: 0.0,
        origin: 0.0,
        last_view_ms: 0,
        last_scale: 1.0,
        last_size: (1, 1),
        pending_drain: false,
        period: Period::default(),
        period_start: 0.0,
        idle: false,
        idle_since: 0.0,
        idle_cpu_ms: 0.0,
        wake: "host",
        trace: host.trace,
        trace_frame: 0,
        trace_origin: now_seconds(),
        device: DeviceFacts::default(),
        host_action: false,
        split_lines: 0,
        created: now_seconds(),
        last_tick_start: 0.0,
        tick: TickSplit::default(),
        startup: Some(Startup::default()),
        gpu_prepared: false,
        page_text: None,
        page_form: None,
        page_text_hidden: false,
        text_events: 0,
        text_first: 0.0,
    }))
}

#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn bpk_loop_destroy(frame_loop: *mut FrameLoop) {
    if !frame_loop.is_null() {
        drop(unsafe { Box::from_raw(frame_loop) });
    }
}

/// One display tick. `surface`: the platform surface for `bpk_view_render` (an `ANativeWindow`
/// on Android); `now`: the tick's time in seconds (CLOCK_MONOTONIC, Choreographer's
/// `frameTimeNanos`); `target`: the time at which the frame is shown (for flings); the view size
/// in view units (dp on Android, points on iOS) and the screen's pixels per unit. Answers bits:
/// 1 call again at the next display tick (else stop until an input), 2 a frame was presented,
/// 4 no engine call (skip rule), 8 the address field has the focus (show the keyboard), 16 a
/// host action waits (`bpk_view_host_action`).
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn bpk_loop_tick(frame_loop: *mut FrameLoop, surface: *mut c_void, now: f64,
    target: f64, width_units: f64, height_units: f64, screen_scale: f64) -> u32 {
    let Some(l) = (unsafe { frame_loop.as_mut() }) else { return 0 };
    if surface.is_null() || !(width_units >= 1.0) || !(height_units >= 1.0) {
        return 0;
    }
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        l.tick(surface, now, target, width_units, height_units, screen_scale)
    })) {
        Ok(bits) => bits,
        Err(_) => {
            eprintln!("{{\"bubblepopLoop\":\"tick panicked\"}}");
            // Not a stop: the next tick tries again (a host with a timer at `RETRY_SECONDS`).
            l.retry_at = Some(now + policy::RETRY_SECONDS);
            if l.startup.is_some() { LOOP_TICK_AGAIN } else { 0 }
        }
    }
}

/// Seconds from `now` (the clock of `bpk_loop_tick`) to the time at which an idle loop must tick
/// again for a pod sync, a feed fetch or a retry, or -1 for none. A host with no timer of its own
/// (Android's Choreographer loop) posts one tick at that time after a tick that answered "stop".
/// Cost of not having it (issue https://github.com/danbri/factoidal-core/issues/1500, moto g06,
/// build cb4f59ee6a): the Android loop stopped at rest, so a pod sync that Lean made due after the
/// failure wait never started, and Settings kept an old "HTTP 401" for more than 10 minutes.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn bpk_loop_next_wake(frame_loop: *const FrameLoop, now: f64) -> f64 {
    let Some(l) = (unsafe { frame_loop.as_ref() }) else { return -1.0 };
    next_wake(l, now).unwrap_or(-1.0)
}

/// One touch (`kind` TOUCH_DOWN, TOUCH_MOVE, TOUCH_UP or TOUCH_CANCEL; `x`, `y` in view units
/// from the top left of the view; `timestamp` in seconds). The browser chrome takes it first
/// (`bpk_view_input`); else it goes to the page. A touch down during a fling stops the fling and
/// goes no further. Answers the bits of `bpk_loop_tick` (bit 1: tick again).
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn bpk_loop_touch(frame_loop: *mut FrameLoop, kind: u32, x: f64, y: f64,
    timestamp: f64) -> u32 {
    unsafe { bpk_loop_touch_taps(frame_loop, kind, x, y, timestamp, 0) }
}

/// `bpk_loop_touch` with the platform's tap count of a down or an up (UIKit `UITouch.tapCount`;
/// 0 when the platform gives none): the browser chrome selects a word in the address field on a
/// double tap and all of it on a triple tap (`bpk_view_input` flags, `WebShell.Shell.placeClicks`).
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn bpk_loop_touch_taps(frame_loop: *mut FrameLoop, kind: u32, x: f64, y: f64,
    timestamp: f64, taps: u32) -> u32 {
    let Some(l) = (unsafe { frame_loop.as_mut() }) else { return 0 };
    if kind == TOUCH_DOWN {
        l.page_text_hidden = false;
    }
    if kind == TOUCH_DOWN && l.flinging {
        l.flinging = false;
        crate::bpk_view_fling_stop(l.view());
        eprintln!("{{\"bubblepopFling\":\"stoppedByTouch\"}}");
        return l.wake_bits();
    }
    if l.browser {
        let bits = unsafe { crate::bpk_view_input(l.view(), kind, x, y, 0, taps.min(255)) };
        if bits & (INPUT_CONSUMED | INPUT_NAVIGATED) != 0 {
            return l.take_browser_bits(bits);
        }
        l.note_browser_bits(bits & !INPUT_ADDRESS_FOCUSED);
    }
    let phase = match kind {
        TOUCH_DOWN => "down",
        TOUCH_MOVE => "move",
        TOUCH_UP => "up",
        TOUCH_CANCEL => "cancel",
        _ => return 0,
    };
    let (rx, ry) = (x.round() as i64, y.round() as i64);
    let mv = json!({"type":"pointerMove","x":rx,"y":ry,"origin":"viewport"});
    let steps = match kind {
        TOUCH_DOWN => json!([mv, {"type":"pointerDown","button":0}]),
        TOUCH_UP => json!([mv, {"type":"pointerUp","button":0}]),
        TOUCH_MOVE => json!([mv]),
        _ => json!([{"type":"pointerCancel"}]),
    };
    let event = json!({"kind":kind,"flags":0,"phase":phase,"x":x,"y":y,
        "timestamp":format!("{timestamp:.17}"),"scripted":false,
        "actions":[{"type":"pointer","id":"touch1","parameters":{"pointerType":"touch"},"actions":steps}]});
    if l.origin > 0.0 {
        l.submit_touch(Some(&event), now_seconds());
    } else {
        // Before the first frame the touch waits in the view host's queue; the first presented
        // frame drains it (as `submitTouch:nil` of the iOS host).
        l.submit_touch(Some(&event), now_seconds());
        l.pending_drain = true;
    }
    l.policy.needs_render = true;
    l.wake_bits()
}

/// A one-finger pan on the page (browser mode): `state` 1 began, 2 moved, 3 ended (with
/// `velocity`, view units per ms, positive when the content moves down), 4 cancelled; `dy` the
/// content movement since the last call in view units; `now` the time of the last tick's target
/// (seconds). The engine decides the scroll and whether a fling starts. Answers the bits of
/// `bpk_loop_tick`.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn bpk_loop_pan(frame_loop: *mut FrameLoop, state: u32, dy: f64, velocity: f64,
    now: f64) -> u32 {
    let Some(l) = (unsafe { frame_loop.as_mut() }) else { return 0 };
    if !l.browser {
        return 0;
    }
    let zoom = policy::zoom_unit(l.last_scale);
    match state {
        1 | 2 => {
            if state == 1 {
                l.flinging = false;
                crate::bpk_view_scroll_phase(l.view(), 1);
            }
            if dy != 0.0 && crate::bpk_view_scroll_by(l.view(), dy, zoom) != 0 {
                l.policy.needs_render = true;
            }
        }
        3 => {
            l.flinging = crate::bpk_view_fling_start(l.view(), velocity, now) != 0;
            l.policy.needs_render = true;
        }
        _ => {
            crate::bpk_view_scroll_phase(l.view(), 3);
            l.policy.needs_render = true;
        }
    }
    l.wake_bits()
}

/// The end of a pinch on the page (the Android host; the iOS host posts it to `async_view`):
/// `factor` the pinch scale, `focus_y` the fingers' centre in units from the top of the view. The
/// engine saves the site's text size (`bpk_view_pinch`); a change draws one new frame.
///
/// # Safety
/// `frame_loop` is null or a loop of `bpk_loop_create`.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn bpk_loop_pinch(frame_loop: *mut FrameLoop, factor: f64, focus_y: f64) -> u32 {
    let Some(l) = (unsafe { frame_loop.as_mut() }) else { return 0 };
    if !l.browser {
        return 0;
    }
    let (width, height, zoom) = last_size(l);
    if crate::bpk_view_pinch(l.view(), factor, focus_y, width, height, zoom) > 0 {
        l.policy.needs_render = true;
    }
    l.wake_bits()
}

/// A key for the browser chrome (the address field): `kind` 9 one typed code point in `key`, 16
/// a key down with the USB HID usage in `key` and the modifiers in `flags` (`bpk_view_input`).
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn bpk_loop_key(frame_loop: *mut FrameLoop, kind: u32, key: i32, flags: u32) -> u32 {
    let Some(l) = (unsafe { frame_loop.as_mut() }) else { return 0 };
    if !l.browser {
        return 0;
    }
    let started = now_seconds();
    let kind_name = if kind == browser_host::TEXT { "text" } else { "key" };
    let address = crate::bpk_view_address_focused(l.view()) != 0;
    // A text control of the page has the focus (and the address field has not): the key goes
    // to the page, as the desktop host sends its keys to the page's script session.
    if policy::key_route(l.page_text.is_some(), l.page_text_hidden, address) == "page" {
        let bits = bpk_loop_page_key(l, kind, key, flags);
        l.text_event("page", kind_name, 1, started);
        return bits;
    }
    let bits = unsafe { crate::bpk_view_input(l.view(), kind, 0.0, 0.0, key, flags) };
    let bits = l.take_browser_bits(bits);
    l.text_event("address", kind_name, 1, started);
    bits
}

fn bpk_loop_page_key(l: &mut FrameLoop, kind: u32, key: i32, flags: u32) -> u32 {
    {
        match browser_host::page_key(kind, key, flags) {
            PageKey::Send(fields) => l.page_key(&fields),
            PageKey::Hide(fields) => {
                l.page_text_hidden = true;
                l.page_key(&fields);
            }
            PageKey::Paste => {
                // The app reads the pasteboard now and gives it back (`bpk_loop_paste`, "page").
                l.view().host_action = Some(json!({"paste":"page"}));
                l.host_action = true;
            }
            PageKey::Ignore => {}
        }
        l.wake_bits()
    }
}

/// The pasteboard's text for a `{"paste":MODE}` host action. Mode "page": typed into the page's
/// focused text control (`WebScripts` action `key` with `text`); the other modes go to the
/// address field (`bpk_view_paste`). Answers the bits of `bpk_loop_tick`. The Android host calls
/// it from its render thread after a `{"paste":MODE}` host action (issue 1518).
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn bpk_loop_paste(frame_loop: *mut FrameLoop, mode: *const c_char, text: *const c_char) -> u32 {
    let Some(l) = (unsafe { frame_loop.as_mut() }) else { return 0 };
    let started = now_seconds();
    if !mode.is_null() && unsafe { CStr::from_ptr(mode) }.to_bytes() == b"page" {
        let text = if text.is_null() { String::new() } else { unsafe { CStr::from_ptr(text) }.to_string_lossy().into_owned() };
        if !text.is_empty() && l.page_text.is_some() {
            l.page_key(&json!({"text":text}));
            l.text_event("page", "text", text.chars().count(), started);
        }
        return l.wake_bits();
    }
    let len = if text.is_null() { 0 } else { unsafe { CStr::from_ptr(text) }.to_string_lossy().chars().count() };
    let bits = unsafe { crate::bpk_view_paste(l.view(), mode, text) };
    let bits = l.take_browser_bits(bits);
    l.text_event("address", "text", len, started);
    bits
}

/// A long press at (`x`, `y`) view units: the engine opens its touch menu for the link under it
/// (`bpk_view_context_menu`; Lean draws it). Answers the bits of `bpk_loop_tick`, or 0 when the
/// engine took no menu.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn bpk_loop_long_press(frame_loop: *mut FrameLoop, x: f64, y: f64) -> u32 {
    let Some(l) = (unsafe { frame_loop.as_mut() }) else { return 0 };
    if !l.browser {
        return 0;
    }
    let text_entry = l.page_keyboard();
    let menu = take_json(crate::context_menu(l.view(), x, y, text_entry), runtime_free);
    eprintln!("{}", json!({"bubblepopLongPress":{"x":x,"y":y,"menu":menu}}));
    if menu.as_ref().and_then(|m| m.get("handled")).and_then(Value::as_bool) != Some(true) {
        return 0;
    }
    l.take_browser_bits(INPUT_REDRAW)
}

/// Facts of the device for the records and for the engine's layer limits: memory available to
/// the process in bytes, a memory warning, Low Power Mode (Android: power save mode), thermal
/// state 0 nominal to 3 critical, its name, and the display's refresh rate in Hz.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn bpk_loop_device(frame_loop: *mut FrameLoop, memory_available: u64,
    memory_warning: u32, low_power: u32, thermal: u32, thermal_name: *const c_char, display_hz: f64) {
    let Some(l) = (unsafe { frame_loop.as_mut() }) else { return };
    l.device = DeviceFacts { thermal: text(thermal_name).unwrap_or_default(), low_power: low_power != 0,
        display_hz };
    let view = l.view;
    unsafe { crate::bpk_view_set_device_state(&mut *view, memory_available, memory_warning, low_power, thermal) };
}

/// The surface changed or went away: the next frame is drawn in full.
#[unsafe(no_mangle)]
pub(crate) unsafe extern "C" fn bpk_loop_invalidate(frame_loop: *mut FrameLoop) {
    let Some(l) = (unsafe { frame_loop.as_mut() }) else { return };
    let view = l.view;
    unsafe { crate::bpk_view_invalidate_surface(&mut *view) };
    l.policy.needs_render = true;
}

/// For the asynchronous host (`async_view`, issue 1505): the bits of a browser call that the
/// render thread made directly (`bpk_view_address_select`, `bpk_view_paste`, a pinch) as loop
/// state, the same as an input's; answers the bits of `bpk_loop_tick`.
pub(crate) fn take_bits(l: &mut FrameLoop, bits: u32) -> u32 {
    l.take_browser_bits(bits)
}

/// The host wakes the loop with a timer at `next_wake` (the async host, issue 1553).
pub(crate) fn use_timer_wake(l: &mut FrameLoop) {
    l.timer_wake = true;
}

/// Seconds from `now` (the clock of the tick's `now`) to the time at which the loop must tick
/// for a pod sync or a feed fetch, or None.
pub(crate) fn next_wake(l: &FrameLoop, now: f64) -> Option<f64> {
    policy::earlier(l.background_at, l.retry_at).map(|at| (at - now).max(0.0))
}

/// The clock of the tick's `now` on this platform (the display link's clock on iOS, the
/// Choreographer's on Android), in seconds.
pub(crate) fn clock_seconds() -> f64 {
    now_seconds()
}

/// The reason of the next tick, for the idle records (`policy::idle_ended_record`).
pub(crate) fn note_wake(l: &mut FrameLoop, wake: &'static str) {
    l.wake = wake;
}

/// The size in pixels and the zoom unit of the last tick (for a pinch).
/// The kind of the page's focused text control (`textEntry` `type`: "url", "password", ...) while
/// the soft keyboard is for it; None otherwise.
pub(crate) fn page_text_type(l: &FrameLoop) -> Option<String> {
    if !l.page_keyboard() {
        return None;
    }
    l.page_text.as_ref().map(|t| t["type"].as_str().unwrap_or("text").to_owned())
}

pub(crate) fn last_size(l: &FrameLoop) -> (u32, u32, u32) {
    (l.last_size.0, l.last_size.1, policy::zoom_unit(l.last_scale))
}
