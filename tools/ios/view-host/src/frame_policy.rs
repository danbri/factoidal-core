//! The frame-loop policy of a BubblePopView host, as pure functions and plain state
//! (https://github.com/danbri/factoidal-core/issues/1495, Foafnaut for Android).
//!
//! These are the host rules of `tools/ios/BubblePopView.m` (`drawFrame`, `renderScale`,
//! `flushRecordAt:`), written once in Rust so that a second host does not write them again:
//! - no engine call when nothing changes (the skip rule);
//! - the scale rule (the engine's `nextZoomUnit` chooses the scale of the next frame);
//! - when the frame loop keeps running and when it stops;
//! - the page clock of script turns;
//! - one frame record each second or more.
//! The Android host (`frame_loop.rs`, through `tools/android/jni-host`) uses this module today.
//! The iOS host still has its Objective-C copy; moving it here is the next step of the issue.
//!
//! Standard library only: `tools/android/test_build_android.py` compiles and tests this file
//! alone with `rustc --test`, with no engine and no GPU.

/// The bits of the answer of `bpk_view_render` (and of `bpk_loop_tick`, see `frame_loop.rs`).
pub const RENDER_PRESENTED: i32 = 1;
pub const RENDER_SAME: i32 = 2;

/// What the host knows about one frame before its render call.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FrameFacts {
    /// Drawable size in device pixels.
    pub width: u32,
    pub height: u32,
    /// Generation of the `animated` list and of the `commands` of the last script turn that
    /// changed them (a new turn with new values gives a new generation).
    pub animated: u64,
    pub commands: u64,
    /// A script turn, a touch turn or a network turn came in this tick.
    pub turn_this_tick: bool,
}

/// The state of the skip rule and of the scale rule between frames.
#[derive(Clone, Debug, Default)]
pub struct FramePolicy {
    /// A frame must be made (a touch, a scroll, a navigation, a failed drawable, a turn).
    pub needs_render: bool,
    last_render_ok: bool,
    last_native_animation: bool,
    last: FrameFacts,
    /// The engine's `nextZoomUnit` of the last reply that had one (0: none yet).
    pub next_zoom_unit: u32,
}

/// What the loop learned from one render call.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct AfterRender {
    /// The frame was presented (result 1).
    pub shown: bool,
    /// The engine answered (result 1, or 2: the same frame, nothing submitted).
    pub rendered: bool,
    /// The engine asked for another scale: one more frame at that scale.
    pub rescale: bool,
}

impl FramePolicy {
    /// The state before the first frame: a frame is needed.
    pub fn starting() -> Self {
        FramePolicy { needs_render: true, ..FramePolicy::default() }
    }

    /// The skip rule of `drawFrame`: the last render call presented its frame and said that
    /// nothing animates natively, and no turn, touch, layout or size change came since. Then the
    /// tick makes no engine call and no GPU submit.
    pub fn skip(&self, frame: &FrameFacts) -> bool {
        !self.needs_render && !frame.turn_this_tick && self.last_render_ok
            && !self.last_native_animation
            && self.last.width == frame.width && self.last.height == frame.height
            && self.last.animated == frame.animated && self.last.commands == frame.commands
    }

    /// Takes the answer of one render call. `zoom_unit` is the zoom unit of this frame;
    /// `scale_rule` says whether the request carried the scale rule; `reply_next_zoom` is the
    /// engine's `nextZoomUnit` (0 when the reply had none: the last one is kept).
    pub fn after_render(&mut self, frame: &FrameFacts, result: i32, native_animation: bool,
        zoom_unit: u32, scale_rule: bool, reply_next_zoom: u32) -> AfterRender {
        let shown = result == RENDER_PRESENTED;
        let rendered = result == RENDER_PRESENTED || result == RENDER_SAME;
        // A drawable that is not available now (result 0) keeps the frame pending; an error
        // (negative) does not start a retry loop.
        self.needs_render = result == 0;
        self.last_render_ok = rendered;
        self.last_native_animation = native_animation;
        self.last = *frame;
        if scale_rule && reply_next_zoom != 0 {
            self.next_zoom_unit = reply_next_zoom;
        }
        let rescale = scale_rule && self.next_zoom_unit != 0 && self.next_zoom_unit != zoom_unit;
        AfterRender { shown, rendered, rescale }
    }

    /// A new document: the first frame is never skipped.
    pub fn last_render_ok(&self) -> bool {
        self.last_render_ok
    }

    pub fn reset_document(&mut self) {
        self.needs_render = true;
        self.last_render_ok = false;
    }
}

/// The scale of the drawable in device pixels per view unit (`renderScale` of the iOS host):
/// a fixed test scale (1, 2 or 3) when given; else, while the scale rule is on
/// (`animation_zoom_unit` not 0), the engine's last `nextZoomUnit` / 100; else the screen scale.
pub fn render_scale(fixed: f64, animation_zoom_unit: u32, next_zoom_unit: u32, screen: f64) -> f64 {
    if fixed == 1.0 || fixed == 2.0 || fixed == 3.0 {
        return fixed;
    }
    if animation_zoom_unit != 0 && next_zoom_unit != 0 {
        return f64::from(next_zoom_unit) / 100.0;
    }
    if screen.is_finite() && screen > 0.0 { screen } else { 1.0 }
}

/// The zoom unit (scale × 100, rounded) of a scale.
pub fn zoom_unit(scale: f64) -> u32 {
    (scale * 100.0).round().clamp(1.0, 10_000.0) as u32
}

/// Device pixels of a length in view units at a scale (rounded up, at least 1).
pub fn pixels(units: f64, scale: f64) -> u32 {
    let v = (units * scale).ceil();
    if v.is_finite() && v >= 1.0 { v.min(16_384.0) as u32 } else { 1 }
}

/// Why the loop asks for the next display tick.
#[derive(Clone, Copy, Debug, Default)]
pub struct Activity {
    pub needs_render: bool,
    pub navigation_loading: bool,
    pub flinging: bool,
    pub network_pending: bool,
    /// The page is pulled past an edge and the engine animates its return.
    pub pulled: bool,
    pub rendered: bool,
    pub native_animation: bool,
    pub script_wake: bool,
    pub rescale: bool,
    /// A pod sync or a feed fetch runs on its own thread (`bpk_view_poll_pod`); its result comes
    /// with a later poll.
    pub background: bool,
    /// The document has no presented frame yet (the first page, or the page after a navigation).
    pub starting: bool,
}

/// The loop runs while one of these holds (`drawFrame`, the display link rule). When it stops,
/// no timer runs until an input comes.
pub fn keep_ticking(a: &Activity) -> bool {
    a.needs_render || a.navigation_loading || a.flinging || a.network_pending || a.pulled || a.background
        || a.starting
        || (a.rendered && (a.native_animation || a.script_wake || a.rescale))
}

/// The rule of a host whose render thread is not the UI thread (`async_loop`, issue
/// https://github.com/danbri/factoidal-core/issues/1553): a display tick posts an engine tick only
/// when no tick is queued or running and one is wanted: the first tick, the last tick answered
/// "tick again" (`keep_ticking`), an input that needs a frame was posted, or the view's size or
/// scale changed. Otherwise the display tick makes no engine call.
///
/// Cost of the earlier rule (2026-12-09, iPhone 17 Pro, build 35406141ea, new tab page at rest):
/// every display tick posted an engine tick, and the answer kept the display link on while that
/// tick was queued. So the loop stopped only when the render thread finished the tick before the
/// UI thread read the answer: 1,623 `bubblepopIdle` lines in 5 to 8 minutes, each after one empty
/// tick.
pub fn post_tick(in_flight: bool, wanted: bool, size_changed: bool) -> bool {
    !in_flight && (wanted || size_changed)
}

/// The least time between two pod and feed polls of the frame loop (`bpk_view_poll_pod`), s.
pub const POLL_SECONDS: f64 = 0.5;

/// When an idle loop must tick again for its background work (issue 1553), on the loop's clock
/// (seconds), or None. `busy`: a pod sync or a feed fetch runs (its result comes with a poll);
/// `due_in_ms`: ms to the earliest time Lean gave for the next sync or feed check. Never before
/// the next poll that the poll interval allows.
///
/// Cost of not having it (2026-12-09, iPhone, build 11ec7ae4bf): when the loop stopped making
/// empty ticks, nothing polled the pod or the feeds again; the pod load that `podDue` gives at
/// start and the feed fetches never ran.
pub fn background_wake(now: f64, last_poll: f64, busy: bool, due_in_ms: Option<u64>) -> Option<f64> {
    let earliest = last_poll + POLL_SECONDS;
    let at = if busy { now } else { now + due_in_ms? as f64 / 1000.0 };
    Some(at.max(earliest))
}

/// The time after a failed render call (an error answer, or a tick that panicked) at which a host
/// with a timer tries again, s. A failed call does not start a retry at every display tick.
pub const RETRY_SECONDS: f64 = 0.25;

/// The earlier of two wake times.
pub fn earlier(a: Option<f64>, b: Option<f64>) -> Option<f64> {
    match (a, b) {
        (Some(x), Some(y)) => Some(x.min(y)),
        (x, y) => x.or(y),
    }
}

/// Whether the display link of such a host stays on after a display tick: an engine tick is
/// queued or running (its answer is not known yet), an input is queued, or a tick is wanted.
pub fn link_stays_on(in_flight: bool, inputs_pending: u64, wanted: bool) -> bool {
    in_flight || inputs_pending > 0 || wanted
}

/// The activity of a tick that the skip rule answered with no engine call. On iOS a skipped tick
/// returns before the display link rule, so the link keeps the decision of the last frame that
/// rendered. Here the decision is made again from the same facts: the last render call answered
/// (the skip rule requires it), nothing animates natively (the skip rule requires that too), and
/// the page's script wake still holds. So a page whose script asks for a later turn
/// (`nextWake`) keeps the loop running through the ticks before that turn.
///
/// Cost of the first port (2026-12-07, moto g06, issue 1495): `after_tick` was given
/// `rendered: false` for a skipped tick, so `keep_ticking` dropped the script wake, the loop
/// stopped at the first tick before the wake, and the ident page did not animate
/// (`ticks:2, renders:1, skipped:1`, then `bubblepopIdle`).
pub fn skipped_activity(last_render_ok: bool, script_wake: bool, base: Activity) -> Activity {
    Activity { rendered: last_render_ok, native_animation: false, rescale: false, script_wake, ..base }
}

/// Page time of a script session (`BubblePopPageTimeMs`): the session's start clock plus the
/// view time since the session started, measured from the session's own start.
pub fn page_time_ms(view_ms: u64, start_view_ms: u64, start_clock: u64) -> u64 {
    start_clock.saturating_add(view_ms.saturating_sub(start_view_ms))
}

/// Whole ms from `origin` to `now` (seconds on one monotonic clock), truncated; 0 with no
/// origin or before it; never less than `last` (the callback rule of `BubblePopFrameTime.h`).
pub fn view_time_ms(origin: f64, now: f64, last: u64) -> u64 {
    if !(origin > 0.0) || !(now > origin) {
        return last;
    }
    let ms = ((now - origin) * 1000.0).floor();
    let ms = if ms >= 1.8e19 { u64::MAX } else { ms as u64 };
    ms.max(last)
}

/// Facts of the device for the record (the Android host gives them from `PowerManager`).
#[derive(Clone, Debug, Default)]
pub struct DeviceFacts {
    /// `PowerManager.getCurrentThermalStatus` name ("none", "light", "moderate", "severe",
    /// "critical", "emergency", "shutdown"), or empty when not known.
    pub thermal: String,
    pub low_power: bool,
    /// The display's refresh rate in Hz (0: not known).
    pub display_hz: f64,
}

/// Process facts for the record, read once for each record (not for each frame).
#[derive(Clone, Copy, Debug, Default)]
pub struct ProcessFacts {
    /// CPU time of the process (user and system), ms.
    pub cpu_ms: f64,
    /// Resident memory and its peak (MB), threads; 0 when not known.
    pub rss_mb: f64,
    pub rss_peak_mb: f64,
    pub threads: u32,
}

/// One record period (`flushRecordAt:` of the iOS host): frames, the longest frame, CPU time of
/// the process, memory. Printed when the period is 1 s or longer.
#[derive(Clone, Debug, Default)]
pub struct Period {
    start: f64,
    cpu_start_ms: f64,
    frame_ms: Vec<f64>,
    render_ms: f64,
    pub ticks: u32,
    pub renders: u32,
    pub turns: u32,
    pub skipped: u32,
    /// Render calls whose answer was 2 (`compositeSame`: the engine says the composed picture is
    /// the one on screen; no submit). They are in `renders` and not in the frame times, so
    /// `renders - compositeSame` is the count of new pictures (issue 1511).
    pub composite_same: u32,
    /// Script work of the ticks (document start, resize start, presentation and network turns),
    /// in ms: the part of a frame outside the render call (issue 1495, moto g06: 385 of 425 ms).
    turn_ms: f64,
    /// The time from the display tick (vsync) to the start of the tick's work, in ms, and the
    /// number of ticks that gave it (a host whose tick time has another clock gives none).
    lag_ms: f64,
    lag_ticks: u32,
    lag_ms_max: f64,
    /// The longest time from one tick's start to the next one's, in ms.
    tick_gap_ms_max: f64,
}

const PERIOD_FRAMES: usize = 512;

impl Period {
    /// Opens a period at `now` (seconds) when none is open.
    pub fn begin(&mut self, now: f64, cpu_ms: f64) {
        if self.start == 0.0 {
            self.start = now;
            self.cpu_start_ms = cpu_ms;
        }
    }

    pub fn open(&self) -> bool {
        self.start != 0.0
    }

    /// One presented or attempted frame: `frame_ms` from the start of the tick's work to the end
    /// of the render call, `render_ms` the render call alone.
    pub fn frame(&mut self, frame_ms: f64, render_ms: f64) {
        if self.frame_ms.len() < PERIOD_FRAMES {
            self.frame_ms.push(frame_ms);
        }
        self.render_ms += render_ms;
    }

    /// The script work of one tick, in ms (see `turn_ms`).
    pub fn turns_took(&mut self, ms: f64) {
        if ms.is_finite() && ms >= 0.0 {
            self.turn_ms += ms;
        }
    }

    /// The vsync lag of one tick (see `lag_ms`); values outside 0 to 10 s are another clock.
    pub fn lag(&mut self, ms: f64) {
        if ms.is_finite() && (0.0..=10_000.0).contains(&ms) {
            self.lag_ms += ms;
            self.lag_ticks += 1;
            self.lag_ms_max = self.lag_ms_max.max(ms);
        }
    }

    /// The time since the start of the previous tick, in ms.
    pub fn tick_gap(&mut self, ms: f64) {
        if ms.is_finite() && ms >= 0.0 {
            self.tick_gap_ms_max = self.tick_gap_ms_max.max(ms);
        }
    }

    /// The record line when the period is 1 s or longer (then a new period starts at `now`),
    /// else None. Field names are those of the iOS record (`bubblepopFrames`, `frameMsMax`,
    /// `cpuMs`, `cpuShare`, ...), so that one reader serves both hosts.
    pub fn record(&mut self, now: f64, p: &ProcessFacts, d: &DeviceFacts, width: u32, height: u32,
        scale: f64, platform: &str) -> Option<String> {
        if !self.open() {
            return None;
        }
        let seconds = now - self.start;
        if !(seconds >= 1.0) {
            return None;
        }
        let mut frames = self.frame_ms.clone();
        frames.sort_by(|a, b| a.total_cmp(b));
        let count = frames.len();
        let median = if count > 0 { frames[count / 2] } else { 0.0 };
        let max = frames.last().copied().unwrap_or(0.0);
        let cpu = (p.cpu_ms - self.cpu_start_ms).max(0.0);
        let renders = self.renders.max(1);
        let line = format!(
            "{{\"bubblepopFrames\":{count},\"platform\":\"{platform}\",\"seconds\":{seconds:.3},\
\"fps\":{fps:.1},\"frameMsMedian\":{median:.1},\"frameMsMax\":{max:.1},\"renderMsMean\":{rmean:.1},\
\"width\":{width},\"height\":{height},\"scale\":{scale:.2},\"ticks\":{ticks},\"renders\":{r},\
\"turns\":{turns},\"skipped\":{skipped},\"compositeSame\":{same},\"cpuMs\":{cpu:.1},\"cpuShare\":{share:.2},\
\"rssMb\":{rss:.1},\"rssPeakMb\":{peak:.1},\"threads\":{threads},\"thermal\":\"{thermal}\",\
\"lowPower\":{low},\"displayHz\":{hz:.0},\"turnMsMean\":{tmean:.1},\"lagMsMean\":{lmean:.1},\
\"lagMsMax\":{lmax:.1},\"tickGapMsMax\":{gap:.1}}}",
            fps = count as f64 / seconds,
            rmean = self.render_ms / f64::from(renders),
            ticks = self.ticks, r = self.renders, turns = self.turns, skipped = self.skipped, same = self.composite_same,
            share = cpu / (seconds * 1000.0), rss = p.rss_mb, peak = p.rss_peak_mb,
            threads = p.threads, thermal = json_text(&d.thermal), low = d.low_power,
            hz = d.display_hz,
            tmean = self.turn_ms / f64::from(self.ticks.max(1)),
            lmean = self.lag_ms / f64::from(self.lag_ticks.max(1)), lmax = self.lag_ms_max,
            gap = self.tick_gap_ms_max);
        *self = Period::default();
        self.begin(now, p.cpu_ms);
        Some(line)
    }

    /// The loop stops: the idle line for the open period, then no period. Fields: `t` (seconds on the
    /// monotonic clock of the host process, so that a log gives the rate of idle
    /// lines), `seconds` and `cpuMs` of the period, `ticks` of the period, and `wake`, the reason
    /// of the tick that went idle (`idle_ended_record`).
    pub fn idle(&mut self, now: f64, cpu_ms: f64, t: f64, wake: &str) -> String {
        let (seconds, cpu) = if self.open() {
            (now - self.start, (cpu_ms - self.cpu_start_ms).max(0.0))
        } else {
            (0.0, 0.0)
        };
        let ticks = self.ticks;
        *self = Period::default();
        format!("{{\"bubblepopIdle\":{{\"t\":{t:.3},\"seconds\":{seconds:.3},\"cpuMs\":{cpu:.1},\
\"ticks\":{ticks},\"wake\":\"{wake}\"}}}}", wake = json_text(wake))
    }
}

/// The line of the first tick after an idle period (issue
/// https://github.com/danbri/factoidal-core/issues/1553): `t` (monotonic seconds), the idle time
/// (`seconds`), the CPU time of the process during it (`cpuMs`), and `wake`, why the tick came:
/// `first` (the first tick), `again` (the last tick asked for one more), `input:KIND` (an input,
/// for example `input:touch`, `input:device`), `size` (the view size or scale changed), `display`
/// (the display link ran and nothing asked for a tick), `host` (a host that calls the frame loop
/// directly and gives no reason, the Android host).
/// The totals of the audio runs at the last audio record (`audio_second_record`).
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct AudioTotals {
    pub underruns: u64,
    pub device_xruns: u64,
    pub late_callbacks: u64,
    pub callbacks: u64,
}

/// The audio line of one second (issue https://github.com/danbri/factoidal-core/issues/1528),
/// from the engine's op `audioRuns` answer: the sums over the runs of the ring's under-runs (the
/// render was late), the device's under-runs (AAudio xruns), late callbacks and callbacks, each as
/// a total and as the change since `before`; the largest device buffer, burst and frames kept
/// ahead; the fewest frames ahead in the window; the first sink error; and the sound setting. None
/// when no run renders.
pub fn audio_second_record(answer: &serde_json::Value, before: AudioTotals) -> Option<(String, AudioTotals)> {
    let items = answer["items"].as_array()?;
    if items.is_empty() {
        return None;
    }
    let n = |v: &serde_json::Value, k: &str| v[k].as_u64().unwrap_or(0);
    let sum = |k: &str| items.iter().map(|i| n(i, k)).sum::<u64>();
    let most = |k: &str| items.iter().map(|i| n(i, k)).max().unwrap_or(0);
    let now = AudioTotals {
        underruns: sum("underruns"),
        device_xruns: sum("deviceXruns"),
        late_callbacks: sum("lateCallbacks"),
        callbacks: sum("callbacks"),
    };
    let ahead_min = items.iter().filter_map(|i| i["window"]["aheadMin"].as_u64()).min();
    let error = items.iter().filter_map(|i| i["sinkError"].as_str()).find(|e| !e.is_empty()).unwrap_or("");
    let line = serde_json::json!({"bubblepopAudio":"second","runs":items.len(),
        "written":sum("written"),"read":sum("read"),
        "underruns":now.underruns,"underrunsNew":now.underruns.saturating_sub(before.underruns),
        "deviceXruns":now.device_xruns,"deviceXrunsNew":now.device_xruns.saturating_sub(before.device_xruns),
        "lateCallbacks":now.late_callbacks,"lateCallbacksNew":now.late_callbacks.saturating_sub(before.late_callbacks),
        "callbacksNew":now.callbacks.saturating_sub(before.callbacks),
        "deviceBuffer":most("deviceBuffer"),"burst":most("burst"),"keepAhead":most("keepAhead"),
        "aheadMin":ahead_min,"sinkError":error,"sound":answer["sound"]["sound"]});
    Some((line.to_string(), now))
}

pub fn idle_ended_record(t: f64, seconds: f64, cpu_ms: f64, wake: &str) -> String {
    let r = |v: f64| if v.is_finite() && v >= 0.0 { v } else { 0.0 };
    format!("{{\"bubblepopIdleEnded\":{{\"t\":{:.3},\"seconds\":{:.3},\"cpuMs\":{:.1},\"wake\":\"{}\"}}}}",
        r(t), r(seconds), r(cpu_ms), json_text(wake))
}

/// The frame trace record of one render call, the fields of `BubblePopFrameTraceRecord`
/// (`tools/ios/BubblePopTrace.h`), which `trace_to_perfetto.py` reads: `t` ms since the loop
/// started, the frame number, the tick's time to the end of the render call, the render call
/// (`sessionMs`), the script work of the tick (`turnMs`), the page clock, the result and the scale.
/// Two more fields than the Objective-C record (issue 1553): `shown` (result 1: a new picture on
/// screen, a composite-only frame of the layers path included; result 2 is the picture already
/// shown) and `displayMs`, the display link time of the tick (ms on the same origin as `t`), so
/// that the interval between two shown frames is read on the display's clock.
pub fn frame_trace_record(t_ms: f64, frame: u64, total_ms: f64, render_ms: f64, turn_ms: f64,
    page_clock_ms: u64, result: i32, scale: f64, display_ms: f64) -> String {
    let r = |v: f64| if v.is_finite() { (v * 100.0).round() / 100.0 } else { 0.0 };
    format!("{{\"type\":\"native-html-frame\",\"t\":{},\"frame\":{frame},\"totalMs\":{},\"sessionMs\":{},\
\"turnMs\":{},\"pageClockMs\":{page_clock_ms},\"result\":{result},\"scale\":{},\"shown\":{},\"displayMs\":{}}}",
        r(t_ms), r(total_ms), r(render_ms), r(turn_ms), r(scale), result == RENDER_PRESENTED, r(display_ms))
}

/// The trace record of one script turn (`native-html-script`; `cause`: "presentation" or "net").
pub fn script_trace_record(t_ms: f64, cause: &str, lean_ms: f64, advance_ms: u64) -> String {
    let r = |v: f64| if v.is_finite() { (v * 100.0).round() / 100.0 } else { 0.0 };
    format!("{{\"type\":\"native-html-script\",\"cause\":\"{}\",\"t\":{},\"leanMs\":{},\"advanceMs\":{advance_ms}}}",
        json_text(cause), r(t_ms), r(lean_ms))
}

/// A text for a JSON string: only letters, digits and a few signs are kept.
fn json_text(text: &str) -> String {
    text.chars().filter(|c| c.is_ascii_alphanumeric() || matches!(c, '-' | '_' | '.' | ':')).collect()
}

/// Facts of `/proc/self/status` (Linux and Android): `VmRSS`, `VmHWM` and `Threads`.
pub fn parse_proc_status(text: &str) -> (f64, f64, u32) {
    let mut rss = 0.0;
    let mut peak = 0.0;
    let mut threads = 0;
    for line in text.lines() {
        let mut words = line.split_whitespace();
        let (Some(key), Some(value)) = (words.next(), words.next()) else { continue };
        let kb = value.parse::<f64>().unwrap_or(0.0);
        match key {
            "VmRSS:" => rss = kb / 1024.0,
            "VmHWM:" => peak = kb / 1024.0,
            "Threads:" => threads = value.parse().unwrap_or(0),
            _ => {}
        }
    }
    (rss, peak, threads)
}

/// Whether the soft keyboard shows, from the engine's facts only: the address field of the
/// chrome has the focus, or the last script turn had `textEntry` (a page text control has the
/// focus; `WebScripts.textEntryFields`) and the person did not hide the keyboard since. Every
/// answer of the loop (an input's and a tick's) uses this one rule. Until 2026-12-08 a tick's
/// answer used only the address field: on Android each tick after a tap on a page field hid the
/// keyboard again and the IME lost its input connection, so no typed text reached the field
/// (moto g06, build 918a0db85f; skill foafnaut-android, trap 28).
pub fn keyboard_wanted(browser: bool, page_text_entry: bool, page_text_hidden: bool, address_focused: bool) -> bool {
    browser && (address_focused || (page_text_entry && !page_text_hidden))
}

/// Where a key or committed text of the host goes: "page" (the focused page control,
/// `bpk_view_page_key`) while a page control has the keyboard and the address field has not the
/// focus; else "address" (the chrome, `bpk_view_input`).
pub fn key_route(page_text_entry: bool, page_text_hidden: bool, address_focused: bool) -> &'static str {
    if page_text_entry && !page_text_hidden && !address_focused { "page" } else { "address" }
}

/// The record of one text or key event that the host sends: route, kind ("text" a code point or
/// a paste, "key" a key down), the length in code points (never the text: it may be a token),
/// and the time of the engine's answer in ms. One line, standard library only.
pub fn text_record(route: &str, kind: &str, len: usize, engine_ms: f64) -> String {
    format!("{{\"bubblepopText\":{{\"route\":\"{route}\",\"kind\":\"{kind}\",\"len\":{len},\"engineMs\":{:.1}}}}}",
        if engine_ms.is_finite() && engine_ms >= 0.0 { engine_ms } else { 0.0 })
}

/// The record of the first presented frame after one or more text events: how many events, and
/// ms from the first of them to that frame.
pub fn text_shown_record(events: u32, ms: f64) -> String {
    format!("{{\"bubblepopTextShown\":{{\"events\":{events},\"ms\":{:.1}}}}}",
        if ms.is_finite() && ms >= 0.0 { ms } else { 0.0 })
}

#[cfg(test)]
mod tests {
    #[test]
    fn the_audio_line_sums_the_runs_and_gives_the_change_of_each_second() {
        let answer = serde_json::json!({"runs":2,"sound":{"sound":"on"},"items":[
            {"written":4800,"read":4600,"underruns":3,"deviceXruns":2,"lateCallbacks":1,"callbacks":250,
             "deviceBuffer":576,"burst":192,"keepAhead":1344,"sinkError":"","window":{"aheadMin":700}},
            {"written":100,"read":90,"underruns":1,"deviceXruns":0,"lateCallbacks":0,"callbacks":10,
             "deviceBuffer":384,"burst":192,"keepAhead":1024,"sinkError":"","window":{"aheadMin":300}}]});
        let before = AudioTotals { underruns: 1, device_xruns: 2, late_callbacks: 0, callbacks: 200 };
        let (line, now) = audio_second_record(&answer, before).expect("a line");
        let v: serde_json::Value = serde_json::from_str(&line).unwrap();
        assert_eq!(v["bubblepopAudio"], "second");
        assert_eq!((v["underruns"].clone(), v["underrunsNew"].clone()), (serde_json::json!(4), serde_json::json!(3)));
        assert_eq!((v["deviceXruns"].clone(), v["deviceXrunsNew"].clone()), (serde_json::json!(2), serde_json::json!(0)));
        assert_eq!(v["lateCallbacksNew"], 1);
        assert_eq!(v["callbacksNew"], 60);
        assert_eq!((v["deviceBuffer"].clone(), v["aheadMin"].clone()), (serde_json::json!(576), serde_json::json!(300)));
        assert_eq!(v["sound"], "on");
        assert_eq!(now, AudioTotals { underruns: 4, device_xruns: 2, late_callbacks: 1, callbacks: 260 });
        assert!(audio_second_record(&serde_json::json!({"runs":0,"items":[]}), now).is_none());
    }

    use super::*;

    #[test]
    fn keyboard_follows_page_text_entry_on_every_answer() {
        // A page field has the focus: the keyboard shows, also when the address field has not.
        assert!(keyboard_wanted(true, true, false, false));
        // The person hid it (Escape): not until the next touch.
        assert!(!keyboard_wanted(true, true, true, false));
        assert!(keyboard_wanted(true, false, false, true));
        assert!(!keyboard_wanted(true, false, false, false));
        assert!(!keyboard_wanted(false, true, false, true));
    }

    #[test]
    fn keys_go_to_the_page_control_that_has_the_keyboard() {
        assert_eq!(key_route(true, false, false), "page");
        assert_eq!(key_route(true, false, true), "address");
        assert_eq!(key_route(true, true, false), "address");
        assert_eq!(key_route(false, false, false), "address");
    }

    #[test]
    fn text_record_has_no_text() {
        assert_eq!(text_record("page", "text", 1, 2.25),
            "{\"bubblepopText\":{\"route\":\"page\",\"kind\":\"text\",\"len\":1,\"engineMs\":2.2}}");
        assert_eq!(text_shown_record(3, f64::NAN), "{\"bubblepopTextShown\":{\"events\":3,\"ms\":0.0}}");
    }

    fn facts(w: u32, h: u32) -> FrameFacts {
        FrameFacts { width: w, height: h, ..FrameFacts::default() }
    }

    #[test]
    fn first_frame_is_not_skipped() {
        let p = FramePolicy::default();
        assert!(!p.skip(&facts(720, 1600)));
    }

    #[test]
    fn a_still_frame_is_skipped_until_something_changes() {
        let mut p = FramePolicy::default();
        let f = facts(720, 1600);
        let a = p.after_render(&f, 1, false, 200, false, 0);
        assert!(a.shown && a.rendered && !a.rescale);
        assert!(p.skip(&f));
        assert!(!p.skip(&facts(720, 1500)), "a new size is drawn");
        assert!(!p.skip(&FrameFacts { turn_this_tick: true, ..f }), "a turn is drawn");
        assert!(!p.skip(&FrameFacts { commands: 1, ..f }), "new commands are drawn");
        assert!(!p.skip(&FrameFacts { animated: 1, ..f }), "a new animated list is drawn");
        p.needs_render = true;
        assert!(!p.skip(&f));
    }

    #[test]
    fn native_animation_and_errors_are_not_skipped() {
        let mut p = FramePolicy::default();
        let f = facts(10, 10);
        p.after_render(&f, 1, true, 100, false, 0);
        assert!(!p.skip(&f), "an animating frame keeps running");
        p.after_render(&f, -3, false, 100, false, 0);
        assert!(!p.skip(&f), "after an error the last render was not ok");
        assert!(!p.needs_render, "an error does not start a retry loop");
        p.after_render(&f, 0, false, 100, false, 0);
        assert!(p.needs_render, "a missing drawable keeps the frame pending");
        let same = p.after_render(&f, 2, false, 100, false, 0);
        assert!(same.rendered && !same.shown);
        assert!(p.skip(&f));
    }

    #[test]
    fn scale_rule() {
        assert_eq!(render_scale(2.0, 200, 300, 1.75), 2.0, "a fixed test scale wins");
        assert_eq!(render_scale(0.0, 200, 0, 1.75), 1.75, "no nextZoomUnit yet: the screen");
        assert_eq!(render_scale(0.0, 200, 150, 1.75), 1.5);
        assert_eq!(render_scale(0.0, 0, 150, 1.75), 1.75, "rule off");
        assert_eq!(render_scale(5.0, 0, 0, f64::NAN), 1.0);
        let mut p = FramePolicy::default();
        let f = facts(1, 1);
        let a = p.after_render(&f, 1, false, 175, true, 100);
        assert!(a.rescale, "the engine asked for another scale: one more frame");
        let b = p.after_render(&f, 1, false, 100, true, 0);
        assert!(!b.rescale, "a reply without nextZoomUnit keeps the last one");
        assert_eq!(p.next_zoom_unit, 100);
        assert_eq!(zoom_unit(1.75), 175);
        assert_eq!(pixels(360.0, 2.0), 720);
        assert_eq!(pixels(0.0, 2.0), 1);
    }

    #[test]
    fn async_host_posts_a_tick_only_when_one_is_wanted() {
        assert!(post_tick(false, true, false));
        assert!(post_tick(false, false, true), "a new size or scale is drawn");
        assert!(!post_tick(false, false, false), "the display link alone posts no tick (issue 1553)");
        assert!(!post_tick(true, true, true), "one tick at a time");
        assert!(link_stays_on(true, 0, false), "the answer of the queued tick is not known yet");
        assert!(link_stays_on(false, 1, false));
        assert!(!link_stays_on(false, 0, false));
    }

    #[test]
    fn a_background_fetch_keeps_the_loop_running() {
        assert!(keep_ticking(&Activity { background: true, ..Activity::default() }));
        assert!(keep_ticking(&skipped_activity(true, false, Activity { background: true, ..Activity::default() })));
    }

    /// Issue 1553, second regression (iPhone, build 11ec7ae4bf): the app showed only the start
    /// stripes and never drew the new tab page. Until a document has a presented frame the loop
    /// keeps ticking, whatever the render call answered (an error, nothing presented).
    #[test]
    fn a_document_with_no_presented_frame_keeps_the_loop_running() {
        let starting = Activity { starting: true, ..Activity::default() };
        assert!(keep_ticking(&starting));
        assert!(keep_ticking(&skipped_activity(false, false, starting)));
        // the first render call failed: needs_render is false, nothing rendered
        let mut p = FramePolicy::starting();
        p.after_render(&facts(10, 10), -2, false, 100, false, 0);
        assert!(!p.needs_render);
        assert!(keep_ticking(&Activity { starting: true, ..Activity::default() }), "the first frame is tried again");
        assert!(!keep_ticking(&Activity::default()), "with a presented frame and nothing else: the loop rests");
        assert_eq!(earlier(Some(2.0), Some(1.5)), Some(1.5));
        assert_eq!(earlier(None, Some(1.5)), Some(1.5));
        assert_eq!(earlier(None, None), None);
    }

    #[test]
    fn background_work_wakes_an_idle_loop() {
        assert_eq!(background_wake(10.0, 9.8, false, None), None, "nothing due: no wake");
        assert_eq!(background_wake(10.0, 9.8, false, Some(0)), Some(10.3), "due now: at the next poll");
        assert_eq!(background_wake(10.0, 9.8, false, Some(5_000)), Some(15.0), "Lean's time");
        assert_eq!(background_wake(10.0, 9.8, true, None), Some(10.3), "a fetch runs: poll again");
        assert_eq!(background_wake(10.0, f64::NEG_INFINITY, false, Some(0)), Some(10.0));
    }

    #[test]
    fn loop_stops_when_nothing_moves() {
        assert!(!keep_ticking(&Activity { rendered: true, ..Activity::default() }));
        assert!(keep_ticking(&Activity { rendered: true, native_animation: true, ..Activity::default() }));
        assert!(!keep_ticking(&Activity { rendered: false, native_animation: true, ..Activity::default() }));
        assert!(keep_ticking(&Activity { navigation_loading: true, ..Activity::default() }));
        assert!(keep_ticking(&Activity { flinging: true, ..Activity::default() }));
        assert!(keep_ticking(&Activity { rendered: true, script_wake: true, ..Activity::default() }));
        assert!(keep_ticking(&Activity { rendered: true, rescale: true, ..Activity::default() }));
    }

    /// The facts of the ident page (`tools/ios/pages/foafnaut-ident-sound-noconv.html`) as the
    /// engine answers them on Linux (libweb-render.so, 720 x 1517 at zoom unit 191): the start
    /// turn has `nextWake` 26 and an `animated` list (transform and opacity values); the first
    /// render says nothing animates natively. The ticks before the wake are skipped and must not
    /// stop the loop; when the turn comes the frame renders again.
    #[test]
    fn a_page_with_a_script_wake_keeps_ticking_through_skipped_ticks() {
        let mut p = FramePolicy::starting();
        let f = FrameFacts { width: 720, height: 1517, animated: 1, commands: 1, turn_this_tick: true };
        assert!(!p.skip(&f), "the first frame renders");
        let a = p.after_render(&f, RENDER_PRESENTED, false, 191, false, 0);
        let wake = true; // nextWake: 26 ms of page time, not reached at the next tick
        assert!(keep_ticking(&Activity { rendered: a.rendered, script_wake: wake, ..Activity::default() }));
        let quiet = FrameFacts { turn_this_tick: false, ..f };
        assert!(p.skip(&quiet), "a tick before the wake makes no engine call");
        let skipped = skipped_activity(p.last_render_ok(), wake, Activity::default());
        assert!(keep_ticking(&skipped), "a skipped tick before the wake keeps the loop running");
        assert!(!keep_ticking(&Activity { rendered: false, script_wake: wake, ..Activity::default() }),
            "the first port's facts for a skipped tick: the loop stopped (the defect)");
        let turn = FrameFacts { turn_this_tick: true, animated: 2, ..f };
        assert!(!p.skip(&turn), "the turn at the wake renders");
        let done = skipped_activity(p.last_render_ok(), false, Activity::default());
        assert!(!keep_ticking(&done), "no wake and nothing animating: the loop stops");
    }

    #[test]
    fn clocks() {
        assert_eq!(page_time_ms(1500, 1000, 20), 520);
        assert_eq!(page_time_ms(900, 1000, 20), 20);
        assert_eq!(page_time_ms(u64::MAX, 0, 5), u64::MAX);
        assert_eq!(view_time_ms(0.0, 5.0, 0), 0);
        assert_eq!(view_time_ms(1.0, 1.0129, 0), 12);
        assert_eq!(view_time_ms(1.0, 1.005, 12), 12, "never goes back");
    }

    #[test]
    fn record_once_per_second() {
        let mut period = Period::default();
        let d = DeviceFacts { thermal: "none\"x".into(), low_power: false, display_hz: 90.0 };
        let p0 = ProcessFacts { cpu_ms: 100.0, ..ProcessFacts::default() };
        assert!(period.record(10.0, &p0, &d, 1, 1, 1.0, "android").is_none(), "no open period");
        period.begin(10.0, 100.0);
        period.frame(8.0, 5.0);
        period.frame(30.0, 20.0);
        period.frame(12.0, 6.0);
        period.renders = 4;
        period.composite_same = 1;
        period.ticks = 4;
        period.turns_took(400.0);
        period.lag(2.0);
        period.lag(6.0);
        period.lag(-5000.0); // another clock: not counted
        period.tick_gap(450.0);
        period.tick_gap(17.0);
        assert!(period.record(10.5, &p0, &d, 1, 1, 1.0, "android").is_none());
        let p1 = ProcessFacts { cpu_ms: 400.0, rss_mb: 180.25, rss_peak_mb: 200.0, threads: 30 };
        let line = period.record(11.0, &p1, &d, 720, 1600, 2.0, "android").expect("a record");
        assert!(line.contains("\"bubblepopFrames\":3"), "{line}");
        assert!(line.contains("\"frameMsMax\":30.0"), "{line}");
        assert!(line.contains("\"renders\":4") && line.contains("\"compositeSame\":1"), "{line}");
        assert!(line.contains("\"frameMsMedian\":12.0"), "{line}");
        assert!(line.contains("\"cpuMs\":300.0"), "{line}");
        assert!(line.contains("\"cpuShare\":0.30"), "{line}");
        assert!(line.contains("\"rssMb\":180.2") || line.contains("\"rssMb\":180.3"), "{line}");
        assert!(line.contains("\"thermal\":\"nonex\""), "{line}");
        assert!(line.contains("\"displayHz\":90"), "{line}");
        assert!(line.contains("\"turnMsMean\":100.0"), "{line}");
        assert!(line.contains("\"lagMsMean\":4.0"), "{line}");
        assert!(line.contains("\"lagMsMax\":6.0"), "{line}");
        assert!(line.contains("\"tickGapMsMax\":450.0"), "{line}");
        assert!(period.open(), "a new period starts at once");
        let idle = period.idle(11.5, 450.0, 1234.5, "input:device");
        assert!(idle.contains("\"cpuMs\":50.0"), "{idle}");
        assert!(idle.contains("\"t\":1234.500") && idle.contains("\"wake\":\"input:device\""), "{idle}");
        assert!(!period.open());
        assert_eq!(idle_ended_record(1235.0, 0.5, f64::NAN, "display"),
            "{\"bubblepopIdleEnded\":{\"t\":1235.000,\"seconds\":0.500,\"cpuMs\":0.0,\"wake\":\"display\"}}");
    }

    #[test]
    fn trace_records_have_the_fields_of_the_objective_c_trace() {
        assert_eq!(frame_trace_record(1234.567, 7, 16.666, 9.5, 2.0, 500, 1, 3.0, 1220.0),
            "{\"type\":\"native-html-frame\",\"t\":1234.57,\"frame\":7,\"totalMs\":16.67,\"sessionMs\":9.5,\
\"turnMs\":2,\"pageClockMs\":500,\"result\":1,\"scale\":3,\"shown\":true,\"displayMs\":1220}");
        assert!(frame_trace_record(1.0, 1, 1.0, 1.0, 0.0, 0, 2, 3.0, 0.0).contains("\"shown\":false"));
        assert_eq!(script_trace_record(5.0, "presentation", f64::NAN, 16),
            "{\"type\":\"native-html-script\",\"cause\":\"presentation\",\"t\":5,\"leanMs\":0,\"advanceMs\":16}");
    }

    #[test]
    fn proc_status() {
        let text = "Name:\tx\nVmHWM:\t  204800 kB\nVmRSS:\t  102400 kB\nThreads:\t17\n";
        assert_eq!(parse_proc_status(text), (100.0, 200.0, 17));
    }
}
