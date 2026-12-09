//! The C functions of the asynchronous host (https://github.com/danbri/factoidal-core/issues/1505):
//! `bpk_async_*`. The frame loop of `frame_loop.rs` (the loop of the Android host) runs on one
//! render thread (`async_loop`); the UI thread posts ticks and inputs and never waits for the
//! engine. After `bpk_async_create` the UI thread makes no `bpk_view_*` call on that view until
//! `bpk_async_destroy` has returned: the render thread owns it.

use std::ffi::{CStr, CString, c_char, c_void};

use crate::ViewHost;
use crate::async_loop::{Async, Target, TickFacts};
use crate::frame_loop::{self as fl, FrameLoop};

/// One input for the render thread.
pub enum Input {
    Touch { kind: u32, x: f64, y: f64, timestamp: f64, taps: u32 },
    Pan { state: u32, dy: f64, velocity: f64, now: f64 },
    Key { kind: u32, key: i32, flags: u32 },
    LongPress { x: f64, y: f64 },
    Device { memory: u64, warning: u32, low_power: u32, thermal: u32, thermal_name: CString, display_hz: f64 },
    Invalidate,
    AddressSelect { anchor: u32, cursor: u32, text: Option<CString> },
    Paste { mode: CString, text: Option<CString> },
    Pinch { factor: f64, focus_y: f64 },
}

struct Loop {
    view: *mut ViewHost,
    frame_loop: *mut FrameLoop,
    surface: *mut c_void,
    browser: bool,
}

impl Drop for Loop {
    fn drop(&mut self) {
        unsafe { fl::bpk_loop_destroy(self.frame_loop) };
    }
}

/// Raw pointers that move to the render thread once, at create.
struct Start {
    view: *mut ViewHost,
    surface: *mut c_void,
    html: CString,
    url: CString,
    bundled: CString,
    browser: u32,
    permit_audio: u32,
    layers: u32,
}
// SAFETY: the UI thread gives up the view at create (see the module comment); the surface is a
// CAMetalLayer, whose drawables may be taken and presented on any thread.
unsafe impl Send for Start {}

const BROWSER_REDRAW: u32 = 8;

impl Target for Loop {
    type Input = Input;

    fn tick(&mut self, f: &TickFacts) -> u32 {
        if let Some(l) = unsafe { self.frame_loop.as_mut() } {
            fl::note_wake(l, f.wake);
        }
        unsafe { fl::bpk_loop_tick(self.frame_loop, self.surface, f.now, f.target, f.width_units, f.height_units,
            f.screen_scale) }
    }

    fn input(&mut self, input: Input) -> u32 {
        let l = self.frame_loop;
        unsafe {
            match input {
                Input::Touch { kind, x, y, timestamp, taps } => fl::bpk_loop_touch_taps(l, kind, x, y, timestamp, taps),
                Input::Pan { state, dy, velocity, now } => fl::bpk_loop_pan(l, state, dy, velocity, now),
                Input::Key { kind, key, flags } => fl::bpk_loop_key(l, kind, key, flags),
                Input::LongPress { x, y } => fl::bpk_loop_long_press(l, x, y),
                Input::Device { memory, warning, low_power, thermal, thermal_name, display_hz } => {
                    fl::bpk_loop_device(l, memory, warning, low_power, thermal, thermal_name.as_ptr(), display_hz);
                    0
                }
                Input::Invalidate => {
                    fl::bpk_loop_invalidate(l);
                    0
                }
                Input::AddressSelect { anchor, cursor, text } => {
                    // UITextInput's replaceRange:withText: and setMarkedText: (dictation, an
                    // input method, text replacement) while a text control of the page has the
                    // keyboard: the copy that UIKit edits is empty, so the text is typed into
                    // the control, as insertText: is (issue 1518). Before, it went to the address
                    // field, which has not the focus, and was dropped.
                    if crate::bpk_view_address_focused(&*self.view) == 0 && fl::page_text_type(&*l).is_some() {
                        let Some(text) = text else { return fl::take_bits(&mut *l, 0) };
                        return fl::bpk_loop_paste(l, c"page".as_ptr(), text.as_ptr());
                    }
                    let bits = crate::bpk_view_address_select(&mut *self.view, anchor, cursor,
                        text.as_ref().map_or(std::ptr::null(), |t| t.as_ptr()));
                    fl::take_bits(&mut *l, bits)
                }
                Input::Paste { mode, text } => {
                    // Mode "page": the text goes to the page's focused text control.
                    fl::bpk_loop_paste(l, mode.as_ptr(), text.as_ref().map_or(std::ptr::null(), |t| t.as_ptr()))
                }
                Input::Pinch { factor, focus_y } => {
                    let (width, height, zoom) = fl::last_size(&*l);
                    let changed = crate::bpk_view_pinch(&mut *self.view, factor, focus_y, width, height, zoom);
                    fl::take_bits(&mut *l, if changed > 0 { BROWSER_REDRAW } else { 0 })
                }
            }
        }
    }

    fn input_name(input: &Input) -> &'static str {
        match input {
            Input::Touch { .. } => "input:touch",
            Input::Pan { .. } => "input:pan",
            Input::Key { .. } => "input:key",
            Input::LongPress { .. } => "input:longPress",
            Input::Device { .. } => "input:device",
            Input::Invalidate => "input:invalidate",
            Input::AddressSelect { .. } => "input:addressSelect",
            Input::Paste { .. } => "input:paste",
            Input::Pinch { .. } => "input:pinch",
        }
    }

    /// Two queued pointer moves of one touch are one (the newer); two pan steps are one with the
    /// sum of their distances (issue 1553).
    fn merge(prev: &mut Input, next: Input) -> Option<Input> {
        match (prev, next) {
            (Input::Touch { kind: fl::TOUCH_MOVE, x, y, timestamp, taps },
             Input::Touch { kind: fl::TOUCH_MOVE, x: nx, y: ny, timestamp: nt, taps: ntaps }) if *taps == ntaps => {
                (*x, *y, *timestamp) = (nx, ny, nt);
                None
            }
            (Input::Pan { state: 2, dy, now, .. }, Input::Pan { state: 2, dy: ndy, now: nnow, .. }) => {
                *dy += ndy;
                *now = nnow;
                None
            }
            (_, next) => Some(next),
        }
    }

    fn next_wake(&mut self) -> Option<f64> {
        let l = unsafe { self.frame_loop.as_ref() }?;
        fl::next_wake(l, fl::clock_seconds())
    }

    fn clock(&mut self) -> f64 {
        fl::clock_seconds()
    }

    /// The device facts of each second change no frame (issue 1553): they post no tick.
    fn input_needs_tick(input: &Input) -> bool {
        !matches!(input, Input::Device { .. })
    }

    fn field(&mut self) -> Option<String> {
        if !self.browser {
            return None;
        }
        // A text control of the page has the keyboard: UITextInput gets an empty copy with the
        // control's kind (keyboard type, secure entry). The engine keeps the control's value.
        if unsafe { crate::bpk_view_address_focused(&*self.view) } == 0
            && let Some(kind) = fl::page_text_type(unsafe { &*self.frame_loop })
        {
            return Some(serde_json::json!({"address":"","cursor":0,"anchor":0,"focused":true,
                "page":true,"type":kind}).to_string());
        }
        take(unsafe { crate::bpk_view_address_field(&*self.view) })
    }

    fn host_action(&mut self) -> Option<String> {
        take(unsafe { crate::bpk_view_host_action(&mut *self.view) })
    }
}

fn take(reply: *mut c_char) -> Option<String> {
    if reply.is_null() {
        return None;
    }
    let text = unsafe { CStr::from_ptr(reply) }.to_string_lossy().into_owned();
    unsafe { crate::bpk_view_runtime_free(reply.cast()) };
    Some(text)
}

fn owned(text: *const c_char) -> Option<CString> {
    if text.is_null() {
        return None;
    }
    Some(unsafe { CStr::from_ptr(text) }.to_owned())
}

pub struct AsyncView(Async<Input>);

/// Starts the render thread of `view` with the first document (the arguments of
/// `bpk_loop_create`) and the platform surface (a `CAMetalLayer` on iOS). From now on the render
/// thread owns `view`. Null when the thread could not start.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_async_create(view: *mut ViewHost, surface: *mut c_void, html: *const c_char,
    url: *const c_char, bundled_name: *const c_char, browser: u32, permit_audio: u32, layers: u32) -> *mut AsyncView {
    if view.is_null() || surface.is_null() {
        return std::ptr::null_mut();
    }
    let start = Start {
        view, surface, browser, permit_audio, layers,
        html: owned(html).unwrap_or_default(),
        url: owned(url).unwrap_or_default(),
        bundled: owned(bundled_name).unwrap_or_default(),
    };
    let made = Async::start(move || {
        let s = start;
        let frame_loop = unsafe { fl::bpk_loop_create(s.view, s.html.as_ptr(), s.url.as_ptr(), s.bundled.as_ptr(),
            s.browser, s.permit_audio, s.layers) };
        // The render thread ticks by itself at the loop's background times (`Target::next_wake`).
        if let Some(l) = unsafe { frame_loop.as_mut() } {
            fl::use_timer_wake(l);
        }
        (!frame_loop.is_null()).then(|| Loop { view: s.view, frame_loop, surface: s.surface, browser: s.browser != 0 })
    }, |line| eprintln!("{line}"));
    match made {
        Ok(a) => Box::into_raw(Box::new(AsyncView(a))),
        Err(error) => {
            eprintln!("{}", serde_json::json!({"bubblepopAsync":"refused","error":error.to_string()}));
            std::ptr::null_mut()
        }
    }
}

/// Stops the render thread (it ends its current message first) and gives the view back to the
/// caller, who may then destroy it.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_async_destroy(a: *mut AsyncView) {
    if !a.is_null() {
        drop(unsafe { Box::from_raw(a) });
    }
}

/// One display tick (the arguments of `bpk_loop_tick`). Never waits for the engine. Answers bits:
/// 1 keep the display link on, 2 a frame was presented since the last call, 8 the address field
/// has the focus, 16 a host action waits (`bpk_async_host_action`), 32 the copy of the address
/// field changed (`bpk_async_address_field`).
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_async_tick(a: *const AsyncView, now: f64, target: f64, width_units: f64,
    height_units: f64, screen_scale: f64) -> u32 {
    let Some(a) = (unsafe { a.as_ref() }) else { return 0 };
    if !(width_units >= 1.0) || !(height_units >= 1.0) {
        return 0;
    }
    a.0.tick(TickFacts { now, target, width_units, height_units, screen_scale, wake: "" })
}

macro_rules! post {
    ($a:expr, $input:expr) => {{
        match unsafe { $a.as_ref() } {
            Some(a) => a.0.input($input),
            None => 0,
        }
    }};
}

/// A touch with the platform's tap count (`bpk_loop_touch_taps`). Answers 1: keep the display
/// link on.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_async_touch(a: *const AsyncView, kind: u32, x: f64, y: f64, timestamp: f64,
    taps: u32) -> u32 {
    post!(a, Input::Touch { kind, x, y, timestamp, taps })
}

/// A one-finger pan on the page (`bpk_loop_pan`).
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_async_pan(a: *const AsyncView, state: u32, dy: f64, velocity: f64, now: f64) -> u32 {
    post!(a, Input::Pan { state, dy, velocity, now })
}

/// A key for the browser chrome (`bpk_loop_key`).
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_async_key(a: *const AsyncView, kind: u32, key: i32, flags: u32) -> u32 {
    post!(a, Input::Key { kind, key, flags })
}

/// A long press (`bpk_loop_long_press`).
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_async_long_press(a: *const AsyncView, x: f64, y: f64) -> u32 {
    post!(a, Input::LongPress { x, y })
}

/// A pinch on the page (`bpk_view_pinch` with the size of the last tick).
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_async_pinch(a: *const AsyncView, factor: f64, focus_y: f64) -> u32 {
    post!(a, Input::Pinch { factor, focus_y })
}

/// Facts of the device (`bpk_loop_device`).
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_async_device(a: *const AsyncView, memory_available: u64, memory_warning: u32,
    low_power: u32, thermal: u32, thermal_name: *const c_char, display_hz: f64) -> u32 {
    let thermal_name = owned(thermal_name).unwrap_or_default();
    post!(a, Input::Device { memory: memory_available, warning: memory_warning, low_power, thermal,
        thermal_name, display_hz })
}

/// The surface changed (`bpk_loop_invalidate`).
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_async_invalidate(a: *const AsyncView) -> u32 {
    post!(a, Input::Invalidate)
}

/// UITextInput sets the selection or replaces a range (`bpk_view_address_select`).
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_async_address_select(a: *const AsyncView, anchor: u32, cursor: u32,
    text: *const c_char) -> u32 {
    let text = owned(text);
    post!(a, Input::AddressSelect { anchor, cursor, text })
}

/// The pasteboard's text for a `{"paste":MODE}` host action (`bpk_view_paste`).
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_async_paste(a: *const AsyncView, mode: *const c_char, text: *const c_char) -> u32 {
    let Some(mode) = owned(mode) else { return 0 };
    let text = owned(text);
    post!(a, Input::Paste { mode, text })
}

fn give(text: Option<String>) -> *mut c_char {
    text.and_then(|t| CString::new(t).ok()).map_or(std::ptr::null_mut(), CString::into_raw)
}

/// The last copy of the address field (the JSON of `bpk_view_address_field`), made by the render
/// thread after its last message; null with no browser chrome. Release with
/// `bpk_view_runtime_free`.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_async_address_field(a: *const AsyncView) -> *mut c_char {
    let Some(a) = (unsafe { a.as_ref() }) else { return std::ptr::null_mut() };
    give(a.0.field())
}

/// The host action that waits (the JSON of `bpk_view_host_action`), once. Release with
/// `bpk_view_runtime_free`.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_async_host_action(a: *const AsyncView) -> *mut c_char {
    let Some(a) = (unsafe { a.as_ref() }) else { return std::ptr::null_mut() };
    give(a.0.take_host_action())
}
