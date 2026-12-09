//! JNI entry points of Foafnaut for Android (https://github.com/danbri/factoidal-core/issues/1495).
//!
//! This file passes facts and moves bytes only. Every browser decision is in Lean, reached
//! through the shared view host (`tools/ios/view-host`, the crate of the iPhone app). The frame
//! loop policy (skip rule, scale rule, script turns, flings, navigation, the record each second)
//! is the view host's `frame_loop.rs` (`bpk_loop_*`), not a copy in Java.
//! The Java side is `tools/android/app/java/org/factoidal/foafnaut/android/BubblePopNative.java`.

use std::ffi::{CString, c_char, c_int, c_void};

use jni::JNIEnv;
use jni::objects::{JClass, JObject, JString};
use jni::sys::{jdouble, jint, jlong};

// Link the view host (its `bpk_view_*` and `bpk_loop_*` symbols are `#[no_mangle]`).
extern crate bubblepop_ios_view_host;

unsafe extern "C" {
    fn bpk_view_create() -> *mut c_void;
    fn bpk_view_destroy(view: *mut c_void);
    fn bpk_view_set_font_dir(view: *mut c_void, path: *const c_char) -> i32;
    fn bpk_view_set_profile_dir(view: *mut c_void, path: *const c_char) -> i32;
    fn bpk_view_set_offline_page(view: *mut c_void, path: *const c_char) -> i32;
    fn bpk_view_set_tls_roots(name: *const c_char) -> i32;
    fn bpk_view_set_pod_token(token: *const c_char) -> i32;
    fn bpk_view_set_build_commit(commit: *const c_char) -> i32;
    fn bpk_view_host_action(view: *mut c_void) -> *mut c_char;
    fn bpk_view_runtime_free(reply: *mut c_void);
    fn bpk_view_surface_gone(view: *mut c_void);
    fn bpk_view_set_pipeline_cache_dir(view: *mut c_void, path: *const c_char) -> i32;
    fn bpk_loop_create(view: *mut c_void, html: *const c_char, url: *const c_char,
        bundled_name: *const c_char, browser: u32, permit_audio: u32, layers: u32) -> *mut c_void;
    fn bpk_loop_destroy(frame_loop: *mut c_void);
    fn bpk_loop_tick(frame_loop: *mut c_void, surface: *mut c_void, now: f64, target: f64,
        width_units: f64, height_units: f64, screen_scale: f64) -> u32;
    fn bpk_loop_touch(frame_loop: *mut c_void, kind: u32, x: f64, y: f64, timestamp: f64) -> u32;
    fn bpk_loop_pan(frame_loop: *mut c_void, state: u32, dy: f64, velocity: f64, now: f64) -> u32;
    fn bpk_loop_key(frame_loop: *mut c_void, kind: u32, key: i32, flags: u32) -> u32;
    fn bpk_loop_long_press(frame_loop: *mut c_void, x: f64, y: f64) -> u32;
    fn bpk_loop_paste(frame_loop: *mut c_void, mode: *const c_char, text: *const c_char) -> u32;
    fn bpk_loop_device(frame_loop: *mut c_void, memory_available: u64, memory_warning: u32,
        low_power: u32, thermal: u32, thermal_name: *const c_char, display_hz: f64);
    fn bpk_loop_invalidate(frame_loop: *mut c_void);
    fn bpk_loop_next_wake(frame_loop: *const c_void, now: f64) -> f64;
    fn bpk_view_engine_tid() -> i32;
    fn bpk_loop_pinch(frame_loop: *mut c_void, factor: f64, focus_y: f64) -> u32;
    fn bpk_set_os_font_scale(scale: f64);
    fn bpk_pinch_limits(min: *mut u32, max: *mut u32);
    fn bpk_pinch_done() -> u64;
}

#[link(name = "android")]
unsafe extern "C" {
    fn ANativeWindow_fromSurface(env: *mut c_void, surface: *mut c_void) -> *mut c_void;
    fn ANativeWindow_release(window: *mut c_void);
}

#[link(name = "log")]
unsafe extern "C" {
    fn __android_log_write(priority: c_int, tag: *const c_char, text: *const c_char) -> c_int;
}

unsafe extern "C" {
    fn pipe(fds: *mut c_int) -> c_int;
    fn dup2(old: c_int, new: c_int) -> c_int;
    fn read(fd: c_int, buffer: *mut c_void, count: usize) -> isize;
}

/// The host of one activity: the view host, its frame loop and the window of the surface.
struct Host {
    view: *mut c_void,
    frame_loop: *mut c_void,
    /// One reference to the `ANativeWindow` of the current surface, from `setSurface` to the
    /// next `setSurface` or `destroy`: the view host's wgpu surface uses the window between calls.
    window: *mut c_void,
}

fn text(env: &mut JNIEnv, s: &JString) -> Option<CString> {
    if s.is_null() {
        return None;
    }
    let s: String = env.get_string(s).ok()?.into();
    CString::new(s).ok()
}

fn host<'a>(handle: jlong) -> Option<&'a mut Host> {
    unsafe { (handle as *mut Host).as_mut() }
}

/// Standard output and standard error go to logcat (tag `Foafnaut`), one line each, so that the
/// view host's JSON records (`bubblepopFrames`, `bubblepopTls`, ...) reach `adb logcat` as they
/// reach the Xcode console on iOS.
fn route_stderr_to_logcat() {
    let mut fds = [0 as c_int; 2];
    if unsafe { pipe(fds.as_mut_ptr()) } != 0 {
        return;
    }
    unsafe {
        dup2(fds[1], 1);
        dup2(fds[1], 2);
    }
    let reader = fds[0];
    let _ = std::thread::Builder::new().name("foafnaut-log".into()).spawn(move || {
        let tag = c"Foafnaut";
        let mut line: Vec<u8> = Vec::new();
        let mut buffer = [0u8; 4096];
        loop {
            // Ends when the pipe closes (the process ends): read answers 0 or an error.
            let n = unsafe { read(reader, buffer.as_mut_ptr().cast(), buffer.len()) };
            if n <= 0 {
                break;
            }
            for &b in &buffer[..n as usize] {
                if b == b'\n' || line.len() >= 3900 {
                    line.retain(|&c| c != 0);
                    if let Ok(text) = CString::new(std::mem::take(&mut line)) {
                        unsafe { __android_log_write(4, tag.as_ptr(), text.as_ptr()) };
                    }
                    if b == b'\n' {
                        continue;
                    }
                }
                line.push(b);
            }
        }
    });
}

#[unsafe(no_mangle)]
pub extern "system" fn JNI_OnLoad(_vm: *mut c_void, _reserved: *mut c_void) -> jint {
    route_stderr_to_logcat();
    jni::sys::JNI_VERSION_1_6
}

/// The TLS trust anchors: "platform" (the Android system store, the default) or "webpki" (the
/// Mozilla roots in the app). Before the first network load. Answers the code of
/// `bpk_view_set_tls_roots`.
#[unsafe(no_mangle)]
pub extern "system" fn Java_org_factoidal_foafnaut_android_BubblePopNative_setTlsRoots(
    mut env: JNIEnv, _class: JClass, name: JString) -> jint {
    match text(&mut env, &name) {
        Some(n) => unsafe { bpk_view_set_tls_roots(n.as_ptr()) },
        None => -1,
    }
}

/// The thread id of the engine thread (0 before the first engine call), for the hint session.
#[unsafe(no_mangle)]
pub extern "system" fn Java_org_factoidal_foafnaut_android_BubblePopNative_engineTid(
    _env: JNIEnv, _class: JClass) -> jint {
    unsafe { bpk_view_engine_tid() }
}

/// A host with the first document. Answers 0 when the engine session could not start.
#[unsafe(no_mangle)]
pub extern "system" fn Java_org_factoidal_foafnaut_android_BubblePopNative_create(
    mut env: JNIEnv, _class: JClass, html: JString, url: JString, bundled: JString,
    fonts: JString, profile: JString, gpu_cache: JString, commit: JString, browser: jint,
    permit_audio: jint, layers: jint) -> jlong {
    let (Some(html), Some(url), Some(bundled)) = (text(&mut env, &html), text(&mut env, &url),
        text(&mut env, &bundled)) else { return 0 };
    let view = unsafe { bpk_view_create() };
    if view.is_null() {
        return 0;
    }
    if let Some(dir) = text(&mut env, &fonts) {
        unsafe { bpk_view_set_font_dir(view, dir.as_ptr()) };
    }
    if let Some(dir) = text(&mut env, &profile) {
        unsafe { bpk_view_set_profile_dir(view, dir.as_ptr()) };
    }
    if let Some(dir) = text(&mut env, &gpu_cache) {
        unsafe { bpk_view_set_pipeline_cache_dir(view, dir.as_ptr()) };
    }
    if let Some(c) = text(&mut env, &commit).filter(|c| !c.as_bytes().is_empty()) {
        unsafe { bpk_view_set_build_commit(c.as_ptr()) };
    }
    let frame_loop = unsafe {
        bpk_loop_create(view, html.as_ptr(), url.as_ptr(), bundled.as_ptr(), browser as u32,
            permit_audio as u32, layers as u32)
    };
    if frame_loop.is_null() {
        unsafe { bpk_view_destroy(view) };
        return 0;
    }
    Box::into_raw(Box::new(Host { view, frame_loop, window: std::ptr::null_mut() })) as jlong
}

/// The folder of the offline page (`particle-rex`, copied from the APK assets), shown at
/// `foafnaut://offline` and when a server cannot be reached (issue
/// https://github.com/danbri/factoidal-core/issues/1473). The same view host function as the iOS
/// app calls. Answers its code: 1 set, 0 no `index.html` in the folder, -1 no path.
#[unsafe(no_mangle)]
pub extern "system" fn Java_org_factoidal_foafnaut_android_BubblePopNative_setOfflinePage(
    mut env: JNIEnv, _class: JClass, handle: jlong, path: JString) -> jint {
    let Some(h) = host(handle) else { return -1 };
    match text(&mut env, &path) {
        Some(p) => unsafe { bpk_view_set_offline_page(h.view, p.as_ptr()) },
        None => -1,
    }
}

#[unsafe(no_mangle)]
pub extern "system" fn Java_org_factoidal_foafnaut_android_BubblePopNative_destroy(
    _env: JNIEnv, _class: JClass, handle: jlong) {
    if handle == 0 { return }
    let h = unsafe { Box::from_raw(handle as *mut Host) };
    unsafe {
        bpk_loop_destroy(h.frame_loop);
        bpk_view_destroy(h.view);
        if !h.window.is_null() { ANativeWindow_release(h.window) }
    }
}

/// The surface was made or changed (`surface` not null) or destroyed (null). The next frame
/// compares the window pointer with the one of its wgpu surface (`bpk_view_surface_gone`,
/// `SurfaceStep` in the view host): the same window (a new size, for example the soft keyboard)
/// keeps its wgpu surface and is configured again; a new window gets a new wgpu surface on the
/// kept device. The wgpu surface holds its own reference to its window, so the release below does
/// not free a window that it still uses, and a new window never has the old pointer. Called on
/// the render thread (`FoafnautActivity`), never on the main thread.
#[unsafe(no_mangle)]
pub extern "system" fn Java_org_factoidal_foafnaut_android_BubblePopNative_setSurface(
    env: JNIEnv, _class: JClass, handle: jlong, surface: JObject) {
    let Some(h) = host(handle) else { return };
    unsafe {
        bpk_view_surface_gone(h.view);
        bpk_loop_invalidate(h.frame_loop);
    }
    if !h.window.is_null() {
        unsafe { ANativeWindow_release(h.window) };
        h.window = std::ptr::null_mut();
    }
    if !surface.is_null() {
        h.window = unsafe {
            ANativeWindow_fromSurface(env.get_raw() as *mut c_void, surface.as_raw() as *mut c_void)
        };
    }
}

/// One display tick (`bpk_loop_tick`). `now` and `target` in seconds on CLOCK_MONOTONIC
/// (Choreographer's frame time, and that time plus one display period); the view in dp; `density`
/// the pixels per dp. Answers the bits of `bpk_loop_tick`.
#[unsafe(no_mangle)]
pub extern "system" fn Java_org_factoidal_foafnaut_android_BubblePopNative_tick(
    _env: JNIEnv, _class: JClass, handle: jlong, now: jdouble, target: jdouble, width_dp: jdouble,
    height_dp: jdouble, density: jdouble) -> jint {
    let Some(h) = host(handle) else { return 0 };
    if h.window.is_null() { return 0 }
    unsafe { bpk_loop_tick(h.frame_loop, h.window, now, target, width_dp, height_dp, density) as jint }
}

/// Seconds from `now` (the clock of `tick`) to the time at which the stopped loop must tick again
/// for a pod sync, a feed fetch or a retry (`bpk_loop_next_wake`), or -1 for none. The render
/// thread posts one tick at that time (issue https://github.com/danbri/factoidal-core/issues/1500).
#[unsafe(no_mangle)]
pub extern "system" fn Java_org_factoidal_foafnaut_android_BubblePopNative_nextWake(
    _env: JNIEnv, _class: JClass, handle: jlong, now: jdouble) -> jdouble {
    let Some(h) = host(handle) else { return -1.0 };
    unsafe { bpk_loop_next_wake(h.frame_loop, now) }
}

#[unsafe(no_mangle)]
pub extern "system" fn Java_org_factoidal_foafnaut_android_BubblePopNative_touch(
    _env: JNIEnv, _class: JClass, handle: jlong, kind: jint, x: jdouble, y: jdouble, t: jdouble) -> jint {
    let Some(h) = host(handle) else { return 0 };
    unsafe { bpk_loop_touch(h.frame_loop, kind as u32, x, y, t) as jint }
}

#[unsafe(no_mangle)]
pub extern "system" fn Java_org_factoidal_foafnaut_android_BubblePopNative_pan(
    _env: JNIEnv, _class: JClass, handle: jlong, state: jint, dy: jdouble, velocity: jdouble,
    now: jdouble) -> jint {
    let Some(h) = host(handle) else { return 0 };
    unsafe { bpk_loop_pan(h.frame_loop, state as u32, dy, velocity, now) as jint }
}

/// The end of a pinch on the page (issue https://github.com/danbri/factoidal-core/issues/1568):
/// `factor` the scale of the gesture, `focus_y` the fingers' centre in dp from the top of the view.
#[unsafe(no_mangle)]
pub extern "system" fn Java_org_factoidal_foafnaut_android_BubblePopNative_pinch(
    _env: JNIEnv, _class: JClass, handle: jlong, factor: jdouble, focus_y: jdouble) -> jint {
    let Some(h) = host(handle) else { return 0 };
    unsafe { bpk_loop_pinch(h.frame_loop, factor, focus_y) as jint }
}

/// The limits of the pinch scale that the engine gave for the page, in thousandths:
/// (smallest << 32) | largest (`bpk_pinch_limits`). Any thread.
#[unsafe(no_mangle)]
pub extern "system" fn Java_org_factoidal_foafnaut_android_BubblePopNative_pinchLimits(
    _env: JNIEnv, _class: JClass) -> jlong {
    let (mut min, mut max) = (0u32, 0u32);
    unsafe { bpk_pinch_limits(&mut min, &mut max) };
    ((i64::from(min)) << 32) | i64::from(max)
}

/// The last pinch end that the view host has taken: (sequence << 1) | changed (`bpk_pinch_done`).
#[unsafe(no_mangle)]
pub extern "system" fn Java_org_factoidal_foafnaut_android_BubblePopNative_pinchDone(
    _env: JNIEnv, _class: JClass) -> jlong {
    unsafe { bpk_pinch_done() as jlong }
}

/// The system font scale (`Configuration.fontScale`), a fact for the engine's text size.
#[unsafe(no_mangle)]
pub extern "system" fn Java_org_factoidal_foafnaut_android_BubblePopNative_setFontScale(
    _env: JNIEnv, _class: JClass, scale: jdouble) {
    unsafe { bpk_set_os_font_scale(scale) }
}

#[unsafe(no_mangle)]
pub extern "system" fn Java_org_factoidal_foafnaut_android_BubblePopNative_key(
    _env: JNIEnv, _class: JClass, handle: jlong, kind: jint, key: jint, flags: jint) -> jint {
    let Some(h) = host(handle) else { return 0 };
    unsafe { bpk_loop_key(h.frame_loop, kind as u32, key, flags as u32) as jint }
}

/// The clipboard's text for a `{"paste":MODE}` host action (issue 1518): mode "page" types it
/// into the page's focused text control, the other modes go to the address field.
#[unsafe(no_mangle)]
pub extern "system" fn Java_org_factoidal_foafnaut_android_BubblePopNative_paste(
    mut env: JNIEnv, _class: JClass, handle: jlong, mode: JString, pasted: JString) -> jint {
    let Some(h) = host(handle) else { return 0 };
    let (Some(mode), Some(pasted)) = (text(&mut env, &mode), text(&mut env, &pasted)) else { return 0 };
    unsafe { bpk_loop_paste(h.frame_loop, mode.as_ptr(), pasted.as_ptr()) as jint }
}

#[unsafe(no_mangle)]
pub extern "system" fn Java_org_factoidal_foafnaut_android_BubblePopNative_longPress(
    _env: JNIEnv, _class: JClass, handle: jlong, x: jdouble, y: jdouble) -> jint {
    let Some(h) = host(handle) else { return 0 };
    unsafe { bpk_loop_long_press(h.frame_loop, x, y) as jint }
}

#[unsafe(no_mangle)]
pub extern "system" fn Java_org_factoidal_foafnaut_android_BubblePopNative_device(
    mut env: JNIEnv, _class: JClass, handle: jlong, memory_available: jlong, memory_warning: jint,
    low_power: jint, thermal: jint, thermal_name: JString, display_hz: jdouble) {
    let Some(h) = host(handle) else { return };
    let name = text(&mut env, &thermal_name).unwrap_or_default();
    unsafe {
        bpk_loop_device(h.frame_loop, memory_available.max(0) as u64, memory_warning as u32,
            low_power as u32, thermal.clamp(0, 3) as u32, name.as_ptr(), display_hz)
    }
}

/// The access token of the bookmarks pod that the app read from its private file at start
/// (`Risk.podTokenInPlainFile`; issue https://github.com/danbri/factoidal-core/issues/1500).
/// Never logged. Answers the code of `bpk_view_set_pod_token`.
#[unsafe(no_mangle)]
pub extern "system" fn Java_org_factoidal_foafnaut_android_BubblePopNative_setPodToken(
    mut env: JNIEnv, _class: JClass, token: JString) -> jint {
    match text(&mut env, &token) {
        Some(t) => unsafe { bpk_view_set_pod_token(t.as_ptr()) },
        None => -1,
    }
}

/// The platform action that a row of the engine's touch menu asks for, as JSON text
/// (`{"copy":TEXT}`, `{"share":URL}` or `{"podToken":TOKEN,"store":"file"}`), or an empty string.
#[unsafe(no_mangle)]
pub extern "system" fn Java_org_factoidal_foafnaut_android_BubblePopNative_hostAction<'a>(
    env: JNIEnv<'a>, _class: JClass, handle: jlong) -> JString<'a> {
    let out = match host(handle) {
        Some(h) => {
            let reply = unsafe { bpk_view_host_action(h.view) };
            if reply.is_null() { String::new() } else {
                let s = unsafe { std::ffi::CStr::from_ptr(reply) }.to_string_lossy().into_owned();
                unsafe { bpk_view_runtime_free(reply.cast()) };
                s
            }
        }
        None => String::new(),
    };
    env.new_string(out).unwrap_or_default()
}
