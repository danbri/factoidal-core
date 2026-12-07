//! JNI entry points of Foafnaut for Android (https://github.com/danbri/factoidal-core/issues/1495).
//!
//! This file passes facts and moves bytes only. Every browser decision is in Lean, reached
//! through the shared view host (`tools/ios/view-host`, the crate of the iPhone app), whose C
//! functions (`bpk_view_*`) this file calls with the same arguments as `tools/ios/BubblePopView.m`.
//! The Java side is `tools/android/app/java/org/factoidal/foafnaut/android/BubblePopNative.java`.

use std::ffi::{CString, c_char, c_void};

use jni::JNIEnv;
use jni::objects::{JClass, JObject, JString};
use jni::sys::{jdouble, jint, jlong};

// Link the view host (its `bpk_view_*` symbols are `#[no_mangle]`).
extern crate bubblepop_ios_view_host;

unsafe extern "C" {
    fn bpk_view_create() -> *mut c_void;
    fn bpk_view_destroy(view: *mut c_void);
    fn bpk_view_set_font_dir(view: *mut c_void, path: *const c_char) -> i32;
    fn bpk_view_set_profile_dir(view: *mut c_void, path: *const c_char) -> i32;
    fn bpk_view_set_layers(view: *mut c_void, on: u32) -> i32;
    fn bpk_view_invalidate_surface(view: *mut c_void);
    fn bpk_view_presented(view: *mut c_void);
    fn bpk_view_timing(view: *const c_void, out: *mut f64, count: u32) -> u32;
    fn bpk_view_set_bundled_name(view: *mut c_void, name: *const c_char) -> i32;
    fn bpk_view_document_start(view: *mut c_void, html: *const c_char, url: *const c_char,
        width: u32, height: u32, zoom: u32, instructions_per_ms: u32, permit_audio: u8) -> *mut c_char;
    fn bpk_view_runtime_free(reply: *mut c_void);
    fn bpk_view_render(view: *mut c_void, layer: *mut c_void, html: *const c_char,
        request: *const c_char, width: u32, height: u32, device_scale: f64,
        animating: *mut u8) -> i32;
}

#[link(name = "android")]
unsafe extern "C" {
    fn ANativeWindow_fromSurface(env: *mut c_void, surface: *mut c_void) -> *mut c_void;
    fn ANativeWindow_release(window: *mut c_void);
}

fn text(env: &mut JNIEnv, s: &JString) -> Option<CString> {
    let s: String = env.get_string(s).ok()?.into();
    CString::new(s).ok()
}

/// A view host, or 0 when the engine session could not start.
#[unsafe(no_mangle)]
pub extern "system" fn Java_org_factoidal_foafnaut_android_BubblePopNative_create(
    _env: JNIEnv, _class: JClass) -> jlong {
    unsafe { bpk_view_create() as jlong }
}

#[unsafe(no_mangle)]
pub extern "system" fn Java_org_factoidal_foafnaut_android_BubblePopNative_destroy(
    _env: JNIEnv, _class: JClass, view: jlong) {
    if view != 0 { unsafe { bpk_view_destroy(view as *mut c_void) } }
}

/// The directory of the bundled fonts (the APK assets copied to the app's files directory).
#[unsafe(no_mangle)]
pub extern "system" fn Java_org_factoidal_foafnaut_android_BubblePopNative_setFontDir(
    mut env: JNIEnv, _class: JClass, view: jlong, path: JString) -> jint {
    match text(&mut env, &path) {
        Some(p) if view != 0 => unsafe { bpk_view_set_font_dir(view as *mut c_void, p.as_ptr()) },
        _ => -1,
    }
}

#[unsafe(no_mangle)]
pub extern "system" fn Java_org_factoidal_foafnaut_android_BubblePopNative_setProfileDir(
    mut env: JNIEnv, _class: JClass, view: jlong, path: JString) -> jint {
    match text(&mut env, &path) {
        Some(p) if view != 0 => unsafe { bpk_view_set_profile_dir(view as *mut c_void, p.as_ptr()) },
        _ => -1,
    }
}

#[unsafe(no_mangle)]
pub extern "system" fn Java_org_factoidal_foafnaut_android_BubblePopNative_setLayers(
    _env: JNIEnv, _class: JClass, view: jlong, on: jint) -> jint {
    if view == 0 { return -1 }
    unsafe { bpk_view_set_layers(view as *mut c_void, on as u32) }
}

/// The surface changed or was destroyed: the next render makes a new wgpu surface.
#[unsafe(no_mangle)]
pub extern "system" fn Java_org_factoidal_foafnaut_android_BubblePopNative_invalidateSurface(
    _env: JNIEnv, _class: JClass, view: jlong) {
    if view != 0 { unsafe { bpk_view_invalidate_surface(view as *mut c_void) } }
}

/// One frame. `request` is the JSON render request, with the fields of the iOS host
/// (`BubblePopView.m`, the request of `bpk_view_render`). Answers the code of
/// `bpk_view_render` (1 presented, 2 same frame, 0 no drawable, negative on an error), plus 16
/// when the engine says that something animates natively.
#[unsafe(no_mangle)]
pub extern "system" fn Java_org_factoidal_foafnaut_android_BubblePopNative_render(
    mut env: JNIEnv, _class: JClass, view: jlong, surface: JObject, html: JString,
    request: JString, width: jint, height: jint, scale: jdouble) -> jint {
    if view == 0 || surface.is_null() || width <= 0 || height <= 0 { return -1 }
    let (Some(html), Some(request)) = (text(&mut env, &html), text(&mut env, &request)) else {
        return -1;
    };
    // The window holds a reference for this call only; the view host's wgpu surface keeps
    // using the same ANativeWindow until invalidateSurface (the Java side calls it in
    // surfaceChanged and surfaceDestroyed).
    let window = unsafe { ANativeWindow_fromSurface(env.get_raw() as *mut c_void, surface.as_raw() as *mut c_void) };
    if window.is_null() { return -1 }
    let mut animating = 0u8;
    let code = unsafe {
        bpk_view_render(view as *mut c_void, window, html.as_ptr(), request.as_ptr(),
            width as u32, height as u32, scale, &mut animating)
    };
    if code == 1 { unsafe { bpk_view_presented(view as *mut c_void) } }
    unsafe { ANativeWindow_release(window) };
    code | if animating != 0 { 16 } else { 0 }
}

/// The timing values of the last frame (`bpk_view_timing`), as a JSON array of numbers, for the
/// frame records that the Java side writes to logcat.
#[unsafe(no_mangle)]
pub extern "system" fn Java_org_factoidal_foafnaut_android_BubblePopNative_timing<'a>(
    env: JNIEnv<'a>, _class: JClass, view: jlong) -> JString<'a> {
    let mut out = [0f64; 32];
    let n = if view == 0 { 0 } else {
        unsafe { bpk_view_timing(view as *const c_void, out.as_mut_ptr(), out.len() as u32) }
    };
    let list: Vec<String> = out[..(n as usize).min(out.len())].iter().map(|v| format!("{v}")).collect();
    env.new_string(format!("[{}]", list.join(","))).unwrap_or_default()
}

/// Declares the first page as bundled under `name` (`bpk_view_set_bundled_name`): its address is
/// then the engine's `foafnaut://app/NAME`.
#[unsafe(no_mangle)]
pub extern "system" fn Java_org_factoidal_foafnaut_android_BubblePopNative_setBundledName(
    mut env: JNIEnv, _class: JClass, view: jlong, name: JString) -> jint {
    match text(&mut env, &name) {
        Some(n) if view != 0 => unsafe { bpk_view_set_bundled_name(view as *mut c_void, n.as_ptr()) },
        _ => -1,
    }
}

/// The document start (`bpk_view_document_start`, as `startDocumentWidth:` of the iOS host).
/// Answers the start turn as JSON text, or an empty string for a document with no script realm.
/// `permitAudio` is 1 only for a bundled page of our own app (CLAUDE.md, 2026-12-03).
#[unsafe(no_mangle)]
pub extern "system" fn Java_org_factoidal_foafnaut_android_BubblePopNative_documentStart<'a>(
    mut env: JNIEnv<'a>, _class: JClass, view: jlong, html: JString, url: JString,
    width: jint, height: jint, zoom: jint, steps_per_ms: jint, permit_audio: jint) -> JString<'a> {
    let (Some(html), Some(url)) = (text(&mut env, &html), text(&mut env, &url)) else {
        return JString::default();
    };
    if view == 0 { return JString::default() }
    let reply = unsafe {
        bpk_view_document_start(view as *mut c_void, html.as_ptr(), url.as_ptr(), width as u32,
            height as u32, zoom as u32, steps_per_ms as u32, permit_audio as u8)
    };
    let out = if reply.is_null() { String::new() } else {
        let s = unsafe { std::ffi::CStr::from_ptr(reply) }.to_string_lossy().into_owned();
        unsafe { bpk_view_runtime_free(reply as *mut c_void) };
        s
    };
    env.new_string(out).unwrap_or_default()
}
