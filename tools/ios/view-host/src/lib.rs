use std::ffi::{c_char, c_void};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::ptr::NonNull;
use std::time::Instant;

use frame_packet::{decode_packet, scene_from_frame};

#[path = "../../../../labs/demos/foafnaut/native-desktop/src/gpu.rs"]
mod gpu;

#[path = "../../../../labs/demos/foafnaut/native-desktop/src/frame_packet.rs"]
mod frame_packet;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

mod engine {
use std::ffi::{CStr, c_char, c_void};
use std::ptr::NonNull;
use serde_json::Value;
use super::Result;

pub struct DeviceLimits {
    pub uniform_bytes: u32,
    pub texture_dimension: u32,
    pub storage_bytes: u32,
    pub buffer_bytes: u32,
}

pub struct Engine;

impl Engine {
    pub fn render_plan(
        &self,
        mode: &CStr,
        format: &CStr,
        size: [u32; 2],
        floats: u32,
        limits: &DeviceLimits,
    ) -> Result<Value> {
        unsafe extern "C" {
            fn web_render_plan(
                mode: *const c_char,
                format: *const c_char,
                width: u32,
                height: u32,
                floats: u32,
                uniform_bytes: u32,
                texture_dimension: u32,
                storage_bytes: u32,
                buffer_bytes: u32,
            ) -> *mut c_char;
            fn web_render_free(pointer: *mut c_void);
        }

        let answer = NonNull::new(unsafe {
            web_render_plan(
                mode.as_ptr(), format.as_ptr(), size[0], size[1], floats,
                limits.uniform_bytes, limits.texture_dimension,
                limits.storage_bytes, limits.buffer_bytes,
            )
        }).ok_or("Lean returned no WebGPU render plan")?;
        let decoded = unsafe { serde_json::from_slice(CStr::from_ptr(answer.as_ptr()).to_bytes()) };
        unsafe { web_render_free(answer.as_ptr().cast()) };
        let value: Value = decoded?;
        if let Some(message) = value["error"].as_str() {
            return Err(message.to_owned().into());
        }
        Ok(value)
    }
}
}

struct ViewHost {
    session: *mut c_void,
    first_presentation: Option<Instant>,
    gpu: Option<gpu::Gpu<'static>>,
    last_error: Option<String>,
}

unsafe extern "C" {
    fn web_session_new() -> *mut c_void;
    fn web_session_free(session: *mut c_void);
    fn web_session_call(
        session: *mut c_void,
        html: *const c_char,
        request: *const c_char,
        width: u32,
        height: u32,
    ) -> *mut c_char;
    fn web_session_call_bin(
        session: *mut c_void,
        html: *const c_char,
        request: *const c_char,
        width: u32,
        height: u32,
        length: *mut u32,
    ) -> *mut u8;
    fn web_render_free(pointer: *mut c_void);
}

#[unsafe(no_mangle)]
extern "C" fn bpk_view_create() -> *mut ViewHost {
    let session = unsafe { web_session_new() };
    if session.is_null() {
        return std::ptr::null_mut();
    }
    Box::into_raw(Box::new(ViewHost {
        session,
        first_presentation: None,
        gpu: None,
        last_error: None,
    }))
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_presented(view: &mut ViewHost) {
    view.first_presentation.get_or_insert_with(Instant::now);
}

#[unsafe(no_mangle)]
extern "C" fn bpk_view_elapsed(view: &ViewHost) -> u64 {
    let elapsed = view.first_presentation.map_or(0, |start| start.elapsed().as_millis());
    u64::try_from(elapsed).unwrap_or(u64::MAX)
}

unsafe fn render_frame(
    view: &mut ViewHost,
    layer: *mut c_void,
    html: *const c_char,
    request: *const c_char,
    width: u32,
    height: u32,
    animating: *mut u8,
) -> Result<bool> {
    if layer.is_null() || html.is_null() || request.is_null() || width == 0 || height == 0 {
        return Err("invalid iOS frame arguments".into());
    }
    if view.gpu.is_none() {
        let instance = wgpu::Instance::new(wgpu::InstanceDescriptor::new_without_display_handle());
        let surface = unsafe {
            instance.create_surface_unsafe(wgpu::SurfaceTargetUnsafe::CoreAnimationLayer(layer))?
        };
        view.gpu = Some(gpu::Gpu::from_surface(instance, surface)?);
    }

    let mut length = 0u32;
    let pointer = unsafe { web_session_call_bin(view.session, html, request, width, height, &mut length) };
    let packet = NonNull::new(pointer).ok_or("Lean returned no frame packet")?;
    let packet_pointer = packet.as_ptr();
    let packet = unsafe { std::slice::from_raw_parts(packet_pointer, length as usize) };
    let result = (|| {
        let (header, sections) = decode_packet(packet)?;
        if let Some(out) = unsafe { animating.as_mut() } {
            *out = u8::from(header["nativeAnimation"].as_bool().unwrap_or(false));
        }
        let scene = scene_from_frame(&header, &sections)?;
        let engine = engine::Engine;
        view.gpu.as_mut().ok_or("iOS GPU was not created")?.present(&engine, scene)
    })();
    unsafe { web_render_free(packet_pointer.cast()) };
    result
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_render(
    view: &mut ViewHost,
    layer: *mut c_void,
    html: *const c_char,
    request: *const c_char,
    width: u32,
    height: u32,
    animating: *mut u8,
) -> i32 {
    match catch_unwind(AssertUnwindSafe(|| unsafe {
        render_frame(view, layer, html, request, width, height, animating)
    })) {
        Ok(Ok(true)) => { view.last_error = None; 1 },
        Ok(Ok(false)) => { view.last_error = None; 0 },
        Ok(Err(error)) => {
            let message = error.to_string();
            if view.last_error.as_deref() != Some(&message) {
                eprintln!("BubblePopView frame failed: {message}");
                view.last_error = Some(message);
            }
            -1
        },
        Err(_) => {
            if view.last_error.as_deref() != Some("BubblePopView frame panicked") {
                eprintln!("BubblePopView frame panicked");
                view.last_error = Some("BubblePopView frame panicked".to_owned());
            }
            -1
        },
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_query(
    view: &ViewHost,
    html: *const c_char,
    request: *const c_char,
    width: u32,
    height: u32,
) -> *mut c_char {
    unsafe { web_session_call(view.session, html, request, width, height) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_destroy(view: *mut ViewHost) {
    if !view.is_null() {
        let mut view = unsafe { Box::from_raw(view) };
        drop(view.gpu.take());
        unsafe { web_session_free(view.session) };
    }
}
