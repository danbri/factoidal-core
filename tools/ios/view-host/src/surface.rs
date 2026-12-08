//! The wgpu surface of the view, made from the pointer that the platform host gives to
//! `bpk_view_render` (https://github.com/danbri/factoidal-core/issues/1495, Foafnaut for Android).
//!
//! - iOS (and the Linux test build): a `CAMetalLayer` pointer (`CoreAnimationLayer`).
//! - Android: an `ANativeWindow` pointer, from `ANativeWindow_fromSurface` in the JNI crate
//!   (`tools/android/jni-host`); wgpu uses its Vulkan backend.
//! This is the only place where the two hosts differ in the view host's frame path.

use std::ffi::c_void;

#[cfg(not(target_os = "android"))]
pub(crate) unsafe fn create(
    instance: &wgpu::Instance,
    layer: *mut c_void,
) -> Result<wgpu::Surface<'static>, wgpu::CreateSurfaceError> {
    unsafe { instance.create_surface_unsafe(wgpu::SurfaceTargetUnsafe::CoreAnimationLayer(layer)) }
}

#[cfg(target_os = "android")]
pub(crate) unsafe fn create(
    instance: &wgpu::Instance,
    window: *mut c_void,
) -> Result<wgpu::Surface<'static>, wgpu::CreateSurfaceError> {
    use wgpu::rwh::{AndroidDisplayHandle, AndroidNdkWindowHandle, RawDisplayHandle, RawWindowHandle};
    // `render_frame` refuses a null pointer before this call.
    let window = std::ptr::NonNull::new(window).expect("non-null ANativeWindow");
    unsafe {
        instance.create_surface_unsafe(wgpu::SurfaceTargetUnsafe::RawHandle {
            raw_display_handle: Some(RawDisplayHandle::Android(AndroidDisplayHandle::new())),
            raw_window_handle: RawWindowHandle::AndroidNdk(AndroidNdkWindowHandle::new(window)),
        })
    }
}

