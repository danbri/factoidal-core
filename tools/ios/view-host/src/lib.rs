use std::ffi::{CStr, CString, c_char, c_void};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::time::Instant;
use bubblepop_wd_listener as wd;

use serde_json::{Value, json};

use bubblepop_native_core::{Session, SessionApi};
use bubblepop_native_core::render::{FrameOwner, LayerDeviceState, LayerLimits, LayerRequest, RequestKind};
use bubblepop_native_core::runtime::RuntimeViewport;
use bubblepop_native_renderer::frame::{Frame, Payload};

use bubblepop_native_renderer::{gpu, layers};

mod document_runtime;
use document_runtime::{DocumentRuntime, LinkFrame, PresentedLinks, TouchInput, validate_turn};
mod browser_host;
use browser_host::{Background, BrowserView, Navigated};
mod fonts;
mod cookies;
use bubblepop_native_core::fonts::FontPlan;
// The network of the browser (issue 1473, step 2): the desktop host's HTTP codec binding (HTTP/1.1,
// and HTTP/2 after TLS ALPN, issue 1330),
// socket worker and TLS stream, compiled here as they are. `engine::Library` gives them the
// statically linked `web_http1_*` exports in place of the desktop's dlopen handle.
#[allow(dead_code)]
#[path = "../../../../labs/demos/foafnaut/native-desktop/src/http1.rs"]
mod http1;
#[allow(dead_code)]
#[path = "../../../../labs/demos/foafnaut/native-desktop/src/socket_http1.rs"]
mod socket_http1;
#[allow(dead_code)]
#[path = "../../../../labs/demos/foafnaut/native-desktop/src/tls.rs"]
mod tls;
#[path = "../../../../labs/demos/foafnaut/native-desktop/src/pod_carrier.rs"]
mod pod_carrier;
mod network;
mod offline_page;
mod wire_fact;
mod script_network;
mod subresources;
mod tls_roots;
mod build_id;
mod text_facts;
mod profile;
mod pod;
mod tabs;
mod surface;
mod surface_step;
mod frame_policy;
mod frame_loop;
mod engine_thread;
mod async_loop;
mod async_view;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

mod engine {
use std::ffi::{CStr, c_char, c_void};
use std::ptr::NonNull;
use serde_json::Value;
use super::Result;

pub use bubblepop_native_core::DeviceLimits;

pub struct Engine;

/// The engine exports that the desktop host finds with `dlsym`, here linked statically from the
/// engine archive (`web_http1_shim.c`, `web_render_shim.c`). The signatures are those of
/// `native-desktop/src/http1.rs` and `http1/stream.rs`.
pub(crate) struct Library;

/// The one library of this process.
pub(crate) static LIBRARY: Library = Library;

unsafe extern "C" {
    fn web_http1_start(wire: *const c_char, limit: u32, handle: *mut *mut c_void,
        packet: *mut *mut u8, length: *mut u32) -> *mut c_char;
    fn web_http1_receive(handle: *mut c_void, bytes: *const u8, length: u32, eof: u32,
        packet: *mut *mut u8, out: *mut u32) -> *mut c_char;
    fn web_http1_stream_start(wire: *const c_char, limit: u32, handle: *mut *mut c_void,
        packet: *mut *mut u8, length: *mut u32) -> *mut c_char;
    fn web_http1_stream_step(handle: *mut c_void, bytes: *const u8, length: u32, action: u32,
        packet: *mut *mut u8, out: *mut u32) -> *mut c_char;
    fn web_http1_free(handle: *mut c_void);
    fn web_http2_start(wire: *const c_char, limit: u32, handle: *mut *mut c_void,
        packet: *mut *mut u8, length: *mut u32) -> *mut c_char;
    fn web_http2_receive(handle: *mut c_void, bytes: *const u8, length: u32, eof: u32,
        packet: *mut *mut u8, out: *mut u32) -> *mut c_char;
    fn web_http_codec(alpn: *const c_char) -> u32;
}

impl Library {
    pub(crate) fn symbol(&self, name: &CStr) -> Result<NonNull<c_void>> {
        let address: *mut c_void = match name.to_bytes() {
            b"web_http1_start" => web_http1_start as *mut c_void,
            b"web_http1_receive" => web_http1_receive as *mut c_void,
            b"web_http1_stream_start" => web_http1_stream_start as *mut c_void,
            b"web_http1_stream_step" => web_http1_stream_step as *mut c_void,
            b"web_http1_free" => web_http1_free as *mut c_void,
            b"web_http2_start" => web_http2_start as *mut c_void,
            b"web_http2_receive" => web_http2_receive as *mut c_void,
            b"web_http_codec" => web_http_codec as *mut c_void,
            b"web_render_free" => super::web_render_free as *mut c_void,
            _ => return Err(format!("the iOS engine table has no symbol {name:?}").into()),
        };
        NonNull::new(address).ok_or_else(|| "null engine symbol".into())
    }
}

impl bubblepop_native_renderer::RenderEngine for Engine {
    fn render_plan(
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
        }

        // On the engine thread (`engine_thread`), as every engine call of this host.
        let answer = super::engine_thread::run(|| super::engine_thread::Sent(unsafe {
            web_render_plan(
                mode.as_ptr(), format.as_ptr(), size[0], size[1], floats,
                limits.uniform_bytes, limits.texture_dimension,
                limits.storage_bytes, limits.buffer_bytes,
            )
        })).0;
        // SAFETY: the render-plan export uses the same owned JSON answer ABI.
        unsafe { super::SESSION_API.read_answer(answer) }
    }
}
}

/// The number of values that `bpk_view_timing` can write.
const TIMING_VALUES: usize = 19;

struct ViewHost {
    session: Session<'static>,
    runtime: DocumentRuntime,
    presented_links: PresentedLinks,
    first_presentation: Option<Instant>,
    gpu: Option<gpu::Gpu<'static>>,
    /// The wgpu instance of `gpu` and the platform pointer that its surface was made from. On
    /// Android each new `Surface` (after the app goes to the background and comes back) is a new
    /// `ANativeWindow`: the view host then makes a new wgpu surface on the same instance and keeps
    /// the device, its pipelines and the layer textures (`gpu::Gpu::replace_surface`). Until
    /// 2026-12-07 the first surface was kept for the life of the view, so after a return to the
    /// app the frames went to the old window and the screen stayed black (moto g06, issue 1495).
    /// On iOS the `CAMetalLayer` does not change, so this never replaces the surface there.
    /// The same window with a new size keeps its wgpu surface (`surface_step::SurfaceStep`): until
    /// 2026-12-08 each `surfaceChanged` made a second wgpu surface for the same `ANativeWindow`,
    /// which Vulkan refuses (`ERROR_NATIVE_WINDOW_IN_USE_KHR`), and every frame after the soft
    /// keyboard opened or the phone turned failed (moto g06, Settings).
    gpu_instance: Option<wgpu::Instance>,
    surface_state: surface_step::SurfaceState,
    /// Directory of the GPU pipeline cache (`bpk_view_set_pipeline_cache_dir`; Vulkan only).
    pipeline_cache_dir: Option<std::path::PathBuf>,
    last_error: Option<String>,
    /// The time split of the last `bpk_view_render` call, in the order of `bpk_view_timing`.
    timing: [f64; TIMING_VALUES],
    /// The test-only shader change set by `bpk_view_set_shader_test`; None for the product.
    shader_test: Option<gpu::ShaderTest>,
    /// `desired_maximum_frame_latency` of the surface (`bpk_view_set_frame_latency`).
    frame_latency: u32,
    /// `-BubblePopTrace 1`: the frame loop writes a `native-html-frame` record for each render
    /// call and a `native-html-script` record for each presentation turn (`bpk_view_set_trace`).
    pub(crate) trace: bool,
    /// The texture pool bound in MiB (`bpk_view_set_texture_pool`); 0, no pool.
    texture_pool_mib: u32,
    /// `nextZoomUnit` of the last render reply (the zoom unit the engine gives for the next
    /// frame while the request has `animationZoomUnit`); 0 when the reply had none.
    next_zoom_unit: u32,
    /// `frameClass` of the last render reply as JSON text (the reply has it when the request has
    /// `"stats": true`); empty when the reply had none.
    frame_class: Vec<u8>,
    /// Compositor layers (`bpk_view_set_layers`; on by default in BubblePopView,
    /// `-BubblePopLayers 0` turns them off): the request gets the fields of contract 9.1 of
    /// `docs/designissues/2026-12-03-gpu-compositor-layers.md`. A refused composite frame does
    /// not turn them off (record 8.5): that frame is drawn from a plain render call.
    layers: bool,
    /// The device state of `layerLimits` (`bpk_view_set_device_state`); None until the app
    /// sets it (then the fields are absent: no limit).
    device: Option<DeviceState>,
    /// A memory warning came since the last render request (`memoryWarning`); a render
    /// request takes it.
    memory_warning: bool,
    /// `compositePolicy` of the last composite reply ("full", "reduced"), or the reason of a
    /// policy fallback ("plain: memory-constrained"); empty before the first reply with one.
    composite_policy: String,
    /// Plain render calls made for refused composite frames, and fallbacks after which the
    /// engine forgot all its rasters (memory-constrained, thermal, texture-constrained).
    plain_redraws: u64,
    forgot_all: u64,
    /// Replies with `compositeFallback`, and the count for each reason (contract 9.8).
    fallback_frames: u64,
    fallback_reasons: std::collections::BTreeMap<String, u64>,
    /// Composite frames that the host refused (contract 9.4).
    composite_errors: u64,
    /// The WebDriver endpoint of the test app (`bpk_view_webdriver_start`), when it runs.
    webdriver: Option<WebDriverEndpoint>,
    /// The engine draws the browser chrome (`bpk_view_set_browser`; issue 1473).
    browser_enabled: bool,
    /// The browser starts on the bundled page, not on the new tab page (`bpk_view_set_browser`
    /// with 2: the launch option of the measured phone runs).
    start_bundled: bool,
    /// A built-in page that the browser opens after its first frame (`bpk_view_set_start_page`;
    /// "offline": Particle Rex), for the measured phone runs.
    start_page: Option<String>,
    /// The name of the page that the app bundles (`bpk_view_set_bundled_name`); its address is
    /// the engine's `appPageURL` of it.
    bundled_name: Option<String>,
    /// The shared browser controller, opened at the first document start in browser mode.
    browser: Option<BrowserView>,
    /// The offline page that the app bundles (`bpk_view_set_offline_page`; issue 1473).
    offline_page: Option<std::rc::Rc<offline_page::OfflinePage>>,
    /// The document that a navigation committed, until the app takes it (`bpk_view_document`).
    /// The new tab page with new feed items, kept while the shown page holds the person's input
    /// (a focused field, a typed value): it replaces the page when Lean says that it may
    /// (`scriptSession` `replaceCheck`; issue https://github.com/danbri/factoidal-core/issues/1524).
    feeds_redraw: Option<(String, String)>,
    next_document: Option<(String, String)>,
    /// The engine's cookie jar of the browser (opaque text; in memory only, issue 1473).
    cookie_jar: Option<String>,
    /// The saved persistent cookies (`bpk_view_set_profile_dir`); None until the app sets it.
    cookie_store: Option<cookies::CookieStore>,
    /// The network load of the newest navigation, on its own thread (`bpk_view_poll_navigation`).
    /// A new navigation replaces it; the old load's result is then dropped.
    loading: Option<Background<WebLoad>>,
    /// The bundled font directory (`bpk_view_set_font_dir`); None until the app sets it.
    font_files: Option<fonts::FontFiles>,
    /// The fonts that `bundledFonts` chose for this session and document (desktop `font_plan`).
    font_plan: FontPlan,
    /// A frame came with no font directory, and that was written to standard error.
    font_dir_missing_reported: bool,
    /// The tabs that are not shown, each with its own engine session (issue 1473).
    tabs: tabs::Tabs<KeptTab, browser_host::Destination>,
    /// What a row of the engine's touch menu asks the app to do, until the app takes it
    /// (`bpk_view_host_action`): `{"copy":TEXT}` or `{"share":URL}`.
    host_action: Option<Value>,
    /// A row of the edit menu of the page's focused text control that the frame loop does next
    /// ("paste" or "selectAll"; issue 1518).
    pub(crate) page_text_edit: Option<&'static str>,
    /// The facts of the load in flight that the last frame had (`Background::progress`).
    load_facts: Option<Value>,
}

/// The state of a tab that is not shown: its session, its document runtime and its browser.
struct KeptTab {
    session: Session<'static>,
    runtime: DocumentRuntime,
    browser: BrowserView,
}

/// The device state that the app gives for `layerLimits` (record 8.6 of the layers record).
#[derive(Clone, Copy)]
struct DeviceState {
    /// `os_proc_available_memory()`.
    memory_available: u64,
    low_power: bool,
    /// `NSProcessInfo.thermalState`: 0 nominal, 1 fair, 2 serious, 3 critical.
    thermal: u32,
}

/// The WebDriver endpoint (https://github.com/danbri/factoidal-core/issues/1386): the listener
/// thread and the script session whose `webdriver` action answers its requests. Every decision
/// (secret, Host, Origin, peer, lock after 16 refusals, the commands) is the engine's Lean gate
/// and protocol (`WebDriver.Gate`, `WebDriver.Protocol`); the host only carries bytes.
struct WebDriverEndpoint {
    listener: wd::Listener,
    session: u64,
    /// The start parameters, given again to the engine session that a navigation makes
    /// (`carry_webdriver`).
    address: String,
    port: u16,
    client: Option<String>,
    /// "loopback" or "network".
    mode: &'static str,
    /// Requests answered from the engine, refused before the engine (a body that is not
    /// UTF-8), and answers with `navigate` (a WebDriver Navigate To; not followed by this host
    /// yet). A navigation by the person is followed (`carry_webdriver`).
    served: u64,
    refused: u64,
    navigations: u64,
}

/// The frame latency of the iOS view host. With 1 (two drawables) the engine call and the
/// wait for the drawable run in sequence on the main thread, and each frame took two display
/// intervals on the iPhone at scale 3 and at scale 2 (25.8 frames per second, 2026-12-03).
/// With 2: 35.8 frames per second at scale 3, 49.8 at scale 2. Cost: one more frame can wait
/// in the queue, so the picture is up to one display interval later after an input
/// (`gpu::Gpu::set_frame_latency`).
const IOS_FRAME_LATENCY: u32 = 2;

fn ms_since(start: Instant) -> f64 {
    start.elapsed().as_secs_f64() * 1000.0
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
    fn web_session_font_call_bin(
        session: *mut c_void,
        bytes: *const u8,
        length: u32,
        family: *const c_char,
        sha256: *const c_char,
        fallback: u32,
    ) -> *mut c_char;
}

/// `web_session_call` on the calling thread's engine thread (`engine_thread`): layout recurses
/// over the document tree and needs more stack than the iOS main thread has.
unsafe extern "C" fn session_call_large_stack(session: *mut c_void, html: *const c_char,
    request: *const c_char, width: u32, height: u32) -> *mut c_char {
    use engine_thread::Sent;
    let (s, h, r) = (Sent(session), Sent(html), Sent(request));
    engine_thread::run(move || {
        let (s, h, r) = (s, h, r);
        // SAFETY: the caller's pointers; the caller waits for this call.
        Sent(unsafe { web_session_call(s.0, h.0, r.0, width, height) })
    }).0
}

/// `web_session_call_bin` on the engine thread (`session_call_large_stack`).
unsafe extern "C" fn session_call_bin_large_stack(session: *mut c_void, html: *const c_char,
    request: *const c_char, width: u32, height: u32, length: *mut u32) -> *mut u8 {
    use engine_thread::Sent;
    let (s, h, r, l) = (Sent(session), Sent(html), Sent(request), Sent(length));
    engine_thread::run(move || {
        let (s, h, r, l) = (s, h, r, l);
        // SAFETY: the caller's pointers; the caller waits for this call.
        Sent(unsafe { web_session_call_bin(s.0, h.0, r.0, width, height, l.0) })
    }).0
}

// SAFETY: these are the statically linked exports of one BubblePopKit build.
// BubblePopView initialises the engine runtime before creating its host.
static SESSION_API: SessionApi = unsafe {
    SessionApi::new(web_session_new, web_session_free, session_call_large_stack,
        session_call_bin_large_stack, web_render_free)
};

#[unsafe(no_mangle)]
extern "C" fn bpk_view_create() -> *mut ViewHost {
    let Ok(session) = SESSION_API.session() else {
        return std::ptr::null_mut();
    };
    Box::into_raw(Box::new(ViewHost {
        session,
        runtime: DocumentRuntime::default(),
        presented_links: PresentedLinks::default(),
        first_presentation: None,
        gpu: None,
        gpu_instance: None,
        surface_state: surface_step::SurfaceState::default(),
        pipeline_cache_dir: None,
        last_error: None,
        timing: [0.0; TIMING_VALUES],
        shader_test: None,
        frame_latency: IOS_FRAME_LATENCY,
        trace: false,
        texture_pool_mib: 0,
        next_zoom_unit: 0,
        frame_class: Vec::new(),
        layers: false,
        device: None,
        memory_warning: false,
        composite_policy: String::new(),
        plain_redraws: 0,
        forgot_all: 0,
        fallback_frames: 0,
        fallback_reasons: std::collections::BTreeMap::new(),
        composite_errors: 0,
        webdriver: None,
        browser_enabled: false,
        start_bundled: false,
        start_page: None,
        bundled_name: None,
        browser: None,
        offline_page: None,
        next_document: None,
        feeds_redraw: None,
        cookie_jar: None,
        cookie_store: None,
        loading: None,
        font_files: None,
        font_plan: FontPlan::default(),
        font_dir_missing_reported: false,
        tabs: tabs::Tabs::new(""),
        host_action: None,
        page_text_edit: None,
        load_facts: None,
    }))
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_presented(view: &mut ViewHost) {
    view.first_presentation.get_or_insert_with(Instant::now);
}

/// Additive lifecycle ABI: the main-runloop UIKit adapter reports exposure or
/// foregrounding without changing existing render/query signatures or clocks.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_invalidate_surface(view: &mut ViewHost) {
    if let Some(gpu) = view.gpu.as_mut() { gpu.invalidate_surface(); }
}

/// Keeps the GPU pipelines that the driver compiles in `path` (a directory that the app owns)
/// between runs. Only the Vulkan backend has such a cache (Android); elsewhere nothing is
/// written. Call before the first frame. Returns 0, or -1 when `path` is null or not UTF-8.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_set_pipeline_cache_dir(view: &mut ViewHost, path: *const c_char) -> i32 {
    if path.is_null() {
        return -1;
    }
    let Ok(text) = unsafe { std::ffi::CStr::from_ptr(path) }.to_str() else { return -1 };
    let dir = std::path::PathBuf::from(text);
    let _ = std::fs::create_dir_all(&dir);
    view.pipeline_cache_dir = Some(dir);
    0
}

/// A platform surface event (Android `surfaceChanged` or `surfaceDestroyed`). The next frame
/// draws in full and compares its window pointer with the one of the wgpu surface
/// (`surface_step::SurfaceState::step`): the same window keeps its wgpu surface and is
/// configured for the new size; a new window gets a new wgpu surface on the kept device, with its pipelines and
/// layer textures (`gpu::Gpu::replace_surface`). A create that failed is tried again only after
/// this call.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_surface_gone(view: &mut ViewHost) {
    view.surface_state.surface_event();
    if let Some(gpu) = view.gpu.as_mut() { gpu.invalidate_surface(); }
}

#[unsafe(no_mangle)]
extern "C" fn bpk_view_elapsed(view: &ViewHost) -> u64 {
    let elapsed = view.first_presentation.map_or(0, |start| start.elapsed().as_millis());
    u64::try_from(elapsed).unwrap_or(u64::MAX)
}

/// Shared compositor facts; platform state is reported without choosing policy.
fn layer_facts(view: &ViewHost) -> LayerRequest {
    let device = view.device.map(|device| LayerDeviceState {
        memory_available_bytes: device.memory_available,
        memory_warning: view.memory_warning,
        low_power_mode: device.low_power,
        thermal_state: device.thermal,
    });
    if let Some(gpu) = &view.gpu {
        return gpu.layer_request(view.layers, device);
    }
    LayerRequest {
        enabled: view.layers, have: Vec::new(), shaders: 0, shader_kinds: Vec::new(),
        canvas_images: Vec::new(), canvas_shaders: 0,
        limits: LayerLimits {
            texture_dimension: None,
            layer_bytes: layers::LAYER_BUDGET_BYTES,
            page_bytes: layers::PAGE_BUDGET_BYTES,
            device,
        },
    }
}

/// Use the same request augmentation as other native hosts. Queries carry no
/// one-shot refusal; a plain retry preserves the original browser/time inputs.
fn layer_request(
    view: &ViewHost,
    request: *const c_char,
    kind: RequestKind,
    refused: Option<&[u32]>,
) -> Result<Option<std::ffi::CString>> {
    if !view.layers { return Ok(None); }
    let text = unsafe { std::ffi::CStr::from_ptr(request) };
    let mut value: Value = serde_json::from_slice(text.to_bytes())?;
    layer_facts(view).augment(&mut value, kind, refused)?;
    Ok(Some(std::ffi::CString::new(serde_json::to_vec(&value)?)?))
}

/// Makes a wgpu surface from `layer`. A panic in wgpu (wgpu-hal 29.0.4 panics on
/// `ERROR_NATIVE_WINDOW_IN_USE_KHR`) becomes an error.
unsafe fn create_surface(instance: &wgpu::Instance, layer: *mut c_void) -> Result<wgpu::Surface<'static>> {
    match catch_unwind(AssertUnwindSafe(|| unsafe { surface::create(instance, layer) })) {
        Ok(Ok(surface)) => Ok(surface),
        Ok(Err(error)) => Err(error.into()),
        Err(payload) => {
            let text = payload.downcast_ref::<&str>().map(|s| (*s).to_owned())
                .or_else(|| payload.downcast_ref::<String>().cloned())
                .unwrap_or_else(|| "panic".to_owned());
            Err(format!("wgpu surface create panicked: {text}").into())
        }
    }
}

/// Makes the device (first frame) or the wgpu surface (new window) that `step` asks for. On a
/// failure: one `createFailed` record, and no new attempt until the next surface event.
unsafe fn ensure_surface(view: &mut ViewHost, layer: *mut c_void, width: u32, height: u32) -> Result<bool> {
    let step = view.surface_state.step(view.gpu.is_some(), layer as usize);
    let made = match step {
        surface_step::SurfaceStep::Wait => return Ok(false),
        surface_step::SurfaceStep::Reconfigure => {
            // The frame's size goes to the engine as the viewport of the render request and to
            // `Gpu::configure` from the plan of that request (record of a size change below).
            let before = view.surface_state.frame_size([width, height]);
            if view.surface_state.take_event() || before.is_some() {
                eprintln!("{}", json!({"bubblepopSurface":"reconfigured","width":width,"height":height,
                    "before":before,"kept":"surface, device, pipelines, layers"}));
            }
            return Ok(true);
        }
        surface_step::SurfaceStep::MakeDevice => unsafe { make_gpu(view, layer) },
        surface_step::SurfaceStep::Replace => match view.gpu_instance.as_ref() {
            None => Err("no wgpu instance".into()),
            Some(instance) => unsafe { create_surface(instance, layer) }.map(|surface| {
                if let Some(gpu) = view.gpu.as_mut() { gpu.replace_surface(surface); }
                view.surface_state.made(layer as usize);
                eprintln!("{}", json!({"bubblepopSurface":"replaced","kept":"device, pipelines, layers"}));
            }),
        },
    };
    match made {
        Ok(()) => {
            view.surface_state.take_event();
            view.surface_state.frame_size([width, height]);
            Ok(true)
        }
        Err(error) => {
            if view.surface_state.create_failed() {
                eprintln!("{}", json!({"bubblepopSurface":"createFailed","step":format!("{step:?}"),
                    "width":width,"height":height,"error":error.to_string()}));
            }
            Ok(false)
        }
    }
}

/// Makes the GPU device of `view` for the platform surface `layer`, with its pipeline cache.
unsafe fn make_gpu(view: &mut ViewHost, layer: *mut c_void) -> Result<()> {
    let instance = wgpu::Instance::new(wgpu::InstanceDescriptor::new_without_display_handle());
    let surface = unsafe { create_surface(&instance, layer)? };
    let mut gpu = gpu::Gpu::from_surface(instance.clone(), surface)?;
    gpu.set_texture_pool(u64::from(view.texture_pool_mib) << 20);
    if let Some(dir) = view.pipeline_cache_dir.as_deref() {
        gpu.use_pipeline_cache_dir(dir);
    }
    view.gpu = Some(gpu);
    view.gpu_instance = Some(instance);
    view.surface_state.made(layer as usize);
    Ok(())
}

/// The kernel thread id of the engine thread (`engine_thread.rs`), 0 before the first engine
/// call: the Android host adds it to its performance hint session, so that the thread that does
/// the work gets the clocks that the frame loop asks for (issue 1495).
#[unsafe(no_mangle)]
pub extern "C" fn bpk_view_engine_tid() -> i32 {
    engine_thread::engine_tid()
}

/// Before the first frame: makes the GPU device for the surface `layer` and starts the compile
/// of the frame path's pipeline on another thread (the layer raster shader with layers on, else
/// the plain scene shader), with the texts of the engine's `gpuShaders` answer. The host calls
/// it before the document start, so the driver compiles while the page's scripts start (issue
/// 1495: the moto g06 compiled the layer raster pipeline for 23.8 s after a document start of
/// about 4 s). The pipelines are kept for the frames they cover; with a pipeline cache (Vulkan)
/// the driver also keeps their binaries for the next start. Returns 1 when a compile started, 0
/// when not (a GPU already made, an engine without `gpuShaders`), -1 on an error.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_prepare_gpu(view: &mut ViewHost, layer: *mut c_void, width: u32, height: u32) -> i32 {
    if layer.is_null() || view.gpu.is_some() {
        return 0;
    }
    let outcome = catch_unwind(AssertUnwindSafe(|| -> Result<i32> {
        let start = Instant::now();
        if !unsafe { ensure_surface(view, layer, width, height)? } {
            return Ok(-1);
        }
        let device_ms = ms_since(start);
        let answer = view.session.call("", &json!({"op":"gpuShaders"}), [width.max(1), height.max(1)]);
        // The texts of the base kinds first (about 0.05 s on lavapipe), then those of all kinds;
        // the first frame takes whichever pipeline is done and covers its page, and compiles its
        // own small text when none is (issue 1495, record section 15).
        let texts = match &answer {
            Ok(value) => gpu::WarmTexts::from_answer(value, view.layers),
            Err(_) => gpu::WarmTexts::default(),
        };
        let started = view.gpu.as_mut().is_some_and(|gpu| gpu.warm_pipelines(texts));
        eprintln!("{}", json!({"gpuWarm":{"started":started,"deviceMs":(device_ms * 10.0).round() / 10.0,
            "layers":view.layers,"shaders":answer.as_ref().err().map(|e| e.to_string())}}));
        Ok(i32::from(started))
    }));
    match outcome {
        Ok(Ok(code)) => code,
        Ok(Err(error)) => {
            eprintln!("{}", json!({"gpuWarm":{"error":error.to_string()}}));
            -1
        }
        Err(_) => -1,
    }
}

/// The return codes of `bpk_view_render` and `bpk_view_redraw`.
const FRAME_PRESENTED: i32 = 1;
const FRAME_NO_DRAWABLE: i32 = 0;
/// `compositeSame`: no submit, the shown image stays (contract 9.10).
const FRAME_SAME: i32 = 2;

unsafe fn render_frame(
    view: &mut ViewHost,
    layer: *mut c_void,
    html: *const c_char,
    request: *const c_char,
    width: u32,
    height: u32,
    device_scale: f64,
    animating: *mut u8,
) -> Result<i32> {
    view.timing = [0.0; TIMING_VALUES];
    if layer.is_null() || width == 0 || height == 0 || !device_scale.is_finite() || device_scale <= 0.0 {
        return Err("invalid iOS frame arguments".into());
    }
    // Before any engine work: with no usable surface (a create failed after the last surface
    // event) the frame is "no drawable" at the cost of one comparison, not one failed create and
    // one engine call for each tick.
    if !unsafe { ensure_surface(view, layer, width, height)? } {
        return Ok(FRAME_NO_DRAWABLE);
    }
    let html = unsafe { required_text(html)? };
    let raw_request = unsafe { required_text(request)? };
    let mut request = view.runtime.frame_request(serde_json::from_slice(raw_request.to_bytes())?, &view.presented_links)?;
    if let Some(browser) = view.browser.as_mut() {
        browser.frame_fields(&mut view.session, &mut request, device_scale)?;
    }
    prepare_fonts(view, html, &request, [width, height]);
    if let Some(gpu) = view.gpu.as_mut() {
        gpu.bind_frame_owner(FrameOwner::new(view.session.id(), 0));
    }
    let refused = view.gpu.as_mut().and_then(gpu::Gpu::take_composite_refused);
    let facts = layer_facts(view);
    facts.augment(&mut request, RequestKind::Render, refused.as_deref())?;
    view.memory_warning = false;
    let sent = CString::new(serde_json::to_vec(&request)?)?;
    match call_and_draw(view, html, &sent, [width, height], device_scale, unsafe { animating.as_mut() })? {
        Drawn::Code(code) => Ok(code),
        Drawn::Refused(error) => {
            // Record 8.5: the composite reply is dropped (nothing was presented), the same
            // frame is drawn from a plain render call, and the next render request sends
            // compositeRefused once (the compositor keeps it). Layers stay on.
            view.composite_errors += 1;
            view.plain_redraws += 1;
            let first_engine_ms = view.timing[0];
            let mut plain = view.runtime.frame_request(serde_json::from_slice(raw_request.to_bytes())?, &view.presented_links)?;
            if let Some(browser) = view.browser.as_mut() {
                browser.frame_fields(&mut view.session, &mut plain, device_scale)?;
            }
            facts.augment(&mut plain, RequestKind::Plain, None)?;
            let sent = CString::new(serde_json::to_vec(&plain)?)?;
            let result = match call_and_draw(view, html, &sent, [width, height], device_scale, unsafe { animating.as_mut() })? {
                Drawn::Code(code) => Ok(code),
                Drawn::Refused(again) => Err(format!("plain render call gave a composite reply: {again}").into()),
            };
            // The engine time of the frame is both calls.
            view.timing[0] += first_engine_ms;
            if view.last_error.as_deref() != Some(error.as_str()) {
                eprintln!("BubblePopView composite frame refused, drawn plain: {error}");
                view.last_error = Some(error);
            }
            result
        }
    }
}

/// Before a frame: the bundled fonts that the engine chooses for this request (`bundledFonts`,
/// asked when the commands, the size, the scale or the presence of the chrome change; desktop
/// `prepare_fonts`). Each chosen file is read from the font directory, its SHA-256 is checked
/// here (the engine does not hash the bytes) and the engine reads it with its font policy.
/// A failure gives one JSON line on standard error and the frame is drawn (with the fonts that
/// loaded, else the engine's built-in font).
fn prepare_fonts(view: &mut ViewHost, html: &CStr, frame: &Value, size: [u32; 2]) {
    let Some(files) = view.font_files.as_ref() else {
        if !view.font_dir_missing_reported {
            view.font_dir_missing_reported = true;
            eprintln!("{}", json!({"bubblepopFonts":"noDirectory",
                "note":"bpk_view_set_font_dir was not called: text uses the engine's built-in font"}));
        }
        return;
    };
    let start = Instant::now();
    let runtime = &view.runtime;
    // The installed faces (CoreText); the engine chooses among them and names each face it
    // wants (https://github.com/danbri/factoidal/issues/1233).
    let system = bubblepop_native_core::system_fonts::installed();
    let outcome = view.font_plan.prepare_with_system(
        &mut view.session,
        || Ok(runtime.inputs(html.to_str()?)),
        frame,
        size,
        system,
        |session, font| {
            let bytes = files.read_checked(font)?;
            load_font(session, &bytes, &font.family, &font.sha256, font.mode)
        },
        |session, face| {
            let bytes = system.ok_or("no system font inventory")?.bytes(&face.id)?;
            load_font(session, &bytes, &face.family, &face.name, face.mode)
        },
    );
    match outcome {
        Ok(None) => {}
        Ok(Some(outcome)) => {
            for failure in &outcome.failures {
                eprintln!("{}", json!({"bubblepopFonts":"loadFailed","path":failure.path,
                    "family":failure.family,"error":failure.error}));
            }
            eprintln!("{}", json!({"bubblepopFonts":"prepared","loaded":outcome.loaded,
                "failed":outcome.failures.len(),"ms":ms_since(start)}));
        }
        Err(error) => eprintln!("{}", json!({"bubblepopFonts":"planFailed",
            "error":error.to_string(),"ms":ms_since(start)})),
    }
}

/// The engine's load of one checked font file (`web_session_font_call_bin`); answers its JSON.
/// `name` is the SHA-256 of a bundled file or the token of a system face.
fn load_font(session: &mut Session<'static>, bytes: &[u8], family: &str, name: &str, mode: u32)
    -> Result<Value> {
    let family = CString::new(family)?;
    let sha256 = CString::new(name)?;
    let length = u32::try_from(bytes.len())?;
    // SAFETY: the shim copies the bytes and both strings during the call; the session is live
    // and exclusively borrowed.
    // On the engine thread (`engine_thread`): the engine parses the font there.
    let handle = engine_thread::Sent(session.handle().as_ptr());
    let answer = engine_thread::run(move || {
        let handle = handle;
        engine_thread::Sent(unsafe {
            web_session_font_call_bin(handle.0, bytes.as_ptr(), length,
                family.as_ptr(), sha256.as_ptr(), mode)
        })
    }).0;
    // SAFETY: the export answers an owned text allocation of this engine (or null).
    unsafe { SESSION_API.read_answer(answer) }
}

/// The result of one engine call and its drawing.
enum Drawn {
    /// A return code of `bpk_view_render`.
    Code(i32),
    /// A composite reply that the host refused (record 8.5), with the reason.
    Refused(String),
}

/// One render call of the engine with `request`, and the drawing of its reply.
fn call_and_draw(
    view: &mut ViewHost,
    html: &CStr,
    request: &CStr,
    size: [u32; 2],
    device_scale: f64,
    animating: Option<&mut u8>,
) -> Result<Drawn> {
    let engine_start = Instant::now();
    let answer = view.session.frame_answer(html, request, size)?;
    view.timing[0] = ms_since(engine_start);
    let packet = answer.as_bytes();
    (|| {
        let decode_start = Instant::now();
        let frame = match Frame::decode(packet) {
            Ok(frame) => frame,
            Err(error) if error.downcast_ref::<layers::FrameRefusal>().is_some() => {
                if let Some(gpu) = view.gpu.as_mut() { gpu.refuse_composite_decode(); }
                return Ok(Drawn::Refused(error.to_string()));
            }
            Err(error) => return Err(error),
        };
        let header = &frame.header;
        let link_frame = LinkFrame {
            token: header["nativeLinkFrame"].as_u64().filter(|token| *token != 0)
                .ok_or("engine frame is missing its link token")?,
            scale: device_scale,
        };
        if let Some(out) = animating {
            *out = u8::from(header["nativeAnimation"].as_bool().unwrap_or(false));
        }
        let scroll = header["scrollPosition"].as_u64();
        let over = header["overscroll"].as_i64();
        view.next_zoom_unit = header["nextZoomUnit"].as_u64()
            .and_then(|unit| u32::try_from(unit).ok()).unwrap_or(0);
        view.frame_class = match &header["frameClass"] {
            serde_json::Value::Null => Vec::new(),
            value => value.to_string().into_bytes(),
        };
        if matches!(&frame.payload, Payload::Composite(_)) {
            if let Some(policy) = header["compositePolicy"].as_str() {
                if view.composite_policy != policy { view.composite_policy = policy.to_owned(); }
            }
        } else if let Some(reasons) = layers::fallback_reasons(header) {
            view.fallback_frames += 1;
            let forget = reasons.iter().find(|r| layers::FORGET_ALL_REASONS.contains(&r.as_str())).cloned();
            for reason in reasons { *view.fallback_reasons.entry(reason).or_insert(0) += 1; }
            if let Some(reason) = forget {
                // The shared dispatcher also drops the engine-released rasters.
                view.forgot_all += 1;
                view.composite_policy = format!("plain: {reason}");
            }
        }
        view.timing[1] = ms_since(decode_start);
        let gpu = view.gpu.as_mut().ok_or("iOS GPU was not created")?;
        gpu.shader_test = view.shader_test;
        gpu.set_frame_latency(view.frame_latency);
        let outcome = gpu.present_frame(&engine::Engine, frame);
        let split = gpu.last_timing;
        set_gpu_timing(&mut view.timing, &split);
        match outcome {
            Ok(frame) => {
                let outcome = frame.outcome;
                let shown = view.presented_links.shown();
                view.presented_links.observe(link_frame, outcome.submitted(), outcome.satisfied());
                if let Some(browser) = view.browser.as_mut() {
                    // The desktop host's order: the scroll position of every frame, the link
                    // frame and size of a frame that is on the screen.
                    browser.frame_done(link_frame.token, scroll, size,
                        outcome.submitted() || (outcome.satisfied() && shown));
                    browser.overscroll_done(over);
                }
                Ok(Drawn::Code(match outcome {
                    gpu::CompositeOutcome::Presented => FRAME_PRESENTED,
                    gpu::CompositeOutcome::Same if shown => FRAME_SAME,
                    gpu::CompositeOutcome::NoDrawable | gpu::CompositeOutcome::Same => FRAME_NO_DRAWABLE,
                }))
            }
            Err(error) if error.downcast_ref::<layers::FrameRefusal>().is_some() =>
                Ok(Drawn::Refused(error.to_string())),
            Err(error) => Err(error),
        }
    })()
}

/// Writes the GPU stages of `split` to `timing[2..]` (all but engine and decode).
fn set_gpu_timing(timing: &mut [f64; TIMING_VALUES], split: &gpu::FrameTiming) {
    // The array type has TIMING_VALUES entries, so a missing or extra value is a
    // compile error, not a short copy.
    let stages: [f64; TIMING_VALUES - 2] = [
        split.plan_ms, split.upload_ms, split.acquire_ms, split.encode_ms,
        split.submit_ms, split.present_ms, split.data_bytes, split.tile_bytes,
        split.gpu_pass_ms, split.gpu_pass_chosen, split.gpu_pass_samples,
        split.gpu_pass_rejects, split.gpu_pass_map_failures,
        split.gpu_pass_reject_zero, split.gpu_pass_reject_max, split.gpu_pass_reject_order,
        split.gpu_pass_order_ms,
    ];
    timing[2..].copy_from_slice(&stages);
}

/// Reports a frame result once per distinct message (`last_error`) and maps it to the
/// return value of `bpk_view_render` and `bpk_view_redraw`.
fn frame_status(view: &mut ViewHost, outcome: std::thread::Result<Result<i32>>) -> i32 {
    match outcome {
        Ok(Ok(code)) => { view.last_error = None; code },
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
unsafe extern "C" fn bpk_view_render(
    view: &mut ViewHost,
    layer: *mut c_void,
    html: *const c_char,
    request: *const c_char,
    width: u32,
    height: u32,
    device_scale: f64,
    animating: *mut u8,
) -> i32 {
    let outcome = catch_unwind(AssertUnwindSafe(|| unsafe {
        render_frame(view, layer, html, request, width, height, device_scale, animating)
    }));
    frame_status(view, outcome)
}

/// Test only (`-BubblePopGpuLoop`): redraws the last successfully shown plain buffers
/// or exact composite ops/held textures (`gpu::Gpu::redraw`). No new scene/raster
/// upload; composite uniforms are supplied again. Returns 1 when a frame was presented,
/// 0 when the surface gave no drawable (outdated, occluded, timeout), -1 on an error (no
/// scene drawn yet included). `bpk_view_timing` then gives engine 0, decode 0, upload 0 and
/// the measured plan (error scope only), acquire, encode, submit and present times.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_redraw(view: &mut ViewHost) -> i32 {
    view.timing = [0.0; TIMING_VALUES];
    let outcome = catch_unwind(AssertUnwindSafe(|| -> Result<i32> {
        let gpu = view.gpu.as_mut().ok_or("no scene to redraw")?;
        gpu.shader_test = view.shader_test;
        gpu.set_frame_latency(view.frame_latency);
        let presented = gpu.redraw(&engine::Engine);
        let split = gpu.last_timing;
        set_gpu_timing(&mut view.timing, &split);
        presented.map(|shown| if shown { FRAME_PRESENTED } else { FRAME_NO_DRAWABLE })
    }));
    frame_status(view, outcome)
}

/// Writes the time split of the last bpk_view_render or bpk_view_redraw call, in milliseconds,
/// in this order:
/// engine, decode, plan, upload, acquire, encode, submit, present, dataBytes, tileBytes, gpuPass,
/// gpuPassChosen, gpuPassSamples, gpuPassRejects, gpuPassMapFailures, gpuPassRejectZero,
/// gpuPassRejectMax, gpuPassRejectOrder, gpuPassOrderMs.
/// dataBytes and tileBytes are byte counts, not milliseconds. A stage that the call did not reach
/// is 0. gpuPassOrderMs is begin minus end (ms) of the last sample rejected for end before begin,
/// or 0 (`gpu::order_ms`). gpuPass is the GPU time of the render pass of the last valid sample, or -1
/// (`gpu::FrameTiming::gpu_pass_ms`). gpuPassChosen to gpuPassRejectOrder are counts since start
/// (`gpu::PassTimerCounts`); gpuPassRejects is the sum of
/// gpuPassRejectZero, gpuPassRejectMax and gpuPassRejectOrder.
/// The stages are defined on `gpu::FrameTiming`; engine is `web_session_call_bin`, decode is
/// the shared `Frame::decode`. Returns the number of values written: the smaller of
/// `count` and the number of values this library has, or 0 when `out` is null.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_timing(view: &ViewHost, out: *mut f64, count: u32) -> u32 {
    if out.is_null() {
        return 0;
    }
    let written = (count as usize).min(TIMING_VALUES);
    // SAFETY: the caller gives `count` writable f64 values at `out`; `written <= count`.
    unsafe { std::ptr::copy_nonoverlapping(view.timing.as_ptr(), out, written) };
    written as u32
}

/// Test only: sets the shader change `name` (`gpu::ShaderTest`: flat, tile-only, arrays-only,
/// depth8, one-sample) for the frames that follow. Returns 1 when the name is known, 0 when it
/// is not known or not UTF-8 (no change is set), and -1 when `name` is null. Call it before the
/// first frame: the shader is changed when the pipeline is made.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_set_shader_test(view: &mut ViewHost, name: *const c_char) -> i32 {
    if name.is_null() {
        return -1;
    }
    let name = unsafe { std::ffi::CStr::from_ptr(name) };
    view.shader_test = name.to_str().ok().and_then(gpu::ShaderTest::from_name);
    i32::from(view.shader_test.is_some())
}

/// Test only: the result of the shader change on the last shader made. Returns 1 when the change
/// was applied, 0 when the text was not found (the normal shader runs), and -1 when no change is
/// set or no shader is made yet. Writes the note (applied) or the reason (not applied) as a
/// NUL-terminated string of at most `capacity` bytes to `text`, when `text` is not null and
/// `capacity` is not 0.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_shader_test(view: &ViewHost, text: *mut c_char, capacity: u32) -> i32 {
    let Some((applied, note)) = view.gpu.as_ref().and_then(|gpu| gpu.shader_test_result) else {
        return -1;
    };
    if !text.is_null() && capacity > 0 {
        let length = note.len().min(capacity as usize - 1);
        // SAFETY: the caller gives `capacity` writable bytes at `text`; `length + 1 <= capacity`.
        unsafe {
            std::ptr::copy_nonoverlapping(note.as_ptr().cast::<c_char>(), text, length);
            *text.add(length) = 0;
        }
    }
    i32::from(applied)
}

/// Turns the frame trace of the frame loop on (1) or off (0): the records that
/// `labs/demos/foafnaut/tools/trace_to_perfetto.py` reads (issue 1553: the async host wrote none).
/// Call before `bpk_async_create` or `bpk_loop_create`.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_set_trace(view: &mut ViewHost, on: u32) {
    view.trace = on != 0;
    // The device log shows where the trace flag stops (issue 1553: no frame records on the phone).
    eprintln!("{}", json!({"bubblepopTraceHost":{"on":view.trace}}));
}

/// A built-in page that the browser opens after its first presented frame, for measured runs
/// (`tools/ios/phone.sh run --start offline`): "offline" (Particle Rex, `foafnaut://offline`).
/// Answers 1 when the name is known, else 0 (nothing changes).
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_set_start_page(view: &mut ViewHost, name: *const c_char) -> i32 {
    let Ok(name) = (unsafe { required_text(name) }).map(|n| n.to_string_lossy().into_owned()) else { return 0 };
    if name != "offline" {
        return 0;
    }
    view.start_page = Some(name);
    1
}

/// The navigation of `bpk_view_set_start_page`, once: the input bits of the navigation
/// (`INPUT_NAVIGATED` when the page was opened), 0 when there is none or no browser.
pub(crate) fn take_start_navigation(view: &mut ViewHost) -> u32 {
    if view.browser.is_none() {
        return 0;
    }
    let Some(page) = view.start_page.take() else { return 0 };
    let destination = browser_host::Destination {
        url: offline_page::OFFLINE_URL.to_owned(),
        page: Some(page),
        profile_edit: None,
        history: None,
        initiator: String::new(),
        post: None,
        local_file: None,
        prepared_page: None,
    };
    match go(view, destination) {
        Ok(bits) => {
            eprintln!("{}", json!({"bubblepopStartPage":"offline","bits":bits}));
            bits
        }
        Err(error) => {
            eprintln!("{}", json!({"bubblepopStartPage":"offline","error":error.to_string()}));
            0
        }
    }
}

/// Sets `desired_maximum_frame_latency` of the surface for the frames that follow: 1, 2 or 3
/// (the default of the iOS view host is 2, `IOS_FRAME_LATENCY`). The next frame configures the
/// surface again. Returns 1 when `latency` is 1, 2 or 3, and 0 for another value (no change).
/// Cost of a value above 1: one more frame can wait in the queue, so the picture is up to one
/// display interval later after an input.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_set_frame_latency(view: &mut ViewHost, latency: u32) -> i32 {
    if !(1..=3).contains(&latency) {
        return 0;
    }
    view.frame_latency = latency;
    if let Some(gpu) = view.gpu.as_mut() {
        gpu.set_frame_latency(latency);
    }
    1
}

/// `nextZoomUnit` of the last `bpk_view_render` reply: the zoom unit (hundredths of a device pixel
/// for each CSS pixel) that the engine gives for the next frame (`Zoom.nextZoomUnit` in
/// `formal/lean4/L4Factoidal/Rendering/Animation/Engine.lean`). 0 when the last reply had none (the
/// request had no `animationZoomUnit`, or the frame failed before its reply was read).
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_next_zoom_unit(view: &ViewHost) -> u32 {
    view.next_zoom_unit
}

/// `frameClass` of the last `bpk_view_render` reply, as JSON text (UTF-8, no terminating 0),
/// copied to `out` when it fits in `capacity` bytes. Answers its length in bytes; 0 when the last
/// reply had no `frameClass`. When the answer is larger than `capacity`, nothing is copied.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_frame_class(view: &ViewHost, out: *mut u8, capacity: usize) -> usize {
    let text = &view.frame_class;
    if !out.is_null() && text.len() <= capacity {
        unsafe { std::ptr::copy_nonoverlapping(text.as_ptr(), out, text.len()) };
    }
    text.len()
}

/// The frame latency that the next frame uses (1, 2 or 3).
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_frame_latency(view: &ViewHost) -> u32 {
    view.frame_latency
}

/// Runs an op other than a render (`nodeAt`, `actions`, `scriptSession`, ...). With layers
/// on, the request gets the same layer fields as a render (`layer_request`). Answers null
/// when the request is null, or is not a JSON object while layers are on.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_query(
    view: &mut ViewHost,
    html: *const c_char,
    request: *const c_char,
    width: u32,
    height: u32,
) -> *mut c_char {
    if html.is_null() || request.is_null() {
        return std::ptr::null_mut();
    }
    let rewritten = match layer_request(view, request, RequestKind::Query, None) {
        Ok(text) => text,
        Err(_) => return std::ptr::null_mut(),
    };
    let sent = rewritten.as_ref().map_or(request, |text| text.as_ptr());
    // SAFETY: pointers were checked above; the caller and rewritten text keep
    // their strings live until the engine returns.
    let (html, sent) = unsafe {
        (std::ffi::CStr::from_ptr(html), std::ffi::CStr::from_ptr(sent))
    };
    view.session.text_answer(html, sent, [width, height])
        .map(|answer| answer.into_raw()).unwrap_or(std::ptr::null_mut())
}

unsafe fn required_text<'a>(text: *const c_char) -> Result<&'a CStr> {
    if text.is_null() {
        return Err("missing iOS request text".into());
    }
    // SAFETY: the caller keeps the NUL-terminated string live for this call.
    Ok(unsafe { CStr::from_ptr(text) })
}

fn runtime_viewport(width: u32, height: u32, zoom: u32) -> RuntimeViewport {
    RuntimeViewport { size: [width, height], zoom_unit: Some(zoom), text_scale_percent: None }
}

/// The viewport of the page's runtime: the view size, less the engine chrome (`shellInfo`) in
/// browser mode. Script starts, turns and touches use it; frames use the whole view.
/// In browser mode it carries the text zoom of the frames (`BrowserView::text_scale`), so that
/// script layout, touches and frames agree.
fn page_viewport(view: &mut ViewHost, width: u32, height: u32, zoom: u32) -> Result<RuntimeViewport> {
    Ok(page_viewport_at(view, width, height, zoom)?.0)
}

/// `page_viewport` and the page viewport's origin in the view, in backing pixels (the engine's
/// `pageViewport`; [0, 0] with no chrome).
fn page_viewport_at(view: &mut ViewHost, width: u32, height: u32, zoom: u32) -> Result<(RuntimeViewport, [u32; 2])> {
    let Some(browser) = view.browser.as_mut() else {
        return Ok((runtime_viewport(width, height, zoom), [0, 0]));
    };
    let page = browser.page_viewport(&mut view.session, [width, height])?;
    let mut viewport = runtime_viewport(page.size[0], page.size[1], zoom);
    viewport.text_scale_percent = Some(browser.text_scale(&mut view.session, zoom)?);
    Ok((viewport, page.origin))
}

/// One step of a one-finger pan or fling on the page (browser mode): `dy` UIKit points of
/// content movement, positive when the content moves down with the finger; `zoom` the zoom
/// unit of the frames. The next frame sends it as `wheelMotion` (device pixels), as the
/// desktop trackpad does; the engine decides the scroll position. Answers 1, or 0 when the
/// browser is off.
#[unsafe(no_mangle)]
extern "C" fn bpk_view_scroll_by(view: &mut ViewHost, dy: f64, zoom: u32) -> u32 {
    let Some(browser) = view.browser.as_mut() else { return 0 };
    if !dy.is_finite() {
        return 0;
    }
    let motion = (dy * f64::from(zoom.max(1)) / 100.0).round().clamp(-1.0e6, 1.0e6) as i32;
    browser.scroll_by(motion);
    1
}

/// A phase of the scroll gesture (browser mode): 1 a finger moves the page, 2 a fling moves it
/// (a pull past an edge follows the motion: the rubber band), 3 the end (a pull returns to the
/// edge). Answers 1, or 0 when the browser is off.
#[unsafe(no_mangle)]
extern "C" fn bpk_view_scroll_phase(view: &mut ViewHost, phase: u32) -> u32 {
    let Some(browser) = view.browser.as_mut() else { return 0 };
    browser.scroll_phase(phase);
    1
}

/// The release of a pan (browser mode): `velocity` the recognizer's speed in UIKit points per
/// ms (positive when the content moves down), `now` the target time of the last display tick
/// in seconds (`CADisplayLink.targetTimestamp`). The engine decides whether a fling starts
/// (`WebHistory.flingStart`). Answers 1 while a fling runs, 0 when not (the gesture ended),
/// 0 when the browser is off.
#[unsafe(no_mangle)]
extern "C" fn bpk_view_fling_start(view: &mut ViewHost, velocity: f64, now: f64) -> u32 {
    let run = || -> Result<bool> {
        let Some(browser) = view.browser.as_mut() else { return Ok(false) };
        browser.fling_start(&mut view.session, velocity, seconds_to_us(now))
    };
    match catch_unwind(AssertUnwindSafe(run)) {
        Ok(Ok(running)) => u32::from(running),
        Ok(Err(error)) => {
            eprintln!("{}", json!({"bubblepopFling":"failed","error":error.to_string()}));
            0
        }
        Err(_) => 0,
    }
}

/// One display tick of a fling: `target` the tick's `targetTimestamp` in seconds, `zoom` the
/// zoom unit of the frames. The engine gives the movement up to that time
/// (`WebHistory.flingStep`); the next frame sends it. Answers bit 1 when the page moved (draw a
/// frame) and bit 2 while the fling goes on; 0 with no fling, on an error, or with the browser
/// off.
#[unsafe(no_mangle)]
extern "C" fn bpk_view_fling_step(view: &mut ViewHost, target: f64, zoom: u32) -> u32 {
    let run = || -> Result<u32> {
        let Some(browser) = view.browser.as_mut() else { return Ok(0) };
        browser.fling_step(&mut view.session, seconds_to_us(target), zoom)
    };
    match catch_unwind(AssertUnwindSafe(run)) {
        Ok(Ok(bits)) => bits,
        Ok(Err(error)) => {
            eprintln!("{}", json!({"bubblepopFling":"failed","error":error.to_string()}));
            if let Some(browser) = view.browser.as_mut() { browser.fling_stop(); }
            0
        }
        Err(_) => 0,
    }
}

/// A touch on the page: stops a fling. Answers 1 when a fling was running (the touch goes no
/// further, as on a decelerating UIScrollView), 0 when not.
#[unsafe(no_mangle)]
extern "C" fn bpk_view_fling_stop(view: &mut ViewHost) -> u32 {
    u32::from(view.browser.as_mut().is_some_and(|browser| browser.fling_stop()))
}

/// 1 while a fling runs (the display link ticks).
#[unsafe(no_mangle)]
extern "C" fn bpk_view_flinging(view: &ViewHost) -> u8 {
    u8::from(view.browser.as_ref().is_some_and(|browser| browser.flinging()))
}

/// A display time in seconds (`CFTimeInterval`) as whole µs; 0 for a value that is not a
/// finite time after 0.
fn seconds_to_us(seconds: f64) -> u64 {
    if seconds.is_finite() && seconds > 0.0 { (seconds * 1.0e6).round().min(1.0e18) as u64 } else { 0 }
}

/// 1 while the page is pulled past an edge (the display link runs until the return ends).
#[unsafe(no_mangle)]
extern "C" fn bpk_view_pulled(view: &ViewHost) -> u8 {
    u8::from(view.browser.as_ref().is_some_and(|browser| browser.pulled()))
}

/// The end of a pinch on the page (browser mode): `factor` the pinch scale, `focus_y` the
/// fingers' centre in UIKit points from the top of the view. The engine chooses the new text
/// size (`textSizePinch`, issue 1568). Answers 1 when it changed (draw a frame), 0 when not, -1 on
/// an error.
#[unsafe(no_mangle)]
extern "C" fn bpk_view_pinch(view: &mut ViewHost, factor: f64, focus_y: f64, width: u32, height: u32,
    zoom: u32) -> i32 {
    let run = || -> Result<bool> {
        let page_height = page_viewport(view, width, height, zoom)?.size[1];
        let chrome = f64::from(height.saturating_sub(page_height));
        let Some(browser) = view.browser.as_mut() else { return Ok(false) };
        let focus = if focus_y.is_finite() { focus_y * f64::from(zoom.max(1)) / 100.0 - chrome } else { 0.0 };
        browser.pinch(&mut view.session, factor, focus.round() as i64, zoom)
    };
    let answer = match catch_unwind(AssertUnwindSafe(run)) {
        Ok(Ok(changed)) => i32::from(changed),
        Ok(Err(error)) => {
            eprintln!("{}", json!({"bubblepopPinch":"failed","error":error.to_string()}));
            -1
        }
        Err(_) => -1,
    };
    // For the UI thread of the asynchronous host, which keeps the scaled frame until the new
    // frame is presented, or ends it at once when the size did not change (issue 1568).
    text_facts::pinch_done(answer);
    answer
}

fn runtime_answer<T: serde::Serialize>(operation: impl FnOnce() -> Result<Option<T>>) -> *mut c_char {
    let answer = match catch_unwind(AssertUnwindSafe(operation)) {
        Ok(Ok(None)) => return std::ptr::null_mut(),
        Ok(Ok(Some(value))) => serde_json::to_vec(&value),
        Ok(Err(error)) => serde_json::to_vec(&json!({"error":error.to_string()})),
        Err(_) => serde_json::to_vec(&json!({"error":"BubblePopView runtime call panicked"})),
    };
    answer.ok().and_then(|bytes| CString::new(bytes).ok())
        .map_or(std::ptr::null_mut(), CString::into_raw)
}

/// The loaded document's validated start turn, or null for a document without a realm.
/// Non-null startup, resize and touch answers belong to bpk_view_runtime_free.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_document_start(
    view: &mut ViewHost,
    html: *const c_char,
    url: *const c_char,
    width: u32,
    height: u32,
    zoom: u32,
    instructions_per_ms: u32,
    permit_audio: u8,
) -> *mut c_char {
    runtime_answer(|| {
        let source = unsafe { required_text(html)? }.to_str()?;
        let url = if url.is_null() { "" } else { unsafe { required_text(url)? }.to_str()? };
        // A page that the app declared as bundled, with no URL from the app: the engine gives its
        // address (`appPageURL`, `foafnaut://app/NAME`).
        let declared = match (url.is_empty(), view.bundled_name.clone()) {
            (true, Some(name)) => Some(bundled_page_url(view, &name)?),
            _ => None,
        };
        let url = declared.as_deref().unwrap_or(url);
        let mut first: Option<(String, String)> = None;
        if view.browser_enabled && view.browser.is_none() {
            // The bundled document keeps its URL, which loads it again (history, reload, the link
            // "Foafnaut ident" of the new tab page). The engine chooses the first page
            // (`appStartPage`): the new tab page, or the bundled document when the launch asks.
            let bundled = if url.is_empty() { "about:blank" } else { url };
            let scale = zoom.saturating_add(50) / 100;
            let start = view.session.call("", &json!({"op":"appStartPage","startBundled":view.start_bundled,
                "bundled":view.bundled_name.clone().unwrap_or_default()}), [1, 1])?;
            let mut browser = if start["page"] == "newtab" {
                let browser = BrowserView::open_start(&mut view.session, bundled, source, scale)?;
                first = Some(browser.document());
                browser
            } else {
                BrowserView::open(&mut view.session, bundled, source, scale)?
            };
            eprintln!("{}", json!({"bubblepopStartPage":start["page"],"url":browser.committed()}));
            browser.set_offline_page(view.offline_page.clone());
            view.browser = Some(browser);
        }
        let first_html = first.as_ref().map(|(_, html)| CString::new(html.as_str())).transpose()?;
        let (url, source) = match &first {
            Some((start_url, start_source)) => (start_url.as_str(), start_source.as_str()),
            None => (url, source),
        };
        if let Some(browser) = &view.browser {
            view.runtime.set_scripts(&browser.scripts);
        }
        view.runtime.set_boring_mode(view.browser.as_ref().map(|browser| browser.browser.boring_mode));
        let viewport = page_viewport(view, width, height, zoom)?;
        // A new document: its fonts are chosen again, before its scripts start. A script that
        // draws text into a canvas at start (Particle Rex rasters its emoji sprites once and
        // keeps them) must find the fallback fonts held (issue
        // https://github.com/danbri/factoidal-core/issues/1502): the engine's `bundledFonts`
        // answer names the faces of the page's text and of its inline canvas scripts.
        view.font_plan.forget();
        view.runtime.set_url(url);
        let html_text = match &first_html {
            Some(text) => text.as_c_str(),
            None => unsafe { required_text(html)? },
        };
        let mut frame = view.runtime.frame_request(json!({"zoomUnit": zoom}), &view.presented_links)?;
        if let Some(browser) = view.browser.as_mut() {
            browser.frame_fields(&mut view.session, &mut frame, f64::from(zoom) / 100.0)?;
        }
        prepare_fonts(view, html_text, &frame, [width, height]);
        view.runtime.load(&mut view.session, source, url, permit_audio != 0,
            instructions_per_ms, viewport)
    })
}

/// The engine's address of the page that the app bundles under `name` (`appPageURL`).
fn bundled_page_url(view: &mut ViewHost, name: &str) -> Result<String> {
    let request = json!({"op":"appPageURL","name":name}).to_string();
    let reply = engine_op(view, &request, 1, 1)?;
    if let Some(error) = reply["error"].as_str() {
        return Err(error.to_owned().into());
    }
    Ok(reply["url"].as_str().ok_or("appPageURL gave no url")?.to_owned())
}

/// Declares the page that the app gives with `bpk_view_document_start` as bundled, with the
/// name `name` (1 to 64 characters a-z, 0-9 or -; the engine checks it). When the app then gives
/// no URL, the document's address is the engine's `foafnaut://app/NAME`, not `about:blank`
/// (https://github.com/danbri/factoidal-core/issues/1473). Call it before the first frame.
/// Answers 1 when the name is set, -1 when `name` is null or not UTF-8.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_set_bundled_name(view: &mut ViewHost, name: *const c_char) -> i32 {
    match c_text(name) {
        Some(name) => {
            view.bundled_name = Some(name);
            1
        }
        None => -1,
    }
}

/// Sets the folder of the offline page (the app's `particle-rex` resource folder: `index.html`
/// and `fonts/`). The engine shows that page at `foafnaut://offline`, and in place of a document
/// whose server could not be reached (`navigationFailure`); the address field and the history
/// keep the failed address (https://github.com/danbri/factoidal-core/issues/1473). Answers 1
/// when the folder has an `index.html`, 0 when it does not (nothing is set), -1 when `path` is
/// null or not UTF-8.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_set_offline_page(view: &mut ViewHost, path: *const c_char) -> i32 {
    let Some(path) = c_text(path) else { return -1 };
    match offline_page::OfflinePage::open(std::path::Path::new(&path)) {
        Ok(page) => {
            let page = std::rc::Rc::new(page);
            if let Some(browser) = view.browser.as_mut() {
                browser.set_offline_page(Some(page.clone()));
            }
            view.offline_page = Some(page);
            1
        }
        Err(error) => {
            eprintln!("{}", json!({"bubblepopOffline":"noPage","path":path,"error":error.to_string()}));
            0
        }
    }
}

/// Sets the directory of the bundled fonts (the app's `fonts` resource folder: the pinned OFL
/// set of `third_party/fonts`). Before each frame the engine chooses fonts from it
/// (`bundledFonts`). Answers 1 when `path` is a directory, 0 when it is not (nothing is set),
/// -1 when `path` is null or not UTF-8.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_set_font_dir(view: &mut ViewHost, path: *const c_char) -> i32 {
    if path.is_null() {
        return -1;
    }
    // SAFETY: the caller gives a NUL-terminated string that is live for this call.
    let Ok(path) = unsafe { CStr::from_ptr(path) }.to_str() else { return -1 };
    if !std::path::Path::new(path).is_dir() {
        eprintln!("{}", json!({"bubblepopFonts":"noDirectory","path":path}));
        return 0;
    }
    view.font_files = Some(fonts::FontFiles::new(path));
    view.font_plan.forget();
    1
}

/// Saves the persistent cookies of the view's jar (the engine decides which; issue 1473).
fn save_cookies(view: &mut ViewHost) {
    let (Some(store), Some(jar)) = (view.cookie_store.as_mut(), view.cookie_jar.as_deref()) else {
        return;
    };
    if let Err(error) = store.save(&mut view.session, jar) {
        eprintln!("{}", json!({"bubblepopCookies":"saveFailed","error":error.to_string()}));
    }
}

/// Gives the host the profile directory (`<Application Support>/Foafnaut`; created when it is
/// missing) and loads the saved persistent cookies into the engine's jar. Persistent cookies are
/// saved there after each navigation that changes the jar; session cookies stay in memory.
/// Answers 1 when the directory is in use, -1 when `path` is null, not UTF-8 or not usable.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_set_profile_dir(view: &mut ViewHost, path: *const c_char) -> i32 {
    if path.is_null() {
        return -1;
    }
    // SAFETY: the caller gives a NUL-terminated string that is live for this call.
    let Ok(path) = unsafe { CStr::from_ptr(path) }.to_str() else { return -1 };
    let outcome = catch_unwind(AssertUnwindSafe(|| -> Result<Option<String>> {
        let store = cookies::CookieStore::open(path)?;
        profile::set_directory(std::path::PathBuf::from(path));
        apply_saved_tls_roots(&mut view.session);
        let jar = store.load(&mut view.session)?;
        view.cookie_store = Some(store);
        Ok(jar)
    }));
    match outcome {
        Ok(Ok(jar)) => {
            eprintln!("{}", json!({"bubblepopCookies":"loaded","saved":jar.is_some()}));
            if jar.is_some() {
                view.cookie_jar = jar;
            }
            1
        }
        Ok(Err(error)) => {
            eprintln!("{}", json!({"bubblepopCookies":"unusable","path":path,"error":error.to_string()}));
            -1
        }
        Err(_) => -1,
    }
}

/// The TLS trust anchors saved in Settings (`WebState.Settings.tlsRoots`), unless the launch
/// argument chose them (`bpk_view_set_tls_roots`). Read once, before the first network load.
fn apply_saved_tls_roots(session: &mut Session<'static>) {
    let read = profile::Profile::shared().borrow_mut()
        .transact(session, json!({"action":"desktopSettingsRead"}));
    match read {
        Ok(answer) => {
            let saved = answer["tlsRoots"].as_str().unwrap_or("platform");
            let applied = !tls_roots::explicit() && tls_roots::parse(saved).is_some_and(tls_roots::set);
            eprintln!("{}", json!({"bubblepopTlsRoots":{"saved":saved,"applied":applied,
                "launchArgument":tls_roots::explicit()}}));
        }
        Err(error) => eprintln!("{}", json!({"bubblepopProfile":"unreadable","error":error.to_string()})),
    }
}

/// Check scalar viewport facts before the caller obtains the document's UTF-8 text.
#[unsafe(no_mangle)]
extern "C" fn bpk_view_needs_runtime_resize(view: &mut ViewHost, width: u32, height: u32, zoom: u32) -> u8 {
    match page_viewport(view, width, height, zoom) {
        Ok(viewport) => u8::from(view.runtime.needs_resize(viewport)),
        Err(error) => {
            eprintln!("BubblePopView page viewport: {error}");
            0
        }
    }
}

/// Ask Lean about CSS runtime needs at a new viewport of a loaded, sessionless document.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_resize_start(
    view: &mut ViewHost,
    html: *const c_char,
    width: u32,
    height: u32,
    zoom: u32,
    permit_audio: u8,
) -> *mut c_char {
    runtime_answer(|| {
        let source = || Ok(unsafe { required_text(html)? }.to_str()?);
        let viewport = page_viewport(view, width, height, zoom)?;
        view.runtime.resize(&mut view.session, source, viewport, permit_audio != 0)
    })
}

/// Submit one native touch, or a null input to drain the first-frame queue.
/// The answer carries ready touches in order with their validated turns.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_touch(
    view: &mut ViewHost,
    html: *const c_char,
    event: *const c_char,
    width: u32,
    height: u32,
    zoom: u32,
    permit_audio: u8,
) -> *mut c_char {
    runtime_answer(|| {
        let (viewport, origin) = page_viewport_at(view, width, height, zoom)?;
        // The page's viewport starts where the engine says (`pageViewport`, below the chrome).
        let chrome_points = f64::from(origin[1]) * 100.0 / f64::from(zoom.max(1));
        // The page scroll of the frame on the screen (device pixels of the shell), as CSS pixels.
        let scroll_points = view.browser.as_ref().map_or(0.0, |browser| browser.shown_scroll() as f64)
            * 100.0 / f64::from(zoom.max(1));
        let touch = if event.is_null() { None } else {
            Some(serde_json::from_slice::<TouchInput>(unsafe { required_text(event)? }.to_bytes())?
                .below_chrome(chrome_points).with_scroll(scroll_points))
        };
        let source = || Ok(unsafe { required_text(html)? }.to_str()?);
        let turns = view.runtime.admit(&mut view.session, source, touch, &view.presented_links,
            viewport, permit_audio != 0)?;
        Ok((!turns.is_empty()).then_some(turns))
    })
}

/// Turns the engine-drawn browser chrome on (`on` not 0) or off: address bar, back, forward
/// and reload, as on the desktop host (issue 1473, step 1). Call it before the first document
/// start. With the chrome the browser starts on the new tab page (`appStartPage`); `on` = 2 starts
/// it on the bundled page (the launch option of the measured phone runs, `-BubblePopStartPage
/// bundled` on iOS, intent extra `browser` 2 on Android). Answers 1, or 0 when the browser is
/// already open (no change).
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_set_browser(view: &mut ViewHost, on: u32) -> i32 {
    if view.browser.is_some() {
        return 0;
    }
    view.browser_enabled = on != 0;
    view.start_bundled = on == 2;
    1
}

/// The bits of the answer of `bpk_view_input`.
const INPUT_CONSUMED: u32 = 1;
const INPUT_ADDRESS_FOCUSED: u32 = 2;
const INPUT_NAVIGATED: u32 = 4;
const INPUT_REDRAW: u32 = 8;
const INPUT_NAVIGATION_FAILED: u32 = 16;
const INPUT_ERROR: u32 = 32;
/// A network load runs on its own thread: call `bpk_view_poll_navigation` from the display link.
const INPUT_LOADING: u32 = 64;
/// A row of the engine's touch menu asks the app for a platform action (copy to the
/// pasteboard, the share sheet): take it with `bpk_view_host_action`.
const INPUT_HOST_ACTION: u32 = 256;
/// `bpk_view_poll_pod`: a pod sync or a feed fetch runs on its own thread; poll again later.
const INPUT_BACKGROUND: u32 = 512;

/// One UIKit input for the browser chrome and the page's links, before the page's own touch
/// transport (`bpk_view_touch`). `kind`: 2 touch down, 3 move, 4 up, 14 cancel (`x`, `y` in
/// UIKit points; the host gives the engine device pixels of the presented frame; `flags` of a
/// down or up is the tap count, `UITouch.tapCount`, 0 for 1); 9 one typed
/// code point in `key`; 16 a key down, `key` the USB HID usage (`UIKeyboardHIDUsage`) and
/// `flags` the modifiers. The engine decides what the input does. A built-in page or the bundled
/// document that it starts loads in this call, in a new engine session; take it with
/// `bpk_view_document`. A page from the network loads on a navigation thread with its
/// subresources (`network.rs`): the answer has bit 64, the old page stays on the screen with the
/// chrome's loading state, and `bpk_view_poll_navigation` gives the end.
/// Answers bits: 1 the chrome took the input (do not send it to the page), 2 the address field
/// has the focus (show the keyboard), 4 a new document is ready, 8 draw again, 16 a navigation
/// failed (the chrome shows it), 32 an error (written to standard error), 64 a network load
/// runs. 0 when the browser is not open.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_input(
    view: &mut ViewHost,
    kind: u32,
    x: f64,
    y: f64,
    key: i32,
    flags: u32,
) -> u32 {
    let outcome = catch_unwind(AssertUnwindSafe(|| browser_input(view, kind, x, y, key, flags)));
    let focused = view.browser.as_ref().is_some_and(BrowserView::address_focused);
    let focus = if focused { INPUT_ADDRESS_FOCUSED } else { 0 };
    match outcome {
        Ok(Ok(bits)) => bits | focus,
        Ok(Err(error)) => {
            eprintln!("{}", json!({"bubblepopBrowser":"error","error":error.to_string()}));
            INPUT_ERROR | INPUT_REDRAW | focus
        }
        Err(_) => {
            eprintln!("{}", json!({"bubblepopBrowser":"error","error":"browser input panicked"}));
            INPUT_ERROR | focus
        }
    }
}

fn browser_input(view: &mut ViewHost, kind: u32, x: f64, y: f64, key: i32, flags: u32) -> Result<u32> {
    use bubblepop_native_core::input::Event;
    if view.browser.is_none() {
        return Ok(0);
    }
    let event = match kind {
        2 | 3 | 4 | 14 => {
            if !(x.is_finite() && y.is_finite()) {
                return Err("touch position is not finite".into());
            }
            // Device pixels of the frame on the screen, as the link frame and shellHit read them.
            let scale = view.presented_links.scale().unwrap_or(1.0);
            let pixel = |value: f64| (value * scale).round().clamp(f64::from(i32::MIN), f64::from(i32::MAX)) as i32;
            // A press: its tap count in bits 8 to 15 (`flags` of a touch is UIKit's
            // `UITouch.tapCount`, 1 to 255; 0 from an older host is 1), primary button (bits 16
            // and 17 are 0). The engine decides what 2 and 3 taps do (`Shell.placeClicks`).
            let taps = if (1..=255).contains(&flags) { flags } else { 1 };
            let clicks = if matches!(kind, browser_host::TOUCH_DOWN | browser_host::TOUCH_UP) { taps << 8 } else { 0 };
            Event { kind, a: pixel(x), b: pixel(y), time: 0, flags: clicks }
        }
        browser_host::TEXT => Event { kind, a: key, b: 0, time: 0, flags: 0 },
        browser_host::KEY => Event { kind, a: key, b: i32::try_from(flags & 15)?, time: 0, flags: 0 },
        _ => return Err(format!("unknown browser input kind {kind}").into()),
    };
    let browser = view.browser.as_mut().ok_or("no browser")?;
    let input = browser.input(&mut view.session, &event)?;
    apply_input(view, input)
}

/// The effects of one browser input (`BrowserView::input`, `BrowserView::form`): the host
/// action, a stop, a reload, a tab change or a navigation. Answers the input bits.
fn apply_input(view: &mut ViewHost, input: browser_host::Input) -> Result<u32> {
    let mut bits = 0;
    if input.consumed {
        bits |= INPUT_CONSUMED;
    }
    if input.redraw {
        bits |= INPUT_REDRAW;
    }
    if let Some(token) = input.pod_token {
        // The app saves it (or removes it when empty) where Lean says (`podTokenStore`): the
        // Keychain on iOS; on Android a file of the app's private storage (`Risk.podTokenInPlainFile`).
        let store = view.session.call("", &json!({"op":"podTokenStore","platform":browser_host::HOST_OS}), [1, 1])
            .ok().and_then(|answer| answer["store"].as_str().map(str::to_owned)).unwrap_or_else(|| "keychain".to_owned());
        view.host_action = Some(json!({"podToken":token,"store":store}));
        bits |= INPUT_HOST_ACTION;
    } else if let Some(text) = input.copy {
        view.host_action = Some(json!({"copy":text}));
        bits |= INPUT_HOST_ACTION;
    } else if let Some(url) = input.share {
        view.host_action = Some(json!({"share":url}));
        bits |= INPUT_HOST_ACTION;
    } else if let Some(mode) = input.paste {
        // The engine asks for the pasteboard (issue 1473): the app reads it now, not before.
        view.host_action = Some(json!({"paste":mode}));
        bits |= INPUT_HOST_ACTION;
    } else if let Some(edit) = input.page_text_edit {
        // A row of the page control's edit menu (issue 1518): the frame loop does it.
        view.page_text_edit = Some(edit);
        bits |= INPUT_REDRAW;
    } else if let Some(style) = input.haptic {
        // A haptic that the engine asks for on a press (issue 1609): an OS operation.
        view.host_action = Some(json!({"haptic":style}));
        bits |= INPUT_HOST_ACTION;
    }
    let stopping = input.unsupported == Some("stop") && view.loading.is_some();
    if let Some(action) = input.unsupported.filter(|_| !stopping) {
        eprintln!("{}", json!({"bubblepopBrowser":"notCarriedOut","action":action,
            "issue":"https://github.com/danbri/factoidal-core/issues/1473"}));
    }
    if stopping
        && let Some(load) = view.loading.take()
    {
        // The engine ends the pending navigation; the load's result is dropped.
        let browser = view.browser.as_mut().ok_or("no browser")?;
        browser.stop(&mut view.session, load.pending)?;
        eprintln!("{}", json!({"bubblepopBrowser":"stopped"}));
        return Ok(bits | INPUT_REDRAW);
    }
    if let Some((url, source)) = input.reload {
        // The same document with a new source (Settings after a change): start it again.
        view.runtime = DocumentRuntime::default();
        view.presented_links = PresentedLinks::default();
        view.next_document = Some((url, source));
        return Ok(bits | INPUT_NAVIGATED | INPUT_REDRAW);
    }
    if let Some(intent) = input.tab {
        return Ok(bits | tab_change(view, intent.change, intent.destination)?);
    }
    let Some(destination) = input.destination else {
        return Ok(bits);
    };
    Ok(bits | go(view, destination)?)
}

/// Starts the navigation to `destination` in the shown tab. Answers the input bits.
fn go(view: &mut ViewHost, mut destination: browser_host::Destination) -> Result<u32> {
    let bits = 0;
    let browser = view.browser.as_mut().ok_or("no browser")?;
    if browser.is_web(&destination) {
        let url = destination.url.clone();
        let initiator = destination.initiator.clone();
        let post = destination.post.take();
        let mut jar = view.cookie_jar.clone();
        // The engine ignores a second activation of the address that is loading in this tab
        // (WebShell.pendingNavigationAnswer, duplicate): the load in flight goes on.
        let Some(pending) = browser.begin_once(&mut view.session, destination)? else {
            eprintln!("{}", json!({"bubblepopNavigation":"duplicateIgnored","url":url}));
            return Ok(bits | INPUT_LOADING);
        };
        // A newer navigation supersedes a load in progress: dropping it cancels its fetches
        // (no new wire starts) and its result is dropped.
        view.loading = None;
        view.loading = Some(Background::spawn(pending, move || {
            let loaded = SESSION_API.session().and_then(|mut session| {
                let page = network::load_page(&mut session, &mut jar, &url, &initiator,
                    post.as_deref())?;
                Ok((session, page))
            });
            (jar, loaded.map_err(|error| browser_host::LoadFailure::of(error.as_ref())))
        })?);
        return Ok(bits | INPUT_LOADING | INPUT_REDRAW);
    }
    let target = destination.url.clone();
    let no_web = |_: &mut Session<'static>, to: &browser_host::Destination| -> Result<(String, String)> {
        Err(format!("not a network page: {}", to.url).into())
    };
    let navigated = browser.navigate(&mut view.session, || SESSION_API.session(), destination, no_web)?;
    Ok(bits | commit(view, navigated, &target, None))
}

/// The result of a network load: the cookie jar after it, and the new session with the page.
type WebLoad = (Option<String>, std::result::Result<(Session<'static>, network::Loaded), browser_host::LoadFailure>);

/// Applies the end of a navigation: the new session and document, or the failure. Answers the
/// input bits.
fn commit(
    view: &mut ViewHost,
    navigated: Navigated<Session<'static>>,
    target: &str,
    resources: Option<subresources::Resources>,
) -> u32 {
    match navigated {
        Navigated::Loaded { mut session, url, source } => {
            // The offline page: the files of its folder (stylesheet, fonts), as the network gives
            // a web page's subresources.
            let resources = match (resources, view.browser.as_ref().and_then(BrowserView::offline_page)) {
                (None, Some(page))
                    if view.browser.as_ref().and_then(BrowserView::page_kind) == Some("offline") =>
                {
                    let page = page.clone();
                    match network::load_offline(&mut session, &page, offline_page::OFFLINE_URL) {
                        Ok(loaded) => Some(loaded),
                        Err(error) => {
                            eprintln!("{}", json!({"bubblepopOffline":"filesNotLoaded","error":error.to_string()}));
                            None
                        }
                    }
                }
                (resources, _) => resources,
            };
            let mut old = std::mem::replace(&mut view.session, session);
            carry_webdriver(view, &mut old, &url);
            let offline = view.browser.as_ref().and_then(BrowserView::page_kind) == Some("offline");
            view.runtime = match resources {
                // The offline page has its files and no network.
                Some(resources) if offline => DocumentRuntime::with_resources(resources),
                // A network document offers script network (fetch, XMLHttpRequest).
                Some(resources) => DocumentRuntime::with_resources(resources)
                    .with_network(script_network::ScriptNetwork::new(network::script_answer())),
                None => DocumentRuntime::default(),
            };
            view.presented_links = PresentedLinks::default();
            // A new engine session holds no fonts.
            view.font_plan.forget();
            eprintln!("{}", json!({"bubblepopBrowser":"committed","url":url}));
            view.tabs.set_title(&url);
            sync_tabs(view);
            view.next_document = Some((url, source));
            drop(old);
            INPUT_NAVIGATED | INPUT_REDRAW
        }
        Navigated::Failed(reason) => {
            let committed = view.browser.as_ref().map(|browser| browser.committed().to_owned());
            eprintln!("{}", json!({"bubblepopBrowser":"failed","url":target,
                "committed":committed,"reason":reason}));
            INPUT_NAVIGATION_FAILED | INPUT_REDRAW
        }
        Navigated::Offline { destination, reason } => {
            let committed = view.browser.as_ref().map(|browser| browser.committed().to_owned());
            eprintln!("{}", json!({"bubblepopBrowser":"failed","url":target,
                "committed":committed,"reason":reason,"shows":offline_page::OFFLINE_URL}));
            let shown = (|| -> Result<Navigated<Session<'static>>> {
                let session = SESSION_API.session()?;
                view.browser.as_mut().ok_or("no browser")?.show_offline(session, destination)
            })();
            match shown {
                Ok(navigated) => INPUT_NAVIGATION_FAILED | commit(view, navigated, target, None),
                Err(error) => {
                    eprintln!("{}", json!({"bubblepopOffline":"notShown","error":error.to_string()}));
                    INPUT_NAVIGATION_FAILED | INPUT_REDRAW
                }
            }
        }
        Navigated::Stale => INPUT_REDRAW,
    }
}

/// The WebDriver endpoint follows the committed document: the Lean state of the endpoint
/// (`webdriverCarry` of the old engine session) goes to the new engine session (`webdriverStart`
/// with `carry` and `url`, where the gate runs its start checks again). The secret, the lock
/// count and the WebDriver session stay. When a step fails the listener stops (no request
/// reaches an engine session without the gate).
/// https://github.com/danbri/factoidal-core/issues/1473
fn carry_webdriver(view: &mut ViewHost, old: &mut Session<'static>, url: &str) {
    let Some(endpoint) = view.webdriver.as_ref() else { return };
    let (session, address, port, client) =
        (endpoint.session, endpoint.address.clone(), endpoint.port, endpoint.client.clone());
    let result = (|| -> std::result::Result<(), String> {
        let request = std::ffi::CString::new(wd::carry_request(session)).map_err(|_| "the request has a 0 byte".to_owned())?;
        let reply = old.call_cstr(c"", &request, [0, 0]).map_err(|e| e.to_string())?;
        if let Some(message) = reply["error"].as_str() {
            return Err(message.to_owned());
        }
        if !reply["carry"].is_object() {
            return Err("the old engine session gave no carry".to_owned());
        }
        let carry = serde_json::to_string(&reply["carry"]).map_err(|e| e.to_string())?;
        let start = wd::resume_request(session, &address, port, client.as_deref(), &carry, url);
        let reply = engine_op(view, &start, 0, 0)?;
        if let Some(message) = reply["error"].as_str() {
            return Err(message.to_owned());
        }
        if reply["carried"] != Value::Bool(true) {
            return Err("the new engine session did not take the carry".to_owned());
        }
        Ok(())
    })();
    match result {
        Ok(()) => eprintln!("{}", json!({"bubblepopWebDriver":{"followed":url}})),
        Err(error) => {
            eprintln!("{}", json!({"bubblepopWebDriver":{"stopped":"the endpoint did not follow the navigation","error":error}}));
            drop(view.webdriver.take());
        }
    }
}

/// Call from the display link while bit 64 (loading) of `bpk_view_input` or of this function
/// is set. Answers the bits of `bpk_view_input`: 64 the load goes on; 4 and 8 a new document is
/// ready (take it with `bpk_view_document`); 16 and 8 the navigation failed; 0 when no load
/// runs. The end of the navigation and the commit are done here, on the main thread.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_poll_navigation(view: &mut ViewHost) -> u32 {
    let outcome = catch_unwind(AssertUnwindSafe(|| poll_navigation(view)));
    match outcome {
        Ok(Ok(bits)) => bits,
        Ok(Err(error)) => {
            eprintln!("{}", json!({"bubblepopBrowser":"error","error":error.to_string()}));
            INPUT_ERROR | INPUT_REDRAW
        }
        Err(_) => {
            eprintln!("{}", json!({"bubblepopBrowser":"error","error":"navigation poll panicked"}));
            INPUT_ERROR
        }
    }
}

/// One step of the pod sync of bookmarks and history (issue 1500; `BrowserView::pod_tick`) and of
/// the feeds of the new tab page (`BrowserView::feed_tick`): call it from the display link. Answers
/// `INPUT_REDRAW` when a sync ended (the star may change), and `INPUT_NAVIGATED` when the new tab
/// page shown was made again with new feed items (take it with `bpk_view_document`), and
/// `INPUT_BACKGROUND` while a sync or a fetch runs (its result comes with a later poll).
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_poll_pod(view: &mut ViewHost) -> u32 {
    let outcome = catch_unwind(AssertUnwindSafe(|| poll_pod(view)));
    match outcome {
        Ok(Ok(bits)) => bits,
        Ok(Err(error)) => {
            eprintln!("{}", json!({"bubblepopPod":{"error":error.to_string()}}));
            0
        }
        Err(_) => {
            eprintln!("{}", json!({"bubblepopPod":{"error":"pod poll panicked"}}));
            0
        }
    }
}

/// For the frame loop (issue 1553): a pod sync or a feed fetch runs, and the ms from now to the
/// earliest time one can be due (0 when due now; None with no browser or no time).
pub(crate) fn background_due(view: &ViewHost) -> (bool, Option<u64>) {
    let Some(browser) = view.browser.as_ref() else { return (false, None) };
    let now_ms = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| u64::try_from(d.as_millis()).unwrap_or(u64::MAX));
    (browser.background_busy(), browser.background_due_ms().map(|due| due.saturating_sub(now_ms)))
}

fn poll_pod(view: &mut ViewHost) -> Result<u32> {
    let Some(browser) = view.browser.as_mut() else { return Ok(0) };
    if !browser.has_pod_runner() {
        browser.set_pod_runner(std::sync::Arc::new(pod::run));
    }
    if !browser.has_feed_runner() {
        browser.set_feed_runner(std::sync::Arc::new(pod::run_feeds));
    }
    let now_ms = u64::try_from(std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH)?.as_millis())?;
    let reach_before = browser.pod_reach();
    let pod_settled = browser.pod_tick(&mut view.session, now_ms)?;
    let mut bits = if pod_settled { INPUT_REDRAW } else { 0 };
    // Settings shown: made again with the new fact and the time of the try (issue 1500).
    let settings = if pod_settled { browser.settings_reload(&mut view.session, &reach_before)? } else { None };
    // The feeds of the new tab page: when a fetch ended and that page is shown, it starts again with
    // the new items (the view takes it with `bpk_view_document`, as after a navigation).
    let reload = match browser.feed_tick(&mut view.session, now_ms) {
        Ok(reload) => reload,
        Err(error) => {
            eprintln!("{}", json!({"bubblepopFeeds":{"error":error.to_string()}}));
            None
        }
    };
    if reload.is_some() {
        view.feeds_redraw = reload;
    }
    if browser.background_busy() {
        bits |= INPUT_BACKGROUND;
    }
    if browser.page_kind() != Some("newtab") {
        view.feeds_redraw = None;
    }
    if settings.is_some() {
        view.feeds_redraw = settings;
    }
    let replace = view.feeds_redraw.is_some() && match view.runtime.session() {
        Some(session) => view
            .session
            .call("", &json!({"op":"scriptSession","action":"replaceCheck","session":session}), [1, 1])
            .map_or(false, |answer| answer["replace"] == true),
        None => true,
    };
    if let Some((url, source)) = view.feeds_redraw.take_if(|_| replace) {
        view.runtime = DocumentRuntime::default();
        view.presented_links = PresentedLinks::default();
        view.next_document = Some((url, source));
        bits |= INPUT_NAVIGATED | INPUT_REDRAW;
    }
    Ok(bits)
}

fn poll_navigation(view: &mut ViewHost) -> Result<u32> {
    let Some(load) = view.loading.as_ref() else {
        return Ok(0);
    };
    let Some(result) = load.poll() else {
        // The progress bar: a new frame when a fact of the load changed.
        let facts = load.progress();
        if view.load_facts.as_ref() == Some(&facts) {
            return Ok(INPUT_LOADING);
        }
        view.load_facts = Some(facts.clone());
        view.browser.as_mut().ok_or("no browser")?.set_load_progress(facts);
        return Ok(INPUT_LOADING | INPUT_REDRAW);
    };
    view.load_facts = None;
    let load = view.loading.take().ok_or("no navigation load")?;
    let target = load.pending.destination.url.clone();
    let (loaded, resources) = match result {
        Ok((jar, loaded)) => {
            if jar != view.cookie_jar {
                view.cookie_jar = jar;
                save_cookies(view);
            }
            match loaded {
                Ok((session, page)) => (Ok((session, page.url, page.source)), Some(page.resources)),
                Err(error) => (Err(error.into()), None),
            }
        }
        Err(error) => (Err(error.into()), None),
    };
    let browser = view.browser.as_mut().ok_or("no browser")?;
    let navigated = browser.finish(&mut view.session, load.pending, loaded)?;
    Ok(commit(view, navigated, &target, resources))
}

/// The tab list of the shell: the titles and the shown tab (the same for all tabs).
fn sync_tabs(view: &mut ViewHost) {
    let (tabs, active) = (view.tabs.json(), view.tabs.active());
    if let Some(browser) = view.browser.as_mut() {
        browser.set_tabs(tabs, active);
    }
}

/// Shows tab `index`. The shown tab's session, document runtime and browser are kept; the
/// selected tab's go into the view host, and its document starts again from its source (its
/// scripts run again; the network is not asked again). A tab that has not loaded gets a new
/// session with the engine's new tab page, then its destination. Answers the input bits.
fn show_tab(view: &mut ViewHost, index: usize) -> Result<u32> {
    if view.browser.is_none() {
        return Ok(0);
    }
    let Some(slot) = view.tabs.take(index) else { return Ok(0) };
    if let Some(load) = view.loading.take() {
        // The pending navigation of the tab that is hidden ends as stopped.
        let browser = view.browser.as_mut().ok_or("no browser")?;
        browser.stop(&mut view.session, load.pending)?;
    }
    let (mut incoming, destination) = match slot {
        tabs::Slot::Kept(tab) => (tab, None),
        tabs::Slot::Waiting(destination) => {
            let mut session = SESSION_API.session()?;
            let browser = view.browser.as_ref().ok_or("no browser")?.new_tab(&mut session)?;
            (KeptTab { session, runtime: DocumentRuntime::default(), browser }, destination)
        }
        tabs::Slot::Shown => return Err("the selected tab is shown".into()),
    };
    std::mem::swap(&mut view.session, &mut incoming.session);
    std::mem::swap(&mut view.runtime, &mut incoming.runtime);
    let browser = view.browser.as_mut().ok_or("no browser")?;
    std::mem::swap(browser, &mut incoming.browser);
    view.tabs.keep_shown(incoming, index);
    view.presented_links = PresentedLinks::default();
    view.font_plan.forget();
    let document = view.browser.as_ref().ok_or("no browser")?.document();
    view.tabs.set_title(&document.0);
    sync_tabs(view);
    eprintln!("{}", json!({"bubblepopTabs":"shown","index":index,"url":document.0,
        "count":view.tabs.count()}));
    view.next_document = Some(document);
    let mut bits = INPUT_NAVIGATED | INPUT_REDRAW;
    if let Some(destination) = destination {
        bits |= go(view, destination)?;
    }
    Ok(bits)
}

/// A tab change that the engine chose (`TabChange`), with the destination of a new tab.
/// Answers the input bits.
fn tab_change(
    view: &mut ViewHost,
    change: bubblepop_native_core::navigation::TabChange,
    destination: Option<browser_host::Destination>,
) -> Result<u32> {
    use bubblepop_native_core::navigation::TabChange;
    match change {
        TabChange::Open { active, .. } => {
            let title = destination.as_ref().map_or("foafnaut://newtab", |to| to.url.as_str()).to_owned();
            let index = view.tabs.push(destination, &title);
            sync_tabs(view);
            if active == index {
                return show_tab(view, index);
            }
            eprintln!("{}", json!({"bubblepopTabs":"openedInBackground","index":index}));
            Ok(INPUT_REDRAW)
        }
        TabChange::Select { active } => show_tab(view, active),
        TabChange::Close { index, active, .. } => {
            let bits = if index == view.tabs.active() {
                // Show the tab that the engine chose (its index after the removal), then remove.
                show_tab(view, if active >= index { active + 1 } else { active })?
            } else {
                INPUT_REDRAW
            };
            view.tabs.remove(index);
            sync_tabs(view);
            eprintln!("{}", json!({"bubblepopTabs":"closed","index":index,"count":view.tabs.count()}));
            Ok(bits | INPUT_REDRAW)
        }
        TabChange::CloseWindow | TabChange::Reopen { .. } => {
            let what = if matches!(change, TabChange::CloseWindow) { "closeWindow" } else { "reopen" };
            eprintln!("{}", json!({"bubblepopBrowser":"notCarriedOut","action":"tab","change":what,
                "issue":"https://github.com/danbri/factoidal-core/issues/1473"}));
            Ok(0)
        }
    }
}

/// The tabs, as `{"tabs":[TITLE...],"active":N}`, for the host's list of tabs. Release the
/// answer with `bpk_view_runtime_free`.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_tabs(view: &mut ViewHost) -> *mut c_char {
    runtime_answer(|| Ok(Some(json!({"tabs":view.tabs.titles(),"active":view.tabs.active()}))))
}

/// A choice in the host's list of tabs: `control` is `tab:N`, `close:N` or `newTab`. The engine
/// answers the tab change (`tabControl`). Answers the bits of `bpk_view_input`.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_tab_control(view: &mut ViewHost, control: *const c_char) -> u32 {
    let outcome = catch_unwind(AssertUnwindSafe(|| -> Result<u32> {
        let control = unsafe { required_text(control)? }.to_str()?;
        let answer = view.session.call("", &json!({"op":"tabControl","control":control,
            "active":view.tabs.active(),"tabs":view.tabs.count()}), [1, 1])?;
        let change: Option<bubblepop_native_core::navigation::TabChange> =
            serde_json::from_value(answer["tabChange"].clone())?;
        match change {
            Some(change) => tab_change(view, change, None),
            None => Ok(0),
        }
    }));
    input_bits(view, outcome)
}

fn input_bits(view: &ViewHost, outcome: std::thread::Result<Result<u32>>) -> u32 {
    let focused = view.browser.as_ref().is_some_and(BrowserView::address_focused);
    let focus = if focused { INPUT_ADDRESS_FOCUSED } else { 0 };
    match outcome {
        Ok(Ok(bits)) => bits | focus,
        Ok(Err(error)) => {
            eprintln!("{}", json!({"bubblepopBrowser":"error","error":error.to_string()}));
            INPUT_ERROR | INPUT_REDRAW | focus
        }
        Err(_) => {
            eprintln!("{}", json!({"bubblepopBrowser":"error","error":"browser call panicked"}));
            INPUT_ERROR | focus
        }
    }
}

/// A long press at (`x`, `y`) UIKit points: the engine opens its touch menu for the link under
/// the press, drawn over the page (`WebShell.openPopup`; owner, 2026-12-07: "Lean, so it is
/// portable"). The taps that follow go to the menu through `bpk_view_input`, which answers bit
/// 256 when a row asks the app to copy or share (`bpk_view_host_action`). Writes
/// `{"bubblepopLinkInfo":{"href","handled"}}` to standard error and answers
/// `{"href","handled"}`: the link under the press and whether the menu opened (draw again).
/// Release the answer with `bpk_view_runtime_free`; null when the browser is not open.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_context_menu(view: &mut ViewHost, x: f64, y: f64) -> *mut c_char {
    context_menu(view, x, y, false)
}

/// `bpk_view_context_menu` with the fact that a text control of the page has the focus (the
/// frame loop's `textEntry`): the engine may open that control's edit menu (issue 1518).
pub(crate) fn context_menu(view: &mut ViewHost, x: f64, y: f64, text_entry: bool) -> *mut c_char {
    runtime_answer(|| {
        if view.browser.is_none() || !(x.is_finite() && y.is_finite()) {
            return Ok(None);
        }
        // Device pixels of the frame on the screen, as browser_input gives them.
        let scale = view.presented_links.scale().unwrap_or(1.0);
        let pixel = |value: f64| (value * scale).round().clamp(f64::from(i32::MIN), f64::from(i32::MAX)) as i32;
        let browser = view.browser.as_mut().ok_or("no browser")?;
        let menu = browser.context_menu(&mut view.session, pixel(x), pixel(y), text_entry)?;
        eprintln!("{}", json!({"bubblepopLinkInfo":{"href":menu["href"],"handled":menu["handled"]}}));
        Ok(Some(menu))
    })
}

/// The platform action that the last input asked for (bit 256 of `bpk_view_input`), once:
/// `{"copy":TEXT}` (put it on the system pasteboard), `{"share":URL}` (show the share sheet) or
/// `{"podToken":TOKEN}` (save the pod's access token in the Keychain; "" deletes it).
/// Null when there is none. Release the answer with `bpk_view_runtime_free`.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_host_action(view: &mut ViewHost) -> *mut c_char {
    let action = view.host_action.take();
    runtime_answer(|| Ok(action))
}

/// The bookmarks pod's access token that the app read from the iOS Keychain at start (Settings,
/// "Access token"; `profile::set_pod_token`). Null or "" removes it. Answers 1, -1 when the text
/// is not UTF-8. The token is never logged.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_set_pod_token(token: *const c_char) -> i32 {
    if token.is_null() {
        profile::set_pod_token("");
        return 1;
    }
    // SAFETY: the app passes a NUL-terminated string that lives for the call.
    match unsafe { CStr::from_ptr(token) }.to_str() {
        Ok(token) => {
            profile::set_pod_token(token);
            1
        }
        Err(_) => -1,
    }
}

/// The source of TLS trust anchors (`tls_roots.rs`): `platform` (Apple SecTrust, the default)
/// or `webpki` (the Mozilla roots in the app). Set it before the first network load. Answers 1,
/// 0 when a TLS configuration was already made (no change), -1 for an unknown name.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_set_tls_roots(name: *const c_char) -> i32 {
    if name.is_null() {
        return -1;
    }
    // SAFETY: the app passes a NUL-terminated string that lives for the call.
    let name = unsafe { CStr::from_ptr(name) }.to_string_lossy();
    match tls_roots::parse(&name) {
        Some(source) => {
            let set = tls_roots::set(source);
            if set {
                tls_roots::mark_explicit();
            }
            i32::from(set)
        }
        None => -1,
    }
}

/// The source commit of the installed build (Info.plist key `FoafnautSourceCommit`), a fact for
/// the engine's Settings page ("Build: " line, `build_id.rs`). Answers 1, or -1 for a null or
/// non-UTF-8 value.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_set_build_commit(value: *const c_char) -> i32 {
    if value.is_null() {
        return -1;
    }
    // SAFETY: the app passes a NUL-terminated string that lives for the call.
    match unsafe { CStr::from_ptr(value) }.to_str() {
        Ok(text) => {
            build_id::set(text);
            1
        }
        Err(_) => -1,
    }
}

/// The document that the last navigation committed, as `{"url","source"}` (once; null when
/// there is none). The app then starts it as a new document (`bpk_view_document_start`).
/// Release the answer with `bpk_view_runtime_free`.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_document(view: &mut ViewHost) -> *mut c_char {
    runtime_answer(|| Ok(view.next_document.take().map(|(url, source)| json!({"url":url,"source":source}))))
}

/// 1 when the address field of the browser chrome has the focus, else 0.
#[unsafe(no_mangle)]
extern "C" fn bpk_view_address_focused(view: &ViewHost) -> u8 {
    u8::from(view.browser.as_ref().is_some_and(BrowserView::address_focused))
}

/// The edit state of the address field, for the app's copy behind UITextInput (issue 1473):
/// `{"address","cursor","anchor","focused",...}` (`Shell.editJson`; `cursor` and `anchor`
/// count Unicode scalar values). Null when the browser is not open. Release the answer with
/// `bpk_view_runtime_free`.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_address_field(view: &ViewHost) -> *mut c_char {
    runtime_answer(|| Ok(view.browser.as_ref().and_then(|browser| browser.browser.address_field())))
}

/// UITextInput sets the selection of the focused address field (`anchor`, `cursor`, Unicode
/// scalar values; the engine clamps them), or, when `text` is not null, replaces that range
/// with `text` (UTF-8, NUL-terminated). The engine decides the new state (`shellSelect`).
/// Answers the bits of `bpk_view_input`: 8 draw again, 2 the field has the focus, 32 an error;
/// 0 when the field does not have the focus.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_address_select(
    view: &mut ViewHost,
    anchor: u32,
    cursor: u32,
    text: *const c_char,
) -> u32 {
    let outcome = catch_unwind(AssertUnwindSafe(|| -> Result<bool> {
        // SAFETY: a non-null `text` is a NUL-terminated string that lives for the call.
        let text = if text.is_null() { None } else { Some(unsafe { CStr::from_ptr(text) }.to_str()?) };
        let Some(browser) = view.browser.as_mut() else {
            return Ok(false);
        };
        browser.browser.address_select(&mut view.session, u64::from(anchor), u64::from(cursor), text)
    }));
    let focused = view.browser.as_ref().is_some_and(BrowserView::address_focused);
    let focus = if focused { INPUT_ADDRESS_FOCUSED } else { 0 };
    match outcome {
        Ok(Ok(true)) => INPUT_REDRAW | focus,
        Ok(Ok(false)) => focus,
        Ok(Err(error)) => {
            eprintln!("{}", json!({"bubblepopBrowser":"error","error":error.to_string()}));
            INPUT_ERROR | INPUT_REDRAW | focus
        }
        Err(_) => {
            eprintln!("{}", json!({"bubblepopBrowser":"error","error":"address select panicked"}));
            INPUT_ERROR | focus
        }
    }
}

/// The pasteboard's text for the host action `{"paste":MODE}` (issue 1473): `mode` "paste" or
/// "pasteGo" as the action gave it, `text` the `UIPasteboard` string (UTF-8, NUL-terminated;
/// null when the pasteboard has no text). The engine cleans it and puts it in the address field,
/// or goes to it. Answers the bits of `bpk_view_input` (4 a document is ready, 64 a network load
/// runs, 8 draw again, 2 the field has the focus).
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_paste(view: &mut ViewHost, mode: *const c_char, text: *const c_char) -> u32 {
    let outcome = catch_unwind(AssertUnwindSafe(|| -> Result<u32> {
        if mode.is_null() || view.browser.is_none() {
            return Ok(0);
        }
        // SAFETY: non-null strings are NUL-terminated and live for the call.
        let mode = unsafe { CStr::from_ptr(mode) }.to_str()?;
        let text = if text.is_null() { "" } else { unsafe { CStr::from_ptr(text) }.to_str()? };
        if !matches!(mode, "paste" | "pasteGo") {
            return Err(format!("unknown paste mode {mode}").into());
        }
        let browser = view.browser.as_mut().ok_or("no browser")?;
        let input = browser.paste(&mut view.session, mode, text)?;
        let bits = INPUT_CONSUMED | if input.redraw { INPUT_REDRAW } else { 0 };
        let Some(destination) = input.destination else {
            return Ok(bits);
        };
        Ok(bits | go(view, destination)?)
    }));
    let focused = view.browser.as_ref().is_some_and(BrowserView::address_focused);
    let focus = if focused { INPUT_ADDRESS_FOCUSED } else { 0 };
    match outcome {
        Ok(Ok(bits)) => bits | focus,
        Ok(Err(error)) => {
            eprintln!("{}", json!({"bubblepopBrowser":"error","error":error.to_string()}));
            INPUT_ERROR | INPUT_REDRAW | focus
        }
        Err(_) => {
            eprintln!("{}", json!({"bubblepopBrowser":"error","error":"paste panicked"}));
            INPUT_ERROR | focus
        }
    }
}

/// One key for the page's focused text control (a script turn said `textEntry`; issue
/// https://github.com/danbri/factoidal-core/issues/1473): `key` is JSON with `text` (committed
/// text) or `mac` (the desktop key code) and `modifiers`. The engine edits the control and fires
/// its events (`WebScripts` action `key`); Enter submits its form. Answers the validated turn, or
/// null when the document has no script session; release it with `bpk_view_runtime_free`.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_page_key(view: &mut ViewHost, key: *const c_char, width: u32, height: u32,
    zoom: u32) -> *mut c_char {
    runtime_answer(|| {
        let key: Value = serde_json::from_slice(unsafe { required_text(key)? }.to_bytes())?;
        let viewport = page_viewport(view, width, height, zoom)?;
        view.runtime.key(&mut view.session, &key, viewport.size)
    })
}

/// A form that the page submitted: the `navigate` of a script turn (JSON `{url, method, ...}`).
/// The engine routes it as the desktop host does (`BrowserView::form`): a built-in page's form
/// (Settings) changes a setting, another form loads its action. Answers the bits of
/// `bpk_view_input`.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_page_form(view: &mut ViewHost, nav: *const c_char) -> u32 {
    let outcome = catch_unwind(AssertUnwindSafe(|| -> Result<u32> {
        if view.browser.is_none() {
            return Ok(0);
        }
        let nav: Value = serde_json::from_slice(unsafe { required_text(nav)? }.to_bytes())?;
        let browser = view.browser.as_mut().ok_or("no browser")?;
        let input = browser.form(&mut view.session, nav)?;
        apply_input(view, input)
    }));
    let focused = view.browser.as_ref().is_some_and(BrowserView::address_focused);
    let focus = if focused { INPUT_ADDRESS_FOCUSED } else { 0 };
    match outcome {
        Ok(Ok(bits)) => bits | focus,
        Ok(Err(error)) => {
            eprintln!("{}", json!({"bubblepopBrowser":"error","error":error.to_string()}));
            INPUT_ERROR | INPUT_REDRAW | focus
        }
        Err(_) => {
            eprintln!("{}", json!({"bubblepopBrowser":"error","error":"page form panicked"}));
            INPUT_ERROR | focus
        }
    }
}

/// Releases a JSON string made by Rust. Engine answers use web_render_free.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_runtime_free(reply: *mut c_void) {
    if !reply.is_null() {
        drop(unsafe { CString::from_raw(reply.cast()) });
    }
}

/// A validated presentation turn with the existing Lean-answer allocation contract.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_script_presentation(
    view: &mut ViewHost,
    advance: u64,
    full: u8,
    width: u32,
    height: u32,
    zoom: u32,
) -> *mut c_char {
    let Some(session) = view.runtime.session() else {
        // The frame loop has a session and the runtime has none (issue 1553): say so, as for the
        // other failures below, so that a phone log names why the turn gave no answer.
        eprintln!("BubblePopView presentation turn: no script session in the runtime");
        return std::ptr::null_mut();
    };
    let run = || -> Result<*mut c_char> {
        let viewport = page_viewport(view, width, height, zoom)?;
        let [width, height] = viewport.size;
        let mut request = json!({
            "op":"scriptSession", "action":"presentation", "session":session,
            "ms":advance, "full":full != 0, "zoomUnit":zoom, "compositor":true,
        });
        viewport.apply_scale(&mut request);
        layer_facts(view).augment(&mut request, RequestKind::Query, None)?;
        let text = CString::new(serde_json::to_vec(&request)?)?;
        let reply = view.session.text_answer(c"", &text, [width, height])?;
        let turn = reply.json()?;
        if turn.get("netSync").is_some() || turn.get("netRequests").is_some()
            || turn.get("netCancels").is_some()
        {
            // Script network effects (`script_network.rs`): the turn after its synchronous
            // effects, in an allocation that web_render_free releases, as the engine's answer.
            drop(reply);
            let turn = view.runtime.finish_turn(&mut view.session, turn, [width, height])?;
            validate_turn(&turn, Some(session), full != 0)?;
            return engine_owned(&serde_json::to_vec(&turn)?);
        }
        validate_turn(&turn, Some(session), full != 0)?;
        Ok(reply.into_raw())
    };
    match catch_unwind(AssertUnwindSafe(run)) {
        Ok(Ok(reply)) => reply,
        Ok(Err(error)) => {
            eprintln!("BubblePopView presentation turn: {error}");
            std::ptr::null_mut()
        }
        Err(_) => {
            eprintln!("BubblePopView presentation turn: panicked");
            std::ptr::null_mut()
        }
    }
}

/// A copy of `text` with a NUL in a `malloc` allocation: `web_render_free` (`free`) releases it,
/// as it releases the engine's own answers.
fn engine_owned(text: &[u8]) -> Result<*mut c_char> {
    unsafe extern "C" {
        fn malloc(size: usize) -> *mut c_void;
    }
    if text.contains(&0) {
        return Err("a script turn answer has a NUL byte".into());
    }
    // SAFETY: a new allocation of text.len() + 1 bytes, written in full below.
    let pointer = unsafe { malloc(text.len() + 1) }.cast::<u8>();
    if pointer.is_null() {
        return Err("no memory for a script turn answer".into());
    }
    // SAFETY: the allocation holds text.len() + 1 bytes and does not overlap `text`.
    unsafe {
        std::ptr::copy_nonoverlapping(text.as_ptr(), pointer, text.len());
        *pointer.add(text.len()) = 0;
    }
    Ok(pointer.cast())
}

/// The script network turn of the display link (issue 1473): gives the replies of the page's
/// script requests (fetch, XMLHttpRequest) to the engine in a `net` turn, as the desktop's
/// `ScriptWake::turn`. `advance` is the page time since the session's clock, as for
/// `bpk_view_script_presentation`. Writes 1 to `pending` while a request waits or runs (the
/// display link must keep running), else 0. Answers the validated turn, or null when no reply
/// came or on an error; release it with `bpk_view_runtime_free`.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_script_network(
    view: &mut ViewHost,
    advance: u64,
    width: u32,
    height: u32,
    zoom: u32,
    pending: *mut u8,
) -> *mut c_char {
    let answer = runtime_answer(|| {
        let viewport = page_viewport(view, width, height, zoom)?;
        view.runtime.network_turn(&mut view.session, advance, viewport.size)
    });
    if !pending.is_null() {
        // SAFETY: the caller gives a writable byte or null.
        unsafe { *pending = u8::from(view.runtime.network_pending()) };
    }
    answer
}

/// Turns compositor layers on (`on` not 0) or off for the frames and ops that follow
/// (BubblePopView: on by default, `-BubblePopLayers 0` turns them off). Off frees the
/// textures. A refused composite frame does not turn them off (record 8.5). Answers 1.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_set_layers(view: &mut ViewHost, on: u32) -> i32 {
    view.layers = on != 0;
    if !view.layers {
        if let Some(gpu) = view.gpu.as_mut() {
            gpu.layers = None;
        }
    }
    1
}

/// The bound of the texture pool of the compositor, in MiB (`-BubblePopTexturePoolMiB N`;
/// 0, the default, is no pool; at most 64), for the GPU now or the one made at the first
/// frame. Answers the bound used, in MiB.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_set_texture_pool(view: &mut ViewHost, mib: u32) -> i32 {
    view.texture_pool_mib = mib.min((layers::POOL_BUDGET_MAX_BYTES >> 20) as u32);
    if let Some(gpu) = view.gpu.as_mut() {
        gpu.set_texture_pool(u64::from(view.texture_pool_mib) << 20);
    }
    view.texture_pool_mib as i32
}

/// The device state for `layerLimits` of the requests that follow (record 8.6):
/// `memory_available` (`os_proc_available_memory()`), `memory_warning` not 0 when a memory
/// warning came since the last call (it stays set until a render request sends it),
/// `low_power` (`lowPowerModeEnabled`) and `thermal` (`thermalState`, 0 to 3).
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_set_device_state(
    view: &mut ViewHost,
    memory_available: u64,
    memory_warning: u32,
    low_power: u32,
    thermal: u32,
) {
    view.device = Some(DeviceState { memory_available, low_power: low_power != 0, thermal: thermal.min(3) });
    view.memory_warning |= memory_warning != 0;
    if memory_warning != 0 {
        // The pool of released textures goes at once; the held textures stay until the
        // engine answers the warning (layerLimits.memoryWarning, record 8.6).
        if let Some(compositor) = view.gpu.as_mut().and_then(|gpu| gpu.layers.as_mut()) {
            compositor.release_pool();
        }
    }
}

/// The layer state as a JSON object text: {"policy": the last compositePolicy ("full",
/// "reduced"), or "plain: REASON" after a policy fallback, "" before either; "plainRedraws":
/// plain render calls for refused composite frames; "forgotAll": policy fallbacks after which
/// all layer textures were freed}. Copied to `out` when it fits in `capacity` bytes; answers
/// its length.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_layer_policy(view: &ViewHost, out: *mut u8, capacity: usize) -> usize {
    let text = serde_json::to_vec(&serde_json::json!({
        "policy": view.composite_policy, "plainRedraws": view.plain_redraws, "forgotAll": view.forgot_all,
    })).unwrap_or_default();
    copy_out(&text, out, capacity)
}

/// Writes the compositor counts since the view was made (contract 9.8), in this order:
/// compositeFrames, compositeSameFrames, fallbackFrames, rastersMade, rasterPx,
/// textureBytes (held now), compositeOps (sum), compositeOpsMax, gpuRasterMs and
/// gpuCompositeMs (last GPU sample, -1 for none), compositeErrors (composite frames refused
/// and drawn plain). Before the first composite frame the counts read 0 and the times -1. Answers the number of values written (the smaller of `count` and
/// 11), or 0 when `out` is null.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_layer_stats(view: &ViewHost, out: *mut f64, count: u32) -> u32 {
    if out.is_null() {
        return 0;
    }
    let mut stats = view.gpu.as_ref().and_then(|gpu| gpu.layers.as_ref()).map(|c| c.stats).unwrap_or(
        layers::LayerStats { gpu_raster_ms: -1.0, gpu_composite_ms: -1.0, ..Default::default() },
    );
    stats.fallback_frames = view.fallback_frames;
    stats.composite_errors = view.composite_errors;
    let values = stats.values();
    let written = (count as usize).min(layers::LAYER_STAT_VALUES);
    // SAFETY: the caller gives `count` writable f64 values at `out`; `written <= count`.
    unsafe { std::ptr::copy_nonoverlapping(values.as_ptr(), out, written) };
    written as u32
}

/// The `compositeFallback` reason counts since the view was made, as a JSON object text
/// (UTF-8, no terminating 0), copied to `out` when it fits in `capacity` bytes. Answers its
/// length in bytes. When the answer is larger than `capacity`, nothing is copied.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_layer_fallback_reasons(view: &ViewHost, out: *mut u8, capacity: usize) -> usize {
    let text = serde_json::to_vec(&view.fallback_reasons).unwrap_or_default();
    if !out.is_null() && text.len() <= capacity {
        unsafe { std::ptr::copy_nonoverlapping(text.as_ptr(), out, text.len()) };
    }
    text.len()
}

/// Copies `text` to `out` when it fits in `capacity` bytes; answers its length.
fn copy_out(text: &[u8], out: *mut u8, capacity: usize) -> usize {
    if !out.is_null() && text.len() <= capacity {
        // SAFETY: the caller gives `capacity` writable bytes at `out`.
        unsafe { std::ptr::copy_nonoverlapping(text.as_ptr(), out, text.len()) };
    }
    text.len()
}

/// One engine op (`web_session_call`) with the JSON text `request`; the reply as JSON, or the
/// reason there is none.
fn engine_op(view: &mut ViewHost, request: &str, width: u32, height: u32) -> std::result::Result<Value, String> {
    let request = std::ffi::CString::new(request).map_err(|_| "the request has a 0 byte".to_owned())?;
    view.session.call_cstr(c"", &request, [width, height]).map_err(|e| e.to_string())
}

/// The HTTP answer of one engine reply of action `webdriver`: `{status, body}` (body: the JSON
/// text of the WebDriver answer), maybe with `navigate`; an `error` reply or one with no status
/// gives 500.
fn webdriver_answer(reply: &Value) -> (wd::Answer, bool) {
    if let Some(message) = reply["error"].as_str() {
        return (wd::engine_failed(message), false);
    }
    match (reply["status"].as_u64(), reply["body"].as_str()) {
        (Some(status), Some(body)) if (100..600).contains(&status) => {
            (wd::Answer::json(status as u16, body.as_bytes().to_vec()), reply["navigate"].is_string())
        }
        _ => (wd::engine_failed("the engine reply has no status and body"), false),
    }
}

fn c_text(p: *const c_char) -> Option<String> {
    if p.is_null() {
        None
    } else {
        // SAFETY: the caller gives a 0-terminated text.
        unsafe { std::ffi::CStr::from_ptr(p) }.to_str().ok().map(str::to_owned)
    }
}

/// One TCP connection attempt to `client` port 9 (discard), on its own thread, at most 1 s, and
/// nothing sent. Reason: iOS asks the person for local network access
/// (`NSLocalNetworkUsageDescription` in `tools/ios/signing/Info.plist`) at the app's first
/// connection to the local network; a listener alone may not ask, and until access is given its
/// answers do not reach the Mac. The result is not used.
fn local_network_probe(client: &str) {
    let Ok(ip) = client.parse::<std::net::Ipv4Addr>() else { return };
    let address = std::net::SocketAddr::from((ip, 9));
    let _ = std::thread::Builder::new().name("bubblepop-local-network".into()).spawn(move || {
        let _ = std::net::TcpStream::connect_timeout(&address, std::time::Duration::from_secs(1));
    });
}

/// Starts the WebDriver endpoint of the test app (launch argument
/// `-BubblePopDangerouslyEnableWebDriverOverNetwork CLIENT`, or loopback with no client):
/// first the engine's gate (action `webdriverStart` of script session `session`, which makes
/// the secret and refuses an address, port or client that its mode does not allow), then the
/// listener on `address`:`port` (it never binds 0.0.0.0). `client` null: the loopback mode.
/// Writes a JSON text to `out` when it fits in `capacity` bytes and answers its length:
/// `{"ok":true,"mode","address","port","secret"}` or `{"ok":false,"error"}`.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_webdriver_start(
    view: &mut ViewHost,
    session: u64,
    address: *const c_char,
    port: u32,
    client: *const c_char,
    out: *mut u8,
    capacity: usize,
) -> usize {
    let answer = (|| -> std::result::Result<Value, String> {
        if view.webdriver.is_some() {
            return Err("the WebDriver endpoint already runs".to_owned());
        }
        let address = c_text(address).ok_or("no address")?;
        let client = if client.is_null() { None } else { Some(c_text(client).ok_or("the client is not UTF-8")?) };
        let port = u16::try_from(port).ok().filter(|p| *p != 0).ok_or("the port is not 1 to 65535")?;
        let ip: std::net::Ipv4Addr = address.parse().map_err(|_| "the address is not an IPv4 address".to_owned())?;
        let reply = engine_op(view, &wd::start_request(session, &address, port, client.as_deref()), 0, 0)?;
        if let Some(message) = reply["error"].as_str() {
            return Err(message.to_owned());
        }
        let secret = reply["secret"].as_str().ok_or("the engine gave no secret")?.to_owned();
        let listener = wd::start(std::net::SocketAddrV4::new(ip, port), wd::Limits::default())
            .map_err(|e| format!("the listener did not start: {e}"))?;
        if let Some(client) = client.as_deref() {
            local_network_probe(client);
        }
        let mode = if client.is_some() { "network" } else { "loopback" };
        view.webdriver = Some(WebDriverEndpoint { listener, session, address: address.clone(), port, client: client.clone(),
            mode, served: 0, refused: 0, navigations: 0 });
        Ok(serde_json::json!({"ok": true, "mode": mode, "address": address, "port": port, "secret": secret}))
    })();
    let value = answer.unwrap_or_else(|e| serde_json::json!({"ok": false, "error": e}));
    copy_out(&serde_json::to_vec(&value).unwrap_or_default(), out, capacity)
}

/// Answers the requests that wait at the WebDriver listener, at most 8 in one call, each by
/// one engine op (action `webdriver`; `width` and `height` as for other ops). Call it from the
/// main thread, where the other engine calls are made. Answers the number of requests
/// answered, or -1 when no endpoint runs.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_webdriver_poll(view: &mut ViewHost, width: u32, height: u32) -> i32 {
    // The script session of the current document (a new one after each navigation).
    let current = view.runtime.session();
    let Some(endpoint) = view.webdriver.as_mut() else { return -1 };
    if let Some(current) = current {
        endpoint.session = current;
    }
    let endpoint = &*endpoint;
    let session = endpoint.session;
    let mut pending = Vec::new();
    while pending.len() < 8 {
        match endpoint.listener.try_next() {
            Some(p) => pending.push(p),
            None => break,
        }
    }
    let (mut served, mut refused, mut navigations) = (0u64, 0u64, 0u64);
    let count = pending.len() as i32;
    for p in pending {
        let answer = match wd::engine_request(session, &p.request) {
            None => {
                refused += 1;
                wd::not_utf8()
            }
            Some(request) => {
                served += 1;
                match engine_op(view, &request, width, height) {
                    Ok(reply) => {
                        let (answer, navigate) = webdriver_answer(&reply);
                        navigations += u64::from(navigate);
                        answer
                    }
                    Err(e) => wd::engine_failed(&e),
                }
            }
        };
        p.answer(answer);
    }
    if let Some(endpoint) = view.webdriver.as_mut() {
        endpoint.served += served;
        endpoint.refused += refused;
        endpoint.navigations += navigations;
    }
    count
}

/// The endpoint's counts as a JSON text, copied to `out` when it fits: `{"mode","port",
/// "served","refused","navigations"}`, or `{}` when no endpoint runs. Answers its length.
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_webdriver_stats(view: &ViewHost, out: *mut u8, capacity: usize) -> usize {
    let value = match &view.webdriver {
        Some(e) => serde_json::json!({"mode": e.mode, "port": e.listener.address().port(),
            "served": e.served, "refused": e.refused, "navigations": e.navigations}),
        None => serde_json::json!({}),
    };
    copy_out(&serde_json::to_vec(&value).unwrap_or_default(), out, capacity)
}

/// Stops the WebDriver listener (its thread ends; a request that waits gets 503).
#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_webdriver_stop(view: &mut ViewHost) {
    drop(view.webdriver.take());
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bpk_view_destroy(view: *mut ViewHost) {
    if !view.is_null() {
        let mut view = unsafe { Box::from_raw(view) };
        // The listener thread first: no request reaches the engine after this.
        drop(view.webdriver.take());
        drop(view.gpu.take());
        // The owned Session now ends with the view, after listener and GPU teardown.
    }
}
