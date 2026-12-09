use serde::Deserialize;
use std::num::NonZeroU64;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, AtomicU8, Ordering};
use std::time::Instant;

// The scene words go to the GPU as raw bytes; the WGSL reads them as little-endian.
#[cfg(not(target_endian = "little"))]
compile_error!("the lean-svg-v1 scene upload assumes a little-endian target");

use crate::RenderEngine;
use crate::frame::{Frame, FrameResult, Payload, PresentationReceipt};
use crate::layers;
use bubblepop_native_core::DeviceLimits;
use bubblepop_native_core::render::{FrameOwner, LayerDeviceState, LayerLimits, LayerRequest};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

pub use bubblepop_native_core::Scene;

#[derive(Clone, Deserialize)]
#[serde(rename_all = "camelCase")]
struct Plan {
    abi: String,
    mode: String,
    format: String,
    width: u32,
    height: u32,
    uniform: Params,
    pipeline: Pipeline,
    bind_group: Binding,
    pass: Pass,
    draw: Draw,
    /// Absent in `svg-layer` (contract 9.9 of the layers record), which has `texture`.
    #[serde(default)]
    surface: Option<Target>,
    /// `svg-layer` only: the usage of the raster texture.
    #[serde(default)]
    texture: Option<TextureUse>,
    /// `composite-window` only: the steps that repeat once for each op.
    #[serde(default)]
    per_op: Option<Vec<String>>,
    commands: Vec<Command>,
}

#[derive(Clone, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "camelCase")]
struct TextureUse {
    usage: Vec<String>,
    depth: u32,
}

#[derive(Clone, Deserialize)]
#[serde(rename_all = "camelCase")]
struct Params {
    float_count: u32,
    bytes: u64,
    offset: u64,
    binding_type: String,
    usage: Vec<String>,
    /// `composite-window` only (contract 9.9).
    #[serde(default)]
    slot_bytes: Option<u64>,
    #[serde(default)]
    dynamic_offset: Option<bool>,
}

#[derive(Clone, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "camelCase")]
struct Pipeline {
    layout: String,
    vertex_entry: String,
    fragment_entry: String,
    topology: String,
    /// `composite-window` only (contract 9.9).
    #[serde(default)]
    blend: Option<serde_json::Value>,
}

#[derive(Clone, Deserialize)]
#[serde(rename_all = "camelCase")]
struct Binding {
    index: u32,
    layout_index: u32,
    binding: u32,
    /// `composite-window` only: the explicit layout (contract 9.9).
    #[serde(default)]
    entries: Option<serde_json::Value>,
}

#[derive(Clone, Deserialize)]
struct Pass {
    clear: [f64; 4],
    load: String,
    store: String,
}

#[derive(Clone, Deserialize)]
#[serde(rename_all = "camelCase")]
struct Draw {
    vertex_count: u32,
    instance_count: u32,
    first_vertex: u32,
    first_instance: u32,
}

#[derive(Clone, Deserialize)]
#[serde(rename_all = "camelCase")]
struct Target {
    alpha_mode: String,
    usage: Vec<String>,
}

#[derive(Clone, Copy, Deserialize, PartialEq, Eq, Debug)]
#[serde(rename_all = "camelCase")]
enum Command {
    /// `composite-window` only: the `perOp` steps, once for each op.
    PerOp,
    BeginPass,
    SetPipeline,
    SetBindGroup,
    Draw,
    EndPass,
    Submit,
    Present,
}

/// A storage buffer kept from frame to frame. It grows when a scene needs more
/// bytes and never shrinks. Only the first `bytes` of the frame are bound, so
/// `arrayLength` in the shader sees the scene's own length, not the capacity.
struct KeptBuffer {
    buffer: wgpu::Buffer,
    capacity: u64,
}

/// The bind group of the last frame, with the byte lengths it binds. It is
/// valid only for the current pipeline and the current kept buffers.
struct KeptGroup {
    data_bytes: u64,
    tile_bytes: u64,
    group: wgpu::BindGroup,
}

/// The inputs of `RenderPlan.request` that change between frames. The mode,
/// format and device limits are fixed for one `Gpu`.
#[derive(Clone, Copy, PartialEq, Eq)]
struct PlanKey {
    width: u32,
    height: u32,
    floats: u32,
}

struct CompiledPipeline {
    descriptor: Pipeline,
    wgsl: String,
    /// `Scene::kinds` and `Scene::form` of the text (issue 1495).
    kinds: u32,
    form: u32,
    handle: wgpu::RenderPipeline,
}

impl CompiledPipeline {
    /// True when this pipeline draws `scene` with `descriptor` as the engine's own text would:
    /// the same text, or (no test change) a text of the same form whose kinds hold the scene's.
    /// A pipeline of the warm thread has a descriptor with the entries and topology of the
    /// engine's plan only (`take_warmed`), so only those are compared for it.
    fn draws(&self, descriptor: &Pipeline, scene: &Scene, exact_only: bool) -> bool {
        let same_descriptor = if self.descriptor.layout == "warm" {
            self.descriptor.vertex_entry == descriptor.vertex_entry
                && self.descriptor.fragment_entry == descriptor.fragment_entry
                && self.descriptor.topology == descriptor.topology
                && descriptor.blend.is_none()
        } else {
            self.descriptor == *descriptor
        };
        same_descriptor
            && (self.wgsl == scene.wgsl
                || (!exact_only
                    && scene.form != u32::MAX
                    && self.form == scene.form
                    && bubblepop_native_core::kinds_cover(self.kinds, scene.kinds)))
    }
}

/// Scene pipelines held besides the current one: a scene whose kinds a held pipeline covers
/// draws with it and compiles nothing (issue 1495).
const HELD_SCENE_PIPELINES: usize = 6;

/// A pipeline compiled on the thread of `Gpu::warm_pipelines`: kept for the first frame that it
/// covers (`raster`: a layer raster pipeline, else a scene pipeline).
pub struct Warmed {
    pub raster: bool,
    pub grouped: bool,
    pub form: u32,
    pub kinds: u32,
    pub text: String,
    pub pipeline: wgpu::RenderPipeline,
}

/// The pipelines that the warm thread has finished, in the order it made them.
pub type WarmShelf = Arc<std::sync::Mutex<Vec<Warmed>>>;

/// The time split of the last `Gpu::present` call, in milliseconds, and the
/// bytes it wrote. A stage that the call did not reach (an early return, for
/// example an outdated surface) stays 0.
///
/// - `plan_ms`: the scene check (`is_finite` over every data word), the plan
///   lookup or the engine call that makes a new plan, the surface configure and
///   pipeline creation when they run, and the pop of the validation error scope
///   at the end (`pollster::block_on`, which waits for the device).
/// - `upload_ms`: buffer growth (`keep_buffer`), the two `queue.write_buffer`
///   calls and bind group creation when it runs.
/// - `acquire_ms`: `surface.get_current_texture()`. On Metal this waits for a
///   free drawable, so it holds the wait for the display.
/// - `encode_ms`: the texture view, the command encoder and the plan's commands,
///   without the time of submit and present.
/// - `submit_ms`: `queue.submit`.
/// - `present_ms`: `texture.present()`.
/// - `data_bytes`, `tile_bytes`: the bytes of the two `write_buffer` calls.
/// - `gpu_pass_ms`: GPU time of the render pass, from two timestamp queries, of the
///   last valid sample (at most one frame each `PASS_TIMER_PERIOD`, read back
///   without a wait some frames later); -1 when the device has no timestamp
///   queries, the timer is off, or no valid sample has been read yet.
/// - `gpu_pass_chosen`, `gpu_pass_samples`, `gpu_pass_rejects`,
///   `gpu_pass_map_failures`, `gpu_pass_reject_zero`, `gpu_pass_reject_max`,
///   `gpu_pass_reject_order`: the `PassTimerCounts` since the timer was made
///   (0 when there is no timer).
/// - `gpu_pass_order_ms`: begin minus end, in ms, of the last pair rejected with
///   `PassReject::Order` (`PassTimer::last_order_ms`); 0 when there is none.
///
/// No path skips the upload: both buffers are written on every drawn frame.
#[derive(Clone, Copy, Default)]
pub struct FrameTiming {
    pub plan_ms: f64,
    pub upload_ms: f64,
    pub acquire_ms: f64,
    pub encode_ms: f64,
    pub submit_ms: f64,
    pub present_ms: f64,
    pub data_bytes: f64,
    pub tile_bytes: f64,
    pub gpu_pass_ms: f64,
    pub gpu_pass_chosen: f64,
    pub gpu_pass_samples: f64,
    pub gpu_pass_rejects: f64,
    pub gpu_pass_map_failures: f64,
    pub gpu_pass_reject_zero: f64,
    pub gpu_pass_reject_max: f64,
    pub gpu_pass_reject_order: f64,
    pub gpu_pass_order_ms: f64,
}

impl FrameTiming {
    fn with_timer(mut self, timer: Option<&PassTimer>) -> Self {
        self.gpu_pass_ms = timer.map_or(-1.0, |timer| timer.last_ms);
        let counts = timer.map(|timer| timer.counts).unwrap_or_default();
        self.gpu_pass_chosen = counts.chosen as f64;
        self.gpu_pass_samples = counts.samples as f64;
        self.gpu_pass_rejects = counts.rejects as f64;
        self.gpu_pass_map_failures = counts.map_failures as f64;
        self.gpu_pass_reject_zero = counts.reject_zero as f64;
        self.gpu_pass_reject_max = counts.reject_max as f64;
        self.gpu_pass_reject_order = counts.reject_order as f64;
        self.gpu_pass_order_ms = timer.map_or(0.0, |timer| timer.last_order_ms);
        self
    }
}

fn ms_since(start: Instant) -> f64 {
    start.elapsed().as_secs_f64() * 1000.0
}

/// At most one frame in this wall time has its render pass timed on the GPU.
/// A time, not a frame count: at 8 frames per second a count of 60 gave one
/// sample in 7.5 s.
const PASS_TIMER_PERIOD: std::time::Duration = std::time::Duration::from_millis(500);
const READBACK_IDLE: u8 = 0;
const READBACK_WAITING: u8 = 1;
const READBACK_READY: u8 = 2;
const READBACK_FAILED: u8 = 3;

/// The counts of a `PassTimer` since it was made.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct PassTimerCounts {
    /// Frames chosen for measurement (their pass had timestamp writes).
    pub chosen: u64,
    /// Readbacks that gave a valid pair of timestamps; each one set `last_ms`.
    pub samples: u64,
    /// Readbacks with a pair that is not valid: a word is 0 or `u64::MAX`
    /// (Metal writes `MTLCounterErrorValue`, all bits set, for a sample that
    /// the GPU did not take), or end < begin. `last_ms` does not change.
    /// `rejects = reject_zero + reject_max + reject_order`.
    pub rejects: u64,
    /// `map_async` callbacks with an error.
    pub map_failures: u64,
    /// Rejects with `PassReject::Zero`.
    pub reject_zero: u64,
    /// Rejects with `PassReject::Max`.
    pub reject_max: u64,
    /// Rejects with `PassReject::Order`.
    pub reject_order: u64,
}

/// The reason a resolved pair of timestamps is not valid.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PassReject {
    /// A word is `u64::MAX` (Metal's `MTLCounterErrorValue`). Checked first.
    Max,
    /// A word is 0 and no word is `u64::MAX`.
    Zero,
    /// Both words are valid and end < begin.
    Order,
}

/// GPU time of the render pass from two timestamp queries (`Features::TIMESTAMP_QUERY`).
/// The timestamps of a measured frame are resolved and copied to `readback` in the
/// frame's own command buffer; `readback` is mapped after the submit and read at the
/// start of a later frame, with `PollType::Poll`, which does not wait. A frame is
/// measured only when no readback is outstanding, so `readback` is never mapped while
/// a submit uses it. Made only on iOS, or when `FOAFNAUT_NATIVE_GPU_PASS_TIME` is set.
/// `counts.chosen - samples - rejects - map_failures` is the number of readbacks
/// still outstanding (0 or 1); when `chosen` stops while frames are drawn, the
/// map callback has not run.
pub struct PassTimer {
    queries: wgpu::QuerySet,
    resolve: wgpu::Buffer,
    readback: wgpu::Buffer,
    /// Nanoseconds for one timestamp tick (`Queue::get_timestamp_period`).
    period_ns: f64,
    last_chosen: Option<Instant>,
    state: Arc<AtomicU8>,
    /// The GPU time of the last valid sample, in ms; -1 before the first one.
    pub last_ms: f64,
    /// Begin minus end, in ms, of the last pair rejected with `PassReject::Order`;
    /// 0 before the first one. It shows whether such rejects are a fixed offset.
    pub last_order_ms: f64,
    pub counts: PassTimerCounts,
}

/// The pass time in ms of one resolved pair, or the reason the pair is not valid
/// (see `PassTimerCounts::rejects`).
pub fn pass_sample(begin: u64, end: u64, period_ns: f64) -> std::result::Result<f64, PassReject> {
    if begin == u64::MAX || end == u64::MAX {
        return Err(PassReject::Max);
    }
    if begin == 0 || end == 0 {
        return Err(PassReject::Zero);
    }
    if end < begin {
        return Err(PassReject::Order);
    }
    Ok((end - begin) as f64 * period_ns / 1.0e6)
}

/// Begin minus end in ms of a pair with end < begin (`PassReject::Order`); 0 otherwise.
pub fn order_ms(begin: u64, end: u64, period_ns: f64) -> f64 {
    begin.saturating_sub(end) as f64 * period_ns / 1.0e6
}

/// `pass_sample` without the reason (tests).
#[cfg(test)]
pub fn pass_ms(begin: u64, end: u64, period_ns: f64) -> Option<f64> {
    pass_sample(begin, end, period_ns).ok()
}

impl PassTimer {
    pub fn new(device: &wgpu::Device, queue: &wgpu::Queue) -> Self {
        let bytes = 2 * wgpu::QUERY_SIZE as u64;
        PassTimer {
            queries: device.create_query_set(&wgpu::QuerySetDescriptor {
                label: None,
                ty: wgpu::QueryType::Timestamp,
                count: 2,
            }),
            resolve: device.create_buffer(&wgpu::BufferDescriptor {
                label: None,
                size: bytes,
                usage: wgpu::BufferUsages::QUERY_RESOLVE | wgpu::BufferUsages::COPY_SRC,
                mapped_at_creation: false,
            }),
            readback: device.create_buffer(&wgpu::BufferDescriptor {
                label: None,
                size: bytes,
                usage: wgpu::BufferUsages::MAP_READ | wgpu::BufferUsages::COPY_DST,
                mapped_at_creation: false,
            }),
            period_ns: f64::from(queue.get_timestamp_period()),
            last_chosen: None,
            state: Arc::new(AtomicU8::new(READBACK_IDLE)),
            last_ms: -1.0,
            last_order_ms: 0.0,
            counts: PassTimerCounts::default(),
        }
    }

    /// Reads a finished readback, if there is one, with no wait. True when the
    /// frame drawn at `now` is to be measured.
    pub fn collect_and_choose(&mut self, device: &wgpu::Device, now: Instant) -> bool {
        if self.state.load(Ordering::Acquire) == READBACK_WAITING {
            // A poll error leaves the readback waiting; the next frame polls again.
            let _ = device.poll(wgpu::PollType::Poll);
        }
        match self.state.load(Ordering::Acquire) {
            READBACK_READY => {
                let (begin, end) = {
                    let view = self.readback.get_mapped_range(..);
                    let word = |at: usize| {
                        let mut bytes = [0u8; 8];
                        bytes.copy_from_slice(&view[at..at + 8]);
                        u64::from_le_bytes(bytes)
                    };
                    (word(0), word(8))
                };
                self.readback.unmap();
                match pass_sample(begin, end, self.period_ns) {
                    Ok(ms) => {
                        self.last_ms = ms;
                        self.counts.samples += 1;
                    }
                    Err(reason) => {
                        self.counts.rejects += 1;
                        match reason {
                            PassReject::Zero => self.counts.reject_zero += 1,
                            PassReject::Max => self.counts.reject_max += 1,
                            PassReject::Order => {
                                self.counts.reject_order += 1;
                                self.last_order_ms = order_ms(begin, end, self.period_ns);
                            }
                        }
                    }
                }
                self.state.store(READBACK_IDLE, Ordering::Release);
            }
            READBACK_FAILED => {
                self.counts.map_failures += 1;
                self.state.store(READBACK_IDLE, Ordering::Release);
            }
            _ => {}
        }
        if self.state.load(Ordering::Acquire) != READBACK_IDLE
            || self
                .last_chosen
                .is_some_and(|at| now.duration_since(at) < PASS_TIMER_PERIOD)
        {
            return false;
        }
        self.last_chosen = Some(now);
        self.counts.chosen += 1;
        true
    }

    /// The timestamp writes of a measured pass: begin at index 0, end at index 1.
    pub fn timestamp_writes(&self) -> wgpu::RenderPassTimestampWrites<'_> {
        wgpu::RenderPassTimestampWrites {
            query_set: &self.queries,
            beginning_of_pass_write_index: Some(0),
            end_of_pass_write_index: Some(1),
        }
    }

    /// The timestamp writes of one pass in a run of passes measured as one span: begin
    /// at index 0 on the first pass, end at index 1 on the last. None for a pass that is
    /// neither (compositor layers: the raster passes of a frame).
    #[allow(dead_code)] // used by the compositor layers of the iOS view host
    pub fn span_writes(
        &self,
        first: bool,
        last: bool,
    ) -> Option<wgpu::RenderPassTimestampWrites<'_>> {
        (first || last).then(|| wgpu::RenderPassTimestampWrites {
            query_set: &self.queries,
            beginning_of_pass_write_index: first.then_some(0),
            end_of_pass_write_index: last.then_some(1),
        })
    }

    /// Resolves the two timestamps and copies them to `readback`. Encode after
    /// the measured pass ends, in the same command buffer.
    pub fn encode_resolve(&self, encoder: &mut wgpu::CommandEncoder) {
        encoder.resolve_query_set(&self.queries, 0..2, &self.resolve, 0);
        encoder.copy_buffer_to_buffer(
            &self.resolve,
            0,
            &self.readback,
            0,
            Some(2 * wgpu::QUERY_SIZE as u64),
        );
    }

    /// Asks for the readback of a measured frame. Call after the submit.
    pub fn request_readback(&self) {
        self.state.store(READBACK_WAITING, Ordering::Release);
        let state = Arc::clone(&self.state);
        self.readback
            .map_async(wgpu::MapMode::Read, .., move |result| {
                let next = if result.is_ok() {
                    READBACK_READY
                } else {
                    READBACK_FAILED
                };
                state.store(next, Ordering::Release);
            });
    }
}

/// A test-only change of the engine's scene shader (iOS launch argument
/// `-BubblePopShaderTest <name>`). Each variant removes part of the fragment work,
/// so that one install on a device can split the GPU time of a frame. A frame
/// drawn with a variant is not a correct picture, and its frame rate is not a
/// frame rate of the product.
///
/// The change is a text substitution on the WGSL from Lean (`sceneShader` in
/// `labs/demos/foafnaut/SVG.lean`). It finds fixed text; when a text is not
/// found, `apply` gives the reason and the host uses the shader unchanged.
/// Every variant keeps a use of both bindings (`params` and `tiles`), because the
/// pipeline layout is derived from the shader (`layout: None`).
// Only the iOS view host sets a shader test; the desktop host has no option for it.
#[cfg_attr(not(target_os = "ios"), allow(dead_code))]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ShaderTest {
    /// The fragment returns a constant colour and calls no `samplePixel`.
    Flat,
    /// `samplePixel` returns the background after the tile, band, cell and list
    /// bounds, before the group arrays and the item loop.
    TileOnly,
    /// `samplePixel` declares the group arrays, writes and reads them with an
    /// index from `tiles`, and returns with no item loop. Grouped shader only.
    ArraysOnly,
    /// The group arrays have 9, 8 and 8 entries in place of 65, 64 and 64.
    /// Grouped shader only. A scene with more than 8 nested opacity groups draws
    /// wrong.
    Depth8,
    /// The fragment returns its first sample `s0`: one `samplePixel` call for
    /// each pixel in place of 4 or 16.
    OneSample,
}

const SHADER_FRAGMENT_HEAD: &str =
    "@fragment fn fragment(@builtin(position) pixel:vec4f)->@location(0) vec4f {";
const SHADER_SAMPLE_HEAD: &str = "fn samplePixel(pixel:vec4f)->vec4f {";
const SHADER_BOUNDS_END: &str = "let refBase=listBase+tiles[3u+across*down];";
const SHADER_GROUP_ARRAYS: &str =
    "var groups:array<vec4f,65>;var ids:array<u32,64>;var alphas:array<f32,64>;";
const SHADER_GROUP_ARRAYS_8: &str =
    "var groups:array<vec4f,9>;var ids:array<u32,8>;var alphas:array<f32,8>;";
const SHADER_GROUP_START: &str = "groups[0]=vec4f(1.0);";

/// The byte offset of the only occurrence of `pattern` in `text`.
fn shader_find_once(text: &str, pattern: &str) -> Option<usize> {
    let first = text.find(pattern)?;
    text[first + pattern.len()..]
        .find(pattern)
        .is_none()
        .then_some(first)
}

#[cfg_attr(not(target_os = "ios"), allow(dead_code))]
impl ShaderTest {
    pub const ALL: [ShaderTest; 5] = [
        ShaderTest::Flat,
        ShaderTest::TileOnly,
        ShaderTest::ArraysOnly,
        ShaderTest::Depth8,
        ShaderTest::OneSample,
    ];

    pub fn from_name(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|test| test.name() == name)
    }

    pub fn name(self) -> &'static str {
        match self {
            ShaderTest::Flat => "flat",
            ShaderTest::TileOnly => "tile-only",
            ShaderTest::ArraysOnly => "arrays-only",
            ShaderTest::Depth8 => "depth8",
            ShaderTest::OneSample => "one-sample",
        }
    }

    /// What the changed shader does, for the console line of the host.
    pub fn note(self) -> &'static str {
        match self {
            ShaderTest::Flat => "fragment returns a constant colour; no samplePixel call",
            ShaderTest::TileOnly => {
                "samplePixel returns the background after the tile and list bounds"
            }
            ShaderTest::ArraysOnly => "samplePixel uses the group arrays and returns; no item loop",
            ShaderTest::Depth8 => {
                "group arrays 9/8/8; a scene with more than 8 nested opacity groups draws wrong"
            }
            ShaderTest::OneSample => "fragment returns s0; one samplePixel call for each pixel",
        }
    }

    /// The changed shader, or the reason that `wgsl` was not changed.
    pub fn apply(self, wgsl: &str) -> std::result::Result<String, &'static str> {
        let fragment = shader_find_once(wgsl, SHADER_FRAGMENT_HEAD)
            .ok_or("fragment function text not found")?;
        let fragment_body = fragment + SHADER_FRAGMENT_HEAD.len();
        if wgsl[fragment_body..].contains("fn ") || !wgsl.trim_end().ends_with('}') {
            return Err("fragment function is not the last function");
        }
        let sample = shader_find_once(wgsl, SHADER_SAMPLE_HEAD)
            .ok_or("samplePixel function text not found")?;
        if sample > fragment
            || wgsl[sample + SHADER_SAMPLE_HEAD.len()..fragment].contains("fn ")
            || !wgsl[..fragment].trim_end().ends_with('}')
        {
            return Err("samplePixel is not the function before the fragment function");
        }
        // Cuts samplePixel after `at` (an offset inside it): `tail` is its last statement.
        let cut_sample = |at: usize, tail: &str| -> String {
            format!("{}{tail}}}\n{}", &wgsl[..at], &wgsl[fragment..])
        };
        let within_sample = |at: usize| sample < at && at < fragment;
        match self {
            ShaderTest::Flat => Ok(format!(
                "{}{SHADER_FRAGMENT_HEAD}return select(vec4f(0.5,0.5,0.5,1.0),vec4f(0.0),\
                 arrayLength(&params.rows)==0u&&arrayLength(&tiles)==0u);}}\n",
                &wgsl[..fragment]
            )),
            ShaderTest::OneSample => {
                let body = &wgsl[fragment_body..];
                // The loop form (issue 1495): the offsets, then one call with the first offset.
                if body.starts_with("let offsets=") {
                    let end = body.find(';').ok_or("let offsets= has no end")?;
                    return Ok(format!(
                        "{}{SHADER_FRAGMENT_HEAD}{}return samplePixel(vec4f(pixel.xy+offsets[0],0.0,1.0));}}\n",
                        &wgsl[..fragment],
                        &body[..=end]
                    ));
                }
                if !body.starts_with("let s0=") {
                    return Err("fragment does not start with let s0= or let offsets=");
                }
                let end = body.find(';').ok_or("let s0= has no end")?;
                Ok(format!(
                    "{}{SHADER_FRAGMENT_HEAD}{}return s0;}}\n",
                    &wgsl[..fragment],
                    &body[..=end]
                ))
            }
            ShaderTest::TileOnly => {
                let at = shader_find_once(wgsl, SHADER_BOUNDS_END)
                    .ok_or("tile and list bounds text not found")?
                    + SHADER_BOUNDS_END.len();
                if !within_sample(at) {
                    return Err("tile and list bounds are not in samplePixel");
                }
                // The condition reads the bounds, so that the compiler keeps their loads;
                // it is false for every scene.
                Ok(cut_sample(
                    at,
                    "return select(vec4f(rgb,1.0),vec4f(0.0),\
                     (listEnd^refBase^cell^tiles[3u+tile])==0xffffffffu);",
                ))
            }
            ShaderTest::ArraysOnly => {
                let arrays = format!("{SHADER_GROUP_ARRAYS}{SHADER_GROUP_START}");
                let at = shader_find_once(wgsl, &arrays)
                    .ok_or("group arrays not found (shader without opacity groups)")?
                    + arrays.len();
                if !within_sample(at) {
                    return Err("group arrays are not in samplePixel");
                }
                // The index comes from the tile list, so the arrays are kept in memory.
                // alphas holds 0 or 1, so the factor is 1 and the colour is the background.
                Ok(cut_sample(
                    at,
                    "let probe=min(tiles[3u+tile],64u);ids[probe%64u]=listEnd;\
                     alphas[probe%64u]=1.0;\
                     groups[probe]=groups[0]*max(alphas[ids[probe%64u]%64u],1.0);\
                     return groups[probe];",
                ))
            }
            ShaderTest::Depth8 => {
                let at = shader_find_once(wgsl, SHADER_GROUP_ARRAYS)
                    .ok_or("group arrays not found (shader without opacity groups)")?;
                if !within_sample(at) {
                    return Err("group arrays are not in samplePixel");
                }
                Ok(wgsl.replacen(SHADER_GROUP_ARRAYS, SHADER_GROUP_ARRAYS_8, 1))
            }
        }
    }
}

pub struct Gpu<'window> {
    surface: wgpu::Surface<'window>,
    device: wgpu::Device,
    queue: wgpu::Queue,
    format: wgpu::TextureFormat,
    /// The surface's composite alpha mode: `Opaque` where offered (Metal, desktop Vulkan);
    /// otherwise `Inherit` or the first mode offered. Android's Vulkan surfaces on Mali offer only
    /// `Inherit` (moto g06, 2026-12-07: "native surface cannot present opaque frames"); every frame
    /// is drawn fully opaque, so the result on screen is the same.
    alpha: wgpu::CompositeAlphaMode,
    config: Option<wgpu::SurfaceConfiguration>,
    pipeline: Option<CompiledPipeline>,
    /// Other scene pipelines made before (`HELD_SCENE_PIPELINES`), newest last.
    held_pipelines: Vec<CompiledPipeline>,
    /// The pipelines that the warm thread finished and no frame took yet.
    warmed: WarmShelf,
    /// The last plan from Lean and the inputs it was made for. `RenderPlan.request`
    /// is a pure function of those inputs, so a frame with the same inputs uses it
    /// without another engine call.
    plan: Option<(PlanKey, Plan)>,
    data: Option<KeptBuffer>,
    tiles: Option<KeptBuffer>,
    group: Option<KeptGroup>,
    trace: bool,
    /// The time split of the last `present` call.
    pub last_timing: FrameTiming,
    timer: Option<PassTimer>,
    /// A test-only shader change (`ShaderTest`); None for the product.
    pub shader_test: Option<ShaderTest>,
    /// The result of `shader_test` on the last shader made: (applied, note or reason).
    pub shader_test_result: Option<(bool, &'static str)>,
    /// `desired_maximum_frame_latency` of the surface: 1, 2 or 3. Default 1 (the
    /// desktop host). See `set_frame_latency`.
    frame_latency: u32,
    /// Compositor layers (iOS `-BubblePopLayers 1`): made at the first composite frame.
    pub layers: Option<layers::Compositor>,
    /// Page WebGPU and WebGL objects of each page session (issue 1311): the replay of the
    /// `gpu` commands of script turns (`replay_page_gpu`), drawn into the pixel rasters of
    /// composite frames (`pageGpuCanvases`).
    pub page_gpu: crate::page_gpu::PageGpu,
    /// The engine session of the frames (`bind_frame_owner`): the key of the page GPU tables
    /// that a composite frame's `pageGpuCanvases` name.
    page_gpu_owner: Option<bubblepop_native_core::SessionId>,
    /// The texture pool bound for the compositor (`set_texture_pool`); 0, no pool.
    pool_budget: u64,
    /// The layer render plans from Lean, by their inputs (`layer_plan`).
    layer_plans: Vec<(LayerPlanKey, Plan)>,
    /// The last composite actually submitted on this owner's current surface.
    presented_composite: PresentationReceipt,
    /// A malformed composite can be refused before a compositor exists.
    decode_refused: bool,
    /// `wgpu::util::pipeline_cache_key` of the adapter when the device has
    /// `Features::PIPELINE_CACHE` (Vulkan); None otherwise.
    pipeline_cache_key: Option<String>,
    /// The Vulkan pipeline cache and its file (`use_pipeline_cache_dir`), and the
    /// `PIPELINES_MADE` count at its last save.
    pipeline_cache: Option<(wgpu::PipelineCache, std::path::PathBuf, u64)>,
    /// The thread of `warm_pipelines`. A frame does not wait for it: it takes the pipelines it
    /// has finished (`warmed`) and compiles its own small one when none covers it.
    warm: Option<std::thread::JoinHandle<()>>,
    /// Bytes of the pipeline cache file read at start (`use_pipeline_cache_dir`): 0 on the first
    /// start after an install (the driver compiles every pipeline), None with no cache.
    pub pipeline_cache_read: Option<usize>,
}

/// What `Gpu::present_composite` did.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CompositeOutcome {
    /// The frame was drawn, submitted and presented.
    Presented,
    /// The surface gave no drawable; nothing was encoded (as `present` answering false).
    NoDrawable,
    /// The exact composite is already shown on this owner/target; no submit.
    Same,
}

impl CompositeOutcome {
    /// This request's image is visible, including an exact held presentation.
    pub fn satisfied(self) -> bool {
        self != Self::NoDrawable
    }

    /// A physical frame was submitted and presented during this call.
    pub fn submitted(self) -> bool {
        self == Self::Presented
    }
}

/// The inputs of one layer render plan: mode, width, height, floatCount.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct LayerPlanKey {
    composite: bool,
    width: u32,
    height: u32,
    floats: u32,
}

/// The plans kept, at most; the oldest goes first.
const LAYER_PLANS: usize = 32;

/// The uniform slot of the composite pass (contract 9.9): 2 for each op.
pub const COMPOSITE_SLOT_FLOATS: u32 = 64;

/// Checks a layer render plan from Lean against contract 9.9 of
/// `docs/designissues/2026-12-03-gpu-compositor-layers.md`: `svg-layer` (`composite` false)
/// or `composite-window`, for `size`, `floats` and the requested surface `format` (the
/// layer format is always `rgba8unorm`). All the plan reading of the two modes is here, so
/// that a change of fields touches one place.
fn check_layer_plan(
    plan: &Plan,
    composite: bool,
    format: &str,
    size: [u32; 2],
    floats: u32,
) -> Result<()> {
    let common = plan.abi == "lean-render-plan-v1"
        && [plan.width, plan.height] == size
        && plan.uniform.float_count == floats
        && plan.uniform.bytes == u64::from(floats) * 4
        && plan.uniform.offset == 0
        && plan.pipeline.topology == "triangle-list"
        && plan.pass.load == "clear"
        && plan.pass.store == "store"
        && plan.draw.instance_count == 1
        && plan.draw.first_vertex == 0
        && plan.draw.first_instance == 0;
    let fits = if composite {
        let over =
            serde_json::json!({"src": "one", "dst": "one-minus-src-alpha", "operation": "add"});
        let entries = serde_json::json!([
            {"binding": 0, "type": "texture", "sampleType": "float", "viewDimension": "2d"},
            {"binding": 1, "type": "sampler", "filter": "linear", "address": "clamp-to-edge"},
            {"binding": 2, "type": "uniform", "dynamicOffset": true, "size": 64},
            {"binding": 3, "type": "uniform", "dynamicOffset": true, "size": 16}
        ]);
        plan.mode == "composite-window"
            && plan.format == format
            && floats > 0
            && floats.is_multiple_of(2 * COMPOSITE_SLOT_FLOATS)
            && plan.uniform.binding_type == "uniform"
            && plan.uniform.usage == ["uniform", "copy-dst"]
            && plan.uniform.slot_bytes == Some(u64::from(COMPOSITE_SLOT_FLOATS) * 4)
            && plan.uniform.dynamic_offset == Some(true)
            && plan.pipeline.layout == "explicit"
            && plan.pipeline.blend == Some(serde_json::json!({"color": over, "alpha": over}))
            && plan.bind_group.index == 0
            && plan.bind_group.entries == Some(entries)
            && plan.draw.vertex_count == 6
            && plan.surface.as_ref().is_some_and(|surface| {
                surface.alpha_mode == "opaque" && surface.usage == ["render-attachment"]
            })
            && plan.per_op.as_deref()
                == Some(
                    &[
                        "setScissor".to_owned(),
                        "setBindGroup".to_owned(),
                        "draw".to_owned(),
                    ][..],
                )
            && plan.commands
                == [
                    Command::BeginPass,
                    Command::SetPipeline,
                    Command::PerOp,
                    Command::EndPass,
                    Command::Submit,
                    Command::Present,
                ]
    } else {
        plan.mode == "svg-layer"
            && plan.format == "rgba8unorm"
            && plan.uniform.binding_type == "read-only-storage"
            && plan.uniform.usage == ["storage", "copy-dst"]
            && plan.pipeline.layout == "auto"
            && plan.pass.clear == [0.0; 4]
            && plan.texture.as_ref().is_some_and(|texture| {
                texture.usage == ["render-attachment", "texture-binding"] && texture.depth == 1
            })
            && plan.surface.is_none()
            && plan.commands
                == [
                    Command::BeginPass,
                    Command::SetPipeline,
                    Command::SetBindGroup,
                    Command::Draw,
                    Command::EndPass,
                ]
    };
    if !(common && fits) {
        let mode = if composite {
            "composite-window"
        } else {
            "svg-layer"
        };
        return Err(format!("unsupported or inconsistent {mode} render plan").into());
    }
    Ok(())
}

impl Plan {
    fn raster_plan(&self) -> layers::RasterPlan {
        layers::RasterPlan {
            group_index: self.bind_group.index,
            layout_index: self.bind_group.layout_index,
            binding: self.bind_group.binding,
            vertex_entry: self.pipeline.vertex_entry.clone(),
            fragment_entry: self.pipeline.fragment_entry.clone(),
            vertex_count: self.draw.vertex_count,
            instance_count: self.draw.instance_count,
        }
    }

    fn composite_plan(&self) -> layers::CompositePlan {
        layers::CompositePlan {
            vertex_entry: self.pipeline.vertex_entry.clone(),
            fragment_entry: self.pipeline.fragment_entry.clone(),
        }
    }
}

/// Read and validate the engine's layer plan at the shared GPU boundary.
fn query_layer_plan(
    engine: &dyn RenderEngine,
    limits: &DeviceLimits,
    composite: bool,
    format: &std::ffi::CStr,
    size: [u32; 2],
    floats: u32,
) -> Result<Plan> {
    let mode = if composite {
        c"composite-window"
    } else {
        c"svg-layer"
    };
    let plan: Plan =
        serde_json::from_value(engine.render_plan(mode, format, size, floats, limits)?)?;
    check_layer_plan(&plan, composite, format.to_str()?, size, floats)?;
    Ok(plan)
}

/// The validated raster plan for callers using the compositor without a window.
/// It uses the same engine operation and validation as `Gpu::present_composite`.
pub fn raster_plan(
    engine: &dyn RenderEngine,
    limits: &DeviceLimits,
    size: [u32; 2],
    floats: u32,
) -> Result<layers::RasterPlan> {
    Ok(query_layer_plan(engine, limits, false, c"rgba8unorm", size, floats)?.raster_plan())
}

/// The validated composition plan for an offscreen or platform-owned target.
pub fn composite_plan(
    engine: &dyn RenderEngine,
    limits: &DeviceLimits,
    format: &std::ffi::CStr,
    size: [u32; 2],
    floats: u32,
) -> Result<layers::CompositePlan> {
    Ok(query_layer_plan(engine, limits, true, format, size, floats)?.composite_plan())
}

impl<'window> Gpu<'window> {
    /// The frame latency that the next surface configuration uses.
    #[allow(dead_code)] // read by the iOS view host only
    pub fn frame_latency(&self) -> u32 {
        self.frame_latency
    }

    /// Replays the page GPU commands of one script turn of engine session `owner` (`gpu`, of page
    /// session `gpuPage`; issue https://github.com/danbri/factoidal-core/issues/1311) on this device. The answer is the
    /// readbacks for Lean (`scriptSession` action `gpuRead`, field `results`); empty when the
    /// commands asked for none.
    pub fn replay_page_gpu(&mut self, owner: &bubblepop_native_core::SessionId, page: u64,
        commands: &[serde_json::Value]) -> Vec<serde_json::Value> {
        self.page_gpu.replay(&self.device, &self.queue, owner, page, commands)
    }

    /// Sets `desired_maximum_frame_latency` of the surface to `latency` (1, 2 or 3)
    /// and makes the next `configure` call configure the surface again. Another
    /// value changes nothing and gives false.
    ///
    /// Cost of a value above 1: one more frame can wait in the queue, so the picture
    /// on the screen is up to one display interval later after an input. Gain, measured
    /// on an iPhone on 2026-12-03 (ident page, medians of one-second records): with 1
    /// (two drawables) the frame took two display intervals (33.2 ms, 25.8 frames per
    /// second) at scale 3 and at scale 2, because the engine call and the wait for the
    /// drawable ran in sequence on the main thread (engine 17.8 ms, wait 16.6 ms at
    /// scale 3). With 2: scale 3 35.8 frames per second (frame 24.8 ms, engine 14.3 ms,
    /// wait 13.0 ms); scale 2 49.8 frames per second (frame 16.5 ms, engine 9.5 ms,
    /// wait 4.8 ms). The iOS view host uses 2.
    /// The bound of the pool of released raster textures, in bytes (0: no pool; at most
    /// `layers::POOL_BUDGET_MAX_BYTES`), for the compositor now and the one made later.
    #[allow(dead_code)] // called by the iOS view host only
    pub fn set_texture_pool(&mut self, bytes: u64) -> u64 {
        self.pool_budget = bytes.min(layers::POOL_BUDGET_MAX_BYTES);
        if let Some(compositor) = self.layers.as_mut() {
            compositor.set_pool_budget(self.pool_budget);
        }
        self.pool_budget
    }

    #[allow(dead_code)] // called by the iOS view host only
    pub fn set_frame_latency(&mut self, latency: u32) -> bool {
        if !(1..=3).contains(&latency) {
            return false;
        }
        if latency != self.frame_latency {
            self.frame_latency = latency;
            self.invalidate_surface();
        }
        true
    }

    pub fn from_surface(instance: wgpu::Instance, surface: wgpu::Surface<'window>) -> Result<Self> {
        let trace = std::env::var_os("FOAFNAUT_NATIVE_GPU_TRACE").is_some();
        if trace {
            eprintln!("native GPU: opening surface");
        }
        let adapter = pollster::block_on(instance.request_adapter(&wgpu::RequestAdapterOptions {
            compatible_surface: Some(&surface),
            power_preference: wgpu::PowerPreference::HighPerformance,
            ..Default::default()
        }))?;
        #[cfg(target_os = "ios")]
        {
            let info = adapter.get_info();
            eprintln!(
                "BubblePopView WebGPU adapter: {} ({:?}, {:?})",
                info.name, info.backend, info.device_type
            );
        }
        if trace {
            let info = adapter.get_info();
            eprintln!("native GPU: adapter {} ({:?})", info.name, info.backend);
        }
        let caps = surface.get_capabilities(&adapter);
        let format = [
            wgpu::TextureFormat::Bgra8Unorm,
            wgpu::TextureFormat::Rgba8Unorm,
        ]
        .into_iter()
        .find(|format| caps.formats.contains(format))
        .ok_or("native surface has no compatible RGBA8 format")?;
        let alpha = surface_alpha(&caps.alpha_modes).ok_or("native surface offers no alpha mode")?;
        if alpha != wgpu::CompositeAlphaMode::Opaque {
            eprintln!("native GPU: surface has no opaque alpha mode; using {alpha:?}");
        }
        let want_timer =
            cfg!(target_os = "ios") || std::env::var_os("FOAFNAUT_NATIVE_GPU_PASS_TIME").is_some();
        let timer_features = if want_timer {
            adapter.features() & wgpu::Features::TIMESTAMP_QUERY
        } else {
            wgpu::Features::empty()
        };
        // A pipeline cache where the backend has one (Vulkan): Android's drivers keep no
        // cache of their own, and on the moto g06 (Mali-G52) 85% of the CPU samples of the
        // first 20 s were in the driver (issue 1495).
        let cache_features = adapter.features() & wgpu::Features::PIPELINE_CACHE;
        let pipeline_cache_key = if cache_features.is_empty() {
            None
        } else {
            wgpu::util::pipeline_cache_key(&adapter.get_info())
        };
        let (device, queue) =
            pollster::block_on(adapter.request_device(&wgpu::DeviceDescriptor {
                required_features: timer_features | cache_features,
                required_limits: adapter.limits(),
                ..Default::default()
            }))?;
        let timer = (!timer_features.is_empty()).then(|| PassTimer::new(&device, &queue));
        Ok(Self {
            surface,
            device,
            queue,
            format,
            alpha,
            config: None,
            pipeline: None,
            held_pipelines: Vec::new(),
            warmed: WarmShelf::default(),
            plan: None,
            data: None,
            tiles: None,
            group: None,
            trace,
            last_timing: FrameTiming::default(),
            timer,
            shader_test: None,
            shader_test_result: None,
            frame_latency: 1,
            layers: None,
            page_gpu: Default::default(),
            page_gpu_owner: None,
            pool_budget: layers::POOL_BUDGET_BYTES,
            layer_plans: Vec::new(),
            presented_composite: PresentationReceipt::default(),
            decode_refused: false,
            pipeline_cache_key,
            pipeline_cache: None,
            warm: None,
            pipeline_cache_read: None,
        })
    }

    /// Keeps compiled pipelines in `dir` between runs (Vulkan only; a no-op on other
    /// backends). The file is named by `wgpu::util::pipeline_cache_key` (driver and device),
    /// so a cache of another driver is never given to this one; the driver also checks the
    /// header and ignores data it does not accept (`fallback: true`). Returns the file when a
    /// cache is in use. One line on standard error says whether data was read.
    pub fn use_pipeline_cache_dir(&mut self, dir: &std::path::Path) -> Option<std::path::PathBuf> {
        let key = self.pipeline_cache_key.as_ref()?;
        let file = dir.join(key);
        let data = std::fs::read(&file).ok();
        // SAFETY: the data was written by `get_data` of a cache of the same key; with
        // `fallback: true` the driver checks it and starts empty when it does not accept it.
        let cache = unsafe {
            self.device.create_pipeline_cache(&wgpu::PipelineCacheDescriptor {
                label: Some("pipeline cache"),
                data: data.as_deref(),
                fallback: true,
            })
        };
        eprintln!(
            "{{\"gpuPipelineCache\":{{\"file\":{:?},\"readBytes\":{}}}}}",
            file.display().to_string(),
            data.as_ref().map_or(0, Vec::len)
        );
        self.pipeline_cache_read = Some(data.as_ref().map_or(0, Vec::len));
        if let Some(layers) = self.layers.as_mut() {
            layers.pipeline_cache = Some(cache.clone());
        }
        self.pipeline_cache = Some((cache, file.clone(), PIPELINES_MADE.load(Ordering::Relaxed)));
        Some(file)
    }

    /// Compiles the pipelines of `texts` on another thread into the pipeline cache, while the
    /// host does other work (the document start). The pipelines are dropped; the driver keeps
    /// their binaries in the cache, so the frame's own pipeline is a cache hit. Only with a
    /// pipeline cache (Vulkan): elsewhere it would compile twice. Answers whether it started.
    /// Issue 1495: on the moto g06 the first frame compiled the layer raster pipeline for 23.8 s
    /// after a document start of about 4 s.
    pub fn warm_pipelines(&mut self, texts: WarmTexts) -> bool {
        if self.warm.is_some() || texts.items.is_empty() {
            return false;
        }
        let cache = self.pipeline_cache.as_ref().map(|(cache, _, _)| cache.clone());
        let (device, format, shelf) = (self.device.clone(), self.format, self.warmed.clone());
        let spawned = std::thread::Builder::new()
            .name("gpu-warm".into())
            .stack_size(16 << 20)
            .spawn(move || {
                // In the order given: the small texts of the base kinds first, so that a first
                // page with those kinds finds its pipeline soon; then the texts of all kinds.
                for item in texts.items {
                    let start = Instant::now();
                    let pipeline = if item.raster {
                        layers::make_raster_pipeline(&device, cache.as_ref(), &item.text, "vertex", "fragment")
                    } else {
                        make_scene_pipeline(&device, cache.as_ref(), &item.text, "vertex", "fragment", format)
                    };
                    pipeline_made_kinds(
                        if item.raster { "warmRaster" } else { "warmScene" },
                        Some(item.kinds),
                        item.text.len(),
                        start,
                    );
                    if let Ok(mut held) = shelf.lock() {
                        held.push(Warmed {
                            raster: item.raster,
                            grouped: item.grouped,
                            form: item.form,
                            kinds: item.kinds,
                            text: item.text,
                            pipeline,
                        });
                    }
                }
            });
        match spawned {
            Ok(handle) => {
                self.warm = Some(handle);
                true
            }
            Err(_) => false,
        }
    }

    /// Moves the pipelines that the warm thread has finished to the scene pipelines and to the
    /// compositor; no wait. One line when the thread has ended.
    fn take_warmed(&mut self) {
        let finished: Vec<Warmed> = match self.warmed.lock() {
            Ok(mut held) => held.drain(..).collect(),
            Err(_) => Vec::new(),
        };
        for item in finished {
            if item.raster {
                if let Some(compositor) = self.layers.as_mut() {
                    compositor.hold_warmed(item);
                } else if let Ok(mut held) = self.warmed.lock() {
                    // kept until the compositor exists (the first composite frame)
                    held.push(item);
                    break;
                }
            } else {
                self.held_pipelines.push(CompiledPipeline {
                    descriptor: Pipeline {
                        layout: "warm".into(),
                        vertex_entry: "vertex".into(),
                        fragment_entry: "fragment".into(),
                        topology: "triangle-list".into(),
                        blend: None,
                    },
                    wgsl: item.text,
                    kinds: item.kinds,
                    form: item.form,
                    handle: item.pipeline,
                });
                if self.held_pipelines.len() > HELD_SCENE_PIPELINES {
                    self.held_pipelines.remove(0);
                }
            }
        }
        if self.warm.as_ref().is_some_and(|handle| handle.is_finished()) {
            let _ = self.warm.take().map(|handle| handle.join());
            eprintln!("{{\"gpuWarm\":{{\"finished\":true}}}}");
        }
    }

    /// Writes the pipeline cache to its file when a pipeline was made since the last write
    /// (a new file, then a rename, so a stopped app leaves the old file or the new one).
    fn save_pipeline_cache(&mut self) {
        let made = PIPELINES_MADE.load(Ordering::Relaxed);
        let Some((cache, file, saved)) = self.pipeline_cache.as_mut() else { return };
        if *saved == made {
            return;
        }
        *saved = made;
        let Some(data) = cache.get_data() else { return };
        let tmp = file.with_extension("tmp");
        let written = std::fs::write(&tmp, &data).and_then(|()| std::fs::rename(&tmp, &*file));
        match written {
            Ok(()) => eprintln!("{{\"gpuPipelineCache\":{{\"savedBytes\":{}}}}}", data.len()),
            Err(error) => eprintln!("{{\"gpuPipelineCache\":{{\"saveError\":{:?}}}}}", error.to_string()),
        }
    }

    /// Bind the engine session/document which owns raster IDs before supplying
    /// cache feedback. A tab, Console or document change must not advertise the
    /// previous owner's identically numbered rasters or refusal receipts.
    pub fn bind_frame_owner(&mut self, owner: FrameOwner) {
        self.page_gpu_owner = Some(owner.session().clone());
        if self.presented_composite.bind(owner) {
            // The rasters, their ids and the refusals belong to the old owner and go. The
            // shader texts, pipelines, layouts and sampler belong to the device and stay
            // (`Compositor::forget_owner`): until 2026-12-07 the whole compositor went, so each
            // new document compiled the three layer pipelines again (moto g06, Mali-G52: about
            // 25 s of CPU for each new document; issue 1495).
            if let Some(layers) = self.layers.as_mut() {
                layers.forget_owner();
            }
            self.decode_refused = false;
        }
    }

    /// A new platform surface for the same view (Android: a new `ANativeWindow` after the app
    /// comes back from the background). The device, the pipelines and the layer textures stay;
    /// the next frame configures the new surface and draws in full.
    pub fn replace_surface(&mut self, surface: wgpu::Surface<'window>) {
        self.surface = surface;
        self.invalidate_surface();
    }

    /// An exposure, resize or platform surface replacement needs a real draw,
    /// even when the engine's next generated frame has unchanged ops.
    pub fn invalidate_surface(&mut self) {
        self.config = None;
        self.presented_composite.invalidate();
    }

    /// Snapshot the actual cache and explicit platform device facts. The
    /// engine retains responsibility for layer budgets and fallback policy.
    pub fn layer_request(&self, enabled: bool, device: Option<LayerDeviceState>) -> LayerRequest {
        LayerRequest {
            enabled,
            have: self
                .layers
                .as_ref()
                .map_or_else(Vec::new, |layers| layers.cache.have()),
            shaders: self
                .layers
                .as_ref()
                .map_or(0, layers::Compositor::shader_version),
            shader_kinds: self
                .layers
                .as_ref()
                .map_or_else(Vec::new, layers::Compositor::shader_kinds_have),
            canvas_images: self.layers.as_ref().map_or_else(Vec::new, |layers| layers.canvas.images()),
            canvas_shaders: self.layers.as_ref().map_or(0, |layers| layers.canvas.shader_version()),
            limits: LayerLimits {
                texture_dimension: Some(self.texture_dimension()),
                layer_bytes: layers::LAYER_BUDGET_BYTES,
                page_bytes: layers::PAGE_BUDGET_BYTES,
                device,
            },
        }
    }

    pub fn take_composite_refused(&mut self) -> Option<Vec<u32>> {
        let prepared = self
            .layers
            .as_mut()
            .and_then(layers::Compositor::take_refused);
        if std::mem::take(&mut self.decode_refused) {
            Some(prepared.unwrap_or_default())
        } else {
            prepared
        }
    }

    /// No prepare/encode happened, so do not discard textures from the last
    /// successfully submitted frame. The next render reports refusal once.
    pub fn refuse_composite_decode(&mut self) {
        self.decode_refused = true;
    }

    /// Execute the engine's payload; browser metadata is retained by its host.
    pub fn present_payload(
        &mut self,
        engine: &dyn RenderEngine,
        payload: Payload,
    ) -> Result<CompositeOutcome> {
        self.take_warmed();
        match payload {
            Payload::Plain(scene) => self.present(engine, scene).map(|shown| {
                if shown {
                    CompositeOutcome::Presented
                } else {
                    CompositeOutcome::NoDrawable
                }
            }),
            Payload::Composite(frame) => self.present_composite(engine, &frame),
        }
        .inspect(|_| self.save_pipeline_cache())
    }

    /// Execute either existing frame wire while retaining its complete header.
    /// Composite execution errors are refusals for one plain retry; a plain
    /// error remains an error. The previous surface is not cleared by a refusal.
    pub fn present_frame(
        &mut self,
        engine: &dyn RenderEngine,
        frame: Frame,
    ) -> Result<FrameResult> {
        if layers::fallback_reasons(&frame.header).is_some_and(|reasons| {
            reasons
                .iter()
                .any(|reason| layers::FORGET_ALL_REASONS.contains(&reason.as_str()))
        }) {
            if let Some(layers) = self.layers.as_mut() {
                layers.forget_all();
            }
            self.presented_composite.invalidate();
        }
        let composite = matches!(&frame.payload, Payload::Composite(_));
        let outcome = self
            .present_payload(engine, frame.payload)
            .map_err(|error| {
                if composite {
                    Box::new(layers::FrameRefusal(error.to_string())) as Box<dyn std::error::Error>
                } else {
                    error
                }
            })?;
        Ok(FrameResult {
            header: frame.header,
            outcome,
        })
    }

    /// Makes sure `slot` holds a buffer of at least `bytes`. A new buffer has
    /// half again the size asked for, within the device limit, so a scene that
    /// grows a little does not reallocate on each frame. True when it made one.
    fn keep_buffer(
        device: &wgpu::Device,
        slot: &mut Option<KeptBuffer>,
        bytes: u64,
    ) -> Result<bool> {
        if slot.as_ref().is_some_and(|kept| kept.capacity >= bytes) {
            return Ok(false);
        }
        let limit = device.limits().max_buffer_size;
        if bytes == 0 || !bytes.is_multiple_of(4) || bytes > limit {
            return Err("scene buffer size outside the device limits".into());
        }
        let capacity = bytes.saturating_add(bytes / 2).min(limit) & !3;
        let buffer = device.create_buffer(&wgpu::BufferDescriptor {
            label: None,
            size: capacity,
            usage: wgpu::BufferUsages::STORAGE | wgpu::BufferUsages::COPY_DST,
            mapped_at_creation: false,
        });
        *slot = Some(KeptBuffer { buffer, capacity });
        Ok(true)
    }

    fn trace(&self, stage: &str) {
        if self.trace {
            eprintln!("native GPU: {stage}");
        }
    }

    pub fn present(&mut self, engine: &dyn RenderEngine, scene: Scene) -> Result<bool> {
        self.presented_composite.uploading_plain();
        self.last_timing = FrameTiming::default().with_timer(self.timer.as_ref());
        let plan_start = Instant::now();
        self.trace("checking frame plan");
        if scene.abi != "lean-svg-v1" || scene.data.iter().any(|x| !x.is_finite()) {
            return Err("invalid native scene payload".into());
        }
        let size = [scene.width, scene.height];
        let format = if self.format == wgpu::TextureFormat::Bgra8Unorm {
            c"bgra8unorm"
        } else {
            c"rgba8unorm"
        };
        let limits = self.device.limits();
        let floats = u32::try_from(scene.data.len())?;
        let key = PlanKey {
            width: size[0],
            height: size[1],
            floats,
        };
        let plan = match &self.plan {
            Some((kept, plan)) if *kept == key => plan.clone(),
            _ => {
                self.trace("requesting frame plan from the engine");
                let plan: Plan = serde_json::from_value(
                    engine.render_plan(
                        c"svg-window",
                        format,
                        size,
                        floats,
                        &DeviceLimits {
                            uniform_bytes: u32::try_from(limits.max_uniform_buffer_binding_size)
                                .unwrap_or(u32::MAX),
                            texture_dimension: limits.max_texture_dimension_2d,
                            storage_bytes: u32::try_from(limits.max_storage_buffer_binding_size)
                                .unwrap_or(u32::MAX),
                            buffer_bytes: u32::try_from(limits.max_buffer_size).unwrap_or(u32::MAX),
                        },
                    )?,
                )?;
                if plan.abi != "lean-render-plan-v1"
                    || plan.mode != "svg-window"
                    || [plan.width, plan.height] != size
                    || plan.format.as_bytes() != format.to_bytes()
                    || plan.uniform.float_count != floats
                    || plan.uniform.bytes != u64::from(floats) * 4
                    || plan.uniform.offset != 0
                    || plan.uniform.binding_type != "read-only-storage"
                    || plan.uniform.usage != ["storage", "copy-dst"]
                    || plan.surface.as_ref().is_none_or(|surface| {
                        surface.usage != ["render-attachment"] || surface.alpha_mode != "opaque"
                    })
                    || plan.pipeline.layout != "auto"
                    || plan.pipeline.topology != "triangle-list"
                    || plan.pass.load != "clear"
                    || plan.pass.store != "store"
                {
                    return Err("unsupported or inconsistent native render plan".into());
                }
                self.plan = Some((key, plan.clone()));
                plan
            }
        };

        let tile_bytes = u64::try_from(scene.tiles.len())?
            .checked_mul(4)
            .ok_or("tile data overflow")?;
        if tile_bytes == 0
            || tile_bytes > limits.max_buffer_size
            || tile_bytes > limits.max_storage_buffer_binding_size
            || plan.uniform.bytes == 0
        {
            return Err("unsupported or inconsistent native render plan".into());
        }
        let error_scope = self.device.push_error_scope(wgpu::ErrorFilter::Validation);
        self.last_timing.plan_ms = ms_since(plan_start);
        let result = self.draw(scene, plan);
        self.trace("checking frame validation");
        let pop_start = Instant::now();
        let popped = pollster::block_on(error_scope.pop());
        self.last_timing.plan_ms += ms_since(pop_start);
        if let Some(error) = popped {
            return Err(error.into());
        }
        if matches!(&result, Ok(true)) {
            self.presented_composite.presented_plain();
        }
        result
    }

    /// Configures the surface for the size of `plan` when it has no configuration,
    /// another size or another frame latency.
    fn configure(&mut self, plan: &Plan) {
        let latency = self.frame_latency;
        if self.config.as_ref().is_none_or(|c| {
            c.width != plan.width
                || c.height != plan.height
                || c.desired_maximum_frame_latency != latency
        }) {
            let config = wgpu::SurfaceConfiguration {
                usage: wgpu::TextureUsages::RENDER_ATTACHMENT,
                format: self.format,
                width: plan.width,
                height: plan.height,
                present_mode: wgpu::PresentMode::Fifo,
                // 1 by default (desktop); the iOS view host sets 2 (`set_frame_latency`,
                // which gives the cost and the measured gain).
                desired_maximum_frame_latency: latency,
                alpha_mode: self.alpha,
                view_formats: vec![],
            };
            self.trace("configuring surface");
            self.presented_composite.invalidate();
            self.surface.configure(&self.device, &config);
            self.config = Some(config);
        }
    }

    /// Test only (iOS `-BubblePopGpuLoop`): replay the last successfully shown
    /// plain buffers or exact composite ops/held textures. Never substitute an
    /// older plain scene after a composite. No new scene or raster upload; the
    /// composite pass still supplies its op uniforms and reuses its cached plan.
    #[allow(dead_code)] // called by the iOS view host only
    pub fn redraw(&mut self, engine: &dyn RenderEngine) -> Result<bool> {
        if let Some(frame) = self.presented_composite.take_composite_replay() {
            let result = self
                .present_composite(engine, &frame)
                .map(CompositeOutcome::submitted);
            self.presented_composite.restore_composite_replay(frame);
            return result;
        }
        if !self.presented_composite.plain_replayable() {
            return Err("no successfully presented scene to redraw".into());
        }
        self.last_timing = FrameTiming::default().with_timer(self.timer.as_ref());
        let plan_start = Instant::now();
        let Some((key, plan)) = self.plan.take() else {
            return Err("no scene to redraw".into());
        };
        let result = (|| {
            let kept = self.group.as_ref().ok_or("no scene to redraw")?;
            if self.pipeline.is_none() {
                return Err("no scene to redraw".into());
            }
            self.last_timing.data_bytes = kept.data_bytes as f64;
            self.last_timing.tile_bytes = kept.tile_bytes as f64;
            self.configure(&plan);
            let error_scope = self.device.push_error_scope(wgpu::ErrorFilter::Validation);
            self.last_timing.plan_ms = ms_since(plan_start);
            let result = self.encode_and_present(&plan);
            let pop_start = Instant::now();
            let popped = pollster::block_on(error_scope.pop());
            self.last_timing.plan_ms += ms_since(pop_start);
            if let Some(error) = popped {
                return Err(error.into());
            }
            result
        })();
        self.plan = Some((key, plan));
        if matches!(&result, Ok(true)) {
            self.presented_composite.invalidate();
        }
        result
    }

    fn surface_format_name(&self) -> &'static std::ffi::CStr {
        if self.format == wgpu::TextureFormat::Bgra8Unorm {
            c"bgra8unorm"
        } else {
            c"rgba8unorm"
        }
    }

    fn device_limits(&self) -> DeviceLimits {
        let limits = self.device.limits();
        DeviceLimits {
            uniform_bytes: u32::try_from(limits.max_uniform_buffer_binding_size)
                .unwrap_or(u32::MAX),
            texture_dimension: limits.max_texture_dimension_2d,
            storage_bytes: u32::try_from(limits.max_storage_buffer_binding_size)
                .unwrap_or(u32::MAX),
            buffer_bytes: u32::try_from(limits.max_buffer_size).unwrap_or(u32::MAX),
        }
    }

    /// The largest width and height of a 2D texture (`layerLimits.textureDimension`).
    #[allow(dead_code)] // read by the iOS view host only
    pub fn texture_dimension(&self) -> u32 {
        self.device.limits().max_texture_dimension_2d
    }

    /// The layer render plan for `composite` (`composite-window`, else `svg-layer`), `size`
    /// and `floats`, from Lean and checked (`check_layer_plan`), or kept from an earlier
    /// frame (the plan is a pure function of these inputs).
    fn layer_plan(
        &mut self,
        engine: &dyn RenderEngine,
        composite: bool,
        size: [u32; 2],
        floats: u32,
    ) -> Result<Plan> {
        let key = LayerPlanKey {
            composite,
            width: size[0],
            height: size[1],
            floats,
        };
        if let Some((_, plan)) = self.layer_plans.iter().find(|(kept, _)| *kept == key) {
            return Ok(plan.clone());
        }
        let format = if composite {
            self.surface_format_name()
        } else {
            c"rgba8unorm"
        };
        let plan = query_layer_plan(
            engine,
            &self.device_limits(),
            composite,
            format,
            size,
            floats,
        )?;
        if self.layer_plans.len() >= LAYER_PLANS {
            self.layer_plans.remove(0);
        }
        self.layer_plans.push((key, plan.clone()));
        Ok(plan)
    }

    /// Draws a composite frame (contract 9 of the layers record): the frame's rasters,
    /// then the composite pass into the surface, in one encoder with one submit, then the
    /// present. An error is a frame that the host refuses (contract 9.4, record 8.5): nothing
    /// is presented, the compositor forgets the frame's rasters and keeps `compositeRefused`
    /// for the next request; the caller draws the frame from a plain render call.
    /// `compositeSame` skips GPU work only when an exact successful presentation
    /// receipt still matches this owner, target, shader and held raster set.
    ///
    /// Order: the plans and the drawable are got before any raster is encoded, so that a
    /// frame with no drawable keeps no texture that was never drawn.
    #[allow(dead_code)] // called by the iOS view host only
    pub fn present_composite(
        &mut self,
        engine: &dyn RenderEngine,
        frame: &layers::CompositeFrame,
    ) -> Result<CompositeOutcome> {
        self.last_timing = FrameTiming::default().with_timer(self.timer.as_ref());
        let plan_start = Instant::now();
        if self.layers.is_none() {
            let timers = self
                .device
                .features()
                .contains(wgpu::Features::TIMESTAMP_QUERY)
                && self.timer.is_some();
            let mut compositor = layers::Compositor::new(&self.device, &self.queue, timers);
            compositor.set_pool_budget(self.pool_budget);
            compositor.pipeline_cache = self.pipeline_cache.as_ref().map(|(cache, _, _)| cache.clone());
            self.layers = Some(compositor);
            // the raster pipelines that the warm thread made before the compositor existed
            self.take_warmed();
        }
        let mut compositor = self.layers.take().expect("compositor made");
        let result = self.present_composite_with(engine, frame, &mut compositor, plan_start);
        // A frame not submitted (no drawable, or refused) did not write its pixel updates
        // (9.11): those textures are dropped, so the next request does not name them and the
        // engine sends their whole pixels again.
        // The same for canvas draws (9.12): the engine counts their ops as drawn.
        if (!frame.pixel_updates.is_empty() || !frame.canvas_draws.is_empty())
            && !matches!(&result, Ok(CompositeOutcome::Presented) | Ok(CompositeOutcome::Same))
        {
            for update in &frame.pixel_updates {
                compositor.cache.release(update.id);
            }
            for draw in &frame.canvas_draws {
                compositor.cache.release(draw.id);
            }
        }
        if let Err(error) = &result {
            // The frame is refused before its submit: its rasters leave the cache, and the
            // next request carries compositeRefused (Compositor::refuse_frame). An allocation
            // error may have lost textures: then the whole cache goes.
            let lost = matches!(
                error.downcast_ref::<wgpu::Error>(),
                Some(wgpu::Error::OutOfMemory { .. })
            );
            compositor.refuse_frame(lost);
        }
        self.layers = Some(compositor);
        result
    }

    fn present_composite_with(
        &mut self,
        engine: &dyn RenderEngine,
        frame: &layers::CompositeFrame,
        compositor: &mut layers::Compositor,
        plan_start: Instant,
    ) -> Result<CompositeOutcome> {
        if compositor.changes_shaders(frame) {
            self.presented_composite.replacing_shaders();
        }
        let target_valid = self.config.as_ref().is_some_and(|config| {
            config.width == frame.width
                && config.height == frame.height
                && config.desired_maximum_frame_latency == self.frame_latency
        });
        let same = self
            .presented_composite
            .can_skip(frame, target_valid, |id| compositor.cache.contains(id));
        let (raster_timed, composite_timed) =
            compositor.prepare_with_same(&self.device, frame, same)?;
        if same {
            compositor.stats.composite_same_frames += 1;
            self.last_timing.plan_ms = ms_since(plan_start);
            return Ok(CompositeOutcome::Same);
        }
        let size = [frame.width, frame.height];
        let ops = u32::try_from(frame.ops.len().max(1))?;
        let floats = ops
            .checked_mul(2 * COMPOSITE_SLOT_FLOATS)
            .ok_or("composite op count overflow")?;
        let composite_plan = self.layer_plan(engine, true, size, floats)?;
        let mut raster_plan: Option<layers::RasterPlan> = None;
        for raster in frame.rasters.iter().filter(|raster| raster.pixels.is_none()) {
            let floats = u32::try_from(raster.data.len())?;
            let plan = self
                .layer_plan(engine, false, [raster.width, raster.height], floats)?
                .raster_plan();
            match &raster_plan {
                Some(first) if *first != plan => {
                    return Err("svg-layer plans differ between rasters".into());
                }
                Some(_) => {}
                None => raster_plan = Some(plan),
            }
        }
        self.configure(&composite_plan);
        self.last_timing.plan_ms = ms_since(plan_start);

        let acquire_start = Instant::now();
        let acquired = self.surface.get_current_texture();
        self.last_timing.acquire_ms = ms_since(acquire_start);
        let texture = match acquired {
            wgpu::CurrentSurfaceTexture::Success(texture) => texture,
            wgpu::CurrentSurfaceTexture::Suboptimal(texture) => {
                self.invalidate_surface();
                texture
            }
            wgpu::CurrentSurfaceTexture::Outdated => {
                self.invalidate_surface();
                return Ok(CompositeOutcome::NoDrawable);
            }
            wgpu::CurrentSurfaceTexture::Occluded | wgpu::CurrentSurfaceTexture::Timeout => {
                return Ok(CompositeOutcome::NoDrawable);
            }
            status => return Err(format!("native surface acquisition failed: {status:?}").into()),
        };

        let encode_start = Instant::now();
        let memory_scope = self.device.push_error_scope(wgpu::ErrorFilter::OutOfMemory);
        let validation_scope = self.device.push_error_scope(wgpu::ErrorFilter::Validation);
        let view = texture
            .texture
            .create_view(&wgpu::TextureViewDescriptor::default());
        let mut encoder = self
            .device
            .create_command_encoder(&wgpu::CommandEncoderDescriptor::default());
        let encoded = (|| -> Result<()> {
            // Scene rasters need the `svg-layer` plan; pixel rasters and pixel updates (9.11)
            // are copies; canvas draws (9.12) are passes into held pixel rasters.
            if !frame.rasters.is_empty() || !frame.pixel_updates.is_empty() || !frame.canvas_draws.is_empty()
                || !frame.canvas_images.is_empty()
            {
                compositor.encode_rasters(
                    &self.device,
                    &self.queue,
                    &mut encoder,
                    raster_plan.as_ref(),
                    frame,
                    raster_timed,
                )?;
            }
            // page WebGPU and WebGL canvases into their pixel rasters (issue 1311)
            if let Some(owner) = &self.page_gpu_owner {
                compositor.encode_page_gpu(&self.device, &mut encoder, &mut self.page_gpu, owner, frame)?;
            }
            compositor.encode_composite(
                &self.device,
                &self.queue,
                &mut encoder,
                &view,
                self.format,
                &composite_plan.composite_plan(),
                frame,
                composite_timed,
            )
        })();
        let popped = [
            pollster::block_on(validation_scope.pop()),
            pollster::block_on(memory_scope.pop()),
        ];
        encoded?;
        if let Some(error) = popped.into_iter().flatten().next() {
            return Err(error.into());
        }
        let finished = encoder.finish();
        self.last_timing.encode_ms = ms_since(encode_start);
        let submit_start = Instant::now();
        self.queue.submit([finished]);
        self.last_timing.submit_ms = ms_since(submit_start);
        compositor.after_submit();
        // After a frame that made rasters or dropped textures: let the device free the
        // resources of finished work now, without a wait (wgpu frees a dropped texture
        // only at a poll or a later submit).
        if compositor.take_poll_wanted()
            && let Err(error) = self.device.poll(wgpu::PollType::Poll)
        {
            eprintln!("layers: device poll after a raster batch failed: {error}");
        }
        let present_start = Instant::now();
        texture.present();
        self.last_timing.present_ms = ms_since(present_start);
        self.presented_composite.presented(frame);
        Ok(CompositeOutcome::Presented)
    }

    fn draw(&mut self, scene: Scene, plan: Plan) -> Result<bool> {
        let setup_start = Instant::now();
        self.configure(&plan);

        // Reuse the engine's exact text, or a text of the same form whose kinds hold the scene's
        // kinds (issue 1495). The surface format and device are fixed for this window.
        let exact_only = self.shader_test.is_some();
        if self
            .pipeline
            .as_ref()
            .is_none_or(|cached| !cached.draws(&plan.pipeline, &scene, exact_only))
            && let Some(at) = self
                .held_pipelines
                .iter()
                .rposition(|held| held.draws(&plan.pipeline, &scene, exact_only))
        {
            let mut found = self.held_pipelines.remove(at);
            if found.descriptor.layout == "warm" {
                found.descriptor = plan.pipeline.clone();
            }
            eprintln!(
                "{{\"gpuPipeline\":{{\"kind\":\"frameHeld\",\"kinds\":{},\"sceneKinds\":{}}}}}",
                found.kinds, scene.kinds
            );
            if let Some(old) = self.pipeline.replace(found) {
                self.held_pipelines.push(old);
            }
            // A bind group belongs to the layout of the pipeline that made it.
            self.group = None;
        }
        if self
            .pipeline
            .as_ref()
            .is_none_or(|cached| !cached.draws(&plan.pipeline, &scene, exact_only))
        {
            self.trace("creating frame pipeline");
            // The cache compares the text from Lean; a test change is made again with it.
            let changed = self.shader_test.map(|test| (test, test.apply(&scene.wgsl)));
            self.shader_test_result = match &changed {
                None => None,
                Some((test, Ok(_))) => Some((true, test.note())),
                Some((_, Err(reason))) => Some((false, *reason)),
            };
            let source = match &changed {
                Some((_, Ok(text))) => text.as_str(),
                _ => scene.wgsl.as_str(),
            };
            let compile_start = Instant::now();
            let wgsl_bytes = source.len();
            let pipeline = make_scene_pipeline(
                &self.device,
                self.pipeline_cache.as_ref().map(|(cache, _, _)| cache),
                source,
                &plan.pipeline.vertex_entry,
                &plan.pipeline.fragment_entry,
                self.format,
            );
            // One line for each pipeline made: on a phone the driver's shader compiler can take
            // seconds, and this is the only place that shows it (issue 1495).
            pipeline_made_kinds("frame", Some(scene.kinds), wgsl_bytes, compile_start);
            // A bind group belongs to the layout of the pipeline that made it.
            self.group = None;
            let made = CompiledPipeline {
                descriptor: plan.pipeline.clone(),
                wgsl: scene.wgsl,
                kinds: scene.kinds,
                form: scene.form,
                handle: pipeline,
            };
            if let Some(old) = self.pipeline.replace(made) {
                self.held_pipelines.push(old);
                if self.held_pipelines.len() > HELD_SCENE_PIPELINES {
                    self.held_pipelines.remove(0);
                }
            }
        }
        self.last_timing.plan_ms += ms_since(setup_start);
        let upload_start = Instant::now();
        let data_bytes = plan.uniform.bytes;
        let tile_bytes = u64::try_from(scene.tiles.len())? * 4;
        self.last_timing.data_bytes = data_bytes as f64;
        self.last_timing.tile_bytes = tile_bytes as f64;
        let data_grew = Self::keep_buffer(&self.device, &mut self.data, data_bytes)?;
        let tiles_grew = Self::keep_buffer(&self.device, &mut self.tiles, tile_bytes)?;
        let data = &self.data.as_ref().expect("data buffer kept").buffer;
        let tiles = &self.tiles.as_ref().expect("tile buffer kept").buffer;
        // Writes are ordered before the next submit and do not change work
        // already submitted for an earlier frame.
        self.queue
            .write_buffer(data, 0, bytemuck::cast_slice(scene.data.as_slice()));
        self.queue
            .write_buffer(tiles, 0, bytemuck::cast_slice(scene.tiles.as_slice()));
        let pipeline = &self.pipeline.as_ref().expect("pipeline initialised").handle;
        if data_grew
            || tiles_grew
            || self
                .group
                .as_ref()
                .is_none_or(|kept| kept.data_bytes != data_bytes || kept.tile_bytes != tile_bytes)
        {
            // The lean-svg-v1 shader ABI puts the tile words immediately after the
            // parameter binding. The existing host binds the same two byte streams.
            let tile_binding = plan
                .bind_group
                .binding
                .checked_add(1)
                .ok_or("tile binding overflow")?;
            let group = self.device.create_bind_group(&wgpu::BindGroupDescriptor {
                label: None,
                layout: &pipeline.get_bind_group_layout(plan.bind_group.layout_index),
                entries: &[
                    wgpu::BindGroupEntry {
                        binding: plan.bind_group.binding,
                        resource: wgpu::BindingResource::Buffer(wgpu::BufferBinding {
                            buffer: data,
                            offset: 0,
                            size: NonZeroU64::new(data_bytes),
                        }),
                    },
                    wgpu::BindGroupEntry {
                        binding: tile_binding,
                        resource: wgpu::BindingResource::Buffer(wgpu::BufferBinding {
                            buffer: tiles,
                            offset: 0,
                            size: NonZeroU64::new(tile_bytes),
                        }),
                    },
                ],
            });
            self.group = Some(KeptGroup {
                data_bytes,
                tile_bytes,
                group,
            });
        }
        self.last_timing.upload_ms = ms_since(upload_start);
        self.encode_and_present(&plan)
    }

    /// Acquires a drawable, encodes the commands of `plan` with the kept pipeline
    /// and bind group, submits and presents. Sets the acquire, encode, submit and
    /// present times of `last_timing`.
    fn encode_and_present(&mut self, plan: &Plan) -> Result<bool> {
        if self.pipeline.is_none() {
            return Err("pipeline not initialised".into());
        }
        if self.group.is_none() {
            return Err("bind group not kept".into());
        }
        self.trace("acquiring surface texture");
        let acquire_start = Instant::now();
        let acquired = self.surface.get_current_texture();
        self.last_timing.acquire_ms = ms_since(acquire_start);
        let mut texture = Some(match acquired {
            wgpu::CurrentSurfaceTexture::Success(texture) => texture,
            wgpu::CurrentSurfaceTexture::Suboptimal(texture) => {
                self.invalidate_surface();
                texture
            }
            wgpu::CurrentSurfaceTexture::Outdated => {
                self.invalidate_surface();
                return Ok(false);
            }
            wgpu::CurrentSurfaceTexture::Occluded | wgpu::CurrentSurfaceTexture::Timeout => {
                return Ok(false);
            }
            status => return Err(format!("native surface acquisition failed: {status:?}").into()),
        });
        let pipeline = &self.pipeline.as_ref().expect("pipeline checked").handle;
        let group = &self.group.as_ref().expect("bind group checked").group;
        let encode_start = Instant::now();
        let measure = match self.timer.as_mut() {
            Some(timer) => timer.collect_and_choose(&self.device, Instant::now()),
            None => false,
        };
        self.last_timing = self.last_timing.with_timer(self.timer.as_ref());
        let timestamp_writes = self
            .timer
            .as_ref()
            .filter(|_| measure)
            .map(PassTimer::timestamp_writes);
        let mut resolved = false;
        let view = texture
            .as_ref()
            .unwrap()
            .texture
            .create_view(&wgpu::TextureViewDescriptor::default());
        let mut encoder = Some(
            self.device
                .create_command_encoder(&wgpu::CommandEncoderDescriptor::default()),
        );
        let mut pass: Option<wgpu::RenderPass<'static>> = None;
        for command in &plan.commands {
            match command {
                Command::BeginPass if pass.is_none() => {
                    let [r, g, b, a] = plan.pass.clear;
                    let attachment = Some(wgpu::RenderPassColorAttachment {
                        view: &view,
                        depth_slice: None,
                        resolve_target: None,
                        ops: wgpu::Operations {
                            load: wgpu::LoadOp::Clear(wgpu::Color { r, g, b, a }),
                            store: wgpu::StoreOp::Store,
                        },
                    });
                    pass = Some(
                        encoder
                            .as_mut()
                            .ok_or("beginPass after submit")?
                            .begin_render_pass(&wgpu::RenderPassDescriptor {
                                color_attachments: &[attachment],
                                timestamp_writes: timestamp_writes.clone(),
                                ..Default::default()
                            })
                            .forget_lifetime(),
                    );
                }
                Command::SetPipeline => pass
                    .as_mut()
                    .ok_or("setPipeline outside pass")?
                    .set_pipeline(pipeline),
                Command::SetBindGroup => pass
                    .as_mut()
                    .ok_or("setBindGroup outside pass")?
                    .set_bind_group(plan.bind_group.index, group, &[]),
                Command::Draw => {
                    let draw = &plan.draw;
                    let end_vertex = draw
                        .first_vertex
                        .checked_add(draw.vertex_count)
                        .ok_or("vertex range overflow")?;
                    let end_instance = draw
                        .first_instance
                        .checked_add(draw.instance_count)
                        .ok_or("instance range overflow")?;
                    pass.as_mut().ok_or("draw outside pass")?.draw(
                        draw.first_vertex..end_vertex,
                        draw.first_instance..end_instance,
                    );
                }
                Command::EndPass => drop(pass.take().ok_or("endPass outside pass")?),
                Command::Submit if pass.is_none() => {
                    self.trace("submitting frame");
                    let mut finished = encoder.take().ok_or("duplicate submit")?;
                    if let (Some(timer), true, false) = (self.timer.as_ref(), measure, resolved) {
                        timer.encode_resolve(&mut finished);
                        resolved = true;
                    }
                    let commands = finished.finish();
                    let submit_start = Instant::now();
                    self.queue.submit([commands]);
                    self.last_timing.submit_ms += ms_since(submit_start);
                }
                Command::Present if encoder.is_none() => {
                    self.trace("presenting frame");
                    let frame = texture.take().ok_or("duplicate present")?;
                    let present_start = Instant::now();
                    frame.present();
                    self.last_timing.present_ms += ms_since(present_start);
                    self.trace("frame presented");
                }
                _ => return Err("out-of-order native GPU command".into()),
            }
        }
        if resolved && let Some(timer) = self.timer.as_ref() {
            timer.request_readback();
        }
        self.last_timing.encode_ms =
            (ms_since(encode_start) - self.last_timing.submit_ms - self.last_timing.present_ms)
                .max(0.0);
        if texture.is_some() {
            return Err("native plan did not present its frame".into());
        }
        Ok(true)
    }
}

#[cfg(test)]
mod pass_timer_tests {
    use super::*;
    use std::time::Duration;

    #[test]
    fn pass_ms_accepts_a_valid_pair_and_rejects_the_rest() {
        assert_eq!(pass_ms(1_000, 108_743_000 + 1_000, 1.0), Some(108.743));
        assert_eq!(pass_ms(5, 5, 1.0), Some(0.0));
        assert_eq!(pass_ms(10, 9, 1.0), None, "end < begin");
        assert_eq!(pass_ms(0, 9, 1.0), None, "begin 0");
        assert_eq!(pass_ms(9, 0, 1.0), None, "end 0");
        assert_eq!(
            pass_ms(u64::MAX, 9, 1.0),
            None,
            "begin MTLCounterErrorValue"
        );
        assert_eq!(pass_ms(9, u64::MAX, 1.0), None, "end MTLCounterErrorValue");
        assert_eq!(pass_sample(10, 9, 1.0), Err(PassReject::Order));
        assert_eq!(pass_sample(0, 9, 1.0), Err(PassReject::Zero));
        assert_eq!(pass_sample(9, 0, 1.0), Err(PassReject::Zero));
        assert_eq!(pass_sample(u64::MAX, 9, 1.0), Err(PassReject::Max));
        assert_eq!(
            pass_sample(0, u64::MAX, 1.0),
            Err(PassReject::Max),
            "Max is checked first"
        );
        assert_eq!(order_ms(3_000_010, 10, 1.0), 3.0, "begin minus end, in ms");
        assert_eq!(
            order_ms(10, 20, 1.0),
            0.0,
            "no offset when end is after begin"
        );
    }

    /// Runs the timer on a real device with no surface: 40 frames 100 ms apart on
    /// the timer's clock. With PASS_TIMER_PERIOD 500 ms, 8 frames are chosen.
    /// Linux: `VK_ICD_FILENAMES=/usr/share/vulkan/icd.d/lvp_icd.json` (lavapipe).
    /// `wait`: the test waits for the GPU after each frame. Without it, only the
    /// timer's own `PollType::Poll` runs, as in the hosts.
    fn run_frames(wait: bool) -> (PassTimerCounts, f64) {
        let instance = wgpu::Instance::new(wgpu::InstanceDescriptor::new_without_display_handle());
        let adapter =
            pollster::block_on(instance.request_adapter(&wgpu::RequestAdapterOptions::default()))
                .expect("no adapter");
        let info = adapter.get_info();
        eprintln!(
            "pass timer test adapter: {} ({:?})",
            info.name, info.backend
        );
        assert!(
            adapter.features().contains(wgpu::Features::TIMESTAMP_QUERY),
            "adapter has no TIMESTAMP_QUERY"
        );
        let (device, queue) = pollster::block_on(adapter.request_device(&wgpu::DeviceDescriptor {
            required_features: wgpu::Features::TIMESTAMP_QUERY,
            ..Default::default()
        }))
        .expect("no device");
        let texture = device.create_texture(&wgpu::TextureDescriptor {
            label: None,
            size: wgpu::Extent3d {
                width: 64,
                height: 64,
                depth_or_array_layers: 1,
            },
            mip_level_count: 1,
            sample_count: 1,
            dimension: wgpu::TextureDimension::D2,
            format: wgpu::TextureFormat::Rgba8Unorm,
            usage: wgpu::TextureUsages::RENDER_ATTACHMENT,
            view_formats: &[],
        });
        let view = texture.create_view(&wgpu::TextureViewDescriptor::default());
        let mut timer = PassTimer::new(&device, &queue);
        let start = Instant::now();
        let mut seen = Vec::new();
        for frame in 0..40u64 {
            let measure =
                timer.collect_and_choose(&device, start + Duration::from_millis(100 * frame));
            let mut encoder =
                device.create_command_encoder(&wgpu::CommandEncoderDescriptor::default());
            {
                let _pass = encoder.begin_render_pass(&wgpu::RenderPassDescriptor {
                    color_attachments: &[Some(wgpu::RenderPassColorAttachment {
                        view: &view,
                        depth_slice: None,
                        resolve_target: None,
                        ops: wgpu::Operations {
                            load: wgpu::LoadOp::Clear(wgpu::Color::BLACK),
                            store: wgpu::StoreOp::Store,
                        },
                    })],
                    timestamp_writes: if measure {
                        Some(timer.timestamp_writes())
                    } else {
                        None
                    },
                    ..Default::default()
                });
            }
            if measure {
                timer.encode_resolve(&mut encoder);
            }
            queue.submit([encoder.finish()]);
            if measure {
                timer.request_readback();
            }
            if wait {
                device
                    .poll(wgpu::PollType::wait_indefinitely())
                    .expect("poll");
            } else {
                std::thread::sleep(Duration::from_millis(5));
            }
            seen.push(timer.counts.samples);
        }
        let counts = timer.counts;
        eprintln!(
            "pass timer (wait {wait}) counts: {counts:?}, last_ms {}, samples by frame {seen:?}",
            timer.last_ms
        );
        (counts, timer.last_ms)
    }

    #[test]
    #[ignore = "needs a GPU adapter with TIMESTAMP_QUERY, for example lavapipe"]
    fn pass_timer_samples_rise_frame_after_frame() {
        let (counts, last_ms) = run_frames(true);
        assert_eq!(counts.chosen, 8, "one frame each 500 ms of 4 s");
        assert_eq!(counts.map_failures, 0);
        assert_eq!(
            counts.samples + counts.rejects,
            8,
            "every chosen frame was read back"
        );
        assert!(counts.samples >= 7, "valid samples: {counts:?}");
        assert!(last_ms >= 0.0);
    }

    #[test]
    #[ignore = "needs a GPU adapter with TIMESTAMP_QUERY, for example lavapipe"]
    fn pass_timer_samples_rise_with_no_wait() {
        let (counts, last_ms) = run_frames(false);
        assert!(counts.chosen >= 6, "chosen: {counts:?}");
        assert_eq!(counts.map_failures, 0);
        assert!(
            counts.samples + counts.rejects + 1 >= counts.chosen,
            "readbacks arrive: {counts:?}"
        );
        assert!(counts.samples >= 5, "valid samples: {counts:?}");
        assert!(last_ms >= 0.0);
    }
}

/// Checks each `ShaderTest` variant on the real shader text from the engine, in both
/// forms (`tests/fixtures/scene-plain.wgsl`, `scene-grouped.wgsl`; made again with
/// `tools/ios/make-shader-fixtures.py`). Each changed text must pass naga's WGSL front
/// end and validator, and its fragment entry point must still use both bindings,
/// because the pipeline layout is derived from the shader.
#[cfg(test)]
mod shader_test_tests {
    use super::ShaderTest;

    const PLAIN: &str = include_str!("../tests/fixtures/scene-plain.wgsl");
    const GROUPED: &str = include_str!("../tests/fixtures/scene-grouped.wgsl");

    fn validate(text: &str, what: &str) {
        let module = naga::front::wgsl::parse_str(text).unwrap_or_else(|error| {
            panic!("{what}: WGSL front end: {}", error.emit_to_string(text))
        });
        let info = naga::valid::Validator::new(
            naga::valid::ValidationFlags::all(),
            naga::valid::Capabilities::default(),
        )
        .validate(&module)
        .unwrap_or_else(|error| panic!("{what}: validator: {}", error.emit_to_string(text)));
        let (index, _) = module
            .entry_points
            .iter()
            .enumerate()
            .find(|(_, entry)| entry.stage == naga::ShaderStage::Fragment)
            .unwrap_or_else(|| panic!("{what}: no fragment entry point"));
        let uses = info.get_entry_point(index);
        for (handle, global) in module.global_variables.iter() {
            let name = global.name.as_deref().unwrap_or("?");
            assert!(
                !uses[handle].is_empty(),
                "{what}: fragment does not use binding {name}"
            );
        }
        assert_eq!(module.global_variables.len(), 2, "{what}: params and tiles");
    }

    #[test]
    fn fixtures_are_the_two_forms() {
        assert!(!PLAIN.contains("var groups:"));
        assert!(GROUPED.contains("var groups:array<vec4f,65>;"));
        validate(PLAIN, "plain");
        validate(GROUPED, "grouped");
    }

    #[test]
    fn every_variant_validates_or_says_why() {
        for (form, text) in [("plain", PLAIN), ("grouped", GROUPED)] {
            for test in ShaderTest::ALL {
                let what = format!("{form} {}", test.name());
                let grouped_only = matches!(test, ShaderTest::ArraysOnly | ShaderTest::Depth8);
                match test.apply(text) {
                    Ok(changed) => {
                        assert!(!(grouped_only && form == "plain"), "{what}: applied");
                        assert_ne!(changed, text, "{what}: no change");
                        validate(&changed, &what);
                    }
                    Err(reason) => {
                        assert!(
                            grouped_only && form == "plain",
                            "{what}: not applied: {reason}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn variants_remove_the_work_they_name() {
        let flat = ShaderTest::Flat.apply(GROUPED).unwrap();
        let fragment = &flat[flat.find("@fragment").unwrap()..];
        assert!(!fragment.contains("samplePixel"));
        let one = ShaderTest::OneSample.apply(GROUPED).unwrap();
        let fragment = &one[one.find("@fragment").unwrap()..];
        assert_eq!(fragment.matches("samplePixel(").count(), 1);
        for test in [ShaderTest::TileOnly, ShaderTest::ArraysOnly] {
            let text = test.apply(GROUPED).unwrap();
            let sample =
                &text[text.find("fn samplePixel").unwrap()..text.find("@fragment").unwrap()];
            assert!(
                !sample.contains("for(var item="),
                "{}: item loop",
                test.name()
            );
            assert_eq!(
                sample.contains("var groups:"),
                test == ShaderTest::ArraysOnly
            );
        }
        let deep = ShaderTest::Depth8.apply(GROUPED).unwrap();
        assert!(
            deep.contains(
                "var groups:array<vec4f,9>;var ids:array<u32,8>;var alphas:array<f32,8>;"
            )
        );
        assert!(!deep.contains("array<vec4f,65>"));
    }

    /// The binding check sees a fragment that drops a binding (the layout would lose it).
    #[test]
    #[should_panic(expected = "fragment does not use binding")]
    fn binding_check_sees_a_dropped_binding() {
        let at = GROUPED.find("@fragment").unwrap();
        let head = "@fragment fn fragment(@builtin(position) pixel:vec4f)->@location(0) vec4f {";
        validate(
            &format!("{}{head}return vec4f(1.0);}}\n", &GROUPED[..at]),
            "constant",
        );
    }

    #[test]
    fn names_and_unknown_text() {
        for test in ShaderTest::ALL {
            assert_eq!(ShaderTest::from_name(test.name()), Some(test));
            assert!(test.apply("fn other()->f32 {return 1.0;}").is_err());
        }
        assert_eq!(ShaderTest::from_name("none"), None);
        assert_eq!(ShaderTest::from_name("Flat"), None);
    }
}

/// The layer render plans of contract 9.9 (`docs/designissues/2026-12-03-gpu-compositor-layers.md`),
/// written from the record's JSON, against `check_layer_plan`.
#[cfg(test)]
mod layer_plan_tests {
    use super::*;
    use serde_json::json;

    fn svg_layer() -> serde_json::Value {
        json!({"abi":"lean-render-plan-v1","mode":"svg-layer","width":64,"height":32,"format":"rgba8unorm",
         "uniform":{"floatCount":8,"rowCount":2,"bytes":32,"offset":0,
                    "bindingType":"read-only-storage","usage":["storage","copy-dst"]},
         "pipeline":{"layout":"auto","vertexEntry":"vertex","fragmentEntry":"fragment",
                     "topology":"triangle-list"},
         "bindGroup":{"index":0,"layoutIndex":0,"binding":0},
         "pass":{"clear":[0,0,0,0],"load":"clear","store":"store"},
         "draw":{"vertexCount":3,"instanceCount":1,"firstVertex":0,"firstInstance":0},
         "texture":{"usage":["render-attachment","texture-binding"],"depth":1},
         "commands":["beginPass","setPipeline","setBindGroup","draw","endPass"]})
    }

    fn composite_window() -> serde_json::Value {
        json!({"abi":"lean-render-plan-v1","mode":"composite-window","width":390,"height":844,"format":"bgra8unorm",
         "uniform":{"floatCount":384,"rowCount":96,"bytes":1536,"offset":0,"bindingType":"uniform",
                    "usage":["uniform","copy-dst"],"slotBytes":256,"dynamicOffset":true},
         "pipeline":{"layout":"explicit","vertexEntry":"vs_composite","fragmentEntry":"fs_composite",
                     "topology":"triangle-list",
                     "blend":{"color":{"src":"one","dst":"one-minus-src-alpha","operation":"add"},
                              "alpha":{"src":"one","dst":"one-minus-src-alpha","operation":"add"}}},
         "bindGroup":{"index":0,"layoutIndex":0,"binding":0,
                      "entries":[{"binding":0,"type":"texture","sampleType":"float","viewDimension":"2d"},
                                 {"binding":1,"type":"sampler","filter":"linear","address":"clamp-to-edge"},
                                 {"binding":2,"type":"uniform","dynamicOffset":true,"size":64},
                                 {"binding":3,"type":"uniform","dynamicOffset":true,"size":16}]},
         "pass":{"clear":[1,1,1,1],"load":"clear","store":"store"},
         "draw":{"vertexCount":6,"instanceCount":1,"firstVertex":0,"firstInstance":0},
         "surface":{"alphaMode":"opaque","usage":["render-attachment"]},
         "perOp":["setScissor","setBindGroup","draw"],
         "commands":["beginPass","setPipeline","perOp","endPass","submit","present"]})
    }

    fn check(
        value: serde_json::Value,
        composite: bool,
        format: &str,
        size: [u32; 2],
        floats: u32,
    ) -> bool {
        let plan: Plan = serde_json::from_value(value).expect("plan parses");
        check_layer_plan(&plan, composite, format, size, floats).is_ok()
    }

    #[test]
    fn the_contract_plans_pass() {
        assert!(check(svg_layer(), false, "rgba8unorm", [64, 32], 8));
        assert!(
            check(composite_window(), true, "bgra8unorm", [390, 844], 384),
            "3 ops"
        );
        let plan: Plan = serde_json::from_value(svg_layer()).unwrap();
        let raster = plan.raster_plan();
        assert_eq!(
            (
                raster.binding,
                raster.vertex_count,
                raster.vertex_entry.as_str()
            ),
            (0, 3, "vertex")
        );
        let plan: Plan = serde_json::from_value(composite_window()).unwrap();
        assert_eq!(plan.composite_plan().fragment_entry, "fs_composite");
    }

    #[test]
    fn a_plan_that_differs_is_refused() {
        assert!(
            !check(svg_layer(), true, "rgba8unorm", [64, 32], 8),
            "wrong mode"
        );
        assert!(
            !check(svg_layer(), false, "rgba8unorm", [64, 33], 8),
            "wrong size"
        );
        assert!(
            !check(svg_layer(), false, "rgba8unorm", [64, 32], 12),
            "wrong floatCount"
        );
        assert!(
            !check(composite_window(), true, "rgba8unorm", [390, 844], 384),
            "wrong format"
        );
        assert!(
            !check(composite_window(), true, "bgra8unorm", [390, 844], 384 + 4),
            "not 2 slots for each op"
        );
        type PlanEdit = fn(&mut serde_json::Value);
        let edits: Vec<(bool, PlanEdit)> = vec![
            (false, |v| v["pass"]["clear"] = json!([0, 0, 0, 1])),
            (false, |v| {
                v["texture"]["usage"] = json!(["render-attachment"])
            }),
            (false, |v| {
                v["commands"] = json!([
                    "beginPass",
                    "setPipeline",
                    "setBindGroup",
                    "draw",
                    "endPass",
                    "submit"
                ])
            }),
            (
                false,
                |v| v["surface"] = json!({"alphaMode":"opaque","usage":["render-attachment"]}),
            ),
            (true, |v| v["draw"]["vertexCount"] = json!(3)),
            (true, |v| {
                v["pipeline"]["blend"]["alpha"]["dst"] = json!("zero")
            }),
            (true, |v| v["uniform"]["slotBytes"] = json!(128)),
            (true, |v| v["uniform"]["dynamicOffset"] = json!(false)),
            (true, |v| v["bindGroup"]["entries"][3]["size"] = json!(32)),
            (true, |v| v["perOp"] = json!(["setBindGroup", "draw"])),
            (true, |v| v["pipeline"]["layout"] = json!("auto")),
        ];
        for (index, (composite, edit)) in edits.into_iter().enumerate() {
            let mut value = if composite {
                composite_window()
            } else {
                svg_layer()
            };
            edit(&mut value);
            let (format, size, floats) = if composite {
                ("bgra8unorm", [390, 844], 384)
            } else {
                ("rgba8unorm", [64, 32], 8)
            };
            assert!(
                !check(value, composite, format, size, floats),
                "edit {index} passed"
            );
        }
    }
}

/// The composite alpha mode of a surface: `Opaque` first, then `Inherit`, then the first mode
/// offered. Frames are always drawn fully opaque, so `Inherit` and the premultiplied modes show
/// the same picture.
fn surface_alpha(modes: &[wgpu::CompositeAlphaMode]) -> Option<wgpu::CompositeAlphaMode> {
    [wgpu::CompositeAlphaMode::Opaque, wgpu::CompositeAlphaMode::Inherit]
        .into_iter()
        .find(|mode| modes.contains(mode))
        .or_else(|| modes.first().copied())
}

#[cfg(test)]
mod surface_alpha_tests {
    use super::surface_alpha;
    use wgpu::CompositeAlphaMode as M;

    #[test]
    fn opaque_first_then_inherit_then_any() {
        assert_eq!(surface_alpha(&[M::PreMultiplied, M::Opaque]), Some(M::Opaque));
        assert_eq!(surface_alpha(&[M::Inherit]), Some(M::Inherit));
        assert_eq!(surface_alpha(&[M::PostMultiplied]), Some(M::PostMultiplied));
        assert_eq!(surface_alpha(&[]), None);
    }
}

/// One text for `Gpu::warm_pipelines`: a layer raster text (`raster`) or a scene text, with its
/// kinds and form (`Scene::kinds`, `Scene::form`).
#[derive(Clone, Debug)]
pub struct WarmText {
    pub raster: bool,
    pub grouped: bool,
    pub form: u32,
    pub kinds: u32,
    pub text: String,
}

/// The shader texts that `Gpu::warm_pipelines` compiles, in order (the engine's `gpuShaders`
/// answer: the texts of the base kinds, then those of all kinds).
#[derive(Clone, Debug, Default)]
pub struct WarmTexts {
    pub items: Vec<WarmText>,
}

impl WarmTexts {
    /// The texts of the engine's `gpuShaders` answer for one frame path (`raster`: the layer
    /// raster path): the base kinds first, then all kinds. An engine without the base texts
    /// gives the text of all kinds only.
    pub fn from_answer(answer: &serde_json::Value, raster: bool) -> Self {
        let kinds = |key: &str, default: u32| {
            answer[key].as_u64().and_then(|k| u32::try_from(k).ok()).unwrap_or(default)
        };
        let all = kinds("kindsAll", bubblepop_native_core::SHADER_KINDS_ALL);
        let base = kinds("kindsBase", all);
        let (base_key, all_key) = if raster {
            ("rasterWgslBase", "rasterWgsl")
        } else {
            ("sceneWgslBase", "sceneWgsl")
        };
        let mut items = Vec::new();
        for (key, k) in [(base_key, base), (all_key, all)] {
            if let Some(text) = answer[key].as_str().filter(|t| !t.is_empty()) {
                items.push(WarmText { raster, grouped: false, form: 0, kinds: k, text: text.to_owned() });
            }
        }
        Self { items }
    }
}

/// The render pipeline of the plain scene shader: one function for the frame and for the
/// warm-up thread, so that the driver gets the same pipeline (issue 1495).
fn make_scene_pipeline(
    device: &wgpu::Device,
    cache: Option<&wgpu::PipelineCache>,
    source: &str,
    vertex_entry: &str,
    fragment_entry: &str,
    format: wgpu::TextureFormat,
) -> wgpu::RenderPipeline {
    let shader = device.create_shader_module(wgpu::ShaderModuleDescriptor {
        label: None,
        source: wgpu::ShaderSource::Wgsl(source.into()),
    });
    device.create_render_pipeline(&wgpu::RenderPipelineDescriptor {
        label: None,
        layout: None,
        vertex: wgpu::VertexState {
            module: &shader,
            entry_point: Some(vertex_entry),
            buffers: &[],
            compilation_options: Default::default(),
        },
        fragment: Some(wgpu::FragmentState {
            module: &shader,
            entry_point: Some(fragment_entry),
            targets: &[Some(format.into())],
            compilation_options: Default::default(),
        }),
        primitive: wgpu::PrimitiveState::default(),
        depth_stencil: None,
        multisample: wgpu::MultisampleState::default(),
        multiview_mask: None,
        cache,
    })
}

/// One JSON line on standard error for a render pipeline that was made: its kind, the bytes of
/// its WGSL and the wall time of `create_shader_module` plus `create_render_pipeline` (which is
/// where the platform's shader compiler runs, on the calling thread, for Vulkan and Metal).
/// Pipelines made in this process (`pipeline_made`): the pipeline cache is written when it moves.
static PIPELINES_MADE: AtomicU64 = AtomicU64::new(0);

pub(crate) fn pipeline_made(kind: &str, wgsl_bytes: usize, start: Instant) {
    pipeline_made_kinds(kind, None, wgsl_bytes, start);
}

/// `pipeline_made` with the shader kinds of the text (issue 1495).
pub(crate) fn pipeline_made_kinds(kind: &str, kinds: Option<u32>, wgsl_bytes: usize, start: Instant) {
    PIPELINES_MADE.fetch_add(1, Ordering::Relaxed);
    let kinds = kinds.map_or(String::new(), |k| format!(",\"kinds\":{k}"));
    eprintln!(
        "{{\"gpuPipeline\":{{\"kind\":\"{kind}\"{kinds},\"wgslBytes\":{wgsl_bytes},\"ms\":{:.1}}}}}",
        ms_since(start)
    );
}

/// The driver's compile time of the scene shader (issue 1495: 23.8 s for the layer raster
/// pipeline on the moto g06's Mali-G52, 21,509 bytes of WGSL). Mesa (lavapipe) inlines every
/// function as the Mali compiler does, so a shader whose fragment calls `samplePixel` at 16 sites
/// compiles 16 copies of it. Run on Linux:
/// `VK_ICD_FILENAMES=/usr/share/vulkan/icd.d/lvp_icd.json cargo test --features vulkan --lib
/// pipeline_compile -- --ignored --nocapture`; `FOAFNAUT_WGSL_FILES` (paths split by `:`) adds
/// other texts. Prints one line for each text: bytes, `samplePixel` call sites, ms.
#[cfg(test)]
mod pipeline_compile_tests {
    const PLAIN: &str = include_str!("../tests/fixtures/scene-plain.wgsl");
    const GROUPED: &str = include_str!("../tests/fixtures/scene-grouped.wgsl");

    fn compile_ms(device: &wgpu::Device, text: &str) -> f64 {
        let start = std::time::Instant::now();
        let shader = device.create_shader_module(wgpu::ShaderModuleDescriptor {
            label: None,
            source: wgpu::ShaderSource::Wgsl(text.into()),
        });
        let _pipeline = device.create_render_pipeline(&wgpu::RenderPipelineDescriptor {
            label: None,
            layout: None,
            vertex: wgpu::VertexState {
                module: &shader,
                entry_point: Some("vertex"),
                buffers: &[],
                compilation_options: Default::default(),
            },
            fragment: Some(wgpu::FragmentState {
                module: &shader,
                entry_point: Some("fragment"),
                targets: &[Some(wgpu::TextureFormat::Rgba8Unorm.into())],
                compilation_options: Default::default(),
            }),
            primitive: wgpu::PrimitiveState::default(),
            depth_stencil: None,
            multisample: wgpu::MultisampleState::default(),
            multiview_mask: None,
            cache: None,
        });
        device.poll(wgpu::PollType::wait_indefinitely()).ok();
        start.elapsed().as_secs_f64() * 1000.0
    }

    #[test]
    fn the_fragment_calls_sample_pixel_at_one_site() {
        for (form, text) in [("plain", PLAIN), ("grouped", GROUPED)] {
            let fragment = &text[text.find("@fragment").unwrap()..];
            assert_eq!(fragment.matches("samplePixel(").count(), 1,
                "{form}: one call site in a loop over the sample offsets (issue 1495)");
        }
    }

    #[test]
    #[ignore = "needs a GPU adapter, for example lavapipe"]
    fn pipeline_compile_time() {
        let instance = wgpu::Instance::new(wgpu::InstanceDescriptor::new_without_display_handle());
        let adapter =
            pollster::block_on(instance.request_adapter(&wgpu::RequestAdapterOptions::default()))
                .expect("no adapter");
        let info = adapter.get_info();
        let (device, _queue) =
            pollster::block_on(adapter.request_device(&wgpu::DeviceDescriptor::default()))
                .expect("no device");
        let mut texts: Vec<(String, String)> =
            vec![("plain".into(), PLAIN.into()), ("grouped".into(), GROUPED.into())];
        if let Ok(files) = std::env::var("FOAFNAUT_WGSL_FILES") {
            for path in files.split(':').filter(|p| !p.is_empty()) {
                texts.push((path.into(), std::fs::read_to_string(path).expect("read WGSL file")));
            }
        }
        for (name, text) in &texts {
            let fragment = &text[text.find("@fragment").unwrap_or(0)..];
            let ms = compile_ms(&device, text);
            eprintln!(
                "{{\"pipelineCompile\":{{\"adapter\":\"{}\",\"text\":\"{name}\",\"bytes\":{},\"sampleSites\":{},\"ms\":{ms:.1}}}}}",
                info.name,
                text.len(),
                fragment.matches("samplePixel(").count()
            );
        }
    }
}
