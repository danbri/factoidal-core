use serde::Deserialize;
use std::num::NonZeroU64;
use std::sync::Arc;
use std::sync::atomic::{AtomicU8, Ordering};
use std::time::Instant;

// The scene words go to the GPU as raw bytes; the WGSL reads them as little-endian.
#[cfg(not(target_endian = "little"))]
compile_error!("the lean-svg-v1 scene upload assumes a little-endian target");

use crate::engine::{DeviceLimits, Engine};
use crate::layers;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

#[derive(Deserialize)]
pub struct Scene {
    pub abi: String,
    pub width: u32,
    pub height: u32,
    pub data: Vec<f32>,
    pub tiles: Vec<u32>,
    pub wgsl: String,
}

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
    handle: wgpu::RenderPipeline,
}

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
            || self.last_chosen.is_some_and(|at| now.duration_since(at) < PASS_TIMER_PERIOD)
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
    pub fn span_writes(&self, first: bool, last: bool) -> Option<wgpu::RenderPassTimestampWrites<'_>> {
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
            &self.resolve, 0, &self.readback, 0, Some(2 * wgpu::QUERY_SIZE as u64),
        );
    }

    /// Asks for the readback of a measured frame. Call after the submit.
    pub fn request_readback(&self) {
        self.state.store(READBACK_WAITING, Ordering::Release);
        let state = Arc::clone(&self.state);
        self.readback.map_async(wgpu::MapMode::Read, .., move |result| {
            let next = if result.is_ok() { READBACK_READY } else { READBACK_FAILED };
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
    text[first + pattern.len()..].find(pattern).is_none().then_some(first)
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
                if !body.starts_with("let s0=") {
                    return Err("fragment does not start with let s0=");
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
    config: Option<wgpu::SurfaceConfiguration>,
    pipeline: Option<CompiledPipeline>,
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
    /// The texture pool bound for the compositor (`set_texture_pool`); 0, no pool.
    pool_budget: u64,
    /// The layer render plans from Lean, by their inputs (`layer_plan`).
    layer_plans: Vec<(LayerPlanKey, Plan)>,
}

/// What `Gpu::present_composite` did.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CompositeOutcome {
    /// The frame was drawn, submitted and presented.
    Presented,
    /// The surface gave no drawable; nothing was encoded (as `present` answering false).
    NoDrawable,
    /// `compositeSame`: no submit; the shown image stays (contract 9.10, code 2).
    Same,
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
const COMPOSITE_SLOT_FLOATS: u32 = 64;

/// Checks a layer render plan from Lean against contract 9.9 of
/// `docs/designissues/2026-12-03-gpu-compositor-layers.md`: `svg-layer` (`composite` false)
/// or `composite-window`, for `size`, `floats` and the requested surface `format` (the
/// layer format is always `rgba8unorm`). All the plan reading of the two modes is here, so
/// that a change of fields touches one place.
fn check_layer_plan(plan: &Plan, composite: bool, format: &str, size: [u32; 2], floats: u32) -> Result<()> {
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
        let over = serde_json::json!({"src": "one", "dst": "one-minus-src-alpha", "operation": "add"});
        let entries = serde_json::json!([
            {"binding": 0, "type": "texture", "sampleType": "float", "viewDimension": "2d"},
            {"binding": 1, "type": "sampler", "filter": "linear", "address": "clamp-to-edge"},
            {"binding": 2, "type": "uniform", "dynamicOffset": true, "size": 64},
            {"binding": 3, "type": "uniform", "dynamicOffset": true, "size": 16}
        ]);
        plan.mode == "composite-window"
            && plan.format == format
            && floats > 0
            && floats % (2 * COMPOSITE_SLOT_FLOATS) == 0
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
            && plan.per_op.as_deref() == Some(&["setScissor".to_owned(), "setBindGroup".to_owned(), "draw".to_owned()][..])
            && plan.commands
                == [Command::BeginPass, Command::SetPipeline, Command::PerOp, Command::EndPass, Command::Submit, Command::Present]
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
                == [Command::BeginPass, Command::SetPipeline, Command::SetBindGroup, Command::Draw, Command::EndPass]
    };
    if !(common && fits) {
        let mode = if composite { "composite-window" } else { "svg-layer" };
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

impl<'window> Gpu<'window> {
    /// The frame latency that the next surface configuration uses.
    #[allow(dead_code)] // read by the iOS view host only
    pub fn frame_latency(&self) -> u32 {
        self.frame_latency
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
            self.config = None;
        }
        true
    }

    pub fn from_surface(
        instance: wgpu::Instance,
        surface: wgpu::Surface<'window>,
    ) -> Result<Self> {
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
            eprintln!("BubblePopView WebGPU adapter: {} ({:?}, {:?})", info.name, info.backend, info.device_type);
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
        if !caps.alpha_modes.contains(&wgpu::CompositeAlphaMode::Opaque) {
            return Err("native surface cannot present opaque frames".into());
        }
        let want_timer = cfg!(target_os = "ios")
            || std::env::var_os("FOAFNAUT_NATIVE_GPU_PASS_TIME").is_some();
        let timer_features = if want_timer {
            adapter.features() & wgpu::Features::TIMESTAMP_QUERY
        } else {
            wgpu::Features::empty()
        };
        let (device, queue) =
            pollster::block_on(adapter.request_device(&wgpu::DeviceDescriptor {
                required_features: timer_features,
                required_limits: adapter.limits(),
                ..Default::default()
            }))?;
        let timer = (!timer_features.is_empty()).then(|| PassTimer::new(&device, &queue));
        Ok(Self {
            surface,
            device,
            queue,
            format,
            config: None,
            pipeline: None,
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
            pool_budget: layers::POOL_BUDGET_BYTES,
            layer_plans: Vec::new(),
        })
    }

    /// Makes sure `slot` holds a buffer of at least `bytes`. A new buffer has
    /// half again the size asked for, within the device limit, so a scene that
    /// grows a little does not reallocate on each frame. True when it made one.
    fn keep_buffer(device: &wgpu::Device, slot: &mut Option<KeptBuffer>, bytes: u64) -> Result<bool> {
        if slot.as_ref().is_some_and(|kept| kept.capacity >= bytes) {
            return Ok(false);
        }
        let limit = device.limits().max_buffer_size;
        if bytes == 0 || bytes % 4 != 0 || bytes > limit {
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

    pub fn present(&mut self, engine: &Engine, scene: Scene) -> Result<bool> {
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
        let key = PlanKey { width: size[0], height: size[1], floats };
        let plan = match &self.plan {
            Some((kept, plan)) if *kept == key => plan.clone(),
            _ => {
                self.trace("requesting frame plan from the engine");
                let plan: Plan = serde_json::from_value(engine.render_plan(
                    c"svg-window",
                    format,
                    size,
                    floats,
                    &DeviceLimits {
                        uniform_bytes:
                            u32::try_from(limits.max_uniform_buffer_binding_size).unwrap_or(u32::MAX),
                        texture_dimension: limits.max_texture_dimension_2d,
                        storage_bytes:
                            u32::try_from(limits.max_storage_buffer_binding_size).unwrap_or(u32::MAX),
                        buffer_bytes: u32::try_from(limits.max_buffer_size).unwrap_or(u32::MAX),
                    },
                )?)?;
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
                alpha_mode: wgpu::CompositeAlphaMode::Opaque,
                view_formats: vec![],
            };
            self.trace("configuring surface");
            self.surface.configure(&self.device, &config);
            self.config = Some(config);
        }
    }

    /// Test only (iOS launch argument `-BubblePopGpuLoop`): draws the last scene
    /// again from the buffers, pipeline and bind group that this `Gpu` holds, and
    /// presents it. No engine call, no plan request, no upload: `upload_ms` is 0
    /// and `data_bytes`, `tile_bytes` give the bound lengths of the kept scene.
    /// The surface configuration is the one `present` uses. An error when no
    /// scene was drawn yet.
    #[allow(dead_code)] // called by the iOS view host only
    pub fn redraw(&mut self) -> Result<bool> {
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
        result
    }

    fn surface_format_name(&self) -> &'static std::ffi::CStr {
        if self.format == wgpu::TextureFormat::Bgra8Unorm { c"bgra8unorm" } else { c"rgba8unorm" }
    }

    fn device_limits(&self) -> DeviceLimits {
        let limits = self.device.limits();
        DeviceLimits {
            uniform_bytes: u32::try_from(limits.max_uniform_buffer_binding_size).unwrap_or(u32::MAX),
            texture_dimension: limits.max_texture_dimension_2d,
            storage_bytes: u32::try_from(limits.max_storage_buffer_binding_size).unwrap_or(u32::MAX),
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
    fn layer_plan(&mut self, engine: &Engine, composite: bool, size: [u32; 2], floats: u32) -> Result<Plan> {
        let key = LayerPlanKey { composite, width: size[0], height: size[1], floats };
        if let Some((_, plan)) = self.layer_plans.iter().find(|(kept, _)| *kept == key) {
            return Ok(plan.clone());
        }
        let format = if composite { self.surface_format_name() } else { c"rgba8unorm" };
        let mode = if composite { c"composite-window" } else { c"svg-layer" };
        let plan: Plan = serde_json::from_value(engine.render_plan(mode, format, size, floats, &self.device_limits())?)?;
        check_layer_plan(&plan, composite, format.to_str()?, size, floats)?;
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
    /// With `compositeSame`, no GPU work is done.
    ///
    /// Order: the plans and the drawable are got before any raster is encoded, so that a
    /// frame with no drawable keeps no texture that was never drawn.
    #[allow(dead_code)] // called by the iOS view host only
    pub fn present_composite(&mut self, engine: &Engine, frame: &layers::CompositeFrame) -> Result<CompositeOutcome> {
        self.last_timing = FrameTiming::default().with_timer(self.timer.as_ref());
        let plan_start = Instant::now();
        if self.layers.is_none() {
            let timers = self.device.features().contains(wgpu::Features::TIMESTAMP_QUERY) && self.timer.is_some();
            let mut compositor = layers::Compositor::new(&self.device, &self.queue, timers);
            compositor.set_pool_budget(self.pool_budget);
            self.layers = Some(compositor);
        }
        let mut compositor = self.layers.take().expect("compositor made");
        let result = self.present_composite_with(engine, frame, &mut compositor, plan_start);
        if let Err(error) = &result {
            // The frame is refused before its submit: its rasters leave the cache, and the
            // next request carries compositeRefused (Compositor::refuse_frame). An allocation
            // error may have lost textures: then the whole cache goes.
            let lost = matches!(error.downcast_ref::<wgpu::Error>(), Some(wgpu::Error::OutOfMemory { .. }));
            compositor.refuse_frame(lost);
        }
        self.layers = Some(compositor);
        result
    }

    fn present_composite_with(
        &mut self,
        engine: &Engine,
        frame: &layers::CompositeFrame,
        compositor: &mut layers::Compositor,
        plan_start: Instant,
    ) -> Result<CompositeOutcome> {
        let (raster_timed, composite_timed) = compositor.prepare(&self.device, frame)?;
        if frame.same {
            compositor.stats.composite_same_frames += 1;
            self.last_timing.plan_ms = ms_since(plan_start);
            return Ok(CompositeOutcome::Same);
        }
        let size = [frame.width, frame.height];
        let ops = u32::try_from(frame.ops.len().max(1))?;
        let floats = ops.checked_mul(2 * COMPOSITE_SLOT_FLOATS).ok_or("composite op count overflow")?;
        let composite_plan = self.layer_plan(engine, true, size, floats)?;
        let mut raster_plan: Option<layers::RasterPlan> = None;
        for raster in &frame.rasters {
            let floats = u32::try_from(raster.data.len())?;
            let plan = self.layer_plan(engine, false, [raster.width, raster.height], floats)?.raster_plan();
            match &raster_plan {
                Some(first) if *first != plan => return Err("svg-layer plans differ between rasters".into()),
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
                self.config = None;
                texture
            }
            wgpu::CurrentSurfaceTexture::Outdated => {
                self.config = None;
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
        let view = texture.texture.create_view(&wgpu::TextureViewDescriptor::default());
        let mut encoder = self.device.create_command_encoder(&wgpu::CommandEncoderDescriptor::default());
        let encoded = (|| -> Result<()> {
            if let Some(plan) = &raster_plan {
                compositor.encode_rasters(&self.device, &self.queue, &mut encoder, plan, frame, raster_timed)?;
            }
            compositor.encode_composite(
                &self.device, &self.queue, &mut encoder, &view, self.format,
                &composite_plan.composite_plan(), frame, composite_timed,
            )
        })();
        let popped = [
            pollster::block_on(validation_scope.pop()),
            pollster::block_on(memory_scope.pop()),
        ];
        if let Err(error) = encoded {
            return Err(error);
        }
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
        if compositor.take_poll_wanted() {
            if let Err(error) = self.device.poll(wgpu::PollType::Poll) {
                eprintln!("layers: device poll after a raster batch failed: {error}");
            }
        }
        let present_start = Instant::now();
        texture.present();
        self.last_timing.present_ms = ms_since(present_start);
        Ok(CompositeOutcome::Presented)
    }

    fn draw(&mut self, scene: Scene, plan: Plan) -> Result<bool> {
        let setup_start = Instant::now();
        self.configure(&plan);

        // Reuse only the exact shader and descriptor supplied by the engine.
        // The surface format and device are fixed for this window.
        if self
            .pipeline
            .as_ref()
            .is_none_or(|cached| cached.descriptor != plan.pipeline || cached.wgsl != scene.wgsl)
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
            let shader = self
                .device
                .create_shader_module(wgpu::ShaderModuleDescriptor {
                    label: None,
                    source: wgpu::ShaderSource::Wgsl(source.into()),
                });
            let pipeline = self
                .device
                .create_render_pipeline(&wgpu::RenderPipelineDescriptor {
                    label: None,
                    layout: None,
                    vertex: wgpu::VertexState {
                        module: &shader,
                        entry_point: Some(&plan.pipeline.vertex_entry),
                        buffers: &[],
                        compilation_options: Default::default(),
                    },
                    fragment: Some(wgpu::FragmentState {
                        module: &shader,
                        entry_point: Some(&plan.pipeline.fragment_entry),
                        targets: &[Some(self.format.into())],
                        compilation_options: Default::default(),
                    }),
                    primitive: wgpu::PrimitiveState::default(),
                    depth_stencil: None,
                    multisample: wgpu::MultisampleState::default(),
                    multiview_mask: None,
                    cache: None,
                });
            // A bind group belongs to the layout of the pipeline that made it.
            self.group = None;
            self.pipeline = Some(CompiledPipeline {
                descriptor: plan.pipeline.clone(),
                wgsl: scene.wgsl,
                handle: pipeline,
            });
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
        self.queue.write_buffer(data, 0, bytemuck::cast_slice(scene.data.as_slice()));
        self.queue.write_buffer(tiles, 0, bytemuck::cast_slice(scene.tiles.as_slice()));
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
            self.group = Some(KeptGroup { data_bytes, tile_bytes, group });
        }
        self.last_timing.upload_ms = ms_since(upload_start);
        self.encode_and_present(&plan)
    }

    /// Acquires a drawable, encodes the commands of `plan` with the kept pipeline
    /// and bind group, submits and presents. Sets the acquire, encode, submit and
    /// present times of `last_timing`.
    fn encode_and_present(&mut self, plan: &Plan) -> Result<bool> {
        let pipeline = &self.pipeline.as_ref().ok_or("pipeline not initialised")?.handle;
        let group = &self.group.as_ref().ok_or("bind group not kept")?.group;
        self.trace("acquiring surface texture");
        let acquire_start = Instant::now();
        let acquired = self.surface.get_current_texture();
        self.last_timing.acquire_ms = ms_since(acquire_start);
        let mut texture = Some(match acquired {
            wgpu::CurrentSurfaceTexture::Success(texture) => texture,
            wgpu::CurrentSurfaceTexture::Suboptimal(texture) => {
                self.config = None;
                texture
            }
            wgpu::CurrentSurfaceTexture::Outdated => {
                self.config = None;
                return Ok(false);
            }
            wgpu::CurrentSurfaceTexture::Occluded | wgpu::CurrentSurfaceTexture::Timeout => {
                return Ok(false);
            }
            status => return Err(format!("native surface acquisition failed: {status:?}").into()),
        });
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
        if resolved {
            if let Some(timer) = self.timer.as_ref() {
                timer.request_readback();
            }
        }
        self.last_timing.encode_ms = (ms_since(encode_start)
            - self.last_timing.submit_ms
            - self.last_timing.present_ms)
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
        assert_eq!(pass_ms(u64::MAX, 9, 1.0), None, "begin MTLCounterErrorValue");
        assert_eq!(pass_ms(9, u64::MAX, 1.0), None, "end MTLCounterErrorValue");
        assert_eq!(pass_sample(10, 9, 1.0), Err(PassReject::Order));
        assert_eq!(pass_sample(0, 9, 1.0), Err(PassReject::Zero));
        assert_eq!(pass_sample(9, 0, 1.0), Err(PassReject::Zero));
        assert_eq!(pass_sample(u64::MAX, 9, 1.0), Err(PassReject::Max));
        assert_eq!(pass_sample(0, u64::MAX, 1.0), Err(PassReject::Max), "Max is checked first");
        assert_eq!(order_ms(3_000_010, 10, 1.0), 3.0, "begin minus end, in ms");
        assert_eq!(order_ms(10, 20, 1.0), 0.0, "no offset when end is after begin");
    }

    /// Runs the timer on a real device with no surface: 40 frames 100 ms apart on
    /// the timer's clock. With PASS_TIMER_PERIOD 500 ms, 8 frames are chosen.
    /// Linux: `VK_ICD_FILENAMES=/usr/share/vulkan/icd.d/lvp_icd.json` (lavapipe).
    /// `wait`: the test waits for the GPU after each frame. Without it, only the
    /// timer's own `PollType::Poll` runs, as in the hosts.
    fn run_frames(wait: bool) -> (PassTimerCounts, f64) {
        let instance = wgpu::Instance::new(wgpu::InstanceDescriptor::new_without_display_handle());
        let adapter = pollster::block_on(instance.request_adapter(&wgpu::RequestAdapterOptions::default()))
            .expect("no adapter");
        let info = adapter.get_info();
        eprintln!("pass timer test adapter: {} ({:?})", info.name, info.backend);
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
            size: wgpu::Extent3d { width: 64, height: 64, depth_or_array_layers: 1 },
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
            let measure = timer.collect_and_choose(&device, start + Duration::from_millis(100 * frame));
            let mut encoder = device.create_command_encoder(&wgpu::CommandEncoderDescriptor::default());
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
                    timestamp_writes: if measure { Some(timer.timestamp_writes()) } else { None },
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
                device.poll(wgpu::PollType::wait_indefinitely()).expect("poll");
            } else {
                std::thread::sleep(Duration::from_millis(5));
            }
            seen.push(timer.counts.samples);
        }
        let counts = timer.counts;
        eprintln!("pass timer (wait {wait}) counts: {counts:?}, last_ms {}, samples by frame {seen:?}", timer.last_ms);
        (counts, timer.last_ms)
    }

    #[test]
    #[ignore = "needs a GPU adapter with TIMESTAMP_QUERY, for example lavapipe"]
    fn pass_timer_samples_rise_frame_after_frame() {
        let (counts, last_ms) = run_frames(true);
        assert_eq!(counts.chosen, 8, "one frame each 500 ms of 4 s");
        assert_eq!(counts.map_failures, 0);
        assert_eq!(counts.samples + counts.rejects, 8, "every chosen frame was read back");
        assert!(counts.samples >= 7, "valid samples: {counts:?}");
        assert!(last_ms >= 0.0);
    }

    #[test]
    #[ignore = "needs a GPU adapter with TIMESTAMP_QUERY, for example lavapipe"]
    fn pass_timer_samples_rise_with_no_wait() {
        let (counts, last_ms) = run_frames(false);
        assert!(counts.chosen >= 6, "chosen: {counts:?}");
        assert_eq!(counts.map_failures, 0);
        assert!(counts.samples + counts.rejects + 1 >= counts.chosen, "readbacks arrive: {counts:?}");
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
        let module = naga::front::wgsl::parse_str(text)
            .unwrap_or_else(|error| panic!("{what}: WGSL front end: {}", error.emit_to_string(text)));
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
            assert!(!uses[handle].is_empty(), "{what}: fragment does not use binding {name}");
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
                        assert!(grouped_only && form == "plain", "{what}: not applied: {reason}");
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
            let sample = &text[text.find("fn samplePixel").unwrap()..text.find("@fragment").unwrap()];
            assert!(!sample.contains("for(var item="), "{}: item loop", test.name());
            assert_eq!(sample.contains("var groups:"), test == ShaderTest::ArraysOnly);
        }
        let deep = ShaderTest::Depth8.apply(GROUPED).unwrap();
        assert!(deep.contains(
            "var groups:array<vec4f,9>;var ids:array<u32,8>;var alphas:array<f32,8>;"
        ));
        assert!(!deep.contains("array<vec4f,65>"));
    }

    /// The binding check sees a fragment that drops a binding (the layout would lose it).
    #[test]
    #[should_panic(expected = "fragment does not use binding")]
    fn binding_check_sees_a_dropped_binding() {
        let at = GROUPED.find("@fragment").unwrap();
        let head = "@fragment fn fragment(@builtin(position) pixel:vec4f)->@location(0) vec4f {";
        validate(&format!("{}{head}return vec4f(1.0);}}\n", &GROUPED[..at]), "constant");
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

    fn check(value: serde_json::Value, composite: bool, format: &str, size: [u32; 2], floats: u32) -> bool {
        let plan: Plan = serde_json::from_value(value).expect("plan parses");
        check_layer_plan(&plan, composite, format, size, floats).is_ok()
    }

    #[test]
    fn the_contract_plans_pass() {
        assert!(check(svg_layer(), false, "rgba8unorm", [64, 32], 8));
        assert!(check(composite_window(), true, "bgra8unorm", [390, 844], 384), "3 ops");
        let plan: Plan = serde_json::from_value(svg_layer()).unwrap();
        let raster = plan.raster_plan();
        assert_eq!((raster.binding, raster.vertex_count, raster.vertex_entry.as_str()), (0, 3, "vertex"));
        let plan: Plan = serde_json::from_value(composite_window()).unwrap();
        assert_eq!(plan.composite_plan().fragment_entry, "fs_composite");
    }

    #[test]
    fn a_plan_that_differs_is_refused() {
        assert!(!check(svg_layer(), true, "rgba8unorm", [64, 32], 8), "wrong mode");
        assert!(!check(svg_layer(), false, "rgba8unorm", [64, 33], 8), "wrong size");
        assert!(!check(svg_layer(), false, "rgba8unorm", [64, 32], 12), "wrong floatCount");
        assert!(!check(composite_window(), true, "rgba8unorm", [390, 844], 384), "wrong format");
        assert!(!check(composite_window(), true, "bgra8unorm", [390, 844], 384 + 4), "not 2 slots for each op");
        let edits: Vec<(bool, fn(&mut serde_json::Value))> = vec![
            (false, |v| v["pass"]["clear"] = json!([0, 0, 0, 1])),
            (false, |v| v["texture"]["usage"] = json!(["render-attachment"])),
            (false, |v| v["commands"] = json!(["beginPass","setPipeline","setBindGroup","draw","endPass","submit"])),
            (false, |v| v["surface"] = json!({"alphaMode":"opaque","usage":["render-attachment"]})),
            (true, |v| v["draw"]["vertexCount"] = json!(3)),
            (true, |v| v["pipeline"]["blend"]["alpha"]["dst"] = json!("zero")),
            (true, |v| v["uniform"]["slotBytes"] = json!(128)),
            (true, |v| v["uniform"]["dynamicOffset"] = json!(false)),
            (true, |v| v["bindGroup"]["entries"][3]["size"] = json!(32)),
            (true, |v| v["perOp"] = json!(["setBindGroup","draw"])),
            (true, |v| v["pipeline"]["layout"] = json!("auto")),
        ];
        for (index, (composite, edit)) in edits.into_iter().enumerate() {
            let mut value = if composite { composite_window() } else { svg_layer() };
            edit(&mut value);
            let (format, size, floats) = if composite { ("bgra8unorm", [390, 844], 384) } else { ("rgba8unorm", [64, 32], 8) };
            assert!(!check(value, composite, format, size, floats), "edit {index} passed");
        }
    }
}

/// A page run through the engine in composite mode (`compositeLayers: 1`) and the host's
/// compositor on a GPU adapter without a window (lavapipe on Linux): the counts of the
/// layers record (frames in composite mode, fallback frames by reason, rastersMade,
/// rasterPx, textureBytes, gpuRasterMs, gpuCompositeMs) and, at the sample times, the
/// composited image against the engine's plain CPU drawing (`cpu: true`) of a second
/// session driven with the same turns.
///
///     FOAFNAUT_LAYERS_LIB=.../libweb-render.so FOAFNAUT_LAYERS_SCALE=3 \
///     VK_ICD_FILENAMES=/usr/share/vulkan/icd.d/lvp_icd.json \
///     cargo test --locked layers_run -- --ignored --nocapture
///
/// Optional: FOAFNAUT_LAYERS_HTML (default the ident page of tools/ios/pages),
/// FOAFNAUT_LAYERS_POINTS (default 402x778), FOAFNAUT_LAYERS_STEP_MS (default 25),
/// FOAFNAUT_LAYERS_SAMPLES (seconds, default 1.5,3,8,15,24,32), FOAFNAUT_LAYERS_OUT (a
/// directory for the RGBA images of both paths at each sample).
/// One JSON line for each sample and one for the run, on standard output.
#[cfg(test)]
mod layers_run {
    use super::*;
    use serde_json::{Value, json};
    use std::collections::BTreeMap;

    fn env(name: &str) -> Option<String> {
        std::env::var(name).ok().filter(|v| !v.is_empty())
    }

    /// FOAFNAUT_LAYERS_TURN_LOG=N: one line for each script turn of N ms or more, with the
    /// fields of the phone's `bubblepopTurn` line (instructions, stepsPerMs, clock, nextWake).
    fn turn_log(kind: &str, begin: std::time::Instant, turn: &Value) {
        let Some(limit) = env("FOAFNAUT_LAYERS_TURN_LOG").and_then(|v| v.parse::<f64>().ok()) else { return };
        let ms = begin.elapsed().as_secs_f64() * 1000.0;
        if ms < limit {
            return;
        }
        let steps = turn["instructions"].as_f64();
        println!("{}", json!({"layersTurn": kind, "ms": (ms * 10.0).round() / 10.0, "instructions": steps,
            "stepsPerMs": steps.map(|s| (s / ms.max(1e-9)).round()), "clock": turn["clock"],
            "nextWake": turn["nextWake"], "changed": turn["changed"], "error": turn["error"],
            "ns": turn["ns"], "layouts": turn["layouts"], "layoutWhy": turn["layoutWhy"],
            "wholeStyles": turn["wholeStyles"], "wholeWhy": turn["wholeWhy"], "partStyles": turn["partStyles"],
            "tasks": turn["tasks"], "timers": turn["timers"], "jobs": turn["jobs"], "reads": turn["reads"],
            "readOps": turn["readOps"], "commandCount": turn["commandCount"], "frames": turn["frames"]}));
    }

    fn split(packet: &[u8]) -> Result<(Value, Vec<&[u8]>)> {
        let word = |at: usize| -> Result<usize> {
            Ok(u32::from_le_bytes(packet.get(at..at + 4).ok_or("short packet")?.try_into()?) as usize)
        };
        if word(0)? != packet.len() {
            return Err("packet total differs from its length".into());
        }
        let (json_len, count) = (word(4)?, word(8)?);
        let mut cursor = 12 + 4 * count;
        let head = serde_json::from_slice(packet.get(cursor..cursor + json_len).ok_or("short head")?)?;
        cursor += json_len;
        let mut sections = Vec::new();
        for index in 0..count {
            let len = word(12 + 4 * index)?;
            sections.push(packet.get(cursor..cursor + len).ok_or("short section")?);
            cursor += len + (4 - len % 4) % 4;
        }
        Ok((head, sections))
    }

    fn read(device: &wgpu::Device, queue: &wgpu::Queue, texture: &wgpu::Texture) -> Vec<u8> {
        let (width, height) = (texture.width(), texture.height());
        let row = (width * 4).next_multiple_of(256);
        let buffer = device.create_buffer(&wgpu::BufferDescriptor {
            label: None,
            size: u64::from(row * height),
            usage: wgpu::BufferUsages::MAP_READ | wgpu::BufferUsages::COPY_DST,
            mapped_at_creation: false,
        });
        let mut encoder = device.create_command_encoder(&wgpu::CommandEncoderDescriptor::default());
        encoder.copy_texture_to_buffer(
            texture.as_image_copy(),
            wgpu::TexelCopyBufferInfo {
                buffer: &buffer,
                layout: wgpu::TexelCopyBufferLayout { offset: 0, bytes_per_row: Some(row), rows_per_image: Some(height) },
            },
            texture.size(),
        );
        queue.submit([encoder.finish()]);
        buffer.map_async(wgpu::MapMode::Read, .., |result| result.expect("map"));
        device.poll(wgpu::PollType::wait_indefinitely()).expect("poll");
        let view = buffer.get_mapped_range(..);
        let mut out = Vec::with_capacity((width * height * 4) as usize);
        for y in 0..height {
            let at = (y * row) as usize;
            out.extend_from_slice(&view[at..at + (width * 4) as usize]);
        }
        out
    }

    fn plan(engine: &Engine, limits: &DeviceLimits, composite: bool, size: [u32; 2], floats: u32) -> Result<Plan> {
        let mode = if composite { c"composite-window" } else { c"svg-layer" };
        let plan: Plan = serde_json::from_value(engine.render_plan(mode, c"rgba8unorm", size, floats, limits)?)?;
        check_layer_plan(&plan, composite, "rgba8unorm", size, floats)?;
        Ok(plan)
    }

    /// Pixels whose largest channel difference is above `t`, and the largest difference.
    /// The picture gate of a composite frame against the plain frame of the same time: the share
    /// of pixels whose largest channel difference is above 16 is under `GATE_OVER16_SHARE`, and no
    /// row has a run of such pixels longer than `GATE_RUN16_PX` (edge anti-aliasing after a
    /// resampled raster gives short runs; a missing, moved or wrongly coloured shape gives long
    /// ones). Measured on the ident page at scale 2 (build 8): share at most 0.33%, runs at most
    /// 17 px.
    const GATE_OVER16_SHARE: f64 = 0.005;
    const GATE_RUN16_PX: u64 = 32;

    /// The rule of a sample in the page set (a sample is a number, rule `exact`, or
    /// `{"at": S, "rule": "edges"}`): `exact` is the gate above on every pixel. `edges` is for a
    /// sample at which a layer is in motion (a fractional offset is the motion, and resampling it
    /// is expected): a pixel whose largest
    /// channel difference is above 16 is excused when, for every channel, the composite value
    /// lies within the range of the plain picture's 3 x 3 neighbourhood widened by 16 (what a
    /// linear filter at an offset under 1 px can give); the gate above then applies to the
    /// pixels that are not excused. Fitted on `css-finite-animation.html` (a box whose
    /// transform animates, sampled at 0.5 and 1.5 s, 2026-12-03); the unit tests
    /// `edge_rule_*` show that it fails a layer drawn 2 px off and a layer not drawn. It passes
    /// a layer drawn 1 px off (each pixel is then inside the 3 x 3 range), so a sample at which
    /// nothing moves must use `exact` (test `exact_rule_fails_a_box_at_rest_drawn_1_px_off`).
    fn compare_edges(composite: &[u8], plain: &[u8], width: u32) -> Value {
        let w = width as usize;
        let h = plain.len() / 4 / w.max(1);
        let mut kept = composite.to_vec();
        let mut excused = 0u64;
        for y in 0..h {
            for x in 0..w {
                let i = (y * w + x) * 4;
                let d = (0..4).map(|k| composite[i + k].abs_diff(plain[i + k])).max().unwrap_or(0);
                if d <= 16 {
                    continue;
                }
                let inside = (0..4).all(|k| {
                    let (mut lo, mut hi) = (255u8, 0u8);
                    for yy in y.saturating_sub(1)..=(y + 1).min(h - 1) {
                        for xx in x.saturating_sub(1)..=(x + 1).min(w - 1) {
                            let v = plain[(yy * w + xx) * 4 + k];
                            lo = lo.min(v);
                            hi = hi.max(v);
                        }
                    }
                    let c = composite[i + k];
                    c.saturating_add(16) >= lo && c <= hi.saturating_add(16)
                });
                if inside {
                    // an excused pixel counts as equal to the plain one
                    kept[i..i + 4].copy_from_slice(&plain[i..i + 4]);
                    excused += 1;
                }
            }
        }
        let mut result = compare(&kept, plain, width);
        result["excused"] = json!(excused);
        result
    }

    fn compare(a: &[u8], b: &[u8], width: u32) -> Value {
        let mut over = [0u64; 3];
        let mut largest = 0u8;
        let (mut run, mut longest) = (0u64, 0u64);
        for (i, (p, q)) in a.chunks_exact(4).zip(b.chunks_exact(4)).enumerate() {
            if i % width as usize == 0 {
                run = 0;
            }
            let d = (0..4).map(|k| p[k].abs_diff(q[k])).max().unwrap_or(0);
            largest = largest.max(d);
            for (i, t) in [2u8, 16, 64].iter().enumerate() {
                if d > *t {
                    over[i] += 1;
                }
            }
            run = if d > 16 { run + 1 } else { 0 };
            longest = longest.max(run);
        }
        let pixels = (a.len() / 4) as u64;
        let share = over[1] as f64 / pixels.max(1) as f64;
        let pass = share < GATE_OVER16_SHARE && longest <= GATE_RUN16_PX;
        json!({"pixels": pixels, "over2": over[0], "over16": over[1], "over64": over[2], "maxDiff": largest,
               "over16Share": share, "longestRun16": longest, "gate": if pass { "pass" } else { "fail" }})
    }

    struct Driver<'e> {
        session: crate::engine::Session<'e>,
        script: Value,
        commands: Option<Value>,
        animated: Option<Value>,
        first: bool,
        /// Fields added to every render request (a page's `render` object in the page set).
        extra: Value,
    }

    impl<'e> Driver<'e> {
        fn start(engine: &'e Engine, html: &str, size: [u32; 2], zoom: u32) -> Result<Self> {
            let mut session = engine.session()?;
            let mut request = json!({"op": "scriptSession", "action": "start", "engine": "bubblepop",
                "url": "about:blank", "width": size[0], "height": size[1], "zoomUnit": zoom});
            // FOAFNAUT_LAYERS_PERMIT_AUDIO=1: the start request of the iOS app's bundled page
            // (`Risk.audioWithoutActivation`), so the page's AudioContext starts at load as on the phone
            if env("FOAFNAUT_LAYERS_PERMIT_AUDIO").as_deref() == Some("1") {
                eprintln!("warning: FOAFNAUT_LAYERS_PERMIT_AUDIO=1 sends dangerouslyPermitAudio: true");
                request["dangerouslyPermitAudio"] = json!(true);
            }
            let begin = std::time::Instant::now();
            let start = session.call(html, &request, size)?;
            turn_log("start", begin, &start);
            Ok(Self { session, script: start["session"].clone(), commands: start.get("commands").cloned(),
                      animated: None, first: true, extra: json!({}) })
        }

        /// Takes the commands and the animated list of a turn reply.
        fn take(&mut self, turn: &Value, full: bool) {
            if turn["animated"].is_array() {
                self.animated = Some(turn["animated"].clone());
            }
            if turn["commands"].is_array() && (turn["changed"] == Value::Bool(true) || full) {
                self.commands = Some(turn["commands"].clone());
            }
        }

        /// WebDriver input actions in a script turn (as the iOS host sends a touch).
        fn actions(&mut self, actions: &Value, size: [u32; 2], zoom: u32) -> Result<()> {
            let turn = self.session.call("", &json!({"op": "scriptSession", "action": "actions",
                "session": self.script, "zoomUnit": zoom, "actions": actions}), size)?;
            if let Some(message) = turn["error"].as_str() {
                return Err(format!("actions turn refused: {message}").into());
            }
            self.take(&turn, false);
            Ok(())
        }

        fn turn(&mut self, ms: u32, size: [u32; 2], zoom: u32) -> Result<()> {
            let full = self.first;
            self.first = false;
            let begin = std::time::Instant::now();
            let turn = self.session.call("", &json!({"op": "scriptSession", "action": "presentation",
                "session": self.script, "ms": ms, "zoomUnit": zoom, "full": full, "compositor": true}), size)?;
            turn_log("presentation", begin, &turn);
            self.take(&turn, full);
            Ok(())
        }

        fn request(&self, t: u64, zoom: u32) -> Value {
            let mut request = json!({"cpu": false, "nativeAnimation": true, "animationTime": t,
                                     "checks": false, "zoomUnit": zoom, "timelineMs": t});
            if let Some(animated) = &self.animated {
                request["animated"] = animated.clone();
            }
            if let Some(commands) = &self.commands {
                request["commands"] = commands.clone();
            }
            if let Some(extra) = self.extra.as_object() {
                for (key, value) in extra {
                    request[key] = value.clone();
                }
            }
            request
        }
    }

    /// One page of the gate: from the environment (one page) or from a page set file.
    struct PageSpec {
        name: String,
        html_path: String,
        points: String,
        samples: Vec<u64>,
        /// `(atMs, WebDriver actions)`: sent in a script turn before the frame of that time.
        actions: Vec<(u64, Value)>,
        /// Fields added to every render request, for example what a host sends when a
        /// stylesheet fetch failed (`liberal`, `resources`, `resourceFailures`).
        render: Value,
        /// The sample times (ms) whose picture rule is `edges` (`compare_edges`); the other
        /// samples use `exact`.
        edges: Vec<u64>,
        /// Expected failures: `{"at": S, "rule": R, "expectedFailure": {"scale": X, "issue": URL}}`
        /// in the page set. At scale X the picture failure of that sample is expected; when the
        /// sample passes, the page fails (a stale expected failure). Other scales: a plain sample.
        expected: Vec<ExpectedFailure>,
    }

    #[derive(Clone, Debug, PartialEq)]
    struct ExpectedFailure {
        at_ms: u64,
        scale: f64,
        issue: String,
    }

    /// The picture failures of a run, with the expected failures of the page set taken out.
    /// Answers (failures that remain, expected failures that failed as expected (ms), stale
    /// expected failures (a text that names the issue)). Only entries of `scale` apply.
    fn apply_expected(failures: &[u64], expected: &[ExpectedFailure], scale: f64) -> (Vec<u64>, Vec<u64>, Vec<String>) {
        let here: Vec<&ExpectedFailure> = expected.iter().filter(|e| (e.scale - scale).abs() < 1e-9).collect();
        let remaining = failures.iter().copied().filter(|t| !here.iter().any(|e| e.at_ms == *t)).collect();
        let (mut met, mut stale) = (Vec::new(), Vec::new());
        for e in here {
            if failures.contains(&e.at_ms) {
                met.push(e.at_ms);
            } else {
                stale.push(format!("the sample at {} ms passes at scale {}: its expected failure is stale; \
                                    remove the mark and update {}", e.at_ms, e.scale, e.issue));
            }
        }
        (remaining, met, stale)
    }

    fn seconds(list: &str) -> Result<Vec<u64>> {
        Ok(list.split(',').map(|s| s.trim().parse::<f64>().map(|x| (x * 1000.0).round() as u64))
            .collect::<std::result::Result<_, _>>()?)
    }

    /// The page set file (tools/ios/layers-gate-pages.json): a list of {name, html (from the
    /// repository root), points ("WxH"), samples (seconds), actions ([{atMs, actions}],
    /// optional), render (object, optional), note (text, not read)}.
    fn page_set(path: &str) -> Result<Vec<PageSpec>> {
        let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../..");
        let list: Value = serde_json::from_str(&std::fs::read_to_string(path)?)?;
        let mut pages = Vec::new();
        for entry in list.as_array().ok_or("the page set is a list")? {
            let text = |key: &str| -> Result<String> {
                Ok(entry[key].as_str().ok_or_else(|| format!("page entry without {key}: {entry}"))?.to_string())
            };
            let (mut samples, mut edges, mut expected) = (Vec::new(), Vec::new(), Vec::new());
            for x in entry["samples"].as_array().ok_or("page entry without samples")? {
                let (at, rule) = match x {
                    Value::Object(o) => (o.get("at").and_then(Value::as_f64), o.get("rule").and_then(Value::as_str)),
                    _ => (x.as_f64(), None),
                };
                let ms = (at.ok_or_else(|| format!("sample without a time: {x}"))? * 1000.0).round() as u64;
                match rule {
                    None | Some("exact") => {}
                    Some("edges") => edges.push(ms),
                    Some(other) => return Err(format!("sample {x}: unknown rule {other}").into()),
                }
                if let Some(mark) = x.get("expectedFailure") {
                    let scale = mark["scale"].as_f64().ok_or_else(|| format!("sample {x}: expectedFailure without scale"))?;
                    let issue = mark["issue"].as_str().filter(|u| u.starts_with("https://github.com/"))
                        .ok_or_else(|| format!("sample {x}: expectedFailure without an issue URL"))?;
                    expected.push(ExpectedFailure { at_ms: ms, scale, issue: issue.to_string() });
                }
                samples.push(ms);
            }
            let mut actions = Vec::new();
            for item in entry["actions"].as_array().into_iter().flatten() {
                actions.push((item["atMs"].as_u64().ok_or("action without atMs")?, item["actions"].clone()));
            }
            pages.push(PageSpec {
                name: text("name")?,
                html_path: format!("{root}/{}", text("html")?),
                points: text("points")?,
                samples,
                actions,
                render: entry.get("render").cloned().unwrap_or_else(|| json!({})),
                edges,
                expected,
            });
        }
        if pages.is_empty() {
            return Err("the page set is empty".into());
        }
        Ok(pages)
    }

    /// NO LAYERS check: the run with layers on may use at most the render calls of the run
    /// with layers off, and at most this share more engine time, plus `NO_LAYERS_SLACK_MS`
    /// (both runs share the machine, frame by frame; the margin is for timing noise, not
    /// measured on a quiet machine).
    const NO_LAYERS_TIME_MARGIN: f64 = 0.10;
    const NO_LAYERS_SLACK_MS: f64 = 50.0;

    #[test]
    #[ignore = "needs FOAFNAUT_LAYERS_LIB (an engine library with compositor layers) and a GPU adapter"]
    fn layers_run() -> Result<()> {
        let env = |name: &str| std::env::var(name).ok().filter(|v| !v.is_empty());
        // Without a library this run has nothing to do; `cargo test layer -- --ignored` (the
        // lavapipe tests of layers.rs) also selects it.
        let Some(lib) = env("FOAFNAUT_LAYERS_LIB") else {
            eprintln!("layers_run: not run (set FOAFNAUT_LAYERS_LIB)");
            return Ok(());
        };
        // FOAFNAUT_LAYERS_PAGE_SET: a page set file; FOAFNAUT_LAYERS_PAGES (names, comma
        // separated) runs only those pages of it. Without it: one page from the environment.
        let pages = match env("FOAFNAUT_LAYERS_PAGE_SET") {
            Some(path) => {
                let only: Vec<String> = env("FOAFNAUT_LAYERS_PAGES").unwrap_or_default()
                    .split(',').filter(|s| !s.is_empty()).map(String::from).collect();
                let pages: Vec<PageSpec> = page_set(&path)?.into_iter()
                    .filter(|p| only.is_empty() || only.contains(&p.name)).collect();
                if pages.is_empty() {
                    return Err(format!("no page of {path} is named in FOAFNAUT_LAYERS_PAGES").into());
                }
                pages
            }
            None => vec![PageSpec {
                name: "env".into(),
                html_path: env("FOAFNAUT_LAYERS_HTML").unwrap_or_else(|| {
                    concat!(env!("CARGO_MANIFEST_DIR"), "/../../../../tools/ios/pages/foafnaut-ident-cut-paper.html").into()
                }),
                points: env("FOAFNAUT_LAYERS_POINTS").unwrap_or_else(|| "402x778".into()),
                samples: seconds(&env("FOAFNAUT_LAYERS_SAMPLES").unwrap_or_else(|| "1.5,3,8,15,24,32".into()))?,
                actions: Vec::new(),
                render: json!({}),
                edges: Vec::new(),
                expected: Vec::new(),
            }],
        };
        // Three outcomes, counted apart: pass, fail, no-layers (not a pass, not a failure).
        let mut counts: BTreeMap<String, u64> = BTreeMap::new();
        let mut failed = Vec::new();
        for page in &pages {
            let outcome = match run_page(&lib, page) {
                Ok(outcome) => outcome,
                Err(error) => json!({"page": page.name, "outcome": "fail", "why": error.to_string()}),
            };
            println!("{}", json!({"pageOutcome": outcome}));
            let kind = outcome["outcome"].as_str().unwrap_or("fail").to_string();
            if kind == "fail" {
                failed.push(page.name.clone());
            }
            *counts.entry(kind).or_default() += 1;
        }
        println!("{}", json!({"pageSet": {"pass": counts.get("pass").copied().unwrap_or(0),
            "fail": counts.get("fail").copied().unwrap_or(0),
            "noLayers": counts.get("no-layers").copied().unwrap_or(0), "pages": pages.len(), "failed": failed}}));
        if !failed.is_empty() {
            return Err(format!("layers_run gate: {} of {} pages fail: {failed:?}", failed.len(), pages.len()).into());
        }
        Ok(())
    }

    /// One page: the composite run beside the plain reference. Answers the page's outcome
    /// line, or an error for a failure that stops the run.
    fn run_page(lib: &str, page: &PageSpec) -> Result<Value> {
        let env = |name: &str| std::env::var(name).ok().filter(|v| !v.is_empty());
        let html_path = page.html_path.clone();
        let points = page.points.clone();
        let samples = page.samples.clone();
        let scale: f64 = env("FOAFNAUT_LAYERS_SCALE").unwrap_or_else(|| "3".into()).parse()?;
        let step: u32 = env("FOAFNAUT_LAYERS_STEP_MS").unwrap_or_else(|| "25".into()).parse()?;
        let out = env("FOAFNAUT_LAYERS_OUT").map(|dir| if page.name == "env" { dir } else { format!("{dir}/{}", page.name) });
        // FOAFNAUT_LAYERS_DUMP_AT: times in ms (multiples of the step) at which to print the
        // `layerCount` answer with `layerDump`
        let dump_at: Vec<u64> = env("FOAFNAUT_LAYERS_DUMP_AT").unwrap_or_default()
            .split(',').filter(|s| !s.is_empty()).map(str::parse).collect::<std::result::Result<_, _>>()?;
        if let Some(dir) = &out {
            std::fs::create_dir_all(dir)?;
        }
        let (pw, ph) = points.split_once('x').ok_or("points is WxH")?;
        let (pw, ph): (f64, f64) = (pw.parse()?, ph.parse()?);
        let size = [(pw * scale).ceil() as u32, (ph * scale).ceil() as u32];
        let zoom = (scale * 100.0).round() as u32;
        let html = std::fs::read_to_string(&html_path)?;

        let instance = wgpu::Instance::new(wgpu::InstanceDescriptor::new_without_display_handle());
        let adapter = pollster::block_on(instance.request_adapter(&wgpu::RequestAdapterOptions::default()))?;
        let info = adapter.get_info();
        let timers = adapter.features().contains(wgpu::Features::TIMESTAMP_QUERY);
        let (device, queue) = pollster::block_on(adapter.request_device(&wgpu::DeviceDescriptor {
            required_features: if timers { wgpu::Features::TIMESTAMP_QUERY } else { wgpu::Features::empty() },
            required_limits: adapter.limits(),
            ..Default::default()
        }))?;
        let limits = device.limits();
        let device_limits = DeviceLimits {
            uniform_bytes: u32::try_from(limits.max_uniform_buffer_binding_size).unwrap_or(u32::MAX),
            texture_dimension: limits.max_texture_dimension_2d,
            storage_bytes: u32::try_from(limits.max_storage_buffer_binding_size).unwrap_or(u32::MAX),
            buffer_bytes: u32::try_from(limits.max_buffer_size).unwrap_or(u32::MAX),
        };
        let target = device.create_texture(&wgpu::TextureDescriptor {
            label: Some("layers run target"),
            size: wgpu::Extent3d { width: size[0], height: size[1], depth_or_array_layers: 1 },
            mip_level_count: 1,
            sample_count: 1,
            dimension: wgpu::TextureDimension::D2,
            format: wgpu::TextureFormat::Rgba8Unorm,
            usage: wgpu::TextureUsages::RENDER_ATTACHMENT | wgpu::TextureUsages::COPY_SRC,
            view_formats: &[],
        });
        let view = target.create_view(&wgpu::TextureViewDescriptor::default());

        let engine = Engine::open(std::path::Path::new(lib))?;
        let mut layered = Driver::start(&engine, &html, size, zoom)?;
        let mut plain = Driver::start(&engine, &html, size, zoom)?;
        layered.extra = page.render.clone();
        plain.extra = page.render.clone();
        // NO LAYERS check: render calls and engine time with layers on and off, over the frames
        // whose layered reply was a `no-layers` fallback.
        let (mut calls_on, mut calls_off, mut ms_on, mut ms_off) = (0u64, 0u64, 0f64, 0f64);
        let (mut max_share, mut max_run) = (0f64, 0u64);
        let mut compositor = layers::Compositor::new(&device, &queue, timers);
        // FOAFNAUT_LAYERS_HOST_PAGE_BYTES: a host texture cap below the engine's (a test of the
        // refused-raster path, record 8.5: the host refuses rasters that the engine sends; the
        // request still says pageBytes PAGE_BUDGET_BYTES). FOAFNAUT_LAYERS_EXPECT_REFUSED=1: the
        // run passes with refused frames when each was drawn from a plain reply and layers stayed on.
        if let Some(bytes) = env("FOAFNAUT_LAYERS_HOST_PAGE_BYTES") {
            compositor.cache.set_page_budget(bytes.parse()?);
        }
        let expect_refused = env("FOAFNAUT_LAYERS_EXPECT_REFUSED").as_deref() == Some("1");
        // Comparison runs: FOAFNAUT_LAYERS_POOL_MIB=N sets the texture pool bound (default 0,
        // no pool: every raster makes a new texture); FOAFNAUT_LAYERS_POLL_EVERY=1 polls the
        // device after every frame.
        if let Some(mib) = env("FOAFNAUT_LAYERS_POOL_MIB") {
            compositor.set_pool_budget(mib.parse::<u64>()? << 20);
        }
        // FOAFNAUT_LAYERS_FRAME_REUSE=0 turns off the reuse of the textures that a frame drops
        // (the comparison run of record section 13.10); FOAFNAUT_LAYERS_SIZE_CLASS=N sets the
        // size class of reused textures (default layers::SIZE_CLASS_PX).
        if env("FOAFNAUT_LAYERS_FRAME_REUSE").as_deref() == Some("0") {
            compositor.set_frame_reuse(false);
        }
        if let Some(px) = env("FOAFNAUT_LAYERS_SIZE_CLASS") {
            compositor.set_size_class(px.parse()?);
        }
        let poll_every = env("FOAFNAUT_LAYERS_POLL_EVERY").as_deref() == Some("1");
        let control = env("FOAFNAUT_LAYERS_CONTROL").as_deref() == Some("1");
        let mut pooled_peak = 0u64;
        let (mut plain_redraws, mut refused_sent, mut composite_after_refused) = (0u64, 0u64, 0u64);
        let mut fallback: BTreeMap<String, u64> = BTreeMap::new();
        // rasters by the engine's `reason` (WebLayers.rasterReasons; "(none)" when a raster has
        // no such field), and the frame with the most raster pixels
        let mut by_reason: BTreeMap<String, u64> = BTreeMap::new();
        let (mut most_raster_px, mut most_raster_ms, mut most_raster_count) = (0u64, 0u64, 0usize);
        let (mut composite_frames, mut errors, mut drawn) = (0u64, Vec::<String>::new(), false);
        let (mut raster_ms, mut composite_ms): (Vec<f64>, Vec<f64>) = (Vec::new(), Vec::new());
        let last = *samples.iter().max().ok_or("no sample time")?;
        let mut t = 0u64;
        let layers_on = true; // a refused frame does not turn layers off (record 8.5)
        // composite and fallback frames (by reason) in each part of the run, and the peak of the
        // texture bytes held after a composite frame
        let part_of = |t: u64| -> &'static str {
            match t { 0..=5000 => "0-5s", 5001..=20000 => "5-20s", 20001..=25000 => "20-25s", _ => "25s-" }
        };
        let mut by_part: BTreeMap<&'static str, BTreeMap<String, u64>> = BTreeMap::new();
        let mut texture_peak = 0u64;
        // FOAFNAUT_LAYERS_MEM_AT (ms, default 10000,30000): memory by owner after that frame, and
        // again after `device.poll(Wait)` (what waits for the GPU before it is freed)
        let mem_at: Vec<u64> = env("FOAFNAUT_LAYERS_MEM_AT").unwrap_or_else(|| "10000,30000".into())
            .split(',').filter(|s| !s.is_empty()).map(str::parse).collect::<std::result::Result<_, _>>()?;
        // the raster sub-scene bytes uploaded (data and tile sections): in all, and the largest frame
        let (mut scene_bytes_total, mut scene_bytes_frame_max) = (0u64, 0u64);
        let memory = |compositor: &layers::Compositor| -> Value {
            let status = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
            let kb = |key: &str| status.lines().find(|l| l.starts_with(key))
                .and_then(|l| l.split_whitespace().nth(1)).and_then(|v| v.parse::<u64>().ok());
            let c = device.get_internal_counters();
            json!({"rssKb": kb("VmRSS:"), "rssAnonKb": kb("RssAnon:"),
                   "cacheBytes": compositor.cache.bytes(), "cacheTextures": compositor.cache.have().len(),
                   "poolBytes": compositor.pool.bytes(), "poolTextures": compositor.pool.len(),
                   "halTextures": c.hal.textures.read(), "halTextureMemory": c.hal.texture_memory.read(),
                   "halBuffers": c.hal.buffers.read(), "halBufferMemory": c.hal.buffer_memory.read(),
                   "halBindGroups": c.hal.bind_groups.read(), "halMemoryAllocations": c.hal.memory_allocations.read()})
        };
        // a sample time that falls on a fallback frame waits for the next composite frame (at most
        // 5 s after the last sample time)
        let mut pending: Option<u64> = None;
        let mut gate_failures: Vec<u64> = Vec::new();
        while t <= last || (pending.is_some() && t <= last + 5000) {
            for (at, actions) in &page.actions {
                if *at > t && *at <= t + u64::from(step) {
                    layered.actions(actions, size, zoom)?;
                    plain.actions(actions, size, zoom)?;
                }
            }
            layered.turn(step, size, zoom)?;
            plain.turn(step, size, zoom)?;
            t += u64::from(step);
            let mut request = layered.request(t, zoom);
            if layers_on {
                request["compositeLayers"] = json!(1);
                request["compositeHave"] = json!(compositor.cache.have());
                request["compositeShaders"] = json!(compositor.shader_version());
                request["layerLimits"] = json!({"textureDimension": device_limits.texture_dimension,
                    "layerBytes": layers::LAYER_BUDGET_BYTES, "pageBytes": layers::PAGE_BUDGET_BYTES});
                if let Some(ids) = compositor.take_refused() {
                    request["compositeRefused"] = json!(ids);
                    refused_sent += 1;
                }
            } else {
                request["compositeLayers"] = json!(0);
            }
            if dump_at.contains(&t) {
                // the stage 0 count of the same frame, with its per-layer dump (why a frame falls back)
                let mut count = layered.request(t, zoom);
                count["op"] = json!("layerCount");
                count["layerDump"] = json!(true);
                count["layerScales"] = json!([f64::from(zoom) / 100.0]);
                count["layerLimits"] = json!({"textureDimension": device_limits.texture_dimension});
                let answer = layered.session.call(&html, &count, size)?;
                println!("{}", json!({"dumpMs": t, "layerCount": answer}));
            }
            let call_start = Instant::now();
            let packet = layered.session.call_bin(&html, &request, size)?;
            let call_ms = ms_since(call_start);
            let (head, sections) = split(&packet)?;
            if let Some(message) = head["error"].as_str() {
                return Err(format!("engine error at {t} ms: {message}").into());
            }
            if !layers::is_composite(&head) {
                let reasons = layers::fallback_reasons(&head).unwrap_or_else(|| vec!["(no compositeFallback field)".into()]);
                if reasons == ["no-layers"] {
                    // the same frame from a host with layers off, for the NO LAYERS check
                    let mut off = plain.request(t, zoom);
                    off["compositeLayers"] = json!(0);
                    let off_start = Instant::now();
                    plain.session.call_bin(&html, &off, size)?;
                    ms_off += ms_since(off_start);
                    calls_off += 1;
                    ms_on += call_ms;
                    calls_on += 1;
                }
                if reasons.iter().any(|r| ["memory-constrained", "thermal", "texture-constrained"].contains(&r.as_str())) {
                    // the engine forgot all its rasters (record 8.6): free all textures
                    compositor.forget_all();
                }
                for reason in reasons {
                    *by_part.entry(part_of(t)).or_default().entry(reason.clone()).or_default() += 1;
                    *fallback.entry(reason).or_default() += 1;
                }
                *by_part.entry(part_of(t)).or_default().entry("fallback".into()).or_default() += 1;
                drawn = false;
            } else {
                let encoded = (|| -> Result<bool> {
                    let frame = layers::CompositeFrame::decode(&head, &sections)?;
                    let reasons: Vec<String> = head["rasters"].as_array().into_iter().flatten()
                        .map(|r| r["reason"].as_str().unwrap_or("(none)").to_owned()).collect();
                    for reason in &reasons {
                        *by_reason.entry(reason.clone()).or_default() += 1;
                    }
                    let px: u64 = frame.rasters.iter().map(|r| u64::from(r.width) * u64::from(r.height)).sum();
                    if px > most_raster_px {
                        (most_raster_px, most_raster_ms, most_raster_count) = (px, t, frame.rasters.len());
                    }
                    if dump_at.contains(&t) {
                        // the ops of the frame (raster, affine texture-to-target, opacity, scissor)
                        let ops: Vec<Value> = frame.ops.iter().map(|op| json!({"raster": op.raster,
                            "affine": op.affine, "opacity": op.opacity, "scissor": op.scissor})).collect();
                        let rasters: Vec<Value> = frame.rasters.iter().zip(reasons.iter().map(Some).chain(std::iter::repeat(None)))
                            .map(|(r, reason)| json!({"id": r.id, "size": [r.width, r.height], "reason": reason})).collect();
                        println!("{}", json!({"opsMs": t, "ops": ops, "rasters": rasters}));
                    }
                    let scene_bytes: u64 = frame.rasters.iter()
                        .map(|r| (r.data.len() as u64 + r.tiles.len() as u64) * 4).sum();
                    scene_bytes_total += scene_bytes;
                    scene_bytes_frame_max = scene_bytes_frame_max.max(scene_bytes);
                    let (raster_timed, composite_timed) = compositor.prepare(&device, &frame)?;
                    if frame.same {
                        compositor.stats.composite_same_frames += 1;
                        return Ok(drawn);
                    }
                    let ops = u32::try_from(frame.ops.len().max(1))?;
                    let composite_plan = plan(&engine, &device_limits, true, size, ops * 2 * COMPOSITE_SLOT_FLOATS)?;
                    let mut raster_plan: Option<layers::RasterPlan> = None;
                    for raster in &frame.rasters {
                        let p = plan(&engine, &device_limits, false, [raster.width, raster.height],
                                     u32::try_from(raster.data.len())?)?.raster_plan();
                        match &raster_plan {
                            Some(first) if *first != p => return Err("svg-layer plans differ between rasters".into()),
                            Some(_) => {}
                            None => raster_plan = Some(p),
                        }
                    }
                    let scope = device.push_error_scope(wgpu::ErrorFilter::Validation);
                    let mut encoder = device.create_command_encoder(&wgpu::CommandEncoderDescriptor::default());
                    if let Some(p) = &raster_plan {
                        compositor.encode_rasters(&device, &queue, &mut encoder, p, &frame, raster_timed)?;
                    }
                    compositor.encode_composite(&device, &queue, &mut encoder, &view, wgpu::TextureFormat::Rgba8Unorm,
                                                &composite_plan.composite_plan(), &frame, composite_timed)?;
                    if let Some(error) = pollster::block_on(scope.pop()) {
                        return Err(error.into());
                    }
                    queue.submit([encoder.finish()]);
                    compositor.after_submit();
                    // As the hosts do (`present_composite_with`); FOAFNAUT_LAYERS_POLL_EVERY=1
                    // polls after every frame (the behaviour before the texture pool).
                    if poll_every || compositor.take_poll_wanted() {
                        device.poll(wgpu::PollType::Poll)?;
                    }
                    Ok(true)
                })();
                match encoded {
                    Ok(now_drawn) => {
                        composite_frames += 1;
                        if plain_redraws > 0 {
                            composite_after_refused += 1;
                        }
                        *by_part.entry(part_of(t)).or_default().entry("composite".into()).or_default() += 1;
                        texture_peak = texture_peak.max(compositor.cache.bytes());
                        pooled_peak = pooled_peak.max(compositor.cache.bytes() + compositor.pool.bytes());
                        drawn = now_drawn;
                        if compositor.stats.gpu_raster_ms >= 0.0 {
                            raster_ms.push(compositor.stats.gpu_raster_ms);
                        }
                        if compositor.stats.gpu_composite_ms >= 0.0 {
                            composite_ms.push(compositor.stats.gpu_composite_ms);
                        }
                    }
                    Err(error) => {
                        // Record 8.5: drop the reply, forget the frame's rasters, draw this frame
                        // from a plain render call, send compositeRefused once in the next request.
                        // Layers stay on.
                        errors.push(format!("{t} ms: {error}"));
                        compositor.refuse_frame(false);
                        let mut again = layered.request(t, zoom);
                        again["compositeLayers"] = json!(0);
                        let packet = layered.session.call_bin(&html, &again, size)?;
                        let (plain_head, _) = split(&packet)?;
                        if layers::is_composite(&plain_head) || !plain_head["dataSection"].is_number() {
                            return Err(format!("the plain render call at {t} ms gave no plain scene").into());
                        }
                        plain_redraws += 1;
                        drawn = false;
                    }
                }
            }
            if mem_at.contains(&t) {
                let before = memory(&compositor);
                device.poll(wgpu::PollType::wait_indefinitely())?;
                let after = memory(&compositor);
                println!("{}", json!({"memMs": t, "scale": scale, "afterFrame": before, "afterWait": after,
                    "rasterSceneBytesTotal": scene_bytes_total, "rasterSceneBytesFrameMax": scene_bytes_frame_max}));
            }
            // a sample time on a fallback frame is compared at the next composite frame
            if samples.contains(&t) && !drawn && pending.is_none() {
                pending = Some(t);
            }
            if samples.contains(&t) || (drawn && pending.is_some()) {
                let asked = if drawn { pending.take().unwrap_or(t) } else { t };
                let cpu = plain.session.call_bin(&html, &dict_cpu(plain.request(t, zoom)), size)?;
                let (cpu_head, cpu_sections) = split(&cpu)?;
                let pixels = cpu_head["pixelsSection"].as_u64().and_then(|k| cpu_sections.get(k as usize).copied());
                let mut line = json!({"sampleMs": asked, "frameMs": t, "scale": scale, "composited": drawn});
                if control {
                    // FOAFNAUT_LAYERS_CONTROL=1: the plain CPU picture of the layered session
                    // against that of the plain session (plain against plain). The two sessions
                    // get the same turns and timeline; a difference here is page state that
                    // does not come from the timeline, and the layers compare is not valid then.
                    let second = layered.session.call_bin(&html, &dict_cpu(layered.request(t, zoom)), size)?;
                    let (second_head, second_sections) = split(&second)?;
                    let second_pixels = second_head["pixelsSection"].as_u64()
                        .and_then(|k| second_sections.get(k as usize).copied());
                    if let (Some(a), Some(b)) = (second_pixels, pixels) {
                        line["control"] = compare(a, b, size[0]);
                        if let Some(dir) = &out {
                            std::fs::write(format!("{dir}/control-{t}.rgba"), a)?;
                        }
                    }
                }
                match pixels {
                    Some(reference) if drawn => {
                        let image = read(&device, &queue, &target);
                        let exact = compare(&image, reference, size[0]);
                        let edges = compare_edges(&image, reference, size[0]);
                        let moving = page.edges.contains(&t);
                        let result = if moving { &edges } else { &exact };
                        max_share = max_share.max(result["over16Share"].as_f64().unwrap_or(0.0));
                        max_run = max_run.max(result["longestRun16"].as_u64().unwrap_or(0));
                        if result["gate"] != "pass" {
                            gate_failures.push(t);
                        }
                        line["rule"] = json!(if moving { "edges" } else { "exact" });
                        line["compare"] = exact;
                        line["compareEdges"] = edges;
                        if let Some(dir) = &out {
                            std::fs::write(format!("{dir}/composite-{t}.rgba"), &image)?;
                            std::fs::write(format!("{dir}/plain-{t}.rgba"), reference)?;
                        }
                    }
                    Some(_) => line["compare"] = json!("this frame was not composited (a fallback or an error)"),
                    None => line["compare"] = json!("the plain reply has no pixelsSection"),
                }
                println!("{line}");
            }
        }
        let stats = compositor.stats;
        let median = |v: &mut Vec<f64>| -> Value {
            if v.is_empty() {
                return Value::Null;
            }
            v.sort_by(|a, b| a.total_cmp(b));
            json!({"median": v[v.len() / 2], "max": v[v.len() - 1], "samples": v.len()})
        };
        let mut summary = json!({
            "run": "layers", "adapter": format!("{} ({:?})", info.name, info.device_type), "scale": scale,
            "size": size, "stepMs": step, "untilMs": t, "frames": t / u64::from(step),
            "compositeFrames": composite_frames, "compositeSameFrames": stats.composite_same_frames,
            "fallbackFrames": fallback.values().sum::<u64>(), "fallbackReasons": fallback,
            "rastersByReason": by_reason,
            "mostRasterWork": {"atMs": most_raster_ms, "rasters": most_raster_count, "px": most_raster_px},
            "rastersMade": stats.rasters_made, "rasterPx": stats.raster_px, "textureBytes": stats.texture_bytes,
            "textureBytesHeld": compositor.cache.bytes(), "textureBytesPeak": texture_peak, "byPart": by_part,
            "evictions": compositor.cache.evictions(),
            "texturesCreated": stats.textures_created, "poolReuses": stats.pool_reuses,
            "poolBytesHeld": compositor.pool.bytes(), "poolDropped": compositor.pool.dropped(),
            "heldAndPooledBytesPeak": pooled_peak, "poolMiB": compositor.pool.budget() >> 20, "pollEvery": poll_every,
            "compositeOps": stats.composite_ops, "compositeOpsMax": stats.composite_ops_max,
            "gpuRasterMs": median(&mut raster_ms), "gpuCompositeMs": median(&mut composite_ms),
            "gpuTimers": timers, "compositeErrors": errors, "pictureGateFailures": gate_failures,
            "pictureGateUnmatched": pending, "plainRedraws": plain_redraws, "refusedSent": refused_sent,
            "compositeAfterRefused": composite_after_refused, "layersOn": layers_on,
        });
        summary["page"] = json!(page.name);
        summary["noLayersCheck"] =
            json!({"callsOn": calls_on, "callsOff": calls_off, "engineMsOn": ms_on, "engineMsOff": ms_off});
        println!("{summary}");
        let mut outcome = json!({"page": page.name, "compositeFrames": composite_frames,
            "fallbackReasons": summary["fallbackReasons"], "maxOver16Share": max_share, "maxRun16": max_run,
            "callsOn": calls_on, "callsOff": calls_off, "engineMsOn": ms_on, "engineMsOff": ms_off});
        if expect_refused {
            // every refused frame drawn plain, compositeRefused sent for it, layers still on and
            // composite frames after the first refusal
            if errors.is_empty() || plain_redraws != errors.len() as u64 || !layers_on
                || refused_sent < plain_redraws.min(1) || composite_after_refused == 0 {
                return Err(format!("refused-raster path: errors {}, plain redraws {plain_redraws}, refused sent \
                                    {refused_sent}, composite after {composite_after_refused}", errors.len()).into());
            }
            outcome["outcome"] = json!("pass");
            return Ok(outcome);
        }
        let only_no_layers = !fallback.is_empty() && fallback.keys().all(|reason| reason == "no-layers");
        if composite_frames == 0 && errors.is_empty() && only_no_layers {
            // NO LAYERS: every frame plain; layers on must cost no more than layers off.
            let limit = ms_off * (1.0 + NO_LAYERS_TIME_MARGIN) + NO_LAYERS_SLACK_MS;
            if calls_on > calls_off || ms_on > limit {
                outcome["outcome"] = json!("fail");
                outcome["why"] = json!(format!("no layers, but layers on cost more: {calls_on} against {calls_off} \
                    render calls, {ms_on:.0} against {ms_off:.0} ms (limit {limit:.0} ms)"));
            } else {
                outcome["outcome"] = json!("no-layers");
            }
            return Ok(outcome);
        }
        let (gate_failures, expected_met, stale) = apply_expected(&gate_failures, &page.expected, scale);
        if !expected_met.is_empty() {
            outcome["expectedFailures"] = json!(expected_met);
        }
        if !stale.is_empty() {
            outcome["outcome"] = json!("fail");
            outcome["why"] = json!(stale.join("; "));
            return Ok(outcome);
        }
        if !gate_failures.is_empty() || pending.is_some() || !errors.is_empty() {
            outcome["outcome"] = json!("fail");
            outcome["why"] = json!(format!("picture failures at {gate_failures:?} ms, sample with no composite \
                                frame {pending:?}, composite errors {}", errors.len()));
            return Ok(outcome);
        }
        outcome["outcome"] = json!("pass");
        Ok(outcome)
    }

    fn dict_cpu(mut request: Value) -> Value {
        request["cpu"] = json!(true);
        request
    }

    /// A picture of `w x h` with a box from `x0` to `x1` (fractional, columns) over all rows
    /// `y0..y1` (whole), drawn with exact coverage: colour (40,30,60) on (240,230,210).
    fn boxed(w: usize, h: usize, x0: f64, x1: f64, y0: usize, y1: usize) -> Vec<u8> {
        let (fg, bg) = ([40.0, 30.0, 60.0], [240.0, 230.0, 210.0]);
        let mut out = vec![255u8; w * h * 4];
        for y in 0..h {
            for x in 0..w {
                let cover = if y >= y0 && y < y1 {
                    ((x as f64 + 1.0).min(x1) - (x as f64).max(x0)).clamp(0.0, 1.0)
                } else {
                    0.0
                };
                for k in 0..3 {
                    out[(y * w + x) * 4 + k] = (fg[k] * cover + bg[k] * (1.0 - cover)).round() as u8;
                }
            }
        }
        out
    }

    /// `src` sampled with a linear filter at `x - t` (a raster drawn `t` px to the right).
    fn shifted(src: &[u8], w: usize, t: f64) -> Vec<u8> {
        let mut out = src.to_vec();
        for (i, px) in out.chunks_exact_mut(4).enumerate() {
            let (x, y) = ((i % w) as f64, i / w);
            let u = x - t;
            let (u0, f) = (u.floor(), u - u.floor());
            let at = |c: f64| -> usize { (y * w + (c.clamp(0.0, (w - 1) as f64) as usize)) * 4 };
            for k in 0..3 {
                px[k] = (src[at(u0) + k] as f64 * (1.0 - f) + src[at(u0 + 1.0) + k] as f64 * f).round() as u8;
            }
        }
        out
    }

    // A box 20 px wide and 200 rows tall on a 64 x 240 picture: its two vertical edges give
    // about 400 pixels of difference when it is resampled (2.6% of the picture, above the 0.5%
    // of the exact rule), so the tests show what the edge rule excuses and what it does not.
    const EW: usize = 64;
    const EH: usize = 240;

    fn mark(at_ms: u64, scale: f64) -> ExpectedFailure {
        ExpectedFailure { at_ms, scale, issue: "https://github.com/danbri/factoidal-core/issues/1396".into() }
    }

    #[test]
    fn expected_failure_that_fails_is_taken_out() {
        let (left, met, stale) = apply_expected(&[3000], &[mark(3000, 3.0)], 3.0);
        assert!(left.is_empty() && met == vec![3000] && stale.is_empty());
    }

    #[test]
    fn expected_failure_that_passes_is_stale_and_names_the_issue() {
        let (left, met, stale) = apply_expected(&[], &[mark(3000, 3.0)], 3.0);
        assert!(left.is_empty() && met.is_empty() && stale.len() == 1);
        assert!(stale[0].contains("issues/1396") && stale[0].contains("3000 ms"), "{stale:?}");
    }

    #[test]
    fn expected_failure_of_another_scale_does_not_apply() {
        // scale 2: the mark is for scale 3; a failure stays a failure and a pass stays a pass
        let (left, met, stale) = apply_expected(&[3000], &[mark(3000, 3.0)], 2.0);
        assert!(left == vec![3000] && met.is_empty() && stale.is_empty());
        let (left, met, stale) = apply_expected(&[], &[mark(3000, 3.0)], 2.0);
        assert!(left.is_empty() && met.is_empty() && stale.is_empty());
    }

    #[test]
    fn expected_failure_takes_out_only_its_sample() {
        let (left, met, stale) = apply_expected(&[1500, 3000], &[mark(3000, 3.0)], 3.0);
        assert!(left == vec![1500] && met == vec![3000] && stale.is_empty());
    }

    #[test]
    fn page_set_reads_an_expected_failure_and_the_gate_file_has_none() {
        // the mark is read from a page set file (issue 1396 was the last mark of the gate file;
        // the edge word of the scissor fixed it)
        let path = std::env::temp_dir().join(format!("layers-mark-{}.json", std::process::id()));
        std::fs::write(&path, r#"[{"name": "m", "html": "tools/ios/fixtures/css-finite-animation.html", "points": "402x778",
            "samples": [1.5, {"at": 3, "rule": "exact", "why": "w",
            "expectedFailure": {"scale": 3, "issue": "https://github.com/danbri/factoidal-core/issues/1396"}}]}]"#).expect("write");
        let pages = page_set(path.to_str().expect("path")).expect("page set");
        let _ = std::fs::remove_file(&path);
        assert_eq!(pages[0].expected, vec![mark(3000, 3.0)]);
        let gate = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../../tools/ios/layers-gate-pages.json");
        assert!(page_set(gate).expect("gate page set").iter().all(|p| p.expected.is_empty()));
    }

    #[test]
    fn edge_rule_passes_a_moving_box_drawn_at_a_fractional_offset() {
        // the raster has the box at 10.3..30.3; the op moves it 0.5 px: the plain picture has
        // it at 10.8..30.8
        let raster = boxed(EW, EH, 10.3, 30.3, 20, 220);
        let plain = boxed(EW, EH, 10.8, 30.8, 20, 220);
        let composite = shifted(&raster, EW, 0.5);
        let edges = compare_edges(&composite, &plain, EW as u32);
        assert_eq!(edges["gate"], "pass", "{edges}");
        assert!(edges["excused"].as_u64().unwrap() > 0, "{edges}");
    }

    #[test]
    fn edge_rule_fails_a_layer_drawn_2_px_off() {
        let raster = boxed(EW, EH, 10.3, 30.3, 20, 220);
        let plain = boxed(EW, EH, 10.8, 30.8, 20, 220);
        let composite = shifted(&raster, EW, 2.5);
        let edges = compare_edges(&composite, &plain, EW as u32);
        assert_eq!(edges["gate"], "fail", "{edges}");
        assert_eq!(compare(&composite, &plain, EW as u32)["gate"], "fail");
    }

    #[test]
    fn edge_rule_fails_a_layer_that_is_not_drawn() {
        let plain = boxed(EW, EH, 10.8, 30.8, 20, 220);
        let composite = boxed(EW, EH, 0.0, 0.0, 0, 0);
        let edges = compare_edges(&composite, &plain, EW as u32);
        assert_eq!(edges["gate"], "fail", "{edges}");
        assert_eq!(compare(&composite, &plain, EW as u32)["gate"], "fail");
    }

    /// A box at rest drawn 1 px off fails the exact rule. The edge rule passes it (each pixel
    /// of a 1 px shift lies inside the 3 x 3 range of the plain picture), and that is why the
    /// edge rule is for samples at which a layer is in motion only.
    #[test]
    fn exact_rule_fails_a_box_at_rest_drawn_1_px_off() {
        let plain = boxed(EW, EH, 10.0, 30.0, 20, 220);
        let composite = boxed(EW, EH, 11.0, 31.0, 20, 220);
        assert_eq!(compare(&composite, &plain, EW as u32)["gate"], "fail");
        assert_eq!(compare_edges(&composite, &plain, EW as u32)["gate"], "pass");
    }

    #[test]
    fn exact_rule_passes_the_same_picture_and_edge_rule_excuses_nothing_then() {
        let plain = boxed(EW, EH, 10.8, 30.8, 20, 220);
        assert_eq!(compare(&plain, &plain, EW as u32)["gate"], "pass");
        assert_eq!(compare_edges(&plain, &plain, EW as u32)["excused"], 0);
    }

    /// The rules on saved pictures of a layers run (FOAFNAUT_LAYERS_OUT), with
    /// FOAFNAUT_LAYERS_RULE_DIR=DIR and FOAFNAUT_LAYERS_RULE_WIDTH=W: prints both rules for each
    /// composite-T.rgba, and for two mutations of it (its box region moved 2 px to the right,
    /// and the pixels that differ from the plain picture by more than 16 set to the plain
    /// picture's background, which removes a layer).
    #[test]
    #[ignore = "needs FOAFNAUT_LAYERS_RULE_DIR (pictures of a layers run)"]
    fn rules_on_saved_pictures() -> Result<()> {
        // `cargo test layers_run -- --ignored` (the gate command) selects this test too: with no
        // picture directory it does nothing and passes.
        let (Ok(dir), Ok(width)) = (std::env::var("FOAFNAUT_LAYERS_RULE_DIR"), std::env::var("FOAFNAUT_LAYERS_RULE_WIDTH")) else {
            println!("SKIP rules_on_saved_pictures: FOAFNAUT_LAYERS_RULE_DIR and FOAFNAUT_LAYERS_RULE_WIDTH are not set");
            return Ok(());
        };
        let w: usize = width.parse()?;
        let mut names: Vec<_> = std::fs::read_dir(&dir)?.filter_map(|e| e.ok())
            .map(|e| e.file_name().to_string_lossy().to_string())
            .filter(|n| n.starts_with("composite-") && n.ends_with(".rgba")).collect();
        names.sort();
        for name in names {
            let t = &name["composite-".len()..name.len() - ".rgba".len()];
            let composite = std::fs::read(format!("{dir}/{name}"))?;
            let plain = std::fs::read(format!("{dir}/plain-{t}.rgba"))?;
            // shift: every pixel takes the value 2 px to its left (the whole picture moves)
            let mut moved = composite.clone();
            for (i, px) in moved.chunks_exact_mut(4).enumerate() {
                if i % w >= 2 {
                    px.copy_from_slice(&composite[(i - 2) * 4..(i - 2) * 4 + 4]);
                }
            }
            // hide: the top-left pixel colour (the page background) wherever the plain picture
            // differs from it by more than 16 inside the middle third of the picture (a layer
            // of content is not drawn there)
            let bg = [plain[0], plain[1], plain[2], plain[3]];
            let h = plain.len() / 4 / w;
            let mut hidden = composite.clone();
            for (i, px) in hidden.chunks_exact_mut(4).enumerate() {
                let (x, y) = (i % w, i / w);
                let p = &plain[i * 4..i * 4 + 4];
                if x > w / 3 && x < 2 * w / 3 && y > h / 3 && y < 2 * h / 3
                    && (0..4).any(|k| p[k].abs_diff(bg[k]) > 16) {
                    px.copy_from_slice(&bg);
                }
            }
            for (what, image) in [("as drawn", &composite), ("moved 2 px", &moved), ("layer hidden", &hidden)] {
                let exact = compare(image, &plain, w as u32);
                let edges = compare_edges(image, &plain, w as u32);
                println!("{}", json!({"picture": name, "case": what, "exact": exact, "edges": edges}));
            }
        }
        Ok(())
    }
}
