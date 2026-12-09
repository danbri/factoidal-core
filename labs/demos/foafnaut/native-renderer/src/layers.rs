//! GPU compositor layers, host side: stage 1 of
//! `docs/designissues/2026-12-03-gpu-compositor-layers.md`, wire contract of its
//! section 9, version `lean-composite-v1` (tracking
//! https://github.com/danbri/factoidal-core/issues/1383).
//!
//! The engine (Lean) decides which rasters to make, which to release, and the
//! composite operations of each frame. This module:
//! - decodes a composite frame (`CompositeFrame::decode`, contract 9.3 to 9.6);
//! - keeps the textures by raster id, with a byte cap for the page and for one
//!   raster (`TextureCache`), and gives the `compositeHave` list;
//! - keeps released raster textures for reuse by size and format, with a byte bound
//!   (`TexturePool`), so that a raster made again does not make a new texture;
//! - rasters a sub-scene into an `rgba8unorm` texture cleared to transparent, with
//!   no blending (`Compositor::encode_rasters`, contract 9.4);
//! - draws the composite pass: one draw of 6 vertices for each op, the op's 64 bytes
//!   and the size as uniforms with dynamic offsets, the op's scissor, blend `One`,
//!   `OneMinusSrcAlpha` (`Compositor::encode_composite`, contract 9.6);
//! - times the raster passes and the composite pass on the GPU (`gpu::PassTimer`).
//!
//! The surface, the error scopes and the present are in `gpu::Gpu::present_composite`.

// Platform adapters do not read every accessor (`serial`, `evictions`, ...)
// or the contract shader copy, which the tests use.
#![allow(dead_code)]

use std::collections::HashMap;
use std::num::NonZeroU64;

use serde_json::Value;

use crate::gpu::PassTimer;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

/// The contract version that this host draws (`compositeAbi`).
pub const COMPOSITE_ABI: &str = "lean-composite-v1";
/// The byte cap for all textures held (section 3.5 of the record, proposed, not an
/// owner decision). It is equal to the engine's cap, `WebLayers.pageCap`
/// (`raster-above-cap`); the host cap is a second check, and the test
/// `caps_are_equal_to_the_engine_caps` holds the two together. Until 2026-12-03 this
/// was 64 MiB against 256 MiB in the engine: on the phone the first composite frame
/// was refused (`page-budget`) and the host turned layers off for the session.
pub const PAGE_BUDGET_BYTES: u64 = 256 << 20;
/// The byte cap for one raster (section 3.5, proposed).
pub const LAYER_BUDGET_BYTES: u64 = 16 << 20;
/// Bytes for each texel of a raster (`rgba8unorm`, open decision 1).
pub const TEXEL_BYTES: u64 = 4;
/// The default byte bound of the pool of released raster textures (`TexturePool`): 0, no
/// pool. A host turns it on with `Compositor::set_pool_budget` (iOS:
/// `-BubblePopTexturePoolMiB N`). Coordinator's decision for phone build 10: off by default,
/// because on lavapipe (ident page, scale 3) a 64 MiB pool took 365 of 690 rasters from the
/// pool but held 48.5 MB more at the end, and the cost of a new texture on the phone GPU is
/// not measured. The pool is also bounded by the room that the page cap leaves after the
/// held textures, so held and pooled textures together stay at or under `PAGE_BUDGET_BYTES`.
pub const POOL_BUDGET_BYTES: u64 = 0;
/// The largest pool bound that a host may set (a quarter of the page cap).
pub const POOL_BUDGET_MAX_BYTES: u64 = 64 << 20;
/// The size class of reused raster textures, in pixels (record section 13.10). A new raster
/// takes the smallest pooled texture that is at least its size and less than this many pixels
/// larger on each side (`TexturePool::take_fit`); only when there is none is a texture made,
/// at the raster's exact size. 1: exact sizes only. It is 1 because a larger texture changes
/// the composed picture: the contract composite shader (9.6) draws the whole texture with a
/// linear filter, so where an op places the raster at a fraction of a pixel or scales it, the
/// edge pixels mix with the transparent rest of the texture (measured: 9 of 32 composite
/// pictures of the gate pages differ by 2 to 34 pixels with 256). A larger class needs a
/// composite shader that samples only the raster's rectangle (a contract change). Textures are
/// never made at sizes rounded up to a class: in the model that raised the allocated peak on
/// every page measured.
pub const SIZE_CLASS_PX: u32 = 1;
/// The format of every raster texture (contract 9.4).
pub const LAYER_FORMAT: wgpu::TextureFormat = wgpu::TextureFormat::Rgba8Unorm;
/// Words of one composite op record (contract 9.6).
pub const OP_WORDS: usize = 16;
/// The largest raster id (contract 9.4: 1 to 2^31 - 1).
pub const MAX_RASTER_ID: u32 = (1 << 31) - 1;

// ---------------------------------------------------------------------------
// Texture cache
// ---------------------------------------------------------------------------

/// Why the cache did not take a texture.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Refusal {
    /// Width or height is 0.
    Empty,
    /// Width or height is above the device's largest texture dimension.
    Dimension,
    /// The texture alone is above the cap for one raster.
    LayerBudget,
    /// The texture does not fit in the page cap after the eviction of every texture
    /// not used in this frame.
    PageBudget,
}

impl Refusal {
    pub fn name(self) -> &'static str {
        match self {
            Refusal::Empty => "empty",
            Refusal::Dimension => "dimension",
            Refusal::LayerBudget => "layer-budget",
            Refusal::PageBudget => "page-budget",
        }
    }
}

impl std::fmt::Display for Refusal {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(out, "raster texture refused: {}", self.name())
    }
}

impl std::error::Error for Refusal {}

struct Entry<T> {
    serial: u32,
    width: u32,
    height: u32,
    bytes: u64,
    last_use: u64,
    value: T,
}

/// Textures by raster id, with a byte budget.
///
/// - A texture of `width x height` costs `width * height * TEXEL_BYTES` bytes.
/// - `insert` refuses a texture above the raster cap or the device dimension. When the
///   page cap would be passed, it evicts the textures not used in this frame, the least
///   recently used first, until the new texture fits. When it cannot fit, nothing is
///   evicted and the texture is refused.
/// - `touch` and `insert` mark a texture as used in this frame; it is not evicted in this
///   frame. The host touches every raster id of the frame's ops before it makes the
///   frame's rasters, so that no op loses its texture (`Compositor::prepare`).
/// - An evicted id is not in the next `have` list, so the engine sends that raster again
///   (contract 9.4).
/// - A value that leaves the cache by `release`, eviction or replacement is kept in the
///   `freed` list until `take_freed` (the compositor puts the textures in its pool).
///   `clear` drops every value and the `freed` list.
pub struct TextureCache<T> {
    entries: HashMap<u32, Entry<T>>,
    freed: Vec<Freed<T>>,
    bytes: u64,
    frame: u64,
    page_budget: u64,
    layer_budget: u64,
    texture_dimension: u32,
    evictions: u64,
}

impl<T> TextureCache<T> {
    pub fn new(page_budget: u64, layer_budget: u64, texture_dimension: u32) -> Self {
        TextureCache {
            entries: HashMap::new(),
            freed: Vec::new(),
            bytes: 0,
            frame: 1,
            page_budget,
            layer_budget,
            texture_dimension,
            evictions: 0,
        }
    }

    /// Starts a new frame: textures used only in earlier frames can be evicted.
    pub fn begin_frame(&mut self) {
        self.frame += 1;
    }

    /// The bytes of a `width x height` texture, or the reason the cache refuses it
    /// whatever else it holds.
    pub fn admit(&self, width: u32, height: u32) -> std::result::Result<u64, Refusal> {
        if width == 0 || height == 0 {
            return Err(Refusal::Empty);
        }
        if width > self.texture_dimension || height > self.texture_dimension {
            return Err(Refusal::Dimension);
        }
        let bytes = u64::from(width) * u64::from(height) * TEXEL_BYTES;
        if bytes > self.layer_budget {
            return Err(Refusal::LayerBudget);
        }
        if bytes > self.page_budget {
            return Err(Refusal::PageBudget);
        }
        Ok(bytes)
    }

    /// Adds `value` under `id` (it replaces a texture with the same id). Answers the ids
    /// evicted to make room, the oldest use first; their values are dropped.
    pub fn insert(
        &mut self,
        id: u32,
        serial: u32,
        width: u32,
        height: u32,
        value: T,
    ) -> std::result::Result<Vec<u32>, Refusal> {
        let bytes = self.admit(width, height)?;
        let replaced = self.entries.get(&id).map_or(0, |entry| entry.bytes);
        let need = (self.bytes - replaced + bytes).saturating_sub(self.page_budget);
        let mut victims: Vec<(u64, u32, u64)> = self
            .entries
            .iter()
            .filter(|(other, entry)| **other != id && entry.last_use < self.frame)
            .map(|(other, entry)| (entry.last_use, *other, entry.bytes))
            .collect();
        victims.sort_unstable();
        let mut chosen = Vec::new();
        let mut freed = 0u64;
        for (_, other, other_bytes) in victims {
            if freed >= need {
                break;
            }
            freed += other_bytes;
            chosen.push(other);
        }
        if freed < need {
            return Err(Refusal::PageBudget);
        }
        for other in &chosen {
            if let Some(entry) = self.entries.remove(other) {
                self.bytes -= entry.bytes;
                self.evictions += 1;
                self.freed.push(Freed {
                    width: entry.width,
                    height: entry.height,
                    value: entry.value,
                });
            }
        }
        let entry = Entry {
            serial,
            width,
            height,
            bytes,
            last_use: self.frame,
            value,
        };
        if let Some(old) = self.entries.insert(id, entry) {
            self.bytes -= old.bytes;
            self.freed.push(Freed {
                width: old.width,
                height: old.height,
                value: old.value,
            });
        }
        self.bytes += bytes;
        Ok(chosen)
    }

    /// Marks `id` as used in this frame. False when the cache does not hold it.
    pub fn touch(&mut self, id: u32) -> bool {
        let frame = self.frame;
        self.entries
            .get_mut(&id)
            .map(|entry| entry.last_use = frame)
            .is_some()
    }

    /// The texture under `id`, marked as used in this frame.
    pub fn get(&mut self, id: u32) -> Option<&T> {
        let frame = self.frame;
        self.entries.get_mut(&id).map(|entry| {
            entry.last_use = frame;
            &entry.value
        })
    }

    fn get_mut(&mut self, id: u32) -> Option<&mut T> {
        let frame = self.frame;
        self.entries.get_mut(&id).map(|entry| {
            entry.last_use = frame;
            &mut entry.value
        })
    }

    pub fn contains(&self, id: u32) -> bool {
        self.entries.contains_key(&id)
    }

    /// The layout serial that the raster `id` was made for (records only).
    pub fn serial(&self, id: u32) -> Option<u32> {
        self.entries.get(&id).map(|entry| entry.serial)
    }

    /// Removes the texture `id`. True when the cache held it.
    pub fn release(&mut self, id: u32) -> bool {
        match self.entries.remove(&id) {
            Some(entry) => {
                self.bytes -= entry.bytes;
                self.freed.push(Freed {
                    width: entry.width,
                    height: entry.height,
                    value: entry.value,
                });
                true
            }
            None => false,
        }
    }

    /// Sets the page cap (a test of the refused-raster path, `FOAFNAUT_LAYERS_HOST_PAGE_BYTES`).
    /// Held textures stay; the cap applies to the next insert.
    pub fn set_page_budget(&mut self, bytes: u64) {
        self.page_budget = bytes;
    }

    /// Removes every texture (a memory warning, a lost device, layers turned off). The
    /// values are dropped, not kept in the `freed` list.
    pub fn clear(&mut self) {
        self.entries.clear();
        self.freed.clear();
        self.bytes = 0;
    }

    /// The values that left the cache since the last call (release, eviction,
    /// replacement), oldest first.
    pub fn take_freed(&mut self) -> Vec<Freed<T>> {
        std::mem::take(&mut self.freed)
    }

    pub fn page_budget(&self) -> u64 {
        self.page_budget
    }

    /// The raster ids held, in increasing order: the `compositeHave` list (contract 9.1).
    pub fn have(&self) -> Vec<u32> {
        let mut ids: Vec<u32> = self.entries.keys().copied().collect();
        ids.sort_unstable();
        ids
    }

    pub fn bytes(&self) -> u64 {
        self.bytes
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn evictions(&self) -> u64 {
        self.evictions
    }
}

/// A value that left the `TextureCache`, with the size of its texture.
pub struct Freed<T> {
    pub width: u32,
    pub height: u32,
    pub value: T,
}

/// Released textures kept for reuse, keyed by width, height and format, with a byte bound.
///
/// - `put` keeps a value; then the oldest values are dropped until the pool is at or under
///   its bound. A value above the bound alone is dropped at once.
/// - `take` gives the most recently kept value of exactly that size and format.
/// - `trim(limit)` drops the oldest values until the pool holds at most `limit` bytes (the
///   compositor gives the room that the page cap leaves after the held textures).
/// - `clear` drops every value (a memory warning, a policy fallback that forgets all
///   rasters, a lost device).
///
/// Each drop is counted (`dropped`), so that the host knows when to let the device free
/// the memory (`Compositor::take_poll_wanted`).
pub struct TexturePool<T, K = wgpu::TextureFormat> {
    free: std::collections::VecDeque<(u32, u32, K, u64, T)>,
    bytes: u64,
    budget: u64,
    dropped: u64,
    /// While a frame makes its rasters (`hold`), `put` does not trim to the bound: the
    /// textures that the frame drops stay for the frame's new rasters (record section 13.10).
    holding: bool,
}

impl<T, K: PartialEq> TexturePool<T, K> {
    pub fn new(budget: u64) -> Self {
        TexturePool {
            free: std::collections::VecDeque::new(),
            bytes: 0,
            budget,
            dropped: 0,
            holding: false,
        }
    }

    /// Keeps `value`, a texture of `width x height` in `format`. Outside a hold, the oldest
    /// values above the bound are then dropped.
    pub fn put(&mut self, width: u32, height: u32, format: K, value: T) {
        let bytes = u64::from(width) * u64::from(height) * TEXEL_BYTES;
        self.free.push_back((width, height, format, bytes, value));
        self.bytes += bytes;
        if !self.holding {
            let budget = self.budget;
            self.trim(budget);
        }
    }

    /// Starts a hold (`put` keeps every value) or ends it (the pool is trimmed to
    /// `min(bound, limit)`). Answers the number dropped.
    pub fn hold(&mut self, on: bool, limit: u64) -> u64 {
        self.holding = on;
        if on {
            0
        } else {
            self.trim(self.budget.min(limit))
        }
    }

    pub fn holding(&self) -> bool {
        self.holding
    }

    /// A kept value of exactly this size and format, the most recent first.
    pub fn take(&mut self, width: u32, height: u32, format: &K) -> Option<T> {
        let at = self
            .free
            .iter()
            .rposition(|(w, h, f, _, _)| *w == width && *h == height && f == format)?;
        let (_, _, _, bytes, value) = self.free.remove(at)?;
        self.bytes -= bytes;
        Some(value)
    }

    /// The smallest kept value in `format` of a size `(w, h)` with `width <= w < width + class`
    /// and `height <= h < height + class` (the most recent of equal sizes), with its size.
    /// `class` 1 is an exact match.
    pub fn take_fit(
        &mut self,
        width: u32,
        height: u32,
        class: u32,
        format: &K,
    ) -> Option<(u32, u32, T)> {
        let class = class.max(1);
        let fits =
            |w: u32, h: u32| w >= width && h >= height && w - width < class && h - height < class;
        let at = self
            .free
            .iter()
            .enumerate()
            .filter(|(_, (w, h, f, _, _))| f == format && fits(*w, *h))
            .min_by_key(|(index, (_, _, _, bytes, _))| (*bytes, std::cmp::Reverse(*index)))?
            .0;
        let (w, h, _, bytes, value) = self.free.remove(at)?;
        self.bytes -= bytes;
        Some((w, h, value))
    }

    /// Drops the oldest values until the pool holds at most `limit` bytes. Answers the
    /// number dropped.
    pub fn trim(&mut self, limit: u64) -> u64 {
        let mut count = 0;
        while self.bytes > limit {
            match self.free.pop_front() {
                Some((_, _, _, bytes, _)) => {
                    self.bytes -= bytes;
                    count += 1;
                }
                None => break,
            }
        }
        self.dropped += count;
        count
    }

    /// Drops every value. Answers the number dropped.
    pub fn clear(&mut self) -> u64 {
        let count = self.free.len() as u64;
        self.free.clear();
        self.bytes = 0;
        self.dropped += count;
        count
    }

    pub fn bytes(&self) -> u64 {
        self.bytes
    }

    pub fn len(&self) -> usize {
        self.free.len()
    }

    pub fn is_empty(&self) -> bool {
        self.free.is_empty()
    }

    pub fn budget(&self) -> u64 {
        self.budget
    }

    /// Sets the bound and drops the oldest values above it; answers the count dropped.
    pub fn set_budget(&mut self, budget: u64) -> u64 {
        self.budget = budget;
        self.trim(budget)
    }

    /// The number of values dropped since the pool was made.
    pub fn dropped(&self) -> u64 {
        self.dropped
    }
}

// ---------------------------------------------------------------------------
// Decode (contract 9.3 to 9.6)
// ---------------------------------------------------------------------------

/// One composite op (contract 9.6), decoded and checked.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct CompositeOp {
    /// The raster id.
    pub raster: u32,
    /// Texture pixel `(u, v)` to target pixel: `x = a u + c v + e`, `y = b u + d v + f`.
    pub affine: [f32; 6],
    /// In (0, 1].
    pub opacity: f32,
    /// `x0 y0 x1 y1` in target pixels (`x1`, `y1` exclusive); None: the whole target.
    pub scissor: Option<[u32; 4]>,
    /// The slice number (records and traces only).
    pub slice: u32,
    /// The 16 words of the record, as sent: the uniform of binding 2.
    pub words: [u32; OP_WORDS],
}

/// Raster pipelines held (`Compositor::raster_pipeline`): the oldest goes past this count.
const MAX_RASTER_PIPELINES: usize = 12;

/// One raster of a composite frame (contract 9.3, 9.4).
#[derive(Clone, Debug, PartialEq)]
pub struct RasterData {
    pub id: u32,
    pub serial: u32,
    pub width: u32,
    pub height: u32,
    pub data: Vec<f32>,
    pub tiles: Vec<u32>,
    /// True: draw with `rasterGroupedWgsl`; false: with `rasterWgsl`.
    pub grouped: bool,
    /// The shader kinds of the raster's sub-scene (`shaderKinds`; all kinds when absent): any
    /// raster pipeline of the same `grouped` whose kinds hold these draws it (issue 1495).
    pub kinds: u32,
    /// A pixel raster (contract 9.11, a page canvas): the texture's premultiplied RGBA8
    /// bytes, `width * height * 4`, copied to the texture with no raster pass. `data` and
    /// `tiles` are empty.
    pub pixels: Option<Vec<u8>>,
}

/// New pixels for a rectangle of a held pixel raster (contract 9.11): `x y width height` in
/// texture pixels, premultiplied RGBA8 rows of `width * 4` bytes.
#[derive(Clone, Debug, PartialEq)]
pub struct PixelUpdate {
    pub id: u32,
    pub x: u32,
    pub y: u32,
    pub width: u32,
    pub height: u32,
    pub bytes: Vec<u8>,
}

/// The shader texts of one `shaderVersion` (contract 9.3).
#[derive(Clone, Debug, PartialEq)]
pub struct Shaders {
    pub version: u32,
    pub raster: String,
    pub raster_grouped: String,
    pub composite: String,
}

/// A pixel raster that shows the page GPU canvas of DOM node `node` of page session `page`
/// (`pageGpuCanvases`, issue https://github.com/danbri/factoidal-core/issues/1311).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PageGpuCanvas {
    pub id: u32,
    pub page: u64,
    pub node: u64,
}

/// A composite frame (contract 9.3), decoded and checked.
#[derive(Clone, Debug, PartialEq)]
pub struct CompositeFrame {
    pub width: u32,
    pub height: u32,
    /// Premultiplied RGBA in 0 to 1.
    pub clear: [f64; 4],
    pub rasters: Vec<RasterData>,
    /// Pixel rectangles written into held pixel rasters before the composite pass (9.11).
    pub pixel_updates: Vec<PixelUpdate>,
    /// Canvas ops drawn into held pixel rasters after the pixel updates (9.12).
    pub canvas_draws: Vec<crate::canvas_gpu::CanvasDraw>,
    /// Images the canvas ops of this and later frames name (9.12).
    pub canvas_images: Vec<crate::canvas_gpu::CanvasImage>,
    /// `canvasShaderVersion` and `canvasWgsl` (9.12).
    pub canvas_shader_version: u32,
    pub canvas_wgsl: Option<String>,
    /// Pixel rasters that show a page's WebGPU or WebGL canvas (issue 1311): the host draws the
    /// canvas texture of (page, node) of its page GPU replay into each, with `page_gpu_wgsl`.
    pub page_gpu_canvases: Vec<PageGpuCanvas>,
    pub page_gpu_wgsl: Option<String>,
    pub release: Vec<u32>,
    pub ops: Vec<CompositeOp>,
    pub same: bool,
    pub shader_version: u32,
    /// The three texts, when the reply has them.
    pub shaders: Option<Shaders>,
    /// `rasterShaders`: the raster shader of each `2 * kinds + grouped` key that the request did
    /// not name in `rasterShaderKinds` (issue 1495).
    pub raster_shaders: Vec<(u32, String)>,
}

/// A composite frame that the host must refuse with the steps of contract 9.4 (no
/// present, `compositeErrors` plus one, and one plain retry of the same frame).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FrameRefusal(pub String);

impl std::fmt::Display for FrameRefusal {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(out, "composite frame refused: {}", self.0)
    }
}

impl std::error::Error for FrameRefusal {}

fn refuse<T>(text: impl Into<String>) -> std::result::Result<T, FrameRefusal> {
    Err(FrameRefusal(text.into()))
}

/// True when `header` is the head of a composite frame (contract 9.2).
pub fn is_composite(header: &Value) -> bool {
    header["compositeAbi"].as_str() == Some(COMPOSITE_ABI)
}

/// These engine policy fallbacks release all rasters without a release list.
pub const FORGET_ALL_REASONS: [&str; 3] = ["memory-constrained", "thermal", "texture-constrained"];

/// The `compositeFallback` reasons of a reply, or None when it has no such field.
pub fn fallback_reasons(header: &Value) -> Option<Vec<String>> {
    let reasons = header["compositeFallback"].as_array()?;
    Some(
        reasons
            .iter()
            .map(|reason| reason.as_str().unwrap_or("?").to_owned())
            .collect(),
    )
}

fn number_u32(value: &Value, what: &str) -> std::result::Result<u32, FrameRefusal> {
    match value.as_u64().and_then(|n| u32::try_from(n).ok()) {
        Some(n) => Ok(n),
        None => refuse(format!("{what} is not a 32-bit count")),
    }
}

fn section<'a>(
    sections: &[&'a [u8]],
    value: &Value,
    what: &str,
) -> std::result::Result<&'a [u8], FrameRefusal> {
    let index = number_u32(value, what)? as usize;
    let Some(bytes) = sections.get(index) else {
        return refuse(format!("{what} {index} is not a section"));
    };
    if bytes.len() % 4 != 0 {
        return refuse(format!("{what} {index} is not word aligned"));
    }
    Ok(bytes)
}

fn words(bytes: &[u8]) -> impl Iterator<Item = u32> + '_ {
    bytes
        .as_chunks::<4>()
        .0
        .iter()
        .map(|b| u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
}

/// Decodes `count` op records from `bytes` (contract 9.6) for a target of `size`.
/// Refuses: a length that is not `count * 64`; a kind other than 1; an affine word that
/// is not finite; an opacity outside (0, 1]; a clip kind other than 0 or 1; a scissor
/// outside the target or with `x1 < x0`; clip words that are not zero for clip kind 0.
pub fn decode_ops(
    bytes: &[u8],
    count: usize,
    size: [u32; 2],
) -> std::result::Result<Vec<CompositeOp>, FrameRefusal> {
    if Some(bytes.len()) != count.checked_mul(OP_WORDS * 4) {
        return refuse(format!(
            "composite section has {} bytes for {count} ops",
            bytes.len()
        ));
    }
    let all: Vec<u32> = words(bytes).collect();
    let mut ops = Vec::with_capacity(count);
    for (index, &words) in all.as_chunks::<OP_WORDS>().0.iter().enumerate() {
        if words[0] != 1 {
            return refuse(format!("op {index}: unknown kind {}", words[0]));
        }
        let float = |at: usize| f32::from_bits(words[at]);
        let affine = [float(2), float(3), float(4), float(5), float(6), float(7)];
        if !affine.iter().all(|x| x.is_finite()) {
            return refuse(format!("op {index}: affine value not finite"));
        }
        let opacity = float(8);
        if !(opacity > 0.0 && opacity <= 1.0) {
            return refuse(format!("op {index}: opacity {opacity} outside (0, 1]"));
        }
        let rect = [words[10], words[11], words[12], words[13]];
        let scissor = match words[9] {
            0 if rect == [0; 4] => None,
            0 => return refuse(format!("op {index}: scissor words without clip kind")),
            1 => {
                let [x0, y0, x1, y1] = rect;
                if !(x0 <= x1 && x1 <= size[0] && y0 <= y1 && y1 <= size[1]) {
                    return refuse(format!("op {index}: scissor {rect:?} outside {size:?}"));
                }
                Some(rect)
            }
            kind => return refuse(format!("op {index}: unknown clip kind {kind}")),
        };
        ops.push(CompositeOp {
            raster: words[1],
            affine,
            opacity,
            scissor,
            slice: words[14],
            words,
        });
    }
    Ok(ops)
}

impl CompositeFrame {
    pub(crate) fn changes_shaders(&self, held: Option<&Shaders>) -> bool {
        self.shaders
            .as_ref()
            .is_some_and(|shaders| held != Some(shaders))
    }

    /// The already shown picture for GPU-only replay. Retain only its small
    /// op list; rasters stay in the GPU cache and shader texts in the compositor.
    pub(crate) fn retained(&self) -> Self {
        Self {
            width: self.width,
            height: self.height,
            clear: self.clear,
            rasters: Vec::new(),
            pixel_updates: Vec::new(),
            canvas_draws: Vec::new(),
            canvas_images: Vec::new(),
            canvas_shader_version: self.canvas_shader_version,
            canvas_wgsl: None,
            page_gpu_canvases: Vec::new(),
            page_gpu_wgsl: None,
            release: Vec::new(),
            ops: self.ops.clone(),
            same: false,
            shader_version: self.shader_version,
            shaders: None,
            raster_shaders: Vec::new(),
        }
    }

    /// Decodes the head and sections of a reply for which `is_composite` holds.
    pub fn decode(header: &Value, sections: &[&[u8]]) -> std::result::Result<Self, FrameRefusal> {
        if !is_composite(header) {
            return refuse("compositeAbi is not lean-composite-v1");
        }
        let width = number_u32(&header["width"], "width")?;
        let height = number_u32(&header["height"], "height")?;
        if width == 0 || height == 0 {
            return refuse("target size is 0");
        }
        let clear = match header["clear"].as_array().map(|values| {
            values
                .iter()
                .map(Value::as_f64)
                .collect::<Option<Vec<f64>>>()
        }) {
            Some(Some(values))
                if values.len() == 4 && values.iter().all(|x| (0.0..=1.0).contains(x)) =>
            {
                [values[0], values[1], values[2], values[3]]
            }
            _ => return refuse("clear is not 4 numbers in 0 to 1"),
        };
        let mut rasters = Vec::new();
        for (index, raster) in header["rasters"]
            .as_array()
            .map(Vec::as_slice)
            .unwrap_or(&[])
            .iter()
            .enumerate()
        {
            let what = |field: &str| format!("rasters[{index}].{field}");
            let id = number_u32(&raster["id"], &what("id"))?;
            if id == 0 || id > MAX_RASTER_ID {
                return refuse(format!("{} {id} outside 1 to 2^31-1", what("id")));
            }
            let width = number_u32(&raster["width"], &what("width"))?;
            let height = number_u32(&raster["height"], &what("height"))?;
            if raster["clearPixels"].as_bool() == Some(true) {
                // A pixel raster that a canvas draw clears (9.12): no bytes.
                if width == 0 || height == 0 {
                    return refuse(format!("rasters[{index}]: empty pixel raster"));
                }
                rasters.push(RasterData {
                    id,
                    serial: number_u32(&raster["serial"], &what("serial"))?,
                    width,
                    height,
                    data: Vec::new(),
                    tiles: Vec::new(),
                    grouped: false,
                    kinds: bubblepop_native_core::SHADER_KINDS_ALL,
                    pixels: Some(Vec::new()),
                });
                continue;
            }
            if !raster["bytesSection"].is_null() {
                // A pixel raster (contract 9.11): the bytes of the whole texture.
                let bytes = section(sections, &raster["bytesSection"], &what("bytesSection"))?;
                if Some(bytes.len() as u64) != u64::from(width).checked_mul(u64::from(height)).and_then(|n| n.checked_mul(4))
                    || bytes.is_empty()
                {
                    return refuse(format!("rasters[{index}]: {} bytes for {width}x{height} pixels", bytes.len()));
                }
                rasters.push(RasterData {
                    id,
                    serial: number_u32(&raster["serial"], &what("serial"))?,
                    width,
                    height,
                    data: Vec::new(),
                    tiles: Vec::new(),
                    grouped: false,
                    kinds: bubblepop_native_core::SHADER_KINDS_ALL,
                    pixels: Some(bytes.to_vec()),
                });
                continue;
            }
            let data = section(sections, &raster["dataSection"], &what("dataSection"))?;
            let tiles = section(sections, &raster["tilesSection"], &what("tilesSection"))?;
            let data: Vec<f32> = words(data).map(f32::from_bits).collect();
            if data.is_empty() || tiles.is_empty() || !data.iter().all(|x| x.is_finite()) {
                return refuse(format!("rasters[{index}]: empty or not finite scene"));
            }
            let Some(grouped) = raster["grouped"].as_bool() else {
                return refuse(what("grouped") + " is not a boolean");
            };
            rasters.push(RasterData {
                id,
                serial: number_u32(&raster["serial"], &what("serial"))?,
                width,
                height,
                data,
                tiles: words(tiles).collect(),
                grouped,
                kinds: raster["shaderKinds"]
                    .as_u64()
                    .and_then(|k| u32::try_from(k).ok())
                    .unwrap_or(bubblepop_native_core::SHADER_KINDS_ALL),
                pixels: None,
            });
        }
        let mut pixel_updates = Vec::new();
        for (index, update) in header["pixelUpdates"]
            .as_array()
            .map(Vec::as_slice)
            .unwrap_or(&[])
            .iter()
            .enumerate()
        {
            let what = |field: &str| format!("pixelUpdates[{index}].{field}");
            let id = number_u32(&update["id"], &what("id"))?;
            let [x, y, width, height] = [
                number_u32(&update["x"], &what("x"))?,
                number_u32(&update["y"], &what("y"))?,
                number_u32(&update["width"], &what("width"))?,
                number_u32(&update["height"], &what("height"))?,
            ];
            let bytes = section(sections, &update["bytesSection"], &what("bytesSection"))?;
            if width == 0
                || height == 0
                || Some(bytes.len() as u64)
                    != u64::from(width).checked_mul(u64::from(height)).and_then(|n| n.checked_mul(4))
            {
                return refuse(format!("pixelUpdates[{index}]: {} bytes for {width}x{height} pixels", bytes.len()));
            }
            pixel_updates.push(PixelUpdate { id, x, y, width, height, bytes: bytes.to_vec() });
        }
        let release = match &header["release"] {
            Value::Null => Vec::new(),
            Value::Array(ids) => ids
                .iter()
                .map(|id| number_u32(id, "release id"))
                .collect::<std::result::Result<Vec<u32>, FrameRefusal>>()?,
            _ => return refuse("release is not an array"),
        };
        let count = number_u32(&header["compositeOps"], "compositeOps")? as usize;
        let ops_bytes = section(sections, &header["compositeSection"], "compositeSection")?;
        let ops = decode_ops(ops_bytes, count, [width, height])?;
        let same = header["compositeSame"].as_bool().unwrap_or(false);
        if same && !rasters.is_empty() {
            return refuse("compositeSame with rasters");
        }
        if same && !pixel_updates.is_empty() {
            return refuse("compositeSame with pixelUpdates");
        }
        let (canvas_draws, canvas_images) =
            crate::canvas_gpu::decode(header, sections).map_err(FrameRefusal)?;
        if same && !canvas_draws.is_empty() {
            return refuse("compositeSame with canvasDraws");
        }
        let canvas_shader_version = header["canvasShaderVersion"].as_u64().unwrap_or(0) as u32;
        let canvas_wgsl = header["canvasWgsl"].as_str().map(str::to_owned);
        let mut page_gpu_canvases = Vec::new();
        for (index, c) in header["pageGpuCanvases"].as_array().map(Vec::as_slice).unwrap_or(&[]).iter().enumerate() {
            let what = |f: &str| format!("pageGpuCanvases[{index}].{f}");
            let id = number_u32(&c["id"], &what("id"))?;
            let (Some(page), Some(node)) = (c["page"].as_u64(), c["node"].as_u64()) else {
                return refuse(format!("{} or {} is not a number", what("page"), what("node")));
            };
            page_gpu_canvases.push(PageGpuCanvas { id, page, node });
        }
        if same && !page_gpu_canvases.is_empty() {
            return refuse("compositeSame with pageGpuCanvases");
        }
        let page_gpu_wgsl = header["pageGpuWgsl"].as_str().map(str::to_owned);
        if !page_gpu_canvases.is_empty() && page_gpu_wgsl.is_none() {
            return refuse("pageGpuCanvases with no pageGpuWgsl");
        }
        let shader_version = number_u32(&header["shaderVersion"], "shaderVersion")?;
        let texts = [
            &header["rasterWgsl"],
            &header["rasterGroupedWgsl"],
            &header["compositeWgsl"],
        ];
        let shaders = match texts.map(Value::as_str) {
            [Some(raster), Some(raster_grouped), Some(composite)] => Some(Shaders {
                version: shader_version,
                raster: raster.to_owned(),
                raster_grouped: raster_grouped.to_owned(),
                composite: composite.to_owned(),
            }),
            [None, None, None] => None,
            _ => return refuse("only some of the three shader texts"),
        };
        let mut raster_shaders = Vec::new();
        for (index, item) in header["rasterShaders"].as_array().into_iter().flatten().enumerate() {
            let key = number_u32(&item["key"], &format!("rasterShaders[{index}].key"))?;
            let Some(text) = item["wgsl"].as_str().filter(|t| !t.is_empty()) else {
                return refuse(format!("rasterShaders[{index}].wgsl is not a text"));
            };
            raster_shaders.push((key, text.to_owned()));
        }
        Ok(CompositeFrame {
            width,
            height,
            clear,
            rasters,
            pixel_updates,
            canvas_draws,
            canvas_images,
            canvas_shader_version,
            canvas_wgsl,
            page_gpu_canvases,
            page_gpu_wgsl,
            release,
            ops,
            same,
            shader_version,
            shaders,
            raster_shaders,
        })
    }
}

// ---------------------------------------------------------------------------
// GPU
// ---------------------------------------------------------------------------

/// How a raster pass draws: the fields of the engine's `svg-layer` render plan that it
/// uses (contract 9.4).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RasterPlan {
    pub group_index: u32,
    pub layout_index: u32,
    /// The binding of the scene words; the tile words are at `binding + 1` (as today).
    pub binding: u32,
    pub vertex_entry: String,
    pub fragment_entry: String,
    pub vertex_count: u32,
    pub instance_count: u32,
}

/// The render pipeline of a layer raster shader. One function for the compositor and for the
/// warm-up thread of `Gpu::warm_pipelines`, so that both give the driver the same pipeline and the
/// second one is found in the pipeline cache (issue 1495).
pub(crate) fn make_raster_pipeline(
    device: &wgpu::Device,
    cache: Option<&wgpu::PipelineCache>,
    wgsl: &str,
    vertex_entry: &str,
    fragment_entry: &str,
) -> wgpu::RenderPipeline {
    let shader = device.create_shader_module(wgpu::ShaderModuleDescriptor {
        label: Some("layer raster shader"),
        source: wgpu::ShaderSource::Wgsl(wgsl.into()),
    });
    device.create_render_pipeline(&wgpu::RenderPipelineDescriptor {
        label: Some("layer raster"),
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
            // Contract 9.4: no blending; the shader writes premultiplied colour.
            targets: &[Some(LAYER_FORMAT.into())],
            compilation_options: Default::default(),
        }),
        primitive: wgpu::PrimitiveState::default(),
        depth_stencil: None,
        multisample: wgpu::MultisampleState::default(),
        multiview_mask: None,
        cache,
    })
}

/// The entry points of the engine's `composite-window` render plan (contract 9.6).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompositePlan {
    pub vertex_entry: String,
    pub fragment_entry: String,
}

/// The counts of the compositor since it was made (contract 9.8). Times are of the last
/// valid GPU sample, or -1.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct LayerStats {
    pub composite_frames: u64,
    pub composite_same_frames: u64,
    pub fallback_frames: u64,
    pub rasters_made: u64,
    pub raster_px: u64,
    pub texture_bytes: u64,
    /// The sum of the ops of the composite frames drawn.
    pub composite_ops: u64,
    /// The largest op count of one composite frame.
    pub composite_ops_max: u64,
    pub gpu_raster_ms: f64,
    pub gpu_composite_ms: f64,
    pub composite_errors: u64,
    /// Raster textures made with `create_texture`.
    pub textures_created: u64,
    /// Rasters made in a texture taken from the pool.
    pub pool_reuses: u64,
    /// Bytes of the textures in the pool now.
    pub pool_bytes: u64,
    /// Pixel rectangles written into held pixel rasters (9.11).
    pub pixel_updates: u64,
    /// Canvas ops drawn (9.12).
    pub canvas_ops: u64,
    /// Bytes copied to pixel rasters, whole and by update (9.11).
    pub pixel_bytes: u64,
}

/// The number of values that `LayerStats::values` gives.
pub const LAYER_STAT_VALUES: usize = 14;

impl LayerStats {
    /// In this order: compositeFrames, compositeSameFrames, fallbackFrames, rastersMade,
    /// rasterPx, textureBytes, compositeOps (sum), compositeOpsMax, gpuRasterMs,
    /// gpuCompositeMs, compositeErrors, texturesCreated, poolReuses, poolBytes.
    pub fn values(&self) -> [f64; LAYER_STAT_VALUES] {
        [
            self.composite_frames as f64,
            self.composite_same_frames as f64,
            self.fallback_frames as f64,
            self.rasters_made as f64,
            self.raster_px as f64,
            self.texture_bytes as f64,
            self.composite_ops as f64,
            self.composite_ops_max as f64,
            self.gpu_raster_ms,
            self.gpu_composite_ms,
            self.composite_errors as f64,
            self.textures_created as f64,
            self.pool_reuses as f64,
            self.pool_bytes as f64,
        ]
    }
}

/// One raster texture, with the composite bind group made for the current uniform
/// buffer (`generation`).
pub struct LayerTexture {
    pub texture: wgpu::Texture,
    pub view: wgpu::TextureView,
    pub width: u32,
    pub height: u32,
    group: Option<(u64, wgpu::BindGroup)>,
}

/// The composite shader of contract 9.6, version 2 (op word 15 weights the edge pixels of
/// the scissor, issue 1396), as `WebLayers.compositeWgsl` gives it. The engine
/// sends it as `compositeWgsl`; this copy is for the tests.
pub const CONTRACT_COMPOSITE_WGSL: &str = r#"struct Op { w : array<vec4<u32>, 4> };
struct Size { v : vec4<f32> };  // target width, target height, texture width, texture height
@group(0) @binding(0) var layerTexture : texture_2d<f32>;
@group(0) @binding(1) var layerSampler : sampler;
@group(0) @binding(2) var<uniform> op : Op;
@group(0) @binding(3) var<uniform> size : Size;
struct Out { @builtin(position) position : vec4<f32>, @location(0) uv : vec2<f32> };
@vertex fn vs_composite(@builtin(vertex_index) i : u32) -> Out {
  var corners = array<vec2<f32>, 6>(vec2(0.0, 0.0), vec2(1.0, 0.0), vec2(0.0, 1.0),
                                    vec2(0.0, 1.0), vec2(1.0, 0.0), vec2(1.0, 1.0));
  let corner = corners[i];
  let u = corner.x * size.v.z;
  let v = corner.y * size.v.w;
  let a = bitcast<f32>(op.w[0].z); let b = bitcast<f32>(op.w[0].w);
  let c = bitcast<f32>(op.w[1].x); let d = bitcast<f32>(op.w[1].y);
  let e = bitcast<f32>(op.w[1].z); let f = bitcast<f32>(op.w[1].w);
  let x = a * u + c * v + e;
  let y = b * u + d * v + f;
  var out : Out;
  out.position = vec4<f32>(2.0 * x / size.v.x - 1.0, 1.0 - 2.0 * y / size.v.y, 0.0, 1.0);
  out.uv = corner;
  return out;
}
@fragment fn fs_composite(input : Out) -> @location(0) vec4<f32> {
  var k = bitcast<f32>(op.w[2].x);
  if (op.w[2].y == 1u) {
    let px = u32(input.position.x); let py = u32(input.position.y); let e = op.w[3].w;
    if (px == op.w[2].z) { k = k * (1.0 - f32(e & 255u) / 255.0); }
    if (py == op.w[2].w) { k = k * (1.0 - f32((e >> 8u) & 255u) / 255.0); }
    if (px + 1u == op.w[3].x) { k = k * (1.0 - f32((e >> 16u) & 255u) / 255.0); }
    if (py + 1u == op.w[3].y) { k = k * (1.0 - f32((e >> 24u) & 255u) / 255.0); }
  }
  return textureSample(layerTexture, layerSampler, input.uv) * k;
}
"#;

/// Copies premultiplied RGBA8 rows (`rect` = `x y width height`, rows of `width * 4` bytes)
/// into `texture` (contract 9.11). The copy is ordered before the next submit.
fn write_pixels(queue: &wgpu::Queue, texture: &wgpu::Texture, rect: [u32; 4], bytes: &[u8]) {
    let [x, y, width, height] = rect;
    queue.write_texture(
        wgpu::TexelCopyTextureInfo {
            texture,
            mip_level: 0,
            origin: wgpu::Origin3d { x, y, z: 0 },
            aspect: wgpu::TextureAspect::All,
        },
        bytes,
        wgpu::TexelCopyBufferLayout { offset: 0, bytes_per_row: Some(width * 4), rows_per_image: Some(height) },
        wgpu::Extent3d { width, height, depth_or_array_layers: 1 },
    );
}

/// The bytes of binding 2 (the op's 16 words) and binding 3 (four floats).
const OP_UNIFORM_BYTES: u64 = 64;
const SIZE_UNIFORM_BYTES: u64 = 16;

/// The GPU side of compositor layers for one device.
pub struct Compositor {
    pub cache: TextureCache<LayerTexture>,
    /// Released raster textures and their views, for reuse (`TexturePool`).
    pub pool: TexturePool<(wgpu::Texture, wgpu::TextureView)>,
    /// A texture was dropped or a raster was made since the last `take_poll_wanted`.
    poll_wanted: bool,
    pub stats: LayerStats,
    /// The shader texts held; `compositeShaders` of the request is their version.
    pub shaders: Option<Shaders>,
    /// The raster pipelines made: (grouped, kinds, text, plan, pipeline); a plan of `None` is a
    /// pipeline of the warm thread (entries `vertex` and `fragment`).
    raster_pipelines: Vec<(bool, u32, String, Option<RasterPlan>, wgpu::RenderPipeline)>,
    /// The raster shader texts by key `2 * kinds + grouped` (`rasterShaders`, warm texts);
    /// the keys go to the engine as `rasterShaderKinds`.
    kind_texts: HashMap<u32, String>,
    composite_layout: wgpu::BindGroupLayout,
    composite_pipeline_layout: wgpu::PipelineLayout,
    composite_pipelines:
        HashMap<wgpu::TextureFormat, (String, CompositePlan, wgpu::RenderPipeline)>,
    sampler: wgpu::Sampler,
    /// The uniform buffer of the composite pass, its capacity and its generation.
    uniforms: Option<(wgpu::Buffer, u64, u64)>,
    /// The stride of one uniform slot: the device's uniform offset alignment, at least 256.
    slot: u64,
    raster_timer: Option<PassTimer>,
    composite_timer: Option<PassTimer>,
    raster_resolved: bool,
    composite_resolved: bool,
    /// The size class of reused raster textures (`SIZE_CLASS_PX`).
    size_class: u32,
    /// The pool holds the textures that a frame drops until its rasters are made (record
    /// section 13.10). False: the behaviour before, for comparison runs.
    frame_reuse: bool,
    /// The raster ids made in this frame (their textures are in the cache, but the frame may
    /// not be submitted), and the raster id that `encode_rasters` was making when it failed.
    frame_made: Vec<u32>,
    failed_raster: Option<u32>,
    /// `compositeRefused` for the next render request (contract 9.4 as agreed in 8.5 of the
    /// layers record): set by `refuse_frame`, taken once by `take_refused`.
    refused: Option<Vec<u32>>,
    /// The pixel rasters that this frame changed by pixel updates or canvas ops (9.11, 9.12): a
    /// refused frame drops them, so that the engine sends their whole picture again.
    frame_touched: Vec<u32>,
    /// The canvas op pipelines and images (9.12).
    pub canvas: crate::canvas_gpu::CanvasGpu,
    /// The device's pipeline cache (`Gpu::use_pipeline_cache_dir`), for the layer pipelines.
    pub pipeline_cache: Option<wgpu::PipelineCache>,
}

impl Compositor {
    /// `timers`: make a GPU timer for each pass kind; the device must have
    /// `Features::TIMESTAMP_QUERY`.
    pub fn new(device: &wgpu::Device, queue: &wgpu::Queue, timers: bool) -> Self {
        let limits = device.limits();
        let uniform = |size: u64| wgpu::BindingType::Buffer {
            ty: wgpu::BufferBindingType::Uniform,
            has_dynamic_offset: true,
            min_binding_size: NonZeroU64::new(size),
        };
        // An explicit layout: a layout derived from the shader has no dynamic offsets.
        let composite_layout = device.create_bind_group_layout(&wgpu::BindGroupLayoutDescriptor {
            label: Some("composite"),
            entries: &[
                wgpu::BindGroupLayoutEntry {
                    binding: 0,
                    visibility: wgpu::ShaderStages::FRAGMENT,
                    ty: wgpu::BindingType::Texture {
                        sample_type: wgpu::TextureSampleType::Float { filterable: true },
                        view_dimension: wgpu::TextureViewDimension::D2,
                        multisampled: false,
                    },
                    count: None,
                },
                wgpu::BindGroupLayoutEntry {
                    binding: 1,
                    visibility: wgpu::ShaderStages::FRAGMENT,
                    ty: wgpu::BindingType::Sampler(wgpu::SamplerBindingType::Filtering),
                    count: None,
                },
                wgpu::BindGroupLayoutEntry {
                    binding: 2,
                    visibility: wgpu::ShaderStages::VERTEX | wgpu::ShaderStages::FRAGMENT,
                    ty: uniform(OP_UNIFORM_BYTES),
                    count: None,
                },
                wgpu::BindGroupLayoutEntry {
                    binding: 3,
                    visibility: wgpu::ShaderStages::VERTEX | wgpu::ShaderStages::FRAGMENT,
                    ty: uniform(SIZE_UNIFORM_BYTES),
                    count: None,
                },
            ],
        });
        let composite_pipeline_layout =
            device.create_pipeline_layout(&wgpu::PipelineLayoutDescriptor {
                label: Some("composite"),
                bind_group_layouts: &[Some(&composite_layout)],
                immediate_size: 0,
            });
        Compositor {
            cache: TextureCache::new(
                PAGE_BUDGET_BYTES,
                LAYER_BUDGET_BYTES,
                limits.max_texture_dimension_2d,
            ),
            pool: TexturePool::new(POOL_BUDGET_BYTES),
            poll_wanted: false,
            stats: LayerStats {
                gpu_raster_ms: -1.0,
                gpu_composite_ms: -1.0,
                ..Default::default()
            },
            shaders: None,
            raster_pipelines: Vec::new(),
            kind_texts: HashMap::new(),
            composite_layout,
            composite_pipeline_layout,
            composite_pipelines: HashMap::new(),
            sampler: device.create_sampler(&wgpu::SamplerDescriptor {
                label: Some("layer sampler"),
                address_mode_u: wgpu::AddressMode::ClampToEdge,
                address_mode_v: wgpu::AddressMode::ClampToEdge,
                mag_filter: wgpu::FilterMode::Linear,
                min_filter: wgpu::FilterMode::Linear,
                ..Default::default()
            }),
            uniforms: None,
            slot: u64::from(limits.min_uniform_buffer_offset_alignment).max(256),
            raster_timer: timers.then(|| PassTimer::new(device, queue)),
            composite_timer: timers.then(|| PassTimer::new(device, queue)),
            raster_resolved: false,
            composite_resolved: false,
            size_class: SIZE_CLASS_PX,
            frame_reuse: true,
            frame_made: Vec::new(),
            failed_raster: None,
            refused: None,
            frame_touched: Vec::new(),
            canvas: Default::default(),
            pipeline_cache: None,
        }
    }

    /// The host refuses the frame that `prepare` started (an error before its submit). Its
    /// rasters were never submitted, so their textures leave the cache, and so does the raster
    /// that failed: the next `compositeHave` is the real set and the engine sends them again.
    /// With `lost` (a device or allocation error), every texture leaves the cache. Sets the
    /// next `compositeRefused`: the failed raster id, or [] for an error with no raster id.
    /// Layers stay on: the host draws this frame from a plain render call.
    pub fn refuse_frame(&mut self, lost: bool) -> Vec<u32> {
        let refused: Vec<u32> = self.failed_raster.take().into_iter().collect();
        if lost {
            self.forget_all();
        } else {
            let touched: Vec<u32> = self.frame_touched.drain(..).collect();
            for id in self.frame_made.drain(..).chain(refused.iter().copied()).chain(touched) {
                self.cache.release(id);
            }
            self.recycle();
        }
        self.end_hold();
        self.frame_made.clear();
        self.stats.texture_bytes = self.cache.bytes();
        self.refused = Some(refused.clone());
        refused
    }

    /// Sets the size class of reused raster textures (`SIZE_CLASS_PX`; 1: exact sizes).
    pub fn set_size_class(&mut self, px: u32) {
        self.size_class = px.max(1);
    }

    /// Turns the hold of the pool in a frame on (the default) or off (comparison runs, record
    /// section 13.10).
    pub fn set_frame_reuse(&mut self, on: bool) {
        self.frame_reuse = on;
    }

    pub fn size_class(&self) -> u32 {
        self.size_class
    }

    /// Ends the hold of the pool that `prepare` started: the pool goes to its bound, and to
    /// the room that the page cap leaves after the held textures.
    fn end_hold(&mut self) {
        if !self.pool.holding() {
            return;
        }
        let room = self.cache.page_budget().saturating_sub(self.cache.bytes());
        if self.pool.hold(false, room) > 0 {
            self.poll_wanted = true;
        }
        self.stats.pool_bytes = self.pool.bytes();
    }

    /// Puts the textures that left the cache in the pool, then bounds the pool by the room
    /// that the page cap leaves after the held textures.
    fn recycle(&mut self) {
        for freed in self.cache.take_freed() {
            let LayerTexture { texture, view, .. } = freed.value;
            self.pool
                .put(freed.width, freed.height, LAYER_FORMAT, (texture, view));
        }
        let room = self.cache.page_budget().saturating_sub(self.cache.bytes());
        let dropped_before = self.pool.dropped();
        self.pool.trim(room);
        if self.pool.dropped() != dropped_before {
            self.poll_wanted = true;
        }
        self.stats.pool_bytes = self.pool.bytes();
    }

    /// Drops every held and pooled texture: a policy fallback that forgets all rasters
    /// (`memory-constrained`, `thermal`, `texture-constrained`), a lost device.
    pub fn forget_all(&mut self) {
        self.cache.clear();
        self.canvas.forget();
        self.pool.clear();
        self.poll_wanted = true;
        self.stats.texture_bytes = 0;
        self.stats.pool_bytes = 0;
    }

    /// A new frame owner (another document, tab or session): every raster texture, its id,
    /// the frame's made list and the refusal go, so the next request advertises nothing of the
    /// old owner. The shader texts and the pipelines, layouts and sampler made from them stay:
    /// they depend on the device and the engine's shader version, not on the owner, and a
    /// pipeline can cost seconds to make on a phone GPU's compiler.
    pub fn forget_owner(&mut self) {
        self.forget_all();
        self.frame_made.clear();
        self.failed_raster = None;
        self.refused = None;
    }

    /// Sets the pool bound, at most `POOL_BUDGET_MAX_BYTES` (0: no pool). Textures above
    /// the new bound are dropped at once.
    pub fn set_pool_budget(&mut self, bytes: u64) {
        if self.pool.set_budget(bytes.min(POOL_BUDGET_MAX_BYTES)) > 0 {
            self.poll_wanted = true;
        }
        self.stats.pool_bytes = self.pool.bytes();
    }

    /// Drops the pooled textures only (a memory warning of the platform). Held textures
    /// stay: the engine decides about them from `layerLimits.memoryWarning`.
    pub fn release_pool(&mut self) {
        if self.pool.clear() > 0 {
            self.poll_wanted = true;
        }
        self.stats.pool_bytes = 0;
    }

    /// True once after a frame that made rasters or dropped textures: the host then lets
    /// the device free released resources without a wait (`device.poll(Poll)`) after
    /// its submit.
    pub fn take_poll_wanted(&mut self) -> bool {
        std::mem::take(&mut self.poll_wanted)
    }

    /// `compositeRefused` for the next render request, once (None when no frame was refused
    /// since the last call).
    pub fn take_refused(&mut self) -> Option<Vec<u32>> {
        self.refused.take()
    }

    /// `compositeShaders` for the next request: the version of the texts held, or 0.
    pub fn shader_version(&self) -> u32 {
        self.shaders.as_ref().map_or(0, |shaders| shaders.version)
    }

    pub(crate) fn changes_shaders(&self, frame: &CompositeFrame) -> bool {
        frame.changes_shaders(self.shaders.as_ref())
    }

    /// Starts a frame: takes new shader texts, deletes the released textures, marks every
    /// raster id of the frame's ops as used (so that no raster of this frame evicts one),
    /// and reads finished GPU time samples (no wait). Answers whether this frame's raster
    /// and composite passes are timed. Refuses a frame whose shader version is not held.
    pub fn prepare(
        &mut self,
        device: &wgpu::Device,
        frame: &CompositeFrame,
    ) -> std::result::Result<(bool, bool), FrameRefusal> {
        self.prepare_with_same(device, frame, frame.same)
    }

    /// The surface executor confirms Same against its actual shown receipt.
    /// A generated Same answer which was never shown still needs GPU timing.
    pub(crate) fn prepare_with_same(
        &mut self,
        device: &wgpu::Device,
        frame: &CompositeFrame,
        same: bool,
    ) -> std::result::Result<(bool, bool), FrameRefusal> {
        self.frame_made.clear();
        self.frame_touched.clear();
        self.canvas.trim();
        self.failed_raster = None;
        if let Some(shaders) = &frame.shaders
            && self.shaders.as_ref() != Some(shaders)
        {
            self.shaders = Some(shaders.clone());
            // pipelines of other texts are not used again (`raster_pipeline` compares the text)
            self.composite_pipelines.clear();
        }
        for (key, text) in &frame.raster_shaders {
            self.kind_texts.insert(*key, text.clone());
        }
        if self.shader_version() != frame.shader_version || self.shaders.is_none() {
            return refuse(format!(
                "shader version {} not held (held {})",
                frame.shader_version,
                self.shader_version()
            ));
        }
        self.cache.begin_frame();
        // The textures that this frame drops (its release list, the old textures of rasters
        // made again, evictions) stay in the pool until its rasters are made, so that a new
        // raster of the same size class takes one of them (record section 13.10).
        if self.frame_reuse && !frame.rasters.is_empty() {
            self.pool.hold(true, 0);
        }
        for id in &frame.release {
            self.cache.release(*id);
        }
        self.recycle();
        for op in &frame.ops {
            self.cache.touch(op.raster);
        }
        self.stats.texture_bytes = self.cache.bytes();
        self.raster_resolved = false;
        self.composite_resolved = false;
        let now = std::time::Instant::now();
        let raster = !frame.rasters.is_empty()
            && self
                .raster_timer
                .as_mut()
                .is_some_and(|timer| timer.collect_and_choose(device, now));
        let composite = !same
            && self
                .composite_timer
                .as_mut()
                .is_some_and(|timer| timer.collect_and_choose(device, now));
        if let Some(timer) = &self.raster_timer {
            self.stats.gpu_raster_ms = timer.last_ms;
        }
        if let Some(timer) = &self.composite_timer {
            self.stats.gpu_composite_ms = timer.last_ms;
        }
        Ok((raster, composite))
    }

    /// The index in `raster_pipelines` of a pipeline that draws a raster of `grouped` and
    /// `kinds` with `plan`: the exact text of those kinds, else any held pipeline of the same
    /// `grouped` whose kinds hold `kinds` (issue 1495: a small text compiles in a fraction of the
    /// time on a phone, and a larger text draws the same pixels). Compiles the exact text when no
    /// pipeline is held for it: the text of `rasterShaders` for those kinds, else the text of all
    /// kinds.
    fn raster_pipeline(
        &mut self,
        device: &wgpu::Device,
        grouped: bool,
        kinds: u32,
        plan: &RasterPlan,
    ) -> Result<usize> {
        let shaders = self.shaders.as_ref().ok_or("no raster shader held")?;
        let all_text = if grouped {
            &shaders.raster_grouped
        } else {
            &shaders.raster
        };
        let all = bubblepop_native_core::SHADER_KINDS_ALL;
        let usable = |text: &str, k: u32, kept: &Option<RasterPlan>| {
            let plan_fits = match kept {
                Some(kept) => kept == plan,
                None => plan.vertex_entry == "vertex" && plan.fragment_entry == "fragment",
            };
            // a text of all kinds is used only when it is the text of the version held
            plan_fits
                && bubblepop_native_core::kinds_cover(k, kinds)
                && (k != all || text == all_text.as_str())
        };
        if let Some(at) = self
            .raster_pipelines
            .iter()
            .rposition(|(g, k, text, kept, _)| *g == grouped && usable(text, *k, kept))
        {
            return Ok(at);
        }
        let key = 2 * kinds + u32::from(grouped);
        let (wgsl, made_kinds) = match self.kind_texts.get(&key) {
            Some(text) if kinds != all => (text.clone(), kinds),
            _ => (all_text.clone(), all),
        };
        let compile_start = std::time::Instant::now();
        let pipeline = make_raster_pipeline(
            device,
            self.pipeline_cache.as_ref(),
            &wgsl,
            &plan.vertex_entry,
            &plan.fragment_entry,
        );
        crate::gpu::pipeline_made_kinds(
            if grouped { "rasterGrouped" } else { "raster" },
            Some(made_kinds),
            wgsl.len(),
            compile_start,
        );
        self.raster_pipelines
            .push((grouped, made_kinds, wgsl, Some(plan.clone()), pipeline));
        if self.raster_pipelines.len() > MAX_RASTER_PIPELINES {
            self.raster_pipelines.remove(0);
        }
        Ok(self.raster_pipelines.len() - 1)
    }

    /// A pipeline of the warm thread (`Gpu::warm_pipelines`): held for the rasters it covers.
    pub fn hold_warmed(&mut self, item: crate::gpu::Warmed) {
        self.kind_texts
            .insert(2 * item.kinds + u32::from(item.grouped), item.text.clone());
        self.raster_pipelines
            .push((item.grouped, item.kinds, item.text, None, item.pipeline));
        if self.raster_pipelines.len() > MAX_RASTER_PIPELINES {
            self.raster_pipelines.remove(0);
        }
    }

    /// `rasterShaderKinds` for the next request: the keys `2 * kinds + grouped` of the raster
    /// texts held (the texts of all kinds once a shader version is held).
    pub fn shader_kinds_have(&self) -> Vec<u32> {
        let all = bubblepop_native_core::SHADER_KINDS_ALL;
        let mut keys: Vec<u32> = self.kind_texts.keys().copied().collect();
        if self.shaders.is_some() {
            keys.extend([2 * all, 2 * all + 1]);
        }
        keys.sort_unstable();
        keys.dedup();
        keys
    }

    fn composite_pipeline(
        &mut self,
        device: &wgpu::Device,
        format: wgpu::TextureFormat,
        plan: &CompositePlan,
    ) -> Result<()> {
        let wgsl = &self
            .shaders
            .as_ref()
            .ok_or("no composite shader held")?
            .composite;
        if self
            .composite_pipelines
            .get(&format)
            .is_some_and(|(text, kept, _)| text == wgsl && kept == plan)
        {
            return Ok(());
        }
        let compile_start = std::time::Instant::now();
        let shader = device.create_shader_module(wgpu::ShaderModuleDescriptor {
            label: Some("layer composite shader"),
            source: wgpu::ShaderSource::Wgsl(wgsl.as_str().into()),
        });
        let over = wgpu::BlendComponent {
            src_factor: wgpu::BlendFactor::One,
            dst_factor: wgpu::BlendFactor::OneMinusSrcAlpha,
            operation: wgpu::BlendOperation::Add,
        };
        let pipeline = device.create_render_pipeline(&wgpu::RenderPipelineDescriptor {
            label: Some("layer composite"),
            layout: Some(&self.composite_pipeline_layout),
            vertex: wgpu::VertexState {
                module: &shader,
                entry_point: Some(&plan.vertex_entry),
                buffers: &[],
                compilation_options: Default::default(),
            },
            fragment: Some(wgpu::FragmentState {
                module: &shader,
                entry_point: Some(&plan.fragment_entry),
                targets: &[Some(wgpu::ColorTargetState {
                    format,
                    blend: Some(wgpu::BlendState {
                        color: over,
                        alpha: over,
                    }),
                    write_mask: wgpu::ColorWrites::ALL,
                })],
                compilation_options: Default::default(),
            }),
            primitive: wgpu::PrimitiveState::default(),
            depth_stencil: None,
            multisample: wgpu::MultisampleState::default(),
            multiview_mask: None,
            cache: self.pipeline_cache.as_ref(),
        });
        crate::gpu::pipeline_made("composite", wgsl.len(), compile_start);
        self.composite_pipelines
            .insert(format, (wgsl.clone(), plan.clone(), pipeline));
        Ok(())
    }

    /// Encodes one render pass for each raster of `frame`, in list order, into a new
    /// texture cleared to `(0,0,0,0)` with no blending, and keeps each texture. With
    /// `timed`, the GPU time from the start of the first pass to the end of the last is
    /// measured. A raster that the cache or the device limits refuse is an error; then no
    /// later raster is encoded (contract 9.4: the host refuses the frame).
    /// A raster texture: render target, sampled, copy source, and copy destination (pixel
    /// rasters, 9.11; a pooled texture may serve either kind).
    fn new_texture(device: &wgpu::Device, width: u32, height: u32) -> (wgpu::Texture, wgpu::TextureView) {
        let texture = device.create_texture(&wgpu::TextureDescriptor {
            label: Some("raster"),
            size: wgpu::Extent3d { width, height, depth_or_array_layers: 1 },
            mip_level_count: 1,
            sample_count: 1,
            dimension: wgpu::TextureDimension::D2,
            format: LAYER_FORMAT,
            usage: wgpu::TextureUsages::RENDER_ATTACHMENT
                | wgpu::TextureUsages::TEXTURE_BINDING
                | wgpu::TextureUsages::COPY_SRC
                | wgpu::TextureUsages::COPY_DST,
            view_formats: &[],
        });
        let view = texture.create_view(&wgpu::TextureViewDescriptor::default());
        (texture, view)
    }

    pub fn encode_rasters(
        &mut self,
        device: &wgpu::Device,
        queue: &wgpu::Queue,
        encoder: &mut wgpu::CommandEncoder,
        plan: Option<&RasterPlan>,
        frame: &CompositeFrame,
        timed: bool,
    ) -> Result<()> {
        let limits = device.limits();
        let count = frame.rasters.len();
        for (index, raster) in frame.rasters.iter().enumerate() {
            // Any error below returns with this id: the raster that the host refuses.
            self.failed_raster = Some(raster.id);
            self.cache.admit(raster.width, raster.height)?;
            // A raster made again under its id: the old texture goes to the pool first, so
            // that a raster of the same size is drawn into it.
            if self.cache.release(raster.id) {
                self.recycle();
            }
            if let Some(bytes) = &raster.pixels {
                // A pixel raster (9.11): a texture of exactly its size (a larger pooled texture
                // would keep old pixels outside the copy), its bytes copied with no pass.
                let (texture, view) = match self.pool.take(raster.width, raster.height, &LAYER_FORMAT) {
                    Some(kept) => {
                        self.stats.pool_reuses += 1;
                        kept
                    }
                    None => {
                        self.stats.textures_created += 1;
                        Self::new_texture(device, raster.width, raster.height)
                    }
                };
                if !bytes.is_empty() {
                    write_pixels(queue, &texture, [0, 0, raster.width, raster.height], bytes);
                }
                let layer = LayerTexture { texture, view, width: raster.width, height: raster.height, group: None };
                self.cache.insert(raster.id, raster.serial, raster.width, raster.height, layer)?;
                self.recycle();
                self.poll_wanted = true;
                self.frame_made.push(raster.id);
                self.failed_raster = None;
                self.stats.rasters_made += 1;
                self.stats.raster_px += u64::from(raster.width) * u64::from(raster.height);
                self.stats.pixel_bytes += bytes.len() as u64;
                continue;
            }
            let plan = plan.ok_or("a scene raster with no svg-layer plan")?;
            let tile_binding = plan.binding.checked_add(1).ok_or("tile binding overflow")?;
            // A kept texture of the raster's size class (`SIZE_CLASS_PX`) may be larger than the
            // raster: the raster pass draws only its `width x height` corner, and the rest stays
            // transparent (the pass clears the whole texture), so the composite quad over the
            // whole texture gives the same pixels. A new texture has the raster's exact size.
            let (class_w, class_h, (texture, view)) = match self.pool.take_fit(
                raster.width,
                raster.height,
                self.size_class,
                &LAYER_FORMAT,
            ) {
                Some(kept) => {
                    self.stats.pool_reuses += 1;
                    kept
                }
                None => {
                    let (class_w, class_h) = (raster.width, raster.height);
                    self.stats.textures_created += 1;
                    (class_w, class_h, Self::new_texture(device, class_w, class_h))
                }
            };
            let data_bytes = u64::try_from(raster.data.len())? * 4;
            let tile_bytes = u64::try_from(raster.tiles.len())? * 4;
            for bytes in [data_bytes, tile_bytes] {
                if bytes == 0
                    || bytes > limits.max_buffer_size
                    || bytes > limits.max_storage_buffer_binding_size
                {
                    return Err("raster section outside the device limits".into());
                }
            }
            let at = self.raster_pipeline(device, raster.grouped, raster.kinds, plan)?;
            let storage = |bytes: u64| {
                device.create_buffer(&wgpu::BufferDescriptor {
                    label: Some("raster scene"),
                    size: bytes,
                    usage: wgpu::BufferUsages::STORAGE | wgpu::BufferUsages::COPY_DST,
                    mapped_at_creation: false,
                })
            };
            let data = storage(data_bytes);
            let tiles = storage(tile_bytes);
            queue.write_buffer(&data, 0, bytemuck::cast_slice(&raster.data));
            queue.write_buffer(&tiles, 0, bytemuck::cast_slice(&raster.tiles));
            let pipeline = &self.raster_pipelines[at].4;
            let group = device.create_bind_group(&wgpu::BindGroupDescriptor {
                label: Some("raster scene"),
                layout: &pipeline.get_bind_group_layout(plan.layout_index),
                entries: &[
                    wgpu::BindGroupEntry {
                        binding: plan.binding,
                        resource: wgpu::BindingResource::Buffer(wgpu::BufferBinding {
                            buffer: &data,
                            offset: 0,
                            size: NonZeroU64::new(data_bytes),
                        }),
                    },
                    wgpu::BindGroupEntry {
                        binding: tile_binding,
                        resource: wgpu::BindingResource::Buffer(wgpu::BufferBinding {
                            buffer: &tiles,
                            offset: 0,
                            size: NonZeroU64::new(tile_bytes),
                        }),
                    },
                ],
            });
            let timestamp_writes = self
                .raster_timer
                .as_ref()
                .filter(|_| timed)
                .and_then(|timer| timer.span_writes(index == 0, index + 1 == count));
            {
                let mut pass = encoder.begin_render_pass(&wgpu::RenderPassDescriptor {
                    label: Some("layer raster"),
                    color_attachments: &[Some(wgpu::RenderPassColorAttachment {
                        view: &view,
                        depth_slice: None,
                        resolve_target: None,
                        ops: wgpu::Operations {
                            load: wgpu::LoadOp::Clear(wgpu::Color::TRANSPARENT),
                            store: wgpu::StoreOp::Store,
                        },
                    })],
                    timestamp_writes,
                    ..Default::default()
                });
                pass.set_pipeline(pipeline);
                pass.set_bind_group(plan.group_index, &group, &[]);
                if (class_w, class_h) != (raster.width, raster.height) {
                    pass.set_viewport(
                        0.0,
                        0.0,
                        raster.width as f32,
                        raster.height as f32,
                        0.0,
                        1.0,
                    );
                    pass.set_scissor_rect(0, 0, raster.width, raster.height);
                }
                pass.draw(0..plan.vertex_count, 0..plan.instance_count);
            }
            let layer = LayerTexture {
                texture,
                view,
                width: class_w,
                height: class_h,
                group: None,
            };
            self.cache
                .insert(raster.id, raster.serial, class_w, class_h, layer)?;
            // Evicted textures go to the pool, for the next raster of this frame.
            self.recycle();
            self.poll_wanted = true;
            self.frame_made.push(raster.id);
            self.failed_raster = None;
            self.stats.rasters_made += 1;
            self.stats.raster_px += u64::from(raster.width) * u64::from(raster.height);
        }
        self.end_hold();
        // New pixels of held pixel rasters (9.11), after this frame's rasters.
        for update in &frame.pixel_updates {
            self.failed_raster = Some(update.id);
            let Some(layer) = self.cache.get(update.id) else {
                return Err(format!("pixel update of raster {} that is not held", update.id).into());
            };
            let inside = update.x.checked_add(update.width).is_some_and(|x1| x1 <= layer.width)
                && update.y.checked_add(update.height).is_some_and(|y1| y1 <= layer.height);
            if !inside {
                return Err(format!("pixel update of raster {} outside its texture", update.id).into());
            }
            write_pixels(queue, &layer.texture, [update.x, update.y, update.width, update.height], &update.bytes);
            self.stats.pixel_updates += 1;
            self.stats.pixel_bytes += update.bytes.len() as u64;
            self.frame_touched.push(update.id);
            self.failed_raster = None;
        }
        // Canvas ops drawn into held pixel rasters (9.12), after their pixel updates.
        self.canvas.set_shader(frame.canvas_shader_version, frame.canvas_wgsl.as_deref());
        self.canvas.take_images(device, queue, LAYER_FORMAT, &frame.canvas_images)?;
        for draw in &frame.canvas_draws {
            self.failed_raster = Some(draw.id);
            let Some(layer) = self.cache.get(draw.id) else {
                return Err(format!("canvas draws of raster {} that is not held", draw.id).into());
            };
            let (view, size) = (layer.view.clone(), [layer.width, layer.height]);
            self.canvas.encode(device, queue, encoder, &view, LAYER_FORMAT, size, draw)?;
            self.frame_touched.push(draw.id);
            self.stats.canvas_ops += draw.count() as u64;
            self.failed_raster = None;
        }
        if timed
            && count > 0
            && let Some(timer) = &self.raster_timer
        {
            timer.encode_resolve(encoder);
            self.raster_resolved = true;
        }
        self.stats.texture_bytes = self.cache.bytes();
        Ok(())
    }

    /// Encodes the composite pass of `frame` into `target` (of `format`): clear to
    /// `frame.clear`, then for each op one draw of 6 vertices with its texture, its 64
    /// bytes (binding 2), the size `(width, height, textureWidth, textureHeight)`
    /// (binding 3) and its scissor. An op whose raster the cache does not hold is an error
    /// and nothing is encoded.
    #[allow(clippy::too_many_arguments)]
    /// Draws each page GPU canvas of the frame (`pageGpuCanvases`, issue 1311) into its held
    /// pixel raster, after `encode_rasters` and before `encode_composite`. A raster whose page
    /// has no texture for the node keeps its pixels.
    pub fn encode_page_gpu(
        &mut self,
        device: &wgpu::Device,
        encoder: &mut wgpu::CommandEncoder,
        page_gpu: &mut crate::page_gpu::PageGpu,
        owner: &bubblepop_native_core::SessionId,
        frame: &CompositeFrame,
    ) -> Result<()> {
        let Some(wgsl) = frame.page_gpu_wgsl.as_deref() else {
            return Ok(());
        };
        for c in &frame.page_gpu_canvases {
            self.failed_raster = Some(c.id);
            let Some(layer) = self.cache.get(c.id) else {
                return Err(format!("page GPU canvas of raster {} that is not held", c.id).into());
            };
            let view = layer.view.clone();
            page_gpu.blit(device, encoder, owner, c.page, c.node, &view, LAYER_FORMAT, wgsl);
            self.frame_touched.push(c.id);
            self.failed_raster = None;
        }
        Ok(())
    }

    pub fn encode_composite(
        &mut self,
        device: &wgpu::Device,
        queue: &wgpu::Queue,
        encoder: &mut wgpu::CommandEncoder,
        target: &wgpu::TextureView,
        format: wgpu::TextureFormat,
        plan: &CompositePlan,
        frame: &CompositeFrame,
        timed: bool,
    ) -> Result<()> {
        self.end_hold();
        self.composite_pipeline(device, format, plan)?;
        let slot = self.slot;
        // Two slots for each op: the op words, then the size.
        let mut bytes = vec![0u8; (frame.ops.len().max(1) * 2) * slot as usize];
        for (index, op) in frame.ops.iter().enumerate() {
            let texture = self.cache.get(op.raster).ok_or_else(|| {
                FrameRefusal(format!("op {index}: raster {} not held", op.raster))
            })?;
            let at = index * 2 * slot as usize;
            bytes[at..at + 64].copy_from_slice(bytemuck::cast_slice(&op.words));
            let size = [
                frame.width as f32,
                frame.height as f32,
                texture.width as f32,
                texture.height as f32,
            ];
            bytes[at + slot as usize..at + slot as usize + 16]
                .copy_from_slice(bytemuck::cast_slice(&size));
        }
        let length = bytes.len() as u64;
        if self
            .uniforms
            .as_ref()
            .is_none_or(|(_, capacity, _)| *capacity < length)
        {
            let capacity = length.saturating_add(length / 2).next_multiple_of(slot * 2);
            let generation = self
                .uniforms
                .as_ref()
                .map_or(1, |(_, _, generation)| generation + 1);
            self.uniforms = Some((
                device.create_buffer(&wgpu::BufferDescriptor {
                    label: Some("composite uniforms"),
                    size: capacity,
                    usage: wgpu::BufferUsages::UNIFORM | wgpu::BufferUsages::COPY_DST,
                    mapped_at_creation: false,
                }),
                capacity,
                generation,
            ));
        }
        let (buffer, _, generation) = self.uniforms.as_ref().expect("uniform buffer kept");
        let generation = *generation;
        queue.write_buffer(buffer, 0, &bytes);
        for op in &frame.ops {
            let layer = self.cache.get_mut(op.raster).expect("raster checked above");
            if layer
                .group
                .as_ref()
                .is_none_or(|(made, _)| *made != generation)
            {
                let group = device.create_bind_group(&wgpu::BindGroupDescriptor {
                    label: Some("composite raster"),
                    layout: &self.composite_layout,
                    entries: &[
                        wgpu::BindGroupEntry {
                            binding: 0,
                            resource: wgpu::BindingResource::TextureView(&layer.view),
                        },
                        wgpu::BindGroupEntry {
                            binding: 1,
                            resource: wgpu::BindingResource::Sampler(&self.sampler),
                        },
                        wgpu::BindGroupEntry {
                            binding: 2,
                            resource: wgpu::BindingResource::Buffer(wgpu::BufferBinding {
                                buffer,
                                offset: 0,
                                size: NonZeroU64::new(OP_UNIFORM_BYTES),
                            }),
                        },
                        wgpu::BindGroupEntry {
                            binding: 3,
                            resource: wgpu::BindingResource::Buffer(wgpu::BufferBinding {
                                buffer,
                                offset: 0,
                                size: NonZeroU64::new(SIZE_UNIFORM_BYTES),
                            }),
                        },
                    ],
                });
                layer.group = Some((generation, group));
            }
        }
        let pipeline = &self.composite_pipelines[&format].2;
        let timestamp_writes = self
            .composite_timer
            .as_ref()
            .filter(|_| timed)
            .map(PassTimer::timestamp_writes);
        let [r, g, b, a] = frame.clear;
        {
            let mut pass = encoder.begin_render_pass(&wgpu::RenderPassDescriptor {
                label: Some("layer composite"),
                color_attachments: &[Some(wgpu::RenderPassColorAttachment {
                    view: target,
                    depth_slice: None,
                    resolve_target: None,
                    ops: wgpu::Operations {
                        load: wgpu::LoadOp::Clear(wgpu::Color { r, g, b, a }),
                        store: wgpu::StoreOp::Store,
                    },
                })],
                timestamp_writes,
                ..Default::default()
            });
            pass.set_pipeline(pipeline);
            for (index, op) in frame.ops.iter().enumerate() {
                let [x0, y0, x1, y1] = op.scissor.unwrap_or([0, 0, frame.width, frame.height]);
                if x1 == x0 || y1 == y0 {
                    continue; // an empty scissor draws nothing; wgpu refuses a 0 size
                }
                pass.set_scissor_rect(x0, y0, x1 - x0, y1 - y0);
                let group = &self.cache.entries[&op.raster]
                    .value
                    .group
                    .as_ref()
                    .expect("bind group made")
                    .1;
                let at = u32::try_from(index as u64 * 2 * slot)?;
                pass.set_bind_group(0, group, &[at, at + u32::try_from(slot)?]);
                pass.draw(0..6, 0..1);
            }
        }
        if timed && let Some(timer) = &self.composite_timer {
            timer.encode_resolve(encoder);
            self.composite_resolved = true;
        }
        let ops = u64::try_from(frame.ops.len())?;
        self.stats.composite_frames += 1;
        self.stats.composite_ops += ops;
        self.stats.composite_ops_max = self.stats.composite_ops_max.max(ops);
        Ok(())
    }

    /// Asks for the GPU time readbacks of this frame. Call after the submit.
    pub fn after_submit(&mut self) {
        if self.raster_resolved
            && let Some(timer) = &self.raster_timer
        {
            timer.request_readback();
        }
        if self.composite_resolved
            && let Some(timer) = &self.composite_timer
        {
            timer.request_readback();
        }
        self.raster_resolved = false;
        self.composite_resolved = false;
    }
}

// ---------------------------------------------------------------------------
// A hand-made frame in the wire form of contract 9.2 (tests of this crate and of the
// iOS view host's decode).
// ---------------------------------------------------------------------------

/// Builds a packet in the framing of contract 9.2: total, JSON length, section count,
/// section lengths, the JSON head, then the sections, each padded to 4 bytes.
#[cfg(test)]
pub fn packet(head: &Value, sections: &[Vec<u8>]) -> Vec<u8> {
    let json = serde_json::to_vec(head).unwrap();
    let mut out = Vec::new();
    let padded = |n: usize| n + (4 - n % 4) % 4;
    let total = 12
        + 4 * sections.len()
        + json.len()
        + sections.iter().map(|s| padded(s.len())).sum::<usize>();
    for word in [total, json.len(), sections.len()] {
        out.extend_from_slice(&(word as u32).to_le_bytes());
    }
    for section in sections {
        out.extend_from_slice(&(section.len() as u32).to_le_bytes());
    }
    out.extend_from_slice(&json);
    // Each section's own length is padded (not its end offset): the JSON head before the
    // sections need not be a multiple of 4 bytes, and the readers advance by padded lengths.
    for section in sections {
        out.extend_from_slice(section);
        out.resize(out.len() + padded(section.len()) - section.len(), 0);
    }
    assert_eq!(out.len(), total);
    out
}

/// The 16 words of one op (contract 9.6) as bytes.
#[cfg(test)]
pub fn op_record(
    raster: u32,
    affine: [f32; 6],
    opacity: f32,
    scissor: Option<[u32; 4]>,
    slice: u32,
) -> Vec<u8> {
    let mut words = vec![1, raster];
    words.extend(affine.iter().map(|x| x.to_bits()));
    words.push(opacity.to_bits());
    match scissor {
        Some(rect) => {
            words.push(1);
            words.extend(rect);
        }
        None => words.extend([0, 0, 0, 0, 0]),
    }
    words.extend([slice, 0]);
    assert_eq!(words.len(), OP_WORDS);
    words.iter().flat_map(|w| w.to_le_bytes()).collect()
}

#[cfg(test)]
mod cache_tests {
    use super::*;

    #[test]
    fn the_cache_hands_released_evicted_and_replaced_values_to_the_freed_list() {
        let mut cache = TextureCache::new(1000, 400, 50);
        cache.insert(1, 0, 10, 10, "a").unwrap();
        cache.begin_frame();
        cache.insert(1, 0, 5, 4, "b").unwrap(); // replaces "a"
        cache.insert(2, 0, 10, 10, "c").unwrap();
        cache.begin_frame();
        cache.insert(3, 0, 10, 10, "d").unwrap();
        cache.begin_frame();
        // 80 + 400 + 400 held; 400 more needs 280 freed: the oldest, id 1 ("b", 80) and
        // id 2 ("c", 400), are evicted.
        assert_eq!(cache.insert(4, 0, 10, 10, "e"), Ok(vec![1, 2]));
        assert!(cache.release(3));
        let freed: Vec<(u32, u32, &str)> = cache
            .take_freed()
            .into_iter()
            .map(|f| (f.width, f.height, f.value))
            .collect();
        assert_eq!(
            freed,
            vec![(10, 10, "a"), (5, 4, "b"), (10, 10, "c"), (10, 10, "d")]
        );
        assert!(cache.take_freed().is_empty(), "taken once");
        cache.release(4);
        cache.clear();
        assert!(
            cache.take_freed().is_empty(),
            "clear drops the freed list too"
        );
    }

    #[test]
    fn pool_reuses_a_texture_of_the_same_size_and_format_only() {
        let mut pool: TexturePool<&str, u8> = TexturePool::new(10_000);
        pool.put(10, 10, 1, "a");
        pool.put(10, 10, 1, "b");
        pool.put(10, 10, 2, "other format");
        pool.put(10, 11, 1, "other size");
        assert_eq!(pool.bytes(), 400 + 400 + 400 + 440);
        assert_eq!(pool.take(10, 10, &1), Some("b"), "the most recent first");
        assert_eq!(pool.take(10, 10, &1), Some("a"));
        assert_eq!(pool.take(10, 10, &1), None);
        assert_eq!(pool.take(10, 10, &2), Some("other format"));
        assert_eq!(pool.bytes(), 440);
        assert_eq!(pool.dropped(), 0);
    }

    #[test]
    fn pool_bound_drops_the_oldest() {
        let mut pool: TexturePool<u32, u8> = TexturePool::new(1000);
        for id in 1..=3 {
            pool.put(10, 10, 0, id); // 400 each
        }
        assert_eq!(pool.len(), 2, "the third put passes 1000 bytes");
        assert_eq!(pool.bytes(), 800);
        assert_eq!(pool.take(10, 10, &0), Some(3));
        assert_eq!(pool.take(10, 10, &0), Some(2));
        assert_eq!(pool.take(10, 10, &0), None, "id 1 was dropped");
        pool.put(20, 20, 0, 9); // 1600 bytes, above the bound alone
        assert_eq!(pool.len(), 0);
        assert_eq!(pool.dropped(), 2);
        for id in 1..=2 {
            pool.put(10, 10, 0, id);
        }
        assert_eq!(pool.trim(500), 1, "trim to the room left by the page cap");
        assert_eq!(pool.take(10, 10, &0), Some(2));
    }

    #[test]
    fn take_fit_gives_the_smallest_texture_of_the_size_class() {
        let mut pool: TexturePool<&str, u8> = TexturePool::new(u64::MAX);
        pool.put(1300, 2400, 0, "large");
        pool.put(1210, 2340, 0, "small");
        pool.put(1210, 2340, 1, "other format");
        pool.put(1206, 2333, 0, "too small");
        pool.put(1462, 2340, 0, "256 wider");
        assert_eq!(
            pool.take_fit(1206, 2334, 256, &0),
            Some((1210, 2340, "small"))
        );
        assert_eq!(
            pool.take_fit(1206, 2334, 256, &0),
            Some((1300, 2400, "large"))
        );
        assert_eq!(
            pool.take_fit(1206, 2334, 256, &0),
            None,
            "256 px wider is outside the class"
        );
        assert_eq!(
            pool.take_fit(1206, 2334, 1, &1),
            None,
            "class 1: exact sizes only"
        );
        assert_eq!(
            pool.take_fit(1210, 2340, 1, &1),
            Some((1210, 2340, "other format"))
        );
        assert_eq!(pool.len(), 2);
    }

    #[test]
    fn a_hold_keeps_the_textures_of_a_frame_above_the_bound() {
        let mut pool: TexturePool<u32, u8> = TexturePool::new(0);
        pool.put(10, 10, 0, 1);
        assert_eq!(pool.len(), 0, "bound 0 and no hold: dropped at once");
        pool.hold(true, 0);
        pool.put(10, 10, 0, 2);
        pool.put(10, 10, 0, 3);
        assert_eq!(
            pool.take(10, 10, &0),
            Some(3),
            "a new raster of the frame takes it"
        );
        assert_eq!(
            pool.hold(false, u64::MAX),
            1,
            "the end of the hold trims to the bound"
        );
        assert_eq!((pool.len(), pool.bytes()), (0, 0));
        let mut pool: TexturePool<u32, u8> = TexturePool::new(1000);
        pool.hold(true, 0);
        for id in 0..3 {
            pool.put(10, 10, 0, id);
        }
        assert_eq!(
            pool.hold(false, 500),
            2,
            "and to the room under the page cap"
        );
        assert_eq!(pool.bytes(), 400);
    }

    #[test]
    fn pool_release_drops_everything() {
        let mut pool: TexturePool<u32, u8> = TexturePool::new(10_000);
        pool.put(10, 10, 0, 1);
        pool.put(5, 5, 0, 2);
        assert_eq!(pool.clear(), 2);
        assert_eq!(pool.bytes(), 0);
        assert_eq!(pool.take(10, 10, &0), None);
        assert_eq!(pool.dropped(), 2);
    }

    #[test]
    fn the_pool_is_off_by_default_and_its_bound_is_under_the_page_cap() {
        assert_eq!(POOL_BUDGET_BYTES, 0);
        const { assert!(POOL_BUDGET_MAX_BYTES < PAGE_BUDGET_BYTES) };
    }

    #[test]
    fn a_lower_bound_drops_the_oldest_at_once() {
        let mut pool: TexturePool<u32, u8> = TexturePool::new(10_000);
        pool.put(10, 10, 0, 1);
        pool.put(10, 10, 0, 2);
        assert_eq!(pool.set_budget(400), 1);
        assert_eq!((pool.bytes(), pool.budget()), (400, 400));
        assert_eq!(pool.take(10, 10, &0), Some(2));
        assert_eq!(pool.set_budget(0), 0);
        pool.put(10, 10, 0, 3);
        assert_eq!((pool.len(), pool.bytes()), (0, 0));
    }

    #[test]
    fn admit_checks_size_dimension_and_caps() {
        let cache: TextureCache<()> = TextureCache::new(1000, 400, 50);
        assert_eq!(cache.admit(0, 4), Err(Refusal::Empty));
        assert_eq!(cache.admit(51, 1), Err(Refusal::Dimension));
        assert_eq!(cache.admit(10, 10), Ok(400));
        assert_eq!(cache.admit(10, 11), Err(Refusal::LayerBudget));
        let small: TextureCache<()> = TextureCache::new(100, 400, 50);
        assert_eq!(small.admit(10, 10), Err(Refusal::PageBudget));
    }

    #[test]
    fn default_caps_are_the_proposed_budget() {
        let cache: TextureCache<()> =
            TextureCache::new(PAGE_BUDGET_BYTES, LAYER_BUDGET_BYTES, 16384);
        assert_eq!(cache.admit(2048, 2048), Ok(16 << 20));
        assert_eq!(cache.admit(2048, 2049), Err(Refusal::LayerBudget));
        assert_eq!(
            cache.admit(1206, 2334),
            Ok(1206 * 2334 * 4),
            "the phone screen at scale 3"
        );
    }

    #[test]
    fn caps_are_equal_to_the_engine_caps() {
        // The engine admits a frame with `WebLayers.layerCap` and `WebLayers.pageCap`. A
        // host cap below the engine's refuses a frame that the engine admitted.
        let lean = include_str!("../../WebLayers.lean");
        assert!(
            lean.contains("def layerCap : Nat := 16 * 1024 * 1024"),
            "WebLayers.layerCap changed"
        );
        assert!(
            lean.contains("def pageCap : Nat := 256 * 1024 * 1024"),
            "WebLayers.pageCap changed"
        );
        assert_eq!(LAYER_BUDGET_BYTES, 16 * 1024 * 1024);
        assert_eq!(PAGE_BUDGET_BYTES, 256 * 1024 * 1024);
    }

    #[test]
    fn insert_counts_bytes_and_replaces_an_id() {
        let mut cache = TextureCache::new(1000, 400, 50);
        assert_eq!(cache.insert(1, 7, 10, 10, "a"), Ok(vec![]));
        assert_eq!(cache.insert(2, 7, 5, 5, "b"), Ok(vec![]));
        assert_eq!(cache.bytes(), 500);
        assert_eq!(cache.insert(1, 8, 5, 5, "c"), Ok(vec![]));
        assert_eq!(cache.bytes(), 200);
        assert_eq!(cache.len(), 2);
        assert_eq!(cache.get(1), Some(&"c"));
        assert_eq!(cache.serial(1), Some(8));
    }

    #[test]
    fn eviction_takes_the_least_recently_used_and_spares_this_frame() {
        let mut cache = TextureCache::new(1000, 400, 50);
        cache.insert(1, 0, 10, 10, 1).unwrap(); // 400
        cache.begin_frame();
        cache.insert(2, 0, 10, 10, 2).unwrap(); // 800
        cache.begin_frame();
        assert!(cache.touch(1)); // id 1 used now; id 2 is older
        cache.begin_frame();
        assert_eq!(cache.insert(3, 0, 10, 10, 3), Ok(vec![2]));
        assert_eq!(cache.bytes(), 800);
        assert_eq!(cache.evictions(), 1);
        assert_eq!(
            cache.insert(4, 0, 10, 10, 4),
            Ok(vec![1]),
            "id 3 is of this frame, id 1 is not"
        );
        assert_eq!(
            cache.insert(5, 0, 10, 10, 5),
            Err(Refusal::PageBudget),
            "both held are of this frame"
        );
        assert_eq!(cache.bytes(), 800, "a refused insert evicts nothing");
        assert!(cache.contains(3) && cache.contains(4));
        assert!(!cache.touch(9));
    }

    #[test]
    fn eviction_frees_only_what_it_needs() {
        let mut cache = TextureCache::new(1000, 400, 50);
        for id in 1..=4 {
            cache.insert(id, 0, 5, 10, id).unwrap(); // 200 each
            cache.begin_frame();
        }
        assert_eq!(cache.insert(9, 0, 10, 10, 9), Ok(vec![1]));
        assert_eq!(cache.len(), 4);
    }

    #[test]
    fn release_have_and_clear() {
        let mut cache = TextureCache::new(10_000, 400, 50);
        for id in [9, 3, 12] {
            cache.insert(id, 1, 2, 2, ()).unwrap();
        }
        assert_eq!(cache.have(), vec![3, 9, 12]);
        assert!(cache.release(9));
        assert!(!cache.release(9));
        assert_eq!(cache.have(), vec![3, 12]);
        assert_eq!(cache.bytes(), 32);
        cache.clear();
        assert!(cache.have().is_empty());
        assert_eq!(cache.bytes(), 0);
    }

    /// The contract's composite shader passes naga's front end and validator, and uses
    /// the four bindings of group 0.
    #[test]
    fn contract_composite_shader_validates() {
        let text = CONTRACT_COMPOSITE_WGSL;
        let module = naga::front::wgsl::parse_str(text)
            .unwrap_or_else(|error| panic!("{}", error.emit_to_string(text)));
        naga::valid::Validator::new(
            naga::valid::ValidationFlags::all(),
            naga::valid::Capabilities::default(),
        )
        .validate(&module)
        .unwrap_or_else(|error| panic!("{}", error.emit_to_string(text)));
        let bindings: Vec<u32> = module
            .global_variables
            .iter()
            .filter_map(|(_, g)| g.binding.as_ref().map(|b| b.binding))
            .collect();
        assert_eq!(bindings, vec![0, 1, 2, 3]);
    }
}

#[cfg(test)]
mod decode_tests {
    use super::*;
    use serde_json::json;

    fn floats(values: &[f32]) -> Vec<u8> {
        values.iter().flat_map(|x| x.to_le_bytes()).collect()
    }

    fn words_bytes(values: &[u32]) -> Vec<u8> {
        values.iter().flat_map(|x| x.to_le_bytes()).collect()
    }

    /// Splits a packet as `decode_packet` of the iOS view host does (contract 9.2).
    pub fn split(packet: &[u8]) -> (Value, Vec<&[u8]>) {
        let word = |at: usize| u32::from_le_bytes(packet[at..at + 4].try_into().unwrap()) as usize;
        assert_eq!(word(0), packet.len());
        let (json_len, count) = (word(4), word(8));
        let mut cursor = 12 + 4 * count;
        let head = serde_json::from_slice(&packet[cursor..cursor + json_len]).unwrap();
        cursor += json_len;
        let mut sections = Vec::new();
        for index in 0..count {
            let len = word(12 + 4 * index);
            sections.push(&packet[cursor..cursor + len]);
            cursor += len + (4 - len % 4) % 4;
        }
        assert_eq!(cursor, packet.len());
        (head, sections)
    }

    /// The hand-made frame of the tests: a 390 x 844 target, two rasters (7 plain, 8
    /// grouped), a release of 3, and three ops: raster 7 translated, raster 8 rotated 90
    /// degrees at half opacity with a scissor, raster 5 (held from an earlier frame).
    pub fn sample() -> (Value, Vec<Vec<u8>>) {
        let head = json!({
            "compositeAbi": "lean-composite-v1",
            "width": 390, "height": 844,
            "clear": [1, 1, 1, 1],
            "rasters": [
                {"id": 7, "serial": 41, "width": 64, "height": 32, "dataSection": 0, "tilesSection": 1, "grouped": false},
                {"id": 8, "serial": 41, "width": 16, "height": 16, "dataSection": 2, "tilesSection": 3, "grouped": true}
            ],
            "release": [3],
            "compositeSection": 4,
            "compositeOps": 3,
            "compositeSame": false,
            "shaderVersion": 1,
            "rasterWgsl": "// raster",
            "rasterGroupedWgsl": "// grouped",
            "compositeWgsl": CONTRACT_COMPOSITE_WGSL,
            "nativeAnimation": true,
            "compositorNextMs": 16
        });
        let mut ops = op_record(7, [1.0, 0.0, 0.0, 1.0, 10.0, 20.0], 1.0, None, 0);
        ops.extend(op_record(
            8,
            [0.0, 1.0, -1.0, 0.0, 200.0, 300.0],
            0.5,
            Some([100, 200, 390, 844]),
            1,
        ));
        ops.extend(op_record(5, [2.0, 0.0, 0.0, 2.0, 0.0, 0.0], 1.0, None, 2));
        let sections = vec![
            floats(&[1.0, 2.0, 3.0]),
            words_bytes(&[4, 5]),
            floats(&[0.5]),
            words_bytes(&[6]),
            ops,
        ];
        (head, sections)
    }

    /// Contract 9.11: a pixel raster carries its bytes, an update names a held raster, and the
    /// byte counts must match the sizes.
    #[test]
    fn decodes_pixel_rasters_and_updates() {
        let (mut head, mut sections) = sample();
        head["rasters"] = json!([{"id": 11, "serial": 0, "width": 2, "height": 3, "bytesSection": 5}]);
        head["pixelUpdates"] = json!([{"id": 5, "x": 1, "y": 0, "width": 1, "height": 2, "bytesSection": 6}]);
        sections.push(vec![7; 24]);
        sections.push(vec![9; 8]);
        let decode = |head: &Value, sections: &Vec<Vec<u8>>| {
            let bytes = packet(head, sections);
            let (head, sections) = split(&bytes);
            CompositeFrame::decode(&head, &sections)
        };
        let frame = decode(&head, &sections).unwrap();
        assert_eq!(frame.rasters[0].pixels.as_deref(), Some(&[7u8; 24][..]));
        assert!(frame.rasters[0].data.is_empty());
        assert_eq!(
            frame.pixel_updates,
            vec![PixelUpdate { id: 5, x: 1, y: 0, width: 1, height: 2, bytes: vec![9; 8] }]
        );
        let mut short = sections.clone();
        short[5].truncate(20);
        assert!(decode(&head, &short).unwrap_err().0.contains("bytes for 2x3"));
        let mut wrong = head.clone();
        wrong["pixelUpdates"][0]["height"] = json!(3);
        assert!(decode(&wrong, &sections).unwrap_err().0.contains("bytes for 1x3"));
        let mut same = head.clone();
        same["rasters"] = json!([]);
        same["compositeSame"] = json!(true);
        assert!(decode(&same, &sections).unwrap_err().0.contains("compositeSame with pixelUpdates"));
    }

    #[test]
    fn decodes_the_hand_made_frame() {
        let (head, sections) = sample();
        let bytes = packet(&head, &sections);
        let (head, sections) = split(&bytes);
        assert!(is_composite(&head));
        assert_eq!(fallback_reasons(&head), None);
        let frame = CompositeFrame::decode(&head, &sections).unwrap();
        assert_eq!(
            (frame.width, frame.height, frame.clear),
            (390, 844, [1.0; 4])
        );
        assert_eq!(frame.release, vec![3]);
        assert!(!frame.same);
        assert_eq!(frame.shader_version, 1);
        let shaders = frame.shaders.as_ref().unwrap();
        assert_eq!(
            (shaders.raster.as_str(), shaders.raster_grouped.as_str()),
            ("// raster", "// grouped")
        );
        assert_eq!(frame.rasters.len(), 2);
        let first = &frame.rasters[0];
        assert_eq!(
            (
                first.id,
                first.serial,
                first.width,
                first.height,
                first.grouped
            ),
            (7, 41, 64, 32, false)
        );
        assert_eq!(
            (first.data.as_slice(), first.tiles.as_slice()),
            (&[1.0f32, 2.0, 3.0][..], &[4u32, 5][..])
        );
        assert!(frame.rasters[1].grouped);
        assert_eq!(frame.ops.len(), 3);
        let op = frame.ops[1];
        assert_eq!(op.raster, 8);
        assert_eq!(op.affine, [0.0, 1.0, -1.0, 0.0, 200.0, 300.0]);
        assert_eq!(op.opacity, 0.5);
        assert_eq!(op.scissor, Some([100, 200, 390, 844]));
        assert_eq!(op.slice, 1);
        assert_eq!(op.words[0], 1);
        assert_eq!(
            op.words[8],
            0.5f32.to_bits(),
            "opacity is word 8, bitcast in the shader"
        );
        assert_eq!(frame.ops[0].scissor, None);
    }

    #[test]
    fn a_frame_without_shader_texts_and_composite_same() {
        let (mut head, mut sections) = sample();
        for field in ["rasterWgsl", "rasterGroupedWgsl", "compositeWgsl"] {
            head.as_object_mut().unwrap().remove(field);
        }
        head["rasters"] = json!([]);
        head["compositeSame"] = json!(true);
        sections.truncate(5);
        let bytes = packet(&head, &sections);
        let (head, sections) = split(&bytes);
        let frame = CompositeFrame::decode(&head, &sections).unwrap();
        assert!(frame.same && frame.shaders.is_none() && frame.rasters.is_empty());
    }

    #[test]
    fn a_fallback_reply_is_not_composite() {
        let head = json!({"abi": "lean-svg-v1", "compositeFallback": ["opacity-layer", "marks"]});
        assert!(!is_composite(&head));
        assert_eq!(
            fallback_reasons(&head),
            Some(vec!["opacity-layer".to_owned(), "marks".to_owned()])
        );
        assert!(CompositeFrame::decode(&head, &[]).is_err());
        assert!(!is_composite(&json!({"compositeAbi": "lean-composite-v2"})));
    }

    fn refused(edit: impl FnOnce(&mut Value, &mut Vec<Vec<u8>>)) -> String {
        let (mut head, mut sections) = sample();
        edit(&mut head, &mut sections);
        let bytes = packet(&head, &sections);
        let (head, sections) = split(&bytes);
        CompositeFrame::decode(&head, &sections).unwrap_err().0
    }

    #[test]
    fn refusals() {
        type FrameEdit = Box<dyn FnOnce(&mut Value, &mut Vec<Vec<u8>>)>;
        let cases: Vec<(&str, FrameEdit)> = vec![
            ("unknown kind", Box::new(|_, s| s[4][0] = 2)),
            ("bytes for", Box::new(|h, _| h["compositeOps"] = json!(4))),
            ("bytes for", Box::new(|_, s| s[4].truncate(60))),
            (
                "opacity",
                Box::new(|_, s| s[4][32..36].copy_from_slice(&0.0f32.to_le_bytes())),
            ),
            (
                "opacity",
                Box::new(|_, s| s[4][32..36].copy_from_slice(&1.5f32.to_le_bytes())),
            ),
            (
                "not finite",
                Box::new(|_, s| s[4][8..12].copy_from_slice(&f32::NAN.to_le_bytes())),
            ),
            ("clip kind", Box::new(|_, s| s[4][36] = 2)),
            ("scissor words", Box::new(|_, s| s[4][40] = 1)),
            (
                "outside",
                Box::new(|_, s| s[4][64 + 48..64 + 52].copy_from_slice(&845u32.to_le_bytes())),
            ),
            (
                "outside",
                Box::new(|_, s| s[4][64 + 40..64 + 44].copy_from_slice(&391u32.to_le_bytes())),
            ),
            (
                "not a section",
                Box::new(|h, _| h["rasters"][0]["dataSection"] = json!(9)),
            ),
            ("word aligned", Box::new(|_, s| s[0].push(0))),
            (
                "outside 1 to",
                Box::new(|h, _| h["rasters"][0]["id"] = json!(0)),
            ),
            (
                "outside 1 to",
                Box::new(|h, _| h["rasters"][0]["id"] = json!(2147483648u64)),
            ),
            (
                "grouped",
                Box::new(|h, _| h["rasters"][1]["grouped"] = json!(1)),
            ),
            (
                "compositeSame with rasters",
                Box::new(|h, _| h["compositeSame"] = json!(true)),
            ),
            (
                "some of the three",
                Box::new(|h, _| {
                    h.as_object_mut().unwrap().remove("compositeWgsl");
                }),
            ),
            ("clear", Box::new(|h, _| h["clear"] = json!([1, 1, 1]))),
            ("target size", Box::new(|h, _| h["width"] = json!(0))),
        ];
        for (expected, edit) in cases {
            let message = refused(edit);
            assert!(
                message.contains(expected),
                "expected {expected:?}, got {message:?}"
            );
        }
    }
}

/// Rasters and composites on a real device with no surface, and reads the target back.
/// Linux: `VK_ICD_FILENAMES=/usr/share/vulkan/icd.d/lvp_icd.json` (lavapipe).
#[cfg(test)]
mod gpu_tests {
    use super::*;
    use serde_json::json;

    /// A raster shader with today's bindings: one full-target triangle; pixels with x
    /// below `tiles[0]` get the premultiplied colour `params.rows[0..4]`, the others stay
    /// transparent. A stand-in for `rasterWgsl` until the engine sends it.
    const TEST_RASTER_WGSL: &str = r#"
struct Params { rows: array<f32> };
@group(0) @binding(0) var<storage, read> params: Params;
@group(0) @binding(1) var<storage, read> tiles: array<u32>;
@vertex fn vertex(@builtin(vertex_index) i: u32) -> @builtin(position) vec4f {
  let x = f32((i << 1u) & 2u) * 2.0 - 1.0;
  let y = f32(i & 2u) * 2.0 - 1.0;
  return vec4f(x, y, 0.0, 1.0);
}
@fragment fn fragment(@builtin(position) p: vec4f) -> @location(0) vec4f {
  if (p.x < f32(tiles[0])) {
    return vec4f(params.rows[0], params.rows[1], params.rows[2], params.rows[3]);
  }
  return vec4f(0.0);
}
"#;

    fn raster_plan() -> RasterPlan {
        RasterPlan {
            group_index: 0,
            layout_index: 0,
            binding: 0,
            vertex_entry: "vertex".into(),
            fragment_entry: "fragment".into(),
            vertex_count: 3,
            instance_count: 1,
        }
    }

    fn composite_plan() -> CompositePlan {
        CompositePlan {
            vertex_entry: "vs_composite".into(),
            fragment_entry: "fs_composite".into(),
        }
    }

    fn device() -> (wgpu::Device, wgpu::Queue, bool) {
        let instance = wgpu::Instance::new(wgpu::InstanceDescriptor::new_without_display_handle());
        let adapter =
            pollster::block_on(instance.request_adapter(&wgpu::RequestAdapterOptions::default()))
                .expect("no adapter");
        let info = adapter.get_info();
        eprintln!(
            "layer test adapter: {} ({:?}, {:?})",
            info.name, info.backend, info.device_type
        );
        let timers = adapter.features().contains(wgpu::Features::TIMESTAMP_QUERY);
        let (device, queue) = pollster::block_on(adapter.request_device(&wgpu::DeviceDescriptor {
            required_features: if timers {
                wgpu::Features::TIMESTAMP_QUERY
            } else {
                wgpu::Features::empty()
            },
            ..Default::default()
        }))
        .expect("no device");
        (device, queue, timers)
    }

    fn target(device: &wgpu::Device, size: [u32; 2]) -> wgpu::Texture {
        device.create_texture(&wgpu::TextureDescriptor {
            label: None,
            size: wgpu::Extent3d {
                width: size[0],
                height: size[1],
                depth_or_array_layers: 1,
            },
            mip_level_count: 1,
            sample_count: 1,
            dimension: wgpu::TextureDimension::D2,
            format: wgpu::TextureFormat::Rgba8Unorm,
            usage: wgpu::TextureUsages::RENDER_ATTACHMENT | wgpu::TextureUsages::COPY_SRC,
            view_formats: &[],
        })
    }

    /// Reads an rgba8 texture back as [r, g, b, a] for each pixel, row by row.
    fn read(device: &wgpu::Device, queue: &wgpu::Queue, texture: &wgpu::Texture) -> Vec<[u8; 4]> {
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
                layout: wgpu::TexelCopyBufferLayout {
                    offset: 0,
                    bytes_per_row: Some(row),
                    rows_per_image: Some(height),
                },
            },
            texture.size(),
        );
        queue.submit([encoder.finish()]);
        buffer.map_async(wgpu::MapMode::Read, .., |result| result.expect("map"));
        device
            .poll(wgpu::PollType::wait_indefinitely())
            .expect("poll");
        let view = buffer.get_mapped_range(..);
        let mut pixels = Vec::new();
        for y in 0..height {
            for x in 0..width {
                let at = (y * row + x * 4) as usize;
                pixels.push([view[at], view[at + 1], view[at + 2], view[at + 3]]);
            }
        }
        pixels
    }

    fn near(actual: [u8; 4], expected: [u8; 4], what: &str) {
        let off = actual
            .iter()
            .zip(expected)
            .map(|(a, e)| (i16::from(*a) - i16::from(e)).abs())
            .max()
            .unwrap();
        assert!(off <= 1, "{what}: {actual:?} against {expected:?}");
    }

    /// A frame on a 16 x 16 white target: raster 5 is 8 x 8, its left 4 columns red at
    /// alpha 0.5 (premultiplied 0.5, 0, 0, 0.5), the rest transparent; one op `op`.
    fn frame_with(op: Vec<u8>) -> CompositeFrame {
        let head = json!({
            "compositeAbi": "lean-composite-v1", "width": 16, "height": 16, "clear": [1, 1, 1, 1],
            "rasters": [{"id": 5, "serial": 1, "width": 8, "height": 8, "dataSection": 0, "tilesSection": 1, "grouped": false}],
            "release": [], "compositeSection": 2, "compositeOps": 1, "compositeSame": false,
            "shaderVersion": 1, "rasterWgsl": TEST_RASTER_WGSL, "rasterGroupedWgsl": TEST_RASTER_WGSL,
            "compositeWgsl": CONTRACT_COMPOSITE_WGSL,
        });
        let sections = vec![
            [0.5f32, 0.0, 0.0, 0.5]
                .iter()
                .flat_map(|x| x.to_le_bytes())
                .collect(),
            4u32.to_le_bytes().to_vec(),
            op,
        ];
        let bytes = packet(&head, &sections);
        let (head, sections) = super::decode_tests::split(&bytes);
        CompositeFrame::decode(&head, &sections).unwrap()
    }

    /// Draws `frame` and reads the target back.
    fn draw(frame: &CompositeFrame) -> (Vec<[u8; 4]>, Compositor) {
        let (device, queue, timers) = device();
        let mut compositor = Compositor::new(&device, &queue, timers);
        let (raster_timed, composite_timed) = compositor.prepare(&device, frame).unwrap();
        assert_eq!(
            (raster_timed, composite_timed),
            (timers, timers),
            "the first frame is timed"
        );
        let out = target(&device, [frame.width, frame.height]);
        let view = out.create_view(&wgpu::TextureViewDescriptor::default());
        let mut encoder = device.create_command_encoder(&wgpu::CommandEncoderDescriptor::default());
        let scope = device.push_error_scope(wgpu::ErrorFilter::Validation);
        compositor
            .encode_rasters(
                &device,
                &queue,
                &mut encoder,
                Some(&raster_plan()),
                frame,
                raster_timed,
            )
            .unwrap();
        compositor
            .encode_composite(
                &device,
                &queue,
                &mut encoder,
                &view,
                wgpu::TextureFormat::Rgba8Unorm,
                &composite_plan(),
                frame,
                composite_timed,
            )
            .unwrap();
        queue.submit([encoder.finish()]);
        compositor.after_submit();
        if let Some(error) = pollster::block_on(scope.pop()) {
            panic!("validation: {error}");
        }
        device
            .poll(wgpu::PollType::wait_indefinitely())
            .expect("poll");
        let pixels = read(&device, &queue, &out);
        // A second frame with the same op and no raster reads the GPU times of the first.
        let mut again = frame.clone();
        again.rasters.clear();
        again.shaders = None;
        compositor.prepare(&device, &again).unwrap();
        (pixels, compositor)
    }

    /// Record 8.5: a raster that the cache refuses fails the frame; `refuse_frame` forgets the
    /// rasters made in that frame (never submitted) and names the refused id once.
    #[test]
    #[ignore = "needs a GPU adapter, for example lavapipe"]
    fn a_refused_raster_is_named_once_and_the_frame_rasters_are_forgotten() {
        let (device, queue, timers) = device();
        let mut compositor = Compositor::new(&device, &queue, timers);
        let mut frame = frame_with(op_record(5, [1.0, 0.0, 0.0, 1.0, 0.0, 0.0], 1.0, None, 0));
        let mut second = frame.rasters[0].clone();
        second.id = 6;
        frame.rasters.push(second);
        // One 8 x 8 texture (256 bytes) fits; both do not, and neither can be evicted.
        compositor.cache.set_page_budget(300);
        let (raster_timed, _) = compositor.prepare(&device, &frame).unwrap();
        let mut encoder = device.create_command_encoder(&wgpu::CommandEncoderDescriptor::default());
        let error = compositor
            .encode_rasters(
                &device,
                &queue,
                &mut encoder,
                Some(&raster_plan()),
                &frame,
                raster_timed,
            )
            .expect_err("the second raster is above the page cap");
        assert!(error.to_string().contains("page-budget"), "{error}");
        assert_eq!(
            compositor.cache.have(),
            vec![5],
            "the first raster was made before the error"
        );
        assert_eq!(compositor.refuse_frame(false), vec![6]);
        assert!(
            compositor.cache.have().is_empty(),
            "the frame was not submitted: its rasters leave the cache"
        );
        assert_eq!(compositor.take_refused(), Some(vec![6]));
        assert_eq!(
            compositor.take_refused(),
            None,
            "compositeRefused is sent once"
        );
        // An error with no raster id (here: none made yet) names no id.
        compositor.prepare(&device, &frame).unwrap();
        assert_eq!(compositor.refuse_frame(false), Vec::<u32>::new());
        assert_eq!(compositor.take_refused(), Some(vec![]));
    }

    /// A raster made again (same id, or a new id after a release) is drawn into a pooled
    /// texture of its size: no new texture, the same pixels. `forget_all` empties both.
    #[test]
    #[ignore = "needs a GPU adapter, for example lavapipe"]
    fn a_raster_made_again_reuses_a_pooled_texture() {
        let (device, queue, _) = device();
        let mut compositor = Compositor::new(&device, &queue, false);
        compositor.set_pool_budget(POOL_BUDGET_MAX_BYTES);
        let first = frame_with(op_record(5, [1.0, 0.0, 0.0, 1.0, 4.0, 2.0], 1.0, None, 0));
        let out = target(&device, [first.width, first.height]);
        let view = out.create_view(&wgpu::TextureViewDescriptor::default());
        let run = |compositor: &mut Compositor, frame: &CompositeFrame| {
            compositor.prepare(&device, frame).unwrap();
            let mut encoder =
                device.create_command_encoder(&wgpu::CommandEncoderDescriptor::default());
            let scope = device.push_error_scope(wgpu::ErrorFilter::Validation);
            compositor
                .encode_rasters(&device, &queue, &mut encoder, Some(&raster_plan()), frame, false)
                .unwrap();
            compositor
                .encode_composite(
                    &device,
                    &queue,
                    &mut encoder,
                    &view,
                    wgpu::TextureFormat::Rgba8Unorm,
                    &composite_plan(),
                    frame,
                    false,
                )
                .unwrap();
            queue.submit([encoder.finish()]);
            compositor.after_submit();
            if let Some(error) = pollster::block_on(scope.pop()) {
                panic!("validation: {error}");
            }
            assert!(
                compositor.take_poll_wanted(),
                "a frame that made a raster asks for a poll"
            );
            device
                .poll(wgpu::PollType::wait_indefinitely())
                .expect("poll");
            read(&device, &queue, &out)
        };
        let made = run(&mut compositor, &first);
        assert_eq!(
            (
                compositor.stats.textures_created,
                compositor.stats.pool_reuses
            ),
            (1, 0)
        );
        // The same id made again.
        let again = run(&mut compositor, &first);
        assert_eq!(again, made);
        assert_eq!(
            (
                compositor.stats.textures_created,
                compositor.stats.pool_reuses
            ),
            (1, 1)
        );
        assert_eq!(compositor.pool.len(), 0);
        // Id 5 released, id 7 of the same size made.
        let mut other = frame_with(op_record(7, [1.0, 0.0, 0.0, 1.0, 4.0, 2.0], 1.0, None, 0));
        other.rasters[0].id = 7;
        other.release = vec![5];
        let moved = run(&mut compositor, &other);
        assert_eq!(moved, made);
        assert_eq!(
            (
                compositor.stats.textures_created,
                compositor.stats.pool_reuses
            ),
            (1, 2)
        );
        assert_eq!(compositor.cache.have(), vec![7]);
        // A release with no new raster keeps the texture in the pool; a memory warning drops it.
        let mut empty = other.clone();
        empty.rasters.clear();
        empty.ops.clear();
        empty.release = vec![7];
        compositor.prepare(&device, &empty).unwrap();
        assert_eq!(
            (compositor.pool.len(), compositor.pool.bytes()),
            (1, 8 * 8 * 4)
        );
        compositor.release_pool();
        assert_eq!(compositor.pool.len(), 0);
        assert!(compositor.take_poll_wanted());
        // forget_all empties the cache and the pool.
        run(&mut compositor, &first);
        compositor.forget_all();
        assert!(compositor.cache.have().is_empty());
        assert_eq!(compositor.pool.len(), 0);
    }

    /// Record section 13.10: with no pool bound (the default), a frame that releases an 8 x 8
    /// raster and makes another 8 x 8 one draws it into the released texture, and the pool is
    /// empty after the frame; with the frame reuse off (the comparison run) it makes a new
    /// texture. With size class 8, a 6 x 6 raster is drawn into the released 8 x 8 texture, only
    /// in its 6 x 6 corner. Same pixels as with no reuse in each case.
    #[test]
    #[ignore = "needs a GPU adapter, for example lavapipe"]
    fn a_frame_reuses_the_texture_that_it_releases() {
        let (device, queue, _) = device();
        let first = frame_with(op_record(5, [1.0, 0.0, 0.0, 1.0, 4.0, 2.0], 1.0, None, 0));
        let other_of = |side: u32| {
            let mut other = frame_with(op_record(7, [1.0, 0.0, 0.0, 1.0, 4.0, 2.0], 1.0, None, 0));
            other.rasters[0].id = 7;
            other.rasters[0].width = side;
            other.rasters[0].height = side;
            other.release = vec![5];
            other
        };
        let out = target(&device, [first.width, first.height]);
        let view = out.create_view(&wgpu::TextureViewDescriptor::default());
        let run = |compositor: &mut Compositor, frame: &CompositeFrame| {
            compositor.prepare(&device, frame).unwrap();
            let mut encoder =
                device.create_command_encoder(&wgpu::CommandEncoderDescriptor::default());
            compositor
                .encode_rasters(&device, &queue, &mut encoder, Some(&raster_plan()), frame, false)
                .unwrap();
            compositor
                .encode_composite(
                    &device,
                    &queue,
                    &mut encoder,
                    &view,
                    wgpu::TextureFormat::Rgba8Unorm,
                    &composite_plan(),
                    frame,
                    false,
                )
                .unwrap();
            queue.submit([encoder.finish()]);
            device
                .poll(wgpu::PollType::wait_indefinitely())
                .expect("poll");
            read(&device, &queue, &out)
        };
        let mut pixels = Vec::new();
        // (frame reuse, size class, side of the second raster, textures made, reuses)
        let cases = [
            (true, SIZE_CLASS_PX, 8, 1, 1),
            (false, SIZE_CLASS_PX, 8, 2, 0),
            (true, 8, 6, 1, 1),
            (false, 1, 6, 2, 0),
        ];
        for (reuse, class, side, created, reuses) in cases {
            let mut compositor = Compositor::new(&device, &queue, false);
            compositor.set_frame_reuse(reuse);
            compositor.set_size_class(class);
            assert_eq!(compositor.pool.budget(), 0);
            run(&mut compositor, &first);
            pixels.push(run(&mut compositor, &other_of(side)));
            let s = &compositor.stats;
            let case = format!("reuse {reuse}, class {class}, side {side}");
            assert_eq!(
                (s.textures_created, s.pool_reuses),
                (created, reuses),
                "{case}"
            );
            assert_eq!(
                (compositor.pool.len(), compositor.pool.bytes()),
                (0, 0),
                "{case}: the pool goes to its bound"
            );
            assert_eq!(compositor.cache.have(), vec![7]);
        }
        assert_eq!(
            pixels[0], pixels[1],
            "8 x 8: the same pixels with and without reuse"
        );
        assert_eq!(
            pixels[2], pixels[3],
            "6 x 6: the same pixels in a reused 8 x 8 texture and in its own"
        );
        let at = |x: usize, y: usize| pixels[2][y * 16 + x];
        near(at(4, 7), PINK, "last row of the 6 x 6 raster");
        near(
            at(4, 8),
            WHITE,
            "below the 6 x 6 raster: the rest of the reused texture is transparent",
        );
    }

    const WHITE: [u8; 4] = [255, 255, 255, 255];
    // Premultiplied red at alpha 0.5 over white: (0.5 + 0.5, 0.5, 0.5, 1).
    const PINK: [u8; 4] = [255, 128, 128, 255];

    #[test]
    #[ignore = "needs a GPU adapter, for example lavapipe"]
    fn translated_raster_lands_on_its_pixels() {
        let frame = frame_with(op_record(5, [1.0, 0.0, 0.0, 1.0, 4.0, 2.0], 1.0, None, 0));
        let (pixels, compositor) = draw(&frame);
        let at = |x: usize, y: usize| pixels[y * 16 + x];
        near(at(4, 2), PINK, "top left of the red half");
        near(at(7, 9), PINK, "bottom right of the red half");
        near(at(8, 5), WHITE, "transparent half");
        near(at(3, 5), WHITE, "left of the raster");
        near(at(5, 10), WHITE, "below the raster");
        near(at(15, 15), WHITE, "corner");
        let s = compositor.stats;
        assert_eq!(
            (
                s.composite_frames,
                s.rasters_made,
                s.raster_px,
                s.composite_ops,
                s.composite_ops_max,
                s.texture_bytes
            ),
            (1, 1, 64, 1, 1, 256)
        );
        eprintln!(
            "GPU times: raster {} ms, composite {} ms",
            s.gpu_raster_ms, s.gpu_composite_ms
        );
        assert_eq!(compositor.cache.have(), vec![5]);
        assert_eq!(compositor.shader_version(), 1);
    }

    /// A pixel raster (9.11, a page canvas): a 4x4 texture from bytes, drawn at scale 2; then a
    /// frame with no raster writes a 2x2 rectangle of new pixels into the held texture.
    /// The canvas shader of the engine (`Gpu.wgsl` of `PageCanvas/Gpu.lean`; the text has no
    /// backslash or quote, so the Lean string literal is the text).
    fn canvas_wgsl() -> String {
        let lean = include_str!("../../../../../formal/lean4/L4Factoidal/PageCanvas/Gpu.lean");
        let start = lean.find("def wgsl : String := \"").expect("wgsl") + "def wgsl : String := \"".len();
        let end = start + lean[start..].find("\"\n").expect("end of wgsl");
        lean[start..end].to_owned()
    }

    /// One op record of contract 9.12: `kind` 1 a rectangle `rect`, else edges `first..first+n`.
    fn canvas_op(kind: u32, blend: u32, first: u32, n: u32, quad: [f32; 4], rect: [f32; 4], color: [f32; 4], alpha: f32) -> Vec<u32> {
        let mut w = vec![0u32; crate::canvas_gpu::OP_WORDS];
        w[0] = kind;
        w[1] = blend;
        w[3] = first;
        w[4] = n;
        for i in 0..4 {
            w[8 + i] = quad[i].to_bits();
            w[17 + i] = color[i].to_bits();
            w[40 + i] = rect[i].to_bits();
        }
        for (i, c) in [-1.0e9f32, -1.0e9, 1.0e9, 1.0e9].iter().enumerate() {
            w[12 + i] = c.to_bits();
        }
        w[16] = alpha.to_bits();
        w[21] = 1.0f32.to_bits();
        w[24] = 1.0f32.to_bits();
        w
    }

    /// Contract 9.12: a pixel raster made with `clearPixels`, then canvas ops drawn into it by the
    /// engine's shader: an opaque red rectangle (rectangle coverage, a half pixel at its right
    /// edge), a blue square from edges (nonzero) at half alpha, and a lighter rectangle.
    #[test]
    #[ignore = "needs a GPU adapter, for example lavapipe"]
    fn canvas_ops_draw_into_a_pixel_raster() {
        let (device, queue, _) = device();
        let mut compositor = Compositor::new(&device, &queue, false);
        let mut ops = canvas_op(1, 0, 0, 0, [1.0, 1.0, 5.0, 5.0], [1.0, 1.0, 4.5, 5.0], [1.0, 0.0, 0.0, 1.0], 1.0);
        ops.extend(canvas_op(0, 0, 0, 2, [5.0, 5.0, 7.0, 7.0], [0.0; 4], [0.0, 0.0, 1.0, 1.0], 0.5));
        ops.extend(canvas_op(1, 1, 0, 0, [0.0, 7.0, 2.0, 8.0], [0.0, 7.0, 2.0, 8.0], [0.0, 1.0, 0.0, 1.0], 1.0));
        let ops: Vec<u8> = ops.iter().flat_map(|w| w.to_le_bytes()).collect();
        // the square 5..7 x 5..7: its two vertical edges (down at x 5, up at x 7)
        let edges: Vec<u8> = [5.0f32, 5.0, 5.0, 7.0, -1.0, 7.0, 5.0, 7.0, 7.0, 1.0]
            .iter()
            .flat_map(|x| x.to_le_bytes())
            .collect();
        let op = op_record(9, [1.0, 0.0, 0.0, 1.0, 0.0, 0.0], 1.0, None, 0);
        let head = json!({
            "compositeAbi": "lean-composite-v1", "width": 8, "height": 8, "clear": [1, 1, 1, 1],
            "rasters": [{"id": 9, "serial": 0, "width": 8, "height": 8, "clearPixels": true}],
            "canvasDraws": [{"id": 9, "clear": true, "ops": 3, "opsSection": 0, "edgesSection": 1, "tablesSection": 2}],
            "canvasShaderVersion": 1, "canvasWgsl": canvas_wgsl(),
            "release": [], "compositeSection": 3, "compositeOps": 1, "compositeSame": false,
            "shaderVersion": 1, "rasterWgsl": TEST_RASTER_WGSL, "rasterGroupedWgsl": TEST_RASTER_WGSL,
            "compositeWgsl": CONTRACT_COMPOSITE_WGSL,
        });
        let bytes = packet(&head, &[ops, edges, Vec::new(), op]);
        let (head, sections) = super::decode_tests::split(&bytes);
        let frame = CompositeFrame::decode(&head, &sections).unwrap();
        assert_eq!(frame.canvas_draws.len(), 1);
        compositor.prepare(&device, &frame).unwrap();
        let out = target(&device, [8, 8]);
        let view = out.create_view(&wgpu::TextureViewDescriptor::default());
        let mut encoder = device.create_command_encoder(&wgpu::CommandEncoderDescriptor::default());
        let scope = device.push_error_scope(wgpu::ErrorFilter::Validation);
        compositor.encode_rasters(&device, &queue, &mut encoder, None, &frame, false).unwrap();
        compositor
            .encode_composite(&device, &queue, &mut encoder, &view, wgpu::TextureFormat::Rgba8Unorm,
                &composite_plan(), &frame, false)
            .unwrap();
        queue.submit([encoder.finish()]);
        compositor.after_submit();
        if let Some(error) = pollster::block_on(scope.pop()) {
            panic!("validation: {error}");
        }
        device.poll(wgpu::PollType::wait_indefinitely()).expect("poll");
        let px = read(&device, &queue, &out);
        near(px[2 * 8 + 2], [255, 0, 0, 255], "inside the red rectangle");
        near(px[2 * 8 + 4], [255, 128, 128, 255], "half covered column at x 4 (rectangle to 4.5)");
        near(px[6 * 8 + 6], [128, 128, 255, 255], "blue square at alpha 0.5 over white");
        near(px[6 * 8 + 3], WHITE, "outside every op");
        near(px[7 * 8 + 1], [0, 255, 0, 255], "lighter green on the transparent canvas, then over white");
        assert_eq!(compositor.stats.canvas_ops, 3);
        assert_eq!(compositor.canvas.shader_version(), 1);
    }

    /// Issue 1311: a page GPU canvas (the red triangle of the replay tests, on blue) drawn into a
    /// `clearPixels` raster named in `pageGpuCanvases`, composited at scale 1 over white.
    #[test]
    #[ignore = "needs a GPU adapter, for example lavapipe"]
    fn a_page_gpu_canvas_lands_in_its_pixel_raster() {
        let (device, queue, _) = device();
        let mut compositor = Compositor::new(&device, &queue, false);
        let mut page_gpu = crate::page_gpu::PageGpu::default();
        let tab = bubblepop_native_core::SessionId::new();
        let verts: Vec<f32> = vec![-0.5, -0.5, 0.5, -0.5, 0.0, 0.5];
        let data = crate::page_gpu::base64_encode(bytemuck::cast_slice(&verts));
        let code = "@vertex fn vs(@location(0) p:vec2f)->@builtin(position) vec4f {return vec4f(p,0.0,1.0);}\n@fragment fn fs()->@location(0) vec4f {return vec4f(1.0,0.0,0.0,1.0);}\n";
        page_gpu.replay(&device, &queue, &tab, 3, &[
            json!({"k":"canvas","g":[3,1],"node":12,"w":8,"h":8,"usage":20}),
            json!({"k":"buffer","g":[3,2],"size":24,"usage":40}),
            json!({"k":"write","g":[3,2],"offset":0,"data":data}),
            json!({"k":"shader","g":[3,3],"code":code}),
            json!({"k":"pipeline","g":[3,4],"shader":[3,3],"vs":"vs","fs":"fs","topology":"triangle-list",
                   "buffers":[{"arrayStride":8,"attributes":[{"format":"float32x2","offset":0,"shaderLocation":0}]}]}),
            json!({"k":"pass","canvas":[3,1],"clear":[0,0,255,255],"draws":[{"pipeline":[3,4],"bind":null,"vbufs":[[3,2]],
                   "count":3,"instances":1,"first":0,"firstInstance":0}]}),
        ]);
        assert_eq!(page_gpu.stats.passes, 1);
        let op = op_record(9, [1.0, 0.0, 0.0, 1.0, 0.0, 0.0], 1.0, None, 0);
        let head = json!({
            "compositeAbi": "lean-composite-v1", "width": 8, "height": 8, "clear": [1, 1, 1, 1],
            "rasters": [{"id": 9, "serial": 0, "width": 8, "height": 8, "clearPixels": true}],
            "pageGpuCanvases": [{"id": 9, "page": 3, "node": 12}],
            "pageGpuWgsl": crate::page_gpu::tests::BLIT,
            "release": [], "compositeSection": 0, "compositeOps": 1, "compositeSame": false,
            "shaderVersion": 1, "rasterWgsl": TEST_RASTER_WGSL, "rasterGroupedWgsl": TEST_RASTER_WGSL,
            "compositeWgsl": CONTRACT_COMPOSITE_WGSL,
        });
        let bytes = packet(&head, &[op]);
        let (head, sections) = super::decode_tests::split(&bytes);
        let frame = CompositeFrame::decode(&head, &sections).unwrap();
        assert_eq!(frame.page_gpu_canvases, vec![PageGpuCanvas { id: 9, page: 3, node: 12 }]);
        compositor.prepare(&device, &frame).unwrap();
        let out = target(&device, [8, 8]);
        let view = out.create_view(&wgpu::TextureViewDescriptor::default());
        let mut encoder = device.create_command_encoder(&wgpu::CommandEncoderDescriptor::default());
        let scope = device.push_error_scope(wgpu::ErrorFilter::Validation);
        compositor.encode_rasters(&device, &queue, &mut encoder, None, &frame, false).unwrap();
        compositor.encode_page_gpu(&device, &mut encoder, &mut page_gpu, &tab, &frame).unwrap();
        compositor
            .encode_composite(&device, &queue, &mut encoder, &view, wgpu::TextureFormat::Rgba8Unorm,
                &composite_plan(), &frame, false)
            .unwrap();
        queue.submit([encoder.finish()]);
        compositor.after_submit();
        if let Some(error) = pollster::block_on(scope.pop()) {
            panic!("validation: {error}");
        }
        device.poll(wgpu::PollType::wait_indefinitely()).expect("poll");
        let px = read(&device, &queue, &out);
        near(px[4 * 8 + 4], [255, 0, 0, 255], "the triangle at the centre");
        near(px[0], [0, 0, 255, 255], "the page's clear colour at the corner");
        assert_eq!(page_gpu.stats.blits, 1);
    }

    #[test]
    #[ignore = "needs a GPU adapter, for example lavapipe"]
    fn a_pixel_raster_and_its_update_land_on_their_pixels() {
        let (device, queue, _) = device();
        let mut compositor = Compositor::new(&device, &queue, false);
        let blue = [0u8, 0, 255, 255];
        let red = [255u8, 0, 0, 255];
        let op = op_record(9, [2.0, 0.0, 0.0, 2.0, 0.0, 0.0], 1.0, None, 0);
        let head = |rasters: Value, updates: Value, ops_section: u32| json!({
            "compositeAbi": "lean-composite-v1", "width": 8, "height": 8, "clear": [1, 1, 1, 1],
            "rasters": rasters, "pixelUpdates": updates, "release": [],
            "compositeSection": ops_section, "compositeOps": 1, "compositeSame": false,
            "shaderVersion": 1, "rasterWgsl": TEST_RASTER_WGSL, "rasterGroupedWgsl": TEST_RASTER_WGSL,
            "compositeWgsl": CONTRACT_COMPOSITE_WGSL,
        });
        let run = |compositor: &mut Compositor, bytes: Vec<u8>| -> Vec<[u8; 4]> {
            let (head, sections) = super::decode_tests::split(&bytes);
            let frame = CompositeFrame::decode(&head, &sections).unwrap();
            compositor.prepare(&device, &frame).unwrap();
            let out = target(&device, [8, 8]);
            let view = out.create_view(&wgpu::TextureViewDescriptor::default());
            let mut encoder = device.create_command_encoder(&wgpu::CommandEncoderDescriptor::default());
            compositor.encode_rasters(&device, &queue, &mut encoder, None, &frame, false).unwrap();
            compositor
                .encode_composite(&device, &queue, &mut encoder, &view, wgpu::TextureFormat::Rgba8Unorm,
                    &composite_plan(), &frame, false)
                .unwrap();
            queue.submit([encoder.finish()]);
            compositor.after_submit();
            device.poll(wgpu::PollType::wait_indefinitely()).expect("poll");
            read(&device, &queue, &out)
        };
        let full: Vec<u8> = (0..16).flat_map(|_| blue).collect();
        let first = packet(
            &head(json!([{"id": 9, "serial": 0, "width": 4, "height": 4, "bytesSection": 0}]), json!([]), 1),
            &[full, op.clone()],
        );
        let pixels = run(&mut compositor, first);
        near(pixels[0], blue, "pixel raster, top left");
        near(pixels[7 * 8 + 7], blue, "pixel raster, bottom right");
        assert_eq!(compositor.cache.have(), vec![9]);
        let patch: Vec<u8> = (0..4).flat_map(|_| red).collect();
        let second = packet(
            &head(json!([]), json!([{"id": 9, "x": 1, "y": 2, "width": 2, "height": 2, "bytesSection": 0}]), 1),
            &[patch, op],
        );
        let pixels = run(&mut compositor, second);
        // pixel centres inside the 2x2 texels with no linear mix with the texels around them
        near(pixels[5 * 8 + 3], red, "updated texels (1..2, 2..3) at scale 2");
        near(pixels[6 * 8 + 4], red, "updated texels (1..2, 2..3) at scale 2, lower right");
        near(pixels[0], blue, "pixels outside the update stay");
        near(pixels[7 * 8 + 7], blue, "pixels outside the update stay, bottom right");
        assert_eq!((compositor.stats.rasters_made, compositor.stats.pixel_updates), (1, 1));
    }

    #[test]
    #[ignore = "needs a GPU adapter, for example lavapipe"]
    fn opacity_scales_premultiplied_colour() {
        let (pixels, _) = draw(&frame_with(op_record(
            5,
            [1.0, 0.0, 0.0, 1.0, 0.0, 0.0],
            0.5,
            None,
            0,
        )));
        // 0.25 red at alpha 0.25 over white: (1.0, 0.75, 0.75).
        near(pixels[3 * 16 + 1], [255, 191, 191, 255], "half opacity");
        near(pixels[3 * 16 + 6], WHITE, "transparent half");
    }

    #[test]
    #[ignore = "needs a GPU adapter, for example lavapipe"]
    fn scale_two_and_scissor() {
        let (pixels, _) = draw(&frame_with(op_record(
            5,
            [2.0, 0.0, 0.0, 2.0, 0.0, 0.0],
            1.0,
            Some([0, 0, 16, 6]),
            0,
        )));
        let at = |x: usize, y: usize| pixels[y * 16 + x];
        near(at(1, 1), PINK, "scaled red, inside the scissor");
        near(at(6, 5), PINK, "scaled red, last scissor row");
        near(at(2, 6), WHITE, "below the scissor");
        near(at(12, 2), WHITE, "scaled transparent half");
    }

    #[test]
    #[ignore = "needs a GPU adapter, for example lavapipe"]
    fn rotation_and_missing_raster() {
        // 90 degrees: (u, v) -> (16 - v, u). The red half (u < 4) goes to the top rows.
        let (pixels, _) = draw(&frame_with(op_record(
            5,
            [0.0, 1.0, -1.0, 0.0, 16.0, 0.0],
            1.0,
            None,
            0,
        )));
        let at = |x: usize, y: usize| pixels[y * 16 + x];
        near(at(12, 1), PINK, "rotated red");
        near(at(12, 6), WHITE, "rotated transparent half");
        near(at(4, 1), WHITE, "left of the rotated raster");

        let (device, queue, _) = device();
        let mut compositor = Compositor::new(&device, &queue, false);
        let frame = frame_with(op_record(5, [1.0, 0.0, 0.0, 1.0, 0.0, 0.0], 1.0, None, 0));
        compositor.prepare(&device, &frame).unwrap();
        let out = target(&device, [16, 16]);
        let view = out.create_view(&wgpu::TextureViewDescriptor::default());
        let mut encoder = device.create_command_encoder(&wgpu::CommandEncoderDescriptor::default());
        let error = compositor
            .encode_composite(
                &device,
                &queue,
                &mut encoder,
                &view,
                wgpu::TextureFormat::Rgba8Unorm,
                &composite_plan(),
                &frame,
                false,
            )
            .unwrap_err();
        assert!(error.to_string().contains("not held"), "{error}");
        assert_eq!(compositor.stats.composite_frames, 0);
    }

    #[test]
    #[ignore = "needs a GPU adapter, for example lavapipe"]
    fn an_old_shader_version_is_refused() {
        let (device, queue, _) = device();
        let mut compositor = Compositor::new(&device, &queue, false);
        let mut frame = frame_with(op_record(5, [1.0, 0.0, 0.0, 1.0, 0.0, 0.0], 1.0, None, 0));
        frame.shaders = None;
        let refusal = compositor.prepare(&device, &frame).unwrap_err();
        assert!(refusal.0.contains("not held"), "{refusal}");
    }
}
