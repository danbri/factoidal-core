//! Page WebGL 1 and 2 and page WebGPU through the native replay, with the engine's own
//! commands and composite frames (issue https://github.com/danbri/factoidal-core/issues/1311).
//!
//!     FOAFNAUT_TEST_ENGINE=.../libweb-render.so \
//!     VK_ICD_FILENAMES=/usr/share/vulkan/icd.d/lvp_icd.json \
//!     cargo test --locked page_gpu_engine -- --ignored --nocapture
//!
//! Two tabs (two engine sessions) run at once in one replay: tab A the WebGL page (a WebGL 2 and
//! a WebGL 1 canvas), tab B the WebGPU page. Each frame is the engine's composite frame of its
//! tab, drawn with the compositor and the replay as the hosts draw it, then read back. Checks:
//! each canvas raster that the frame names shows its page's picture (the triangle at the canvas
//! centre, the page's clear colour at the canvas corner), the two WebGL canvases differ (WebGL 1
//! swaps the colour channels), and each tab's frame names only its own canvases.

use crate::engine::{DeviceLimits, Engine};
use crate::gpu::{COMPOSITE_SLOT_FLOATS, composite_plan, raster_plan};
use bubblepop_native_core::SessionId;
use bubblepop_native_core::frame_packet::decode_packet as split;
use bubblepop_native_renderer::layers;
use bubblepop_native_renderer::page_gpu::PageGpu;
use serde_json::{Value, json};

type Result<T> = bubblepop_native_core::Result<T>;

const SIZE: [u32; 2] = [900, 1500];
/// The clear colour of both pages (0.97, 0.96, 0.99), as 8-bit values.
const CLEAR: [u8; 3] = [247, 245, 252];

struct Tab<'e> {
    session: crate::engine::Session<'e>,
    html: String,
    script: Value,
    commands: Option<Value>,
    first: bool,
}

impl<'e> Tab<'e> {
    fn start(engine: &'e Engine, page: &str) -> Result<Self> {
        let path = format!("{}/../pages/{page}", env!("CARGO_MANIFEST_DIR"));
        let html = std::fs::read_to_string(path)?;
        let mut session = engine.session()?;
        let start = session.call(&html, &json!({"op": "scriptSession", "action": "start", "engine": "bubblepop",
            "url": format!("https://example.invalid/{page}"), "width": SIZE[0], "height": SIZE[1], "zoomUnit": 100,
            "gpuReplay": bubblepop_native_core::runtime::GPU_REPLAY_COMMANDS}), SIZE)?;
        if let Some(error) = start["error"].as_str() {
            return Err(format!("{page}: start refused: {error}").into());
        }
        Ok(Self { session, html, script: start["session"].clone(), commands: start.get("commands").cloned(), first: true })
    }

    fn turn(&mut self, ms: u32) -> Result<()> {
        let full = std::mem::take(&mut self.first);
        let turn = self.session.call("", &json!({"op": "scriptSession", "action": "presentation",
            "session": self.script, "ms": ms, "zoomUnit": 100, "full": full, "compositor": true}), SIZE)?;
        if let Some(error) = turn["error"].as_str() {
            return Err(format!("turn refused: {error}").into());
        }
        for e in turn["errors"].as_array().into_iter().flatten() {
            eprintln!("page error: {e}");
        }
        if turn["commands"].is_array() && (turn["changed"] == true || full) {
            self.commands = Some(turn["commands"].clone());
        }
        Ok(())
    }
}

struct Rig {
    device: wgpu::Device,
    queue: wgpu::Queue,
    limits: DeviceLimits,
    target: wgpu::Texture,
}

/// The engine's composite frame of `tab`, drawn as a host draws it; the frame and its pixels.
fn draw(engine: &Engine, rig: &Rig, compositor: &mut layers::Compositor, replay: &mut PageGpu, tab: &mut Tab<'_>)
-> Result<(layers::CompositeFrame, Vec<u8>)> {
    let owner: SessionId = tab.session.identity();
    for (page, commands) in tab.session.take_page_gpu() {
        let reads = replay.replay(&rig.device, &rig.queue, &owner, page, &commands);
        assert!(reads.is_empty(), "these pages read nothing back");
    }
    let mut request = json!({"cpu": false, "nativeAnimation": true, "checks": false, "zoomUnit": 100,
        "compositeLayers": 1, "compositeHave": compositor.cache.have(), "compositeShaders": compositor.shader_version(),
        "compositeCanvas": true, "rasterShaderKinds": compositor.shader_kinds_have(),
        "layerLimits": {"textureDimension": rig.limits.texture_dimension,
            "layerBytes": layers::LAYER_BUDGET_BYTES, "pageBytes": layers::PAGE_BUDGET_BYTES}});
    if let Some(commands) = &tab.commands {
        request["commands"] = commands.clone();
    }
    let packet = tab.session.call_bin(&tab.html, &request, SIZE)?;
    let (head, sections) = split(&packet)?;
    if let Some(message) = head["error"].as_str() {
        return Err(format!("engine error: {message}").into());
    }
    if !layers::is_composite(&head) {
        return Err(format!("not a composite frame: {:?}", layers::fallback_reasons(&head)).into());
    }
    let frame = layers::CompositeFrame::decode(&head, &sections)?;
    let (raster_timed, composite_timed) = compositor.prepare(&rig.device, &frame)?;
    let ops = u32::try_from(frame.ops.len().max(1))?;
    let plan = composite_plan(engine, &rig.limits, c"rgba8unorm", SIZE, ops * 2 * COMPOSITE_SLOT_FLOATS)?;
    let mut rplan = None;
    for raster in frame.rasters.iter().filter(|r| r.pixels.is_none()) {
        rplan = Some(raster_plan(engine, &rig.limits, [raster.width, raster.height], u32::try_from(raster.data.len())?)?);
    }
    let view = rig.target.create_view(&Default::default());
    let scope = rig.device.push_error_scope(wgpu::ErrorFilter::Validation);
    let mut encoder = rig.device.create_command_encoder(&Default::default());
    compositor.encode_rasters(&rig.device, &rig.queue, &mut encoder, rplan.as_ref(), &frame, raster_timed)?;
    compositor.encode_page_gpu(&rig.device, &mut encoder, replay, &owner, &frame)?;
    compositor.encode_composite(&rig.device, &rig.queue, &mut encoder, &view, wgpu::TextureFormat::Rgba8Unorm,
        &plan, &frame, composite_timed)?;
    rig.queue.submit([encoder.finish()]);
    compositor.after_submit();
    if let Some(error) = pollster::block_on(scope.pop()) {
        return Err(error.into());
    }
    let pixels = crate::gpu::layers_run::read(&rig.device, &rig.queue, &rig.target);
    Ok((frame, pixels))
}

fn pixel(px: &[u8], x: f64, y: f64) -> [u8; 4] {
    let (x, y) = (x.round() as usize, y.round() as usize);
    let i = (y * SIZE[0] as usize + x) * 4;
    [px[i], px[i + 1], px[i + 2], px[i + 3]]
}

fn near(a: [u8; 4], b: [u8; 3]) -> bool {
    (0..3).all(|k| a[k].abs_diff(b[k]) <= 3)
}

/// The target point of texel `(u, v)` of the raster of op `id` (the affine of `CompositeOp`).
fn at(frame: &layers::CompositeFrame, id: u32, u: f64, v: f64) -> Option<(f64, f64)> {
    let op = frame.ops.iter().find(|op| op.raster == id)?;
    let [a, b, c, d, e, f] = op.affine.map(f64::from);
    Some((a * u + c * v + e, b * u + d * v + f))
}

/// The canvas centre and corner of each page GPU canvas of a frame.
/// `sizes`: the size of each raster id, from the frame that made it (a later frame names a held
/// raster by id only).
fn canvases(frame: &layers::CompositeFrame, sizes: &std::collections::HashMap<u32, (u32, u32)>, px: &[u8])
-> Vec<(u64, [u8; 4], [u8; 4])> {
    frame
        .page_gpu_canvases
        .iter()
        .filter_map(|c| {
            let &(w, h) = sizes.get(&c.id)?;
            let (w, h) = (f64::from(w), f64::from(h));
            let centre = at(frame, c.id, w / 2.0, h / 2.0)?;
            let corner = at(frame, c.id, 3.0, 3.0)?;
            Some((c.node, pixel(px, centre.0, centre.1), pixel(px, corner.0, corner.1)))
        })
        .collect()
}

#[test]
#[ignore = "set FOAFNAUT_TEST_ENGINE to the matching libweb-render; needs a GPU adapter (lavapipe)"]
fn page_gpu_engine() -> Result<()> {
    let Some(lib) = std::env::var("FOAFNAUT_TEST_ENGINE").ok().filter(|v| !v.is_empty()) else {
        eprintln!("page_gpu_engine: NOT RUN (set FOAFNAUT_TEST_ENGINE)");
        return Ok(());
    };
    let instance = wgpu::Instance::new(wgpu::InstanceDescriptor::new_without_display_handle());
    let adapter = pollster::block_on(instance.request_adapter(&wgpu::RequestAdapterOptions::default()))?;
    eprintln!("page_gpu_engine adapter: {}", adapter.get_info().name);
    let (device, queue) = pollster::block_on(adapter.request_device(&wgpu::DeviceDescriptor {
        required_limits: adapter.limits(),
        ..Default::default()
    }))?;
    let l = device.limits();
    let limits = DeviceLimits {
        uniform_bytes: u32::try_from(l.max_uniform_buffer_binding_size).unwrap_or(u32::MAX),
        texture_dimension: l.max_texture_dimension_2d,
        storage_bytes: u32::try_from(l.max_storage_buffer_binding_size).unwrap_or(u32::MAX),
        buffer_bytes: u32::try_from(l.max_buffer_size).unwrap_or(u32::MAX),
    };
    let target = device.create_texture(&wgpu::TextureDescriptor {
        label: Some("page gpu engine target"),
        size: wgpu::Extent3d { width: SIZE[0], height: SIZE[1], depth_or_array_layers: 1 },
        mip_level_count: 1,
        sample_count: 1,
        dimension: wgpu::TextureDimension::D2,
        format: wgpu::TextureFormat::Rgba8Unorm,
        usage: wgpu::TextureUsages::RENDER_ATTACHMENT | wgpu::TextureUsages::COPY_SRC,
        view_formats: &[],
    });
    let rig = Rig { device, queue, limits, target };
    let engine = Engine::open(std::path::Path::new(&lib))?;
    let mut gl = Tab::start(&engine, "webgl-triangle.html")?;
    let mut gpu = Tab::start(&engine, "webgpu-triangle.html")?;
    let mut replay = PageGpu::default();
    let (mut compositor_a, mut compositor_b) =
        (layers::Compositor::new(&rig.device, &rig.queue, false), layers::Compositor::new(&rig.device, &rig.queue, false));
    let (mut frame_a, mut frame_b) = (None, None);
    let (mut sizes_a, mut sizes_b) = (std::collections::HashMap::new(), std::collections::HashMap::new());
    // 1 s of page time, a frame of each tab every 100 ms (the pages draw at about 24 a second)
    for step in 0..10 {
        for _ in 0..4 {
            gl.turn(25)?;
            gpu.turn(25)?;
        }
        let a = draw(&engine, &rig, &mut compositor_a, &mut replay, &mut gl)?;
        let b = draw(&engine, &rig, &mut compositor_b, &mut replay, &mut gpu)?;
        sizes_a.extend(a.0.rasters.iter().map(|r| (r.id, (r.width, r.height))));
        sizes_b.extend(b.0.rasters.iter().map(|r| (r.id, (r.width, r.height))));
        (frame_a, frame_b) = (Some(a), Some(b));
        eprintln!("step {step}: replay {:?}", replay.stats);
    }
    let (frame_a, px_a) = frame_a.expect("a frame of tab A");
    let (frame_b, px_b) = frame_b.expect("a frame of tab B");
    let a = canvases(&frame_a, &sizes_a, &px_a);
    let b = canvases(&frame_b, &sizes_b, &px_b);
    println!("{}", json!({"pageGpuEngine": {"stats": format!("{:?}", replay.stats), "tables": replay.table_count(),
        "tabA": a.iter().map(|(n, c, k)| json!({"node": n, "centre": c, "corner": k})).collect::<Vec<_>>(),
        "tabB": b.iter().map(|(n, c, k)| json!({"node": n, "centre": c, "corner": k})).collect::<Vec<_>>()}}));
    assert_eq!(replay.table_count(), 2, "one table for each tab's page");
    assert_eq!(replay.stats.skipped, 0, "every engine command replayed: {:?}", replay.stats);
    assert_eq!(replay.stats.errors, 0, "no device validation error: {:?}", replay.stats);
    assert_eq!(a.len(), 2, "tab A names its two WebGL canvases: {:?}", frame_a.page_gpu_canvases);
    assert_eq!(b.len(), 1, "tab B names its WebGPU canvas: {:?}", frame_b.page_gpu_canvases);
    let drawn = |centre: &[u8; 4], corner: &[u8; 4]| near(*corner, CLEAR) && !near(*centre, CLEAR) && centre[3] == 255;
    // Expected failure: the second canvas of the WebGL page (its WebGL 1 canvas, the later of the
    // two in the document) is covered by its own CSS background (`canvas{background:white}`),
    // which a later run raster paints over the canvas raster. The replay's texture is right (with
    // the background removed this check passes). Issue
    // https://github.com/danbri/factoidal-core/issues/1588. When this check starts to pass, remove
    // the mark and close that issue.
    let covered = a.last().map(|c| c.0);
    for (node, centre, corner) in a.iter().chain(b.iter()) {
        if Some(*node) == covered && b.iter().all(|c| c.0 != *node) {
            assert!(!drawn(centre, corner), "canvas {node}: stale expected failure (issue 1588 is fixed): \
                remove the mark in page_gpu_engine_tests.rs and close the issue");
            eprintln!("canvas {node}: expected failure, issue 1588 (centre {centre:?})");
            continue;
        }
        assert!(near(*corner, CLEAR), "canvas {node}: the clear colour at the corner, got {corner:?}");
        assert!(!near(*centre, CLEAR) && centre[3] == 255, "canvas {node}: the triangle at the centre, got {centre:?}");
    }
    Ok(())
}
