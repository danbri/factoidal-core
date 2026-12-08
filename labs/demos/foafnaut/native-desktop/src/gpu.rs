// The platform host uses the one shared GPU executor. Engine-loading integration
// tests stay here; pure GPU, shader, plan and cache tests live with that executor.
pub use bubblepop_native_renderer::gpu::*;

#[cfg(test)]
use crate::engine::{DeviceLimits, Engine};
#[cfg(test)]
use crate::layers;
#[cfg(test)]
use std::time::Instant;
#[cfg(test)]
type Result<T> = bubblepop_native_core::Result<T>;
#[cfg(test)]
fn ms_since(start: Instant) -> f64 {
    start.elapsed().as_secs_f64() * 1000.0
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
/// directory for the RGBA images of both paths at each sample), FOAFNAUT_LAYERS_GPU_CANVAS=1 (page
/// canvases drawn by the GPU, contract 9.12, against the plain session's CPU raster).
/// One JSON line for each sample and one for the run, on standard output.
#[cfg(test)]
pub(crate) mod layers_run {
    use super::*;
    use serde_json::{Value, json};
    use std::collections::BTreeMap;

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE; requires a real GPU adapter for the browser picture gate"]
    fn browser_compositor_picture_gate() -> Result<()> {
        crate::frame_tests::composite::check_browser_compositor_pixels()
    }

    fn env(name: &str) -> Option<String> {
        std::env::var(name).ok().filter(|v| !v.is_empty())
    }

    /// FOAFNAUT_LAYERS_TURN_LOG=N: one line for each script turn of N ms or more, with the
    /// fields of the phone's `bubblepopTurn` line (instructions, stepsPerMs, clock, nextWake).
    fn turn_log(kind: &str, begin: std::time::Instant, turn: &Value) {
        let Some(limit) = env("FOAFNAUT_LAYERS_TURN_LOG").and_then(|v| v.parse::<f64>().ok())
        else {
            return;
        };
        let ms = begin.elapsed().as_secs_f64() * 1000.0;
        if ms < limit {
            return;
        }
        let steps = turn["instructions"].as_f64();
        println!(
            "{}",
            json!({"layersTurn": kind, "ms": (ms * 10.0).round() / 10.0, "instructions": steps,
            "stepsPerMs": steps.map(|s| (s / ms.max(1e-9)).round()), "clock": turn["clock"],
            "nextWake": turn["nextWake"], "changed": turn["changed"], "error": turn["error"],
            "ns": turn["ns"], "layouts": turn["layouts"], "layoutWhy": turn["layoutWhy"],
            "wholeStyles": turn["wholeStyles"], "wholeWhy": turn["wholeWhy"], "partStyles": turn["partStyles"],
            "tasks": turn["tasks"], "timers": turn["timers"], "jobs": turn["jobs"], "reads": turn["reads"],
            "readOps": turn["readOps"], "commandCount": turn["commandCount"], "frames": turn["frames"]})
        );
    }

    use bubblepop_native_core::frame_packet::decode_packet as split;

    pub(crate) fn read(
        device: &wgpu::Device,
        queue: &wgpu::Queue,
        texture: &wgpu::Texture,
    ) -> Vec<u8> {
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
        let mut out = Vec::with_capacity((width * height * 4) as usize);
        for y in 0..height {
            let at = (y * row) as usize;
            out.extend_from_slice(&view[at..at + (width * 4) as usize]);
        }
        out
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
                let d = (0..4)
                    .map(|k| composite[i + k].abs_diff(plain[i + k]))
                    .max()
                    .unwrap_or(0);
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

    pub(crate) fn compare(a: &[u8], b: &[u8], width: u32) -> Value {
        let mut over = [0u64; 3];
        let mut largest = 0u8;
        let (mut run, mut longest) = (0u64, 0u64);
        for (i, (p, q)) in a
            .as_chunks::<4>()
            .0
            .iter()
            .zip(b.as_chunks::<4>().0.iter())
            .enumerate()
        {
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
                eprintln!(
                    "warning: FOAFNAUT_LAYERS_PERMIT_AUDIO=1 sends dangerouslyPermitAudio: true"
                );
                request["dangerouslyPermitAudio"] = json!(true);
            }
            let begin = std::time::Instant::now();
            let start = session.call(html, &request, size)?;
            turn_log("start", begin, &start);
            Ok(Self {
                session,
                script: start["session"].clone(),
                commands: start.get("commands").cloned(),
                animated: None,
                first: true,
                extra: json!({}),
            })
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
            let turn = self.session.call(
                "",
                &json!({"op": "scriptSession", "action": "actions",
                "session": self.script, "zoomUnit": zoom, "actions": actions}),
                size,
            )?;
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
    fn apply_expected(
        failures: &[u64],
        expected: &[ExpectedFailure],
        scale: f64,
    ) -> (Vec<u64>, Vec<u64>, Vec<String>) {
        let here: Vec<&ExpectedFailure> = expected
            .iter()
            .filter(|e| (e.scale - scale).abs() < 1e-9)
            .collect();
        let remaining = failures
            .iter()
            .copied()
            .filter(|t| !here.iter().any(|e| e.at_ms == *t))
            .collect();
        let (mut met, mut stale) = (Vec::new(), Vec::new());
        for e in here {
            if failures.contains(&e.at_ms) {
                met.push(e.at_ms);
            } else {
                stale.push(format!(
                    "the sample at {} ms passes at scale {}: its expected failure is stale; \
                                    remove the mark and update {}",
                    e.at_ms, e.scale, e.issue
                ));
            }
        }
        (remaining, met, stale)
    }

    fn seconds(list: &str) -> Result<Vec<u64>> {
        Ok(list
            .split(',')
            .map(|s| s.trim().parse::<f64>().map(|x| (x * 1000.0).round() as u64))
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
                Ok(entry[key]
                    .as_str()
                    .ok_or_else(|| format!("page entry without {key}: {entry}"))?
                    .to_string())
            };
            let (mut samples, mut edges, mut expected) = (Vec::new(), Vec::new(), Vec::new());
            for x in entry["samples"]
                .as_array()
                .ok_or("page entry without samples")?
            {
                let (at, rule) = match x {
                    Value::Object(o) => (
                        o.get("at").and_then(Value::as_f64),
                        o.get("rule").and_then(Value::as_str),
                    ),
                    _ => (x.as_f64(), None),
                };
                let ms = (at.ok_or_else(|| format!("sample without a time: {x}"))? * 1000.0).round()
                    as u64;
                match rule {
                    None | Some("exact") => {}
                    Some("edges") => edges.push(ms),
                    Some(other) => return Err(format!("sample {x}: unknown rule {other}").into()),
                }
                if let Some(mark) = x.get("expectedFailure") {
                    let scale = mark["scale"]
                        .as_f64()
                        .ok_or_else(|| format!("sample {x}: expectedFailure without scale"))?;
                    let issue = mark["issue"]
                        .as_str()
                        .filter(|u| u.starts_with("https://github.com/"))
                        .ok_or_else(|| {
                            format!("sample {x}: expectedFailure without an issue URL")
                        })?;
                    expected.push(ExpectedFailure {
                        at_ms: ms,
                        scale,
                        issue: issue.to_string(),
                    });
                }
                samples.push(ms);
            }
            let mut actions = Vec::new();
            for item in entry["actions"].as_array().into_iter().flatten() {
                actions.push((
                    item["atMs"].as_u64().ok_or("action without atMs")?,
                    item["actions"].clone(),
                ));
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
                let only: Vec<String> = env("FOAFNAUT_LAYERS_PAGES")
                    .unwrap_or_default()
                    .split(',')
                    .filter(|s| !s.is_empty())
                    .map(String::from)
                    .collect();
                let pages: Vec<PageSpec> = page_set(&path)?
                    .into_iter()
                    .filter(|p| only.is_empty() || only.contains(&p.name))
                    .collect();
                if pages.is_empty() {
                    return Err(
                        format!("no page of {path} is named in FOAFNAUT_LAYERS_PAGES").into(),
                    );
                }
                pages
            }
            None => vec![PageSpec {
                name: "env".into(),
                html_path: env("FOAFNAUT_LAYERS_HTML").unwrap_or_else(|| {
                    concat!(
                        env!("CARGO_MANIFEST_DIR"),
                        "/../../../../tools/ios/pages/foafnaut-ident-cut-paper.html"
                    )
                    .into()
                }),
                points: env("FOAFNAUT_LAYERS_POINTS").unwrap_or_else(|| "402x778".into()),
                samples: seconds(
                    &env("FOAFNAUT_LAYERS_SAMPLES").unwrap_or_else(|| "1.5,3,8,15,24,32".into()),
                )?,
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
                Err(error) => {
                    json!({"page": page.name, "outcome": "fail", "why": error.to_string()})
                }
            };
            println!("{}", json!({"pageOutcome": outcome}));
            let kind = outcome["outcome"].as_str().unwrap_or("fail").to_string();
            if kind == "fail" {
                failed.push(page.name.clone());
            }
            *counts.entry(kind).or_default() += 1;
        }
        println!(
            "{}",
            json!({"pageSet": {"pass": counts.get("pass").copied().unwrap_or(0),
            "fail": counts.get("fail").copied().unwrap_or(0),
            "noLayers": counts.get("no-layers").copied().unwrap_or(0), "pages": pages.len(), "failed": failed}})
        );
        if !failed.is_empty() {
            return Err(format!(
                "layers_run gate: {} of {} pages fail: {failed:?}",
                failed.len(),
                pages.len()
            )
            .into());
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
        let scale: f64 = env("FOAFNAUT_LAYERS_SCALE")
            .unwrap_or_else(|| "3".into())
            .parse()?;
        let step: u32 = env("FOAFNAUT_LAYERS_STEP_MS")
            .unwrap_or_else(|| "25".into())
            .parse()?;
        let out = env("FOAFNAUT_LAYERS_OUT").map(|dir| {
            if page.name == "env" {
                dir
            } else {
                format!("{dir}/{}", page.name)
            }
        });
        // FOAFNAUT_LAYERS_DUMP_AT: times in ms (multiples of the step) at which to print the
        // `layerCount` answer with `layerDump`
        let dump_at: Vec<u64> = env("FOAFNAUT_LAYERS_DUMP_AT")
            .unwrap_or_default()
            .split(',')
            .filter(|s| !s.is_empty())
            .map(str::parse)
            .collect::<std::result::Result<_, _>>()?;
        if let Some(dir) = &out {
            std::fs::create_dir_all(dir)?;
        }
        let (pw, ph) = points.split_once('x').ok_or("points is WxH")?;
        let (pw, ph): (f64, f64) = (pw.parse()?, ph.parse()?);
        let size = [(pw * scale).ceil() as u32, (ph * scale).ceil() as u32];
        let zoom = (scale * 100.0).round() as u32;
        let html = std::fs::read_to_string(&html_path)?;

        let instance = wgpu::Instance::new(wgpu::InstanceDescriptor::new_without_display_handle());
        let adapter =
            pollster::block_on(instance.request_adapter(&wgpu::RequestAdapterOptions::default()))?;
        let info = adapter.get_info();
        let timers = adapter.features().contains(wgpu::Features::TIMESTAMP_QUERY);
        let (device, queue) =
            pollster::block_on(adapter.request_device(&wgpu::DeviceDescriptor {
                required_features: if timers {
                    wgpu::Features::TIMESTAMP_QUERY
                } else {
                    wgpu::Features::empty()
                },
                required_limits: adapter.limits(),
                ..Default::default()
            }))?;
        let limits = device.limits();
        let device_limits = DeviceLimits {
            uniform_bytes: u32::try_from(limits.max_uniform_buffer_binding_size)
                .unwrap_or(u32::MAX),
            texture_dimension: limits.max_texture_dimension_2d,
            storage_bytes: u32::try_from(limits.max_storage_buffer_binding_size)
                .unwrap_or(u32::MAX),
            buffer_bytes: u32::try_from(limits.max_buffer_size).unwrap_or(u32::MAX),
        };
        let target = device.create_texture(&wgpu::TextureDescriptor {
            label: Some("layers run target"),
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
            match t {
                0..=5000 => "0-5s",
                5001..=20000 => "5-20s",
                20001..=25000 => "20-25s",
                _ => "25s-",
            }
        };
        let mut by_part: BTreeMap<&'static str, BTreeMap<String, u64>> = BTreeMap::new();
        let mut texture_peak = 0u64;
        // FOAFNAUT_LAYERS_MEM_AT (ms, default 10000,30000): memory by owner after that frame, and
        // again after `device.poll(Wait)` (what waits for the GPU before it is freed)
        let mem_at: Vec<u64> = env("FOAFNAUT_LAYERS_MEM_AT")
            .unwrap_or_else(|| "10000,30000".into())
            .split(',')
            .filter(|s| !s.is_empty())
            .map(str::parse)
            .collect::<std::result::Result<_, _>>()?;
        // the raster sub-scene bytes uploaded (data and tile sections): in all, and the largest frame
        let (mut scene_bytes_total, mut scene_bytes_frame_max) = (0u64, 0u64);
        let memory = |compositor: &layers::Compositor| -> Value {
            let status = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
            let kb = |key: &str| {
                status
                    .lines()
                    .find(|l| l.starts_with(key))
                    .and_then(|l| l.split_whitespace().nth(1))
                    .and_then(|v| v.parse::<u64>().ok())
            };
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
                // the request contract of the desktop host (native-core `LayerRequest::augment`):
                // page canvases as pixel rasters (contract 9.11), a raster shader for each set of
                // kinds (issue 1495). Without compositeCanvas a canvas page (Particle Rex) gave
                // plain frames (2026-12-08).
                request["compositeCanvas"] = json!(true);
                request["rasterShaderKinds"] = json!(compositor.shader_kinds_have());
                if env("FOAFNAUT_LAYERS_GPU_CANVAS").as_deref() == Some("1") {
                    // page canvases as textures that the GPU draws (contract 9.12, issue 1502):
                    // the plain session's canvas is the CPU raster, the reference
                    request["gpuCanvas"] = json!(true);
                    request["canvasImages"] = json!(compositor.canvas.images());
                    request["canvasShaders"] = json!(compositor.canvas.shader_version());
                }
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
                let reasons = layers::fallback_reasons(&head)
                    .unwrap_or_else(|| vec!["(no compositeFallback field)".into()]);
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
                if reasons.iter().any(|r| {
                    ["memory-constrained", "thermal", "texture-constrained"].contains(&r.as_str())
                }) {
                    // the engine forgot all its rasters (record 8.6): free all textures
                    compositor.forget_all();
                }
                for reason in reasons {
                    *by_part
                        .entry(part_of(t))
                        .or_default()
                        .entry(reason.clone())
                        .or_default() += 1;
                    *fallback.entry(reason).or_default() += 1;
                }
                *by_part
                    .entry(part_of(t))
                    .or_default()
                    .entry("fallback".into())
                    .or_default() += 1;
                drawn = false;
            } else {
                let encoded = (|| -> Result<bool> {
                    let frame = layers::CompositeFrame::decode(&head, &sections)?;
                    let reasons: Vec<String> = head["rasters"]
                        .as_array()
                        .into_iter()
                        .flatten()
                        .map(|r| r["reason"].as_str().unwrap_or("(none)").to_owned())
                        .collect();
                    for reason in &reasons {
                        *by_reason.entry(reason.clone()).or_default() += 1;
                    }
                    let px: u64 = frame
                        .rasters
                        .iter()
                        .map(|r| u64::from(r.width) * u64::from(r.height))
                        .sum();
                    if px > most_raster_px {
                        (most_raster_px, most_raster_ms, most_raster_count) =
                            (px, t, frame.rasters.len());
                    }
                    if dump_at.contains(&t) {
                        // the ops of the frame (raster, affine texture-to-target, opacity, scissor)
                        let ops: Vec<Value> = frame
                            .ops
                            .iter()
                            .map(|op| {
                                json!({"raster": op.raster,
                            "affine": op.affine, "opacity": op.opacity, "scissor": op.scissor})
                            })
                            .collect();
                        let rasters: Vec<Value> = frame.rasters.iter().zip(reasons.iter().map(Some).chain(std::iter::repeat(None)))
                            .map(|(r, reason)| json!({"id": r.id, "size": [r.width, r.height], "reason": reason})).collect();
                        println!("{}", json!({"opsMs": t, "ops": ops, "rasters": rasters}));
                    }
                    let scene_bytes: u64 = frame
                        .rasters
                        .iter()
                        .map(|r| (r.data.len() as u64 + r.tiles.len() as u64) * 4)
                        .sum();
                    scene_bytes_total += scene_bytes;
                    scene_bytes_frame_max = scene_bytes_frame_max.max(scene_bytes);
                    let (raster_timed, composite_timed) = compositor.prepare(&device, &frame)?;
                    if frame.same {
                        compositor.stats.composite_same_frames += 1;
                        return Ok(drawn);
                    }
                    let ops = u32::try_from(frame.ops.len().max(1))?;
                    let composite_plan = composite_plan(
                        &engine,
                        &device_limits,
                        c"rgba8unorm",
                        size,
                        ops * 2 * COMPOSITE_SLOT_FLOATS,
                    )?;
                    let mut raster_plan: Option<layers::RasterPlan> = None;
                    // a pixel raster (9.11, 9.12) has no scene and needs no `svg-layer` plan
                    for raster in frame.rasters.iter().filter(|r| r.pixels.is_none()) {
                        let p = bubblepop_native_renderer::gpu::raster_plan(
                            &engine,
                            &device_limits,
                            [raster.width, raster.height],
                            u32::try_from(raster.data.len())?,
                        )?;
                        match &raster_plan {
                            Some(first) if *first != p => {
                                return Err("svg-layer plans differ between rasters".into());
                            }
                            Some(_) => {}
                            None => raster_plan = Some(p),
                        }
                    }
                    let scope = device.push_error_scope(wgpu::ErrorFilter::Validation);
                    let mut encoder =
                        device.create_command_encoder(&wgpu::CommandEncoderDescriptor::default());
                    compositor.encode_rasters(
                        &device,
                        &queue,
                        &mut encoder,
                        raster_plan.as_ref(),
                        &frame,
                        raster_timed,
                    )?;
                    compositor.encode_composite(
                        &device,
                        &queue,
                        &mut encoder,
                        &view,
                        wgpu::TextureFormat::Rgba8Unorm,
                        &composite_plan,
                        &frame,
                        composite_timed,
                    )?;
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
                        *by_part
                            .entry(part_of(t))
                            .or_default()
                            .entry("composite".into())
                            .or_default() += 1;
                        texture_peak = texture_peak.max(compositor.cache.bytes());
                        pooled_peak =
                            pooled_peak.max(compositor.cache.bytes() + compositor.pool.bytes());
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
                        if layers::is_composite(&plain_head)
                            || !plain_head["dataSection"].is_number()
                        {
                            return Err(format!(
                                "the plain render call at {t} ms gave no plain scene"
                            )
                            .into());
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
                println!(
                    "{}",
                    json!({"memMs": t, "scale": scale, "afterFrame": before, "afterWait": after,
                    "rasterSceneBytesTotal": scene_bytes_total, "rasterSceneBytesFrameMax": scene_bytes_frame_max})
                );
            }
            // a sample time on a fallback frame is compared at the next composite frame
            if samples.contains(&t) && !drawn && pending.is_none() {
                pending = Some(t);
            }
            if samples.contains(&t) || (drawn && pending.is_some()) {
                let asked = if drawn {
                    pending.take().unwrap_or(t)
                } else {
                    t
                };
                let cpu = plain
                    .session
                    .call_bin(&html, &dict_cpu(plain.request(t, zoom)), size)?;
                let (cpu_head, cpu_sections) = split(&cpu)?;
                let pixels = cpu_head["pixelsSection"]
                    .as_u64()
                    .and_then(|k| cpu_sections.get(k as usize).copied());
                let mut line =
                    json!({"sampleMs": asked, "frameMs": t, "scale": scale, "composited": drawn});
                if control {
                    // FOAFNAUT_LAYERS_CONTROL=1: the plain CPU picture of the layered session
                    // against that of the plain session (plain against plain). The two sessions
                    // get the same turns and timeline; a difference here is page state that
                    // does not come from the timeline, and the layers compare is not valid then.
                    let second = layered.session.call_bin(
                        &html,
                        &dict_cpu(layered.request(t, zoom)),
                        size,
                    )?;
                    let (second_head, second_sections) = split(&second)?;
                    let second_pixels = second_head["pixelsSection"]
                        .as_u64()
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
                    Some(_) => {
                        line["compare"] =
                            json!("this frame was not composited (a fallback or an error)")
                    }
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
        // pixel rasters (9.11) and canvas ops drawn by the GPU (9.12)
        summary["pixelUpdates"] = json!(stats.pixel_updates);
        summary["pixelBytes"] = json!(stats.pixel_bytes);
        summary["canvasOps"] = json!(stats.canvas_ops);
        summary["page"] = json!(page.name);
        summary["noLayersCheck"] = json!({"callsOn": calls_on, "callsOff": calls_off, "engineMsOn": ms_on, "engineMsOff": ms_off});
        println!("{summary}");
        let mut outcome = json!({"page": page.name, "compositeFrames": composite_frames,
            "fallbackReasons": summary["fallbackReasons"], "maxOver16Share": max_share, "maxRun16": max_run,
            "callsOn": calls_on, "callsOff": calls_off, "engineMsOn": ms_on, "engineMsOff": ms_off});
        if expect_refused {
            // every refused frame drawn plain, compositeRefused sent for it, layers still on and
            // composite frames after the first refusal
            if errors.is_empty()
                || plain_redraws != errors.len() as u64
                || !layers_on
                || refused_sent < plain_redraws.min(1)
                || composite_after_refused == 0
            {
                return Err(format!(
                    "refused-raster path: errors {}, plain redraws {plain_redraws}, refused sent \
                                    {refused_sent}, composite after {composite_after_refused}",
                    errors.len()
                )
                .into());
            }
            outcome["outcome"] = json!("pass");
            return Ok(outcome);
        }
        let only_no_layers =
            !fallback.is_empty() && fallback.keys().all(|reason| reason == "no-layers");
        if composite_frames == 0 && errors.is_empty() && only_no_layers {
            // NO LAYERS: every frame plain; layers on must cost no more than layers off.
            let limit = ms_off * (1.0 + NO_LAYERS_TIME_MARGIN) + NO_LAYERS_SLACK_MS;
            if calls_on > calls_off || ms_on > limit {
                outcome["outcome"] = json!("fail");
                outcome["why"] = json!(format!(
                    "no layers, but layers on cost more: {calls_on} against {calls_off} \
                    render calls, {ms_on:.0} against {ms_off:.0} ms (limit {limit:.0} ms)"
                ));
            } else {
                outcome["outcome"] = json!("no-layers");
            }
            return Ok(outcome);
        }
        let (gate_failures, expected_met, stale) =
            apply_expected(&gate_failures, &page.expected, scale);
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
            outcome["why"] = json!(format!(
                "picture failures at {gate_failures:?} ms, sample with no composite \
                                frame {pending:?}, composite errors {}",
                errors.len()
            ));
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
                    out[(y * w + x) * 4 + k] =
                        (fg[k] * cover + bg[k] * (1.0 - cover)).round() as u8;
                }
            }
        }
        out
    }

    /// `src` sampled with a linear filter at `x - t` (a raster drawn `t` px to the right).
    fn shifted(src: &[u8], w: usize, t: f64) -> Vec<u8> {
        let mut out = src.to_vec();
        for (i, px) in out.as_chunks_mut::<4>().0.iter_mut().enumerate() {
            let (x, y) = ((i % w) as f64, i / w);
            let u = x - t;
            let (u0, f) = (u.floor(), u - u.floor());
            let at = |c: f64| -> usize { (y * w + (c.clamp(0.0, (w - 1) as f64) as usize)) * 4 };
            for k in 0..3 {
                px[k] = (src[at(u0) + k] as f64 * (1.0 - f) + src[at(u0 + 1.0) + k] as f64 * f)
                    .round() as u8;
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
        ExpectedFailure {
            at_ms,
            scale,
            issue: "https://github.com/danbri/factoidal-core/issues/1396".into(),
        }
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
        assert!(
            stale[0].contains("issues/1396") && stale[0].contains("3000 ms"),
            "{stale:?}"
        );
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
        let gate = concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../../tools/ios/layers-gate-pages.json"
        );
        assert!(
            page_set(gate)
                .expect("gate page set")
                .iter()
                .all(|p| p.expected.is_empty())
        );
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
        let (Ok(dir), Ok(width)) = (
            std::env::var("FOAFNAUT_LAYERS_RULE_DIR"),
            std::env::var("FOAFNAUT_LAYERS_RULE_WIDTH"),
        ) else {
            println!(
                "SKIP rules_on_saved_pictures: FOAFNAUT_LAYERS_RULE_DIR and FOAFNAUT_LAYERS_RULE_WIDTH are not set"
            );
            return Ok(());
        };
        let w: usize = width.parse()?;
        let mut names: Vec<_> = std::fs::read_dir(&dir)?
            .filter_map(|e| e.ok())
            .map(|e| e.file_name().to_string_lossy().to_string())
            .filter(|n| n.starts_with("composite-") && n.ends_with(".rgba"))
            .collect();
        names.sort();
        for name in names {
            let t = &name["composite-".len()..name.len() - ".rgba".len()];
            let composite = std::fs::read(format!("{dir}/{name}"))?;
            let plain = std::fs::read(format!("{dir}/plain-{t}.rgba"))?;
            // shift: every pixel takes the value 2 px to its left (the whole picture moves)
            let mut moved = composite.clone();
            for (i, px) in moved.as_chunks_mut::<4>().0.iter_mut().enumerate() {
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
            for (i, px) in hidden.as_chunks_mut::<4>().0.iter_mut().enumerate() {
                let (x, y) = (i % w, i / w);
                let p = &plain[i * 4..i * 4 + 4];
                if x > w / 3
                    && x < 2 * w / 3
                    && y > h / 3
                    && y < 2 * h / 3
                    && (0..4).any(|k| p[k].abs_diff(bg[k]) > 16)
                {
                    px.copy_from_slice(&bg);
                }
            }
            for (what, image) in [
                ("as drawn", &composite),
                ("moved 2 px", &moved),
                ("layer hidden", &hidden),
            ] {
                let exact = compare(image, &plain, w as u32);
                let edges = compare_edges(image, &plain, w as u32);
                println!(
                    "{}",
                    json!({"picture": name, "case": what, "exact": exact, "edges": edges})
                );
            }
        }
        Ok(())
    }
}
