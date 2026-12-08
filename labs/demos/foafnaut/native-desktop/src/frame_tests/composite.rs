//! Complete browser frames through the unchanged compositor wire. The metadata
//! check needs the matching engine only; the picture entry point also requires
//! an actual GPU adapter and reports it. Neither claims a native surface test.

use super::*;
use bubblepop_native_core::presentation::AnimationFrame;
use bubblepop_native_core::render::{LayerDeviceState, LayerLimits, LayerRequest};
use bubblepop_native_renderer::frame::Frame;
use bubblepop_native_renderer::layers::{self, CompositeFrame, RasterData};
use std::collections::BTreeMap;

fn browser_metadata(frame: Value) -> Value {
    let mut frame = metadata(frame);
    let fields = frame.as_object_mut().unwrap();
    // Only wire-specific GPU fields differ. All remaining browser fields must
    // match, including unknown future metadata rather than a permissive subset.
    for key in [
        "abi",
        "profile",
        "binding",
        "primitiveCount",
        "tree",
        "checks",
        "wgsl",
        "compositeAbi",
        "clear",
        "rasters",
        "release",
        "compositeSection",
        "compositeOps",
        "compositeSame",
        "compositePolicy",
        "shaderVersion",
        "rasterWgsl",
        "rasterGroupedWgsl",
        "compositeWgsl",
        "compositeFallback",
    ] {
        fields.remove(key);
    }
    frame
}

fn sample(tab: &mut Tab<'_>, now: u64) -> Result<AnimationFrame, Box<dyn Error>> {
    let page_size = tab
        .browser
        .as_ref()
        .unwrap()
        .page_size(&mut tab.page, tab.viewport.size)?;
    let (session, wake) = tab
        .scripting
        .as_mut()
        .ok_or("fixture CSS runtime did not start")?;
    if !wake.presentation.initialized() || wake.presentation.next_wake.is_some_and(|due| due <= now)
    {
        let request = wake.presentation.request(session, now);
        let turn = tab.page.call("", &request, page_size)?;
        let turn = finish_document_turn(&mut tab.page, turn, page_size, tab.document.remote)?;
        check_turn(&turn)?;
        wake.observe(&turn)?;
        wake.presentation.presented();
        if let Some(commands) = turn.get("commands") {
            tab.commands = commands.clone();
        }
    }
    Ok(wake.presentation.frame(now))
}

fn request(
    tab: &mut Tab<'_>,
    step: usize,
    sample: &AnimationFrame,
) -> Result<Value, Box<dyn Error>> {
    let browser = tab.browser.as_ref().unwrap();
    let mut shell = browser.shell().unwrap();
    if step >= 4 {
        shell["loading"] = json!(true);
    }
    if step >= 5 {
        shell["address"] = json!("https://example.test/typed-café");
    }
    if step == 7 {
        shell["findOpen"] = json!(true);
        shell["find"] = json!("paragraph");
    }
    let find = json!({"query":"paragraph","current":0});
    let mut request = browser_frame_request(
        &mut tab.page,
        &tab.document,
        &tab.commands,
        tab.viewport,
        Some(shell),
        (step == 3).then_some(-80),
        FrameDetails {
            link_frame: (step != 15).then_some(browser.link_frame()),
            find: (step == 7).then_some(&find),
            selection: (step == 9).then_some(selection::Selection::All),
            splash: (step == 11).then_some((100, false)),
            diagnostics: step == 0,
            follow_animation: true,
            presented_animation: Some(sample),
            ..Default::default()
        },
    )?;
    request["nativeAnimation"] = json!(true);
    Ok(request)
}

#[test]
#[ignore = "set FOAFNAUT_TEST_ENGINE to the matching browser compositor engine"]
fn browser_composites_preserve_metadata_layout_hits_and_plain_fallbacks()
-> Result<(), Box<dyn Error>> {
    let engine = Engine::open(Path::new(&std::env::var("FOAFNAUT_TEST_ENGINE")?))?;
    exercise(&engine, None)
}

#[test]
#[ignore = "set FOAFNAUT_TEST_ENGINE to the matching browser compositor engine"]
fn browser_host_refusal_retries_once_with_frozen_request_and_final_token()
-> Result<(), Box<dyn Error>> {
    let engine = Engine::open(Path::new(&std::env::var("FOAFNAUT_TEST_ENGINE")?))?;
    const SOURCE: &str = "<style>body{margin:0}a{display:block;height:30px}p{height:700px} @keyframes motion{from{transform:translateX(0px)}to{transform:translateX(80px)}} #moving{animation:motion 0.128s linear forwards}</style><a href='/first'>First link</a><svg width='180' height='100'><rect id='moving' width='60' height='60' fill='blue'/></svg><p>Long page</p>";
    let viewport = Viewport {
        size: [480, 360],
        backing_scale: 1,
        text_scale: None,
    };
    let facts = LayerRequest {
        enabled: true,
        have: Vec::new(),
        shaders: 0,
        shader_kinds: Vec::new(),
        canvas_images: Vec::new(),
        canvas_shaders: 0,
        limits: LayerLimits {
            texture_dimension: Some(8192),
            layer_bytes: layers::LAYER_BUDGET_BYTES,
            page_bytes: layers::PAGE_BUDGET_BYTES,
            device: None,
        },
    };
    // The first run accepts the retry; the second rejects it, proving that the
    // same production boundary cannot make a third request or invent success.
    for refuse_plain in [false, true] {
        let mut tab = Tab::new(
            &engine,
            engine.session()?,
            Document::embedded(SOURCE, "https://example.test/refusal"),
            None,
            true,
            viewport,
        )?;
        let clock = tab
            .scripting
            .as_ref()
            .ok_or("fixture CSS runtime")?
            .1
            .presentation
            .clock;
        let animation = sample(&mut tab, clock)?;
        let mut original = request(&mut tab, 3, &animation)?;
        original["wheelMotion"] = json!(-8);
        assert!(original["timelineMs"].is_u64());
        assert!(original["shell"].is_object());
        let requested_token = tab.browser.as_ref().unwrap().link_frame();
        let mut attempts = Vec::new();
        let result = with_browser_frame_retry(original.clone(), &facts, None, |request, plain| {
            let frame = tab
                .document
                .render_frame(&mut tab.page, request, viewport.size)?;
            check_frame_links(&frame.header, Some(requested_token))?;
            assert_eq!(matches!(&frame.payload, Payload::Plain(_)), plain);
            attempts.push((plain, request.clone(), frame.header.clone()));
            if !plain || refuse_plain {
                Err(
                    Box::new(FrameRefusal("injected after real packet decode".into()))
                        as Box<dyn Error>,
                )
            } else {
                Ok(frame)
            }
        });
        assert_eq!(
            attempts.len(),
            2,
            "exactly one retry even if that retry refuses"
        );
        assert!(!attempts[0].0);
        assert!(attempts[1].0);
        for (index, (_, sent, _)) in attempts.iter().enumerate() {
            assert_eq!(
                sent["compositeLayers"],
                json!(if index == 0 { 1 } else { 0 })
            );
            let mut frozen = sent.clone();
            for field in [
                "compositeLayers",
                "compositeHave",
                "compositeShaders",
                "layerLimits",
                "compositeRefused",
            ] {
                frozen.as_object_mut().unwrap().remove(field);
            }
            assert_eq!(
                frozen, original,
                "no time, wheel, shell or source resampling"
            );
        }
        let first = &attempts[0].2;
        let final_header = &attempts[1].2;
        assert_ne!(first["nativeLinkFrame"], final_header["nativeLinkFrame"]);
        assert_eq!(first["scrollPosition"], final_header["scrollPosition"]);
        assert!(
            final_header["scrollPosition"]
                .as_u64()
                .is_some_and(|scroll| scroll > 0)
        );
        assert_eq!(tab.browser.as_ref().unwrap().link_frame(), requested_token);
        if refuse_plain {
            let error = match result {
                Err(error) => error,
                Ok(_) => panic!("a refused plain retry must remain an error"),
            };
            assert!(error.downcast_ref::<FrameRefusal>().is_some());
        } else {
            assert_eq!(
                result?.header, *final_header,
                "only the final header may be committed"
            );
        }
    }
    Ok(())
}

#[test]
fn browser_frame_retry_does_not_retry_an_unrelated_error() -> Result<(), Box<dyn Error>> {
    let facts = LayerRequest {
        enabled: true,
        have: Vec::new(),
        shaders: 0,
        shader_kinds: Vec::new(),
        canvas_images: Vec::new(),
        canvas_shaders: 0,
        limits: LayerLimits {
            texture_dimension: None,
            layer_bytes: 0,
            page_bytes: 0,
            device: None,
        },
    };
    let mut attempts = 0;
    let result: Result<(), Box<dyn Error>> = with_browser_frame_retry(
        json!({"url":"https://example.test/"}),
        &facts,
        None,
        |_, plain| {
            attempts += 1;
            assert!(!plain);
            Err("invalid source packet".into())
        },
    );
    assert_eq!(attempts, 1);
    assert_eq!(result.unwrap_err().to_string(), "invalid source packet");
    Ok(())
}

pub(crate) fn check_browser_compositor_pixels() -> Result<(), Box<dyn Error>> {
    let engine = Engine::open(Path::new(&std::env::var("FOAFNAUT_TEST_ENGINE")?))?;
    let mut gpu = Offscreen::new()?; // no adapter is an error, never a passing skip
    exercise(&engine, Some(&mut gpu))
}

fn exercise(engine: &Engine, mut gpu: Option<&mut Offscreen>) -> Result<(), Box<dyn Error>> {
    for (name, content, supported) in [
        (
            "mixed SVG",
            "<svg width='180' height='70'><rect id='moving' width='60' height='30' fill='blue'/></svg>",
            true,
        ),
        (
            "HTML fallback",
            "<div id='moving' style='width:60px;height:30px;background:blue'></div>",
            false,
        ),
    ] {
        for scale in [1, 2] {
            if let Some(gpu) = gpu.as_deref_mut() {
                gpu.reset();
            }
            let source = format!(
                "<style>body{{margin:0}}p{{height:160.25px;margin:0;font-size:13.375px}} a{{display:block;height:30px}} @keyframes motion{{from{{transform:translateX(0px)}}to{{transform:translateX(80px)}}}} #moving{{animation:motion 0.128s linear forwards}}</style><a href='/first'>Café link</a>{content}<p>First paragraph</p><p>Second paragraph</p><a href='/last'>Last link</a><script>console.log('browser fixture')</script>"
            );
            let viewport = Viewport {
                size: [480 * scale, 360 * scale],
                backing_scale: scale,
                text_scale: None,
            };
            let make = || {
                Tab::new(
                    engine,
                    engine.session()?,
                    Document::internal(source.clone(), "https://example.test/composite".into()),
                    None,
                    true,
                    viewport,
                )
            };
            let mut plain = make()?;
            let mut layered = make()?;
            let plain_clock = plain
                .scripting
                .as_ref()
                .ok_or("plain runtime")?
                .1
                .presentation
                .clock;
            let layered_clock = layered
                .scripting
                .as_ref()
                .ok_or("layered runtime")?
                .1
                .presentation
                .clock;
            assert_eq!(plain_clock, layered_clock);
            let mut held = BTreeMap::<u32, RasterData>::new();
            let mut shaders = 0;
            let mut composites = 0;
            let mut positive_link = false;
            // Repeat, animation, scroll, chrome-only changes, resize, each mark
            // fallback followed by recovery, policy fallback, and link modes.
            for step in 0..17 {
                let elapsed = if step <= 1 { 0 } else { 128 };
                if step == 6 {
                    let next = Viewport {
                        size: [640 * scale, 400 * scale],
                        ..viewport
                    };
                    plain.resize(engine, next)?;
                    layered.resize(engine, next)?;
                }
                let plain_sample = sample(&mut plain, plain_clock + elapsed)?;
                let layered_sample = sample(&mut layered, layered_clock + elapsed)?;
                let plain_request = request(&mut plain, step, &plain_sample)?;
                let mut layered_request = request(&mut layered, step, &layered_sample)?;
                let facts = LayerRequest {
                    enabled: true,
                    have: held.keys().copied().collect(),
                    shaders,
                    shader_kinds: Vec::new(),
                    canvas_images: Vec::new(),
                    canvas_shaders: 0,
                    limits: LayerLimits {
                        texture_dimension: Some(8192),
                        layer_bytes: layers::LAYER_BUDGET_BYTES,
                        page_bytes: layers::PAGE_BUDGET_BYTES,
                        device: (step == 13).then_some(LayerDeviceState {
                            memory_available_bytes: 0,
                            memory_warning: true,
                            low_power_mode: false,
                            thermal_state: 0,
                        }),
                    },
                };
                facts.augment(&mut layered_request, RequestKind::Render, None)?;
                let size = layered.viewport.size;
                let reference = plain
                    .document
                    .request(&mut plain.page, &plain_request, size)?;
                let (frame, layout) = layered.document.with_frame(
                    &mut layered.page,
                    &layered_request,
                    size,
                    |packet| {
                        let (header, sections) = frame_packet::decode_packet(packet)?;
                        let layout = Layout::decode(&header, &sections)?;
                        // All extra sections are checked while the packet is held.
                        Ok((Frame::from_sections(header, &sections)?, layout))
                    },
                )?;
                layout.compare(&reference["webRender"])?;
                assert_eq!(
                    browser_metadata(frame.header.clone()),
                    browser_metadata(reference.clone()),
                    "{name}, scale {scale}, step {step}"
                );
                let marks = matches!(step, 7 | 9 | 11);
                let expect_composite = supported && !marks && step != 13;
                match &frame.payload {
                    Payload::Composite(composite) => {
                        assert!(
                            expect_composite,
                            "{name} unexpectedly composited step {step}"
                        );
                        composites += 1;
                        for id in &composite.release {
                            held.remove(id);
                        }
                        for raster in &composite.rasters {
                            held.insert(raster.id, raster.clone());
                        }
                        assert!(
                            composite.ops.iter().all(|op| held.contains_key(&op.raster)),
                            "unheld raster"
                        );
                        shaders = composite.shader_version;
                        if let Some(gpu) = gpu.as_deref_mut() {
                            let mut cpu = plain_request.clone();
                            cpu["cpu"] = json!(true);
                            // Do not issue another native token in the reference session.
                            cpu.as_object_mut().unwrap().remove("nativeLinkFrame");
                            let pixels = plain.document.with_frame(
                                &mut plain.page,
                                &cpu,
                                size,
                                |packet| {
                                    let (header, sections) = frame_packet::decode_packet(packet)?;
                                    let index = header["pixelsSection"]
                                        .as_u64()
                                        .ok_or("missing CPU pixels")?
                                        as usize;
                                    Ok(sections.get(index).ok_or("invalid CPU pixels")?.to_vec())
                                },
                            )?;
                            let page_size = plain
                                .browser
                                .as_ref()
                                .unwrap()
                                .page_size(&mut plain.page, size)?;
                            gpu.compare(engine, composite, &pixels, size[1] - page_size[1], step)?;
                            assert_eq!(
                                gpu.compositor.cache.have(),
                                held.keys().copied().collect::<Vec<_>>()
                            );
                        }
                    }
                    Payload::Plain(scene) => {
                        assert!(
                            !expect_composite,
                            "{name}, scale {scale}, step {step}: {:?}",
                            frame.header["compositeFallback"]
                        );
                        same_scene(&reference, scene)?;
                        let reasons = layers::fallback_reasons(&frame.header)
                            .ok_or("fallback without a reason")?;
                        if marks {
                            assert!(reasons.iter().any(|reason| reason == "marks"));
                        }
                        if step == 13 {
                            assert!(reasons.iter().any(|reason| reason == "memory-constrained"));
                            held.clear();
                            if let Some(gpu) = gpu.as_deref_mut() {
                                gpu.compositor.forget_all();
                            }
                        }
                    }
                }
                plain
                    .browser
                    .as_mut()
                    .unwrap()
                    .rendered_scroll(reference["scrollPosition"].as_u64());
                layered
                    .browser
                    .as_mut()
                    .unwrap()
                    .rendered_scroll(frame.header["scrollPosition"].as_u64());
                if step != 15 {
                    let a = reference["nativeLinkFrame"]
                        .as_u64()
                        .ok_or("plain link token")?;
                    let b = frame.header["nativeLinkFrame"]
                        .as_u64()
                        .ok_or("composite link token")?;
                    for (x, y) in [(10, 10), (10, 50), (30, 100), (100, 220)] {
                        let x = x * scale as i32;
                        let y = y * scale as i32;
                        let actual = layered.page.native_link_hit(b, x, y)?;
                        assert_eq!(
                            actual,
                            plain.page.native_link_hit(a, x, y)?,
                            "{name}, step {step}, hit {x},{y}"
                        );
                        positive_link |= actual["href"]
                            .as_str()
                            .is_some_and(|href| href.contains("/first"));
                    }
                    plain.browser.as_mut().unwrap().shown(a, size);
                    layered.browser.as_mut().unwrap().shown(b, size);
                } else {
                    assert!(
                        !layout.links.is_empty(),
                        "inline link mode lost the HTML links"
                    );
                }
            }
            assert!(
                positive_link,
                "the native-hit equality needs a real HTML link control"
            );
            assert_eq!(composites > 0, supported);
        }
    }
    Ok(())
}

struct Offscreen {
    device: wgpu::Device,
    queue: wgpu::Queue,
    limits: DeviceLimits,
    compositor: layers::Compositor,
}

impl Offscreen {
    fn new() -> Result<Self, Box<dyn Error>> {
        let instance = wgpu::Instance::new(wgpu::InstanceDescriptor::new_without_display_handle());
        let adapter =
            pollster::block_on(instance.request_adapter(&wgpu::RequestAdapterOptions::default()))?;
        println!(
            "{}",
            json!({"browserCompositorAdapter":format!("{:?}", adapter.get_info())})
        );
        let (device, queue) =
            pollster::block_on(adapter.request_device(&wgpu::DeviceDescriptor {
                required_limits: adapter.limits(),
                ..Default::default()
            }))?;
        let limits = device.limits();
        let limits = DeviceLimits {
            uniform_bytes: u32::try_from(limits.max_uniform_buffer_binding_size)
                .unwrap_or(u32::MAX),
            texture_dimension: limits.max_texture_dimension_2d,
            storage_bytes: u32::try_from(limits.max_storage_buffer_binding_size)
                .unwrap_or(u32::MAX),
            buffer_bytes: u32::try_from(limits.max_buffer_size).unwrap_or(u32::MAX),
        };
        let compositor = layers::Compositor::new(&device, &queue, false);
        Ok(Self {
            device,
            queue,
            limits,
            compositor,
        })
    }

    fn reset(&mut self) {
        self.compositor = layers::Compositor::new(&self.device, &self.queue, false);
    }

    fn compare(
        &mut self,
        engine: &Engine,
        frame: &CompositeFrame,
        reference: &[u8],
        chrome_top: u32,
        step: usize,
    ) -> Result<(), Box<dyn Error>> {
        let target = self.device.create_texture(&wgpu::TextureDescriptor {
            label: Some("complete browser compositor fixture"),
            size: wgpu::Extent3d {
                width: frame.width,
                height: frame.height,
                depth_or_array_layers: 1,
            },
            mip_level_count: 1,
            sample_count: 1,
            dimension: wgpu::TextureDimension::D2,
            format: wgpu::TextureFormat::Rgba8Unorm,
            usage: wgpu::TextureUsages::RENDER_ATTACHMENT | wgpu::TextureUsages::COPY_SRC,
            view_formats: &[],
        });
        self.compositor.prepare(&self.device, frame)?;
        let mut encoder = self.device.create_command_encoder(&Default::default());
        let mut raster_plan = None;
        for raster in &frame.rasters {
            let plan = gpu::raster_plan(
                engine,
                &self.limits,
                [raster.width, raster.height],
                raster.data.len().try_into()?,
            )?;
            if let Some(first) = &raster_plan {
                assert_eq!(first, &plan);
            } else {
                raster_plan = Some(plan);
            }
        }
        if let Some(plan) = raster_plan {
            self.compositor.encode_rasters(
                &self.device,
                &self.queue,
                &mut encoder,
                Some(&plan),
                frame,
                false,
            )?;
        }
        let plan = gpu::composite_plan(
            engine,
            &self.limits,
            c"rgba8unorm",
            [frame.width, frame.height],
            u32::try_from(frame.ops.len().max(1))? * 2 * gpu::COMPOSITE_SLOT_FLOATS,
        )?;
        self.compositor.encode_composite(
            &self.device,
            &self.queue,
            &mut encoder,
            &target.create_view(&Default::default()),
            wgpu::TextureFormat::Rgba8Unorm,
            &plan,
            frame,
            false,
        )?;
        self.queue.submit([encoder.finish()]);
        self.compositor.after_submit();
        let actual = gpu::layers_run::read(&self.device, &self.queue, &target);
        assert_eq!(actual.len(), reference.len());
        let whole = gpu::layers_run::compare(&actual, reference, frame.width);
        let split = usize::try_from(chrome_top)? * frame.width as usize * 4;
        let chrome = gpu::layers_run::compare(&actual[..split], &reference[..split], frame.width);
        let page = gpu::layers_run::compare(&actual[split..], &reference[split..], frame.width);
        println!(
            "{}",
            json!({"browserCompositorPicture":{"step":step,"size":[frame.width,frame.height],
            "whole":whole,"chrome":chrome,"page":page,"rule":"existing non-edge pixel gate"}})
        );
        assert_eq!(whole["gate"], "pass");
        assert_eq!(
            chrome["gate"], "pass",
            "the small chrome cannot hide in a whole-page aggregate"
        );
        assert_eq!(page["gate"], "pass");
        if step == 0 {
            let erased = vec![255u8; split];
            assert_eq!(
                gpu::layers_run::compare(&erased, &reference[..split], frame.width)["gate"],
                "fail",
                "missing chrome negative control"
            );
        }
        Ok(())
    }
}
