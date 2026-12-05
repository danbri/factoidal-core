//! Differential checks of the browser's real JSON and binary frame calls.
//! Two sessions receive the same requests: the second call in one session is
//! not an independent reference for its cache and frame-token behaviour.
use crate::*;

pub(crate) mod composite;
mod layout;
mod measure;

use layout::Layout;

fn same_scene(reference: &Value, scene: &Scene) -> Result<(), Box<dyn Error>> {
    let expected: Scene = serde_json::from_value(reference.clone())?;
    assert_eq!(scene.abi, expected.abi);
    assert_eq!(
        [scene.width, scene.height],
        [expected.width, expected.height]
    );
    assert_eq!(scene.wgsl, expected.wgsl);
    assert_eq!(scene.data.len(), expected.data.len(), "scene word count");
    if let Some((index, (actual, expected))) = scene
        .data
        .iter()
        .zip(&expected.data)
        .enumerate()
        .find(|(_, (a, b))| a.to_bits() != b.to_bits())
    {
        return Err(format!(
            "scene word {index}: binary {actual:?} ({:08x}), JSON {expected:?} ({:08x})",
            actual.to_bits(),
            expected.to_bits()
        )
        .into());
    }
    assert_eq!(scene.tiles, expected.tiles);
    Ok(())
}

fn metadata(mut frame: Value) -> Value {
    let fields = frame.as_object_mut().expect("frame object");
    for field in ["data", "tiles", "dataSection", "tilesSection", "layout"] {
        fields.remove(field);
    }
    if let Some(web) = frame.get_mut("webRender").and_then(Value::as_object_mut) {
        for field in ["boxes", "glyphRuns", "links", "layoutSections"] {
            web.remove(field);
        }
    }
    frame
}

fn inspected_frame(
    document: &Document,
    page: &mut Session<'_>,
    request: &Value,
    size: [u32; 2],
) -> Result<(Value, Scene, Layout), Box<dyn Error>> {
    document.with_frame(page, request, size, |packet| {
        let (header, sections) = frame_packet::decode_packet(packet)?;
        let layout = Layout::decode(&header, &sections)?;
        let scene = frame_packet::scene_from_frame(&header, &sections)?;
        Ok((header, scene, layout))
    })
}

fn same_frame(
    reference: &Value,
    actual: &Value,
    scene: &Scene,
    layout: &Layout,
) -> Result<(), Box<dyn Error>> {
    same_scene(reference, scene)?;
    layout.compare(&reference["webRender"])?;
    // These fields are removed only after every array record was checked.
    assert_eq!(metadata(actual.clone()), metadata(reference.clone()));
    Ok(())
}

#[test]
#[ignore = "set FOAFNAUT_TEST_ENGINE to the matching libweb-render"]
fn browser_binary_frames_preserve_html_svg_chrome_and_hit_state() -> Result<(), Box<dyn Error>> {
    const PAGES: [&str; 3] = [
        "<style>body{margin:0}p{height:160px}</style><p>First paragraph</p><p>Second paragraph</p><a href='/next'>Next</a>",
        "<form action='/search'><label>Search <input name='q' value='browser'></label><button>Go</button></form><p>Editable HTML</p>",
        "<h1>Mixed page</h1><svg width='160' height='100'><rect width='100' height='60' fill='blue'/><circle cx='90' cy='50' r='25' fill='red'/></svg><a href='/next'>HTML link after SVG</a>",
    ];
    let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
    let engine = Engine::open(Path::new(&library))?;
    for html in PAGES {
        for scale in [1, 2] {
            let viewport = Viewport {
                size: [480 * scale, 360 * scale],
                backing_scale: scale,
                text_scale: None,
            };
            let document = Document::embedded(html, "https://example.test/");
            let mut json_page = engine.session()?;
            let mut binary_page = engine.session()?;
            let mut json_browser =
                navigation::Browser::open(&mut json_page, &document.url, Some(1))?;
            let mut binary_browser =
                navigation::Browser::open(&mut binary_page, &document.url, Some(1))?;
            let commands = json!([]);
            let find = json!({"query":"paragraph","current":0});
            // First paint, repeat, wheel, Find, selection, startup overlay, resize.
            for step in 0..7 {
                let viewport = if step == 6 {
                    Viewport {
                        size: [360 * scale, 480 * scale],
                        ..viewport
                    }
                } else {
                    viewport
                };
                let details = |token| FrameDetails {
                    link_frame: Some(token),
                    diagnostics: step == 0,
                    find: (step == 3).then_some(&find),
                    selection: (step == 4).then_some(selection::Selection::All),
                    splash: (step == 5).then_some((100, false)),
                    follow_animation: true,
                    animation_time: Some(0),
                    ..FrameDetails::default()
                };
                let wheel = (step == 2).then_some(-80);
                let reference = frame_with_shell(
                    &mut json_page,
                    &document,
                    &commands,
                    viewport,
                    json_browser.shell(),
                    wheel,
                    details(json_browser.link_frame()),
                )?;
                let mut request = frame_request(
                    &mut binary_page,
                    &document,
                    &commands,
                    viewport,
                    binary_browser.shell(),
                    wheel,
                    details(binary_browser.link_frame()),
                )?;
                request["layoutSections"] = json!(true);
                let (actual, scene, layout) =
                    inspected_frame(&document, &mut binary_page, &request, viewport.size)?;
                assert!(
                    layout.links.is_empty(),
                    "native hit tokens suppress inline links"
                );
                same_frame(&reference, &actual, &scene, &layout)
                    .map_err(|error| format!("page {html}, scale {scale}, step {step}: {error}"))?;
                let token = actual["nativeLinkFrame"]
                    .as_u64()
                    .ok_or("missing frame token")?;
                assert!(token > 0);
                // The hit map belongs to the presented frame on both transports.
                assert_eq!(
                    json_page.native_link_hit(token, 10, 10)?,
                    binary_page.native_link_hit(token, 10, 10)?,
                );
                json_browser.rendered_scroll(reference["scrollPosition"].as_u64());
                binary_browser.rendered_scroll(actual["scrollPosition"].as_u64());
                json_browser.shown(token, viewport.size);
                binary_browser.shown(token, viewport.size);
            }
        }
    }
    Ok(())
}

#[test]
#[ignore = "set FOAFNAUT_TEST_ENGINE to the matching libweb-render"]
fn production_browser_binary_frames_request_layout_sections() -> Result<(), Box<dyn Error>> {
    let engine = Engine::open(Path::new(&std::env::var("FOAFNAUT_TEST_ENGINE")?))?;
    let document = Document::embedded(
        "<p>Browser transport</p><a href='/next'>Next</a>",
        "https://example.test/",
    );
    let mut page = engine.session()?;
    let browser = navigation::Browser::open(&mut page, &document.url, Some(1))?;
    let (header, scene) = binary_frame_with_shell(
        &mut page,
        &document,
        &json!([]),
        Viewport::unscaled([480, 360]),
        browser.shell(),
        None,
        FrameDetails {
            link_frame: Some(0),
            ..FrameDetails::default()
        },
    )?;
    assert!(!scene.data.is_empty());
    assert_eq!(header["webRender"]["layoutSections"], true);
    assert!(header["layout"]["section"].is_u64());
    assert!(header["layout"]["strings"].is_u64());
    assert!(
        header["nativeLinkFrame"]
            .as_u64()
            .is_some_and(|token| token > 0)
    );
    for field in ["boxes", "glyphRuns", "links"] {
        assert!(
            header["webRender"].get(field).is_none(),
            "production retained JSON {field}"
        );
    }
    Ok(())
}

fn fractional_layout_document() -> Document {
    let paragraphs = (0..18)
        .map(|index| format!(
            "<p class='row'>Café {index} <span>several text runs</span> <a href='/café/{index}?q=🙂'>Crème brûlée {index}</a></p>"
        ))
        .collect::<String>();
    Document::internal(
        format!(
            "<style>body{{margin:0}} .row{{height:180.25px;margin:0 0 0 0.125px;font-size:13.375px}} span{{font-size:11.125px}} a{{display:block;width:180.375px;height:22.5px}}</style>{paragraphs}"
        ),
        "https://example.test/fractional".to_owned(),
    )
}

#[test]
#[ignore = "set FOAFNAUT_TEST_ENGINE to the matching libweb-render"]
fn browser_cpu_layout_sections_follow_the_pixel_section() -> Result<(), Box<dyn Error>> {
    let engine = Engine::open(Path::new(&std::env::var("FOAFNAUT_TEST_ENGINE")?))?;
    let document = Document::embedded(
        "<style>body{margin:0}a{display:block;width:20.5px;height:10.25px;background:red}</style><a href='/next'></a>",
        "https://example.test/cpu-sections",
    );
    let viewport = Viewport::unscaled([96, 128]);
    let mut json_page = engine.session()?;
    let mut binary_page = engine.session()?;
    let mut requests = Vec::new();
    for page in [&mut json_page, &mut binary_page] {
        let browser = navigation::Browser::open(page, &document.url, Some(1))?;
        requests.push(frame_request(
            page,
            &document,
            &json!([]),
            viewport,
            browser.shell(),
            None,
            FrameDetails::default(),
        )?);
    }
    let reference = document.request(&mut json_page, &requests[0], viewport.size)?;
    requests[1]["layoutSections"] = json!(true);
    requests[1]["cpu"] = json!(true);
    document.with_frame(&mut binary_page, &requests[1], viewport.size, |packet| {
        let (mut header, sections) = frame_packet::decode_packet(packet)?;
        let pixel_index = usize::try_from(
            header["pixelsSection"]
                .as_u64()
                .ok_or("missing CPU pixels")?,
        )?;
        assert_eq!(
            sections
                .get(pixel_index)
                .ok_or("invalid CPU pixel section")?
                .len(),
            96 * 128 * 4
        );
        assert!(header["layout"]["section"].as_u64().unwrap() > pixel_index as u64);
        let layout = Layout::decode(&header, &sections)?;
        let scene = frame_packet::scene_from_frame(&header, &sections)?;
        // Pixel payload is the extra transport requested above. The GPU scene,
        // every layout field and the remaining metadata retain the plain values.
        header.as_object_mut().unwrap().remove("pixelsSection");
        same_frame(&reference, &header, &scene, &layout)
    })
}

#[test]
#[ignore = "set FOAFNAUT_TEST_ENGINE to the matching libweb-render"]
fn browser_layout_sections_survive_cache_shell_and_link_mode_changes() -> Result<(), Box<dyn Error>>
{
    let engine = Engine::open(Path::new(&std::env::var("FOAFNAUT_TEST_ENGINE")?))?;
    let document = fractional_layout_document();
    for scale in [1, 2] {
        let viewport = Viewport {
            size: [480 * scale, 360 * scale],
            backing_scale: scale,
            text_scale: None,
        };
        let mut json_page = engine.session()?;
        let mut binary_page = engine.session()?;
        let json_browser = navigation::Browser::open(&mut json_page, &document.url, Some(scale))?;
        let binary_browser =
            navigation::Browser::open(&mut binary_page, &document.url, Some(scale))?;
        let mut json_token = 0;
        let mut binary_token = 0;
        let mut last_hits: Vec<([i32; 2], Value)> = Vec::new();
        // A layers frame at band top 0 used to collide with the plain layout's
        // (serial, 0) key. Chrome/scroll changes also leave its layout unchanged.
        for (label, has_shell, scroll, loading, layers, native_links) in [
            ("prime top band", true, 0, false, true, false),
            ("plain after band", true, 0, false, false, false),
            ("repeat plain", true, 0, false, false, false),
            ("scroll", true, 80, false, false, false),
            ("chrome only", true, 80, true, false, false),
            ("prime later band", true, 1600, false, true, false),
            ("plain after later band", true, 1600, false, false, false),
            ("shell free", false, 0, false, false, false),
            ("inline links", true, 80, false, false, false),
            ("native links", true, 80, false, false, true),
            ("inline links again", true, 80, false, false, false),
            ("native links again", true, 80, false, false, true),
            ("shell free again", false, 0, false, false, false),
        ] {
            let shell = |browser: &navigation::Browser| {
                has_shell.then(|| {
                    let mut shell = browser.shell().unwrap();
                    shell["scroll"] = json!(scroll * scale);
                    shell["loading"] = json!(loading);
                    shell
                })
            };
            let mut json_request = frame_request(
                &mut json_page,
                &document,
                &json!([]),
                viewport,
                shell(&json_browser),
                None,
                FrameDetails {
                    link_frame: native_links.then_some(json_token),
                    ..FrameDetails::default()
                },
            )?;
            let mut binary_request = frame_request(
                &mut binary_page,
                &document,
                &json!([]),
                viewport,
                shell(&binary_browser),
                None,
                FrameDetails {
                    link_frame: native_links.then_some(binary_token),
                    ..FrameDetails::default()
                },
            )?;
            binary_request["layoutSections"] = json!(true);
            if layers {
                json_request["layoutSections"] = json!(true);
                json_request["layers"] = json!(true);
                binary_request["layers"] = json!(true);
                for (page, request) in [
                    (&mut json_page, &json_request),
                    (&mut binary_page, &binary_request),
                ] {
                    document.with_frame(page, request, viewport.size, |packet| {
                        let (header, _) = frame_packet::decode_packet(packet)?;
                        assert!(header["page"].is_object(), "{label}: no page layer");
                        assert!(
                            header["layout"].is_object(),
                            "{label}: no layout-cache prime"
                        );
                        Ok(())
                    })?;
                }
                continue;
            }
            let reference = document.request(&mut json_page, &json_request, viewport.size)?;
            let (actual, scene, layout) =
                inspected_frame(&document, &mut binary_page, &binary_request, viewport.size)?;
            same_frame(&reference, &actual, &scene, &layout)
                .map_err(|error| format!("{label}, scale {scale}: {error}"))?;
            assert!(
                layout
                    .boxes
                    .iter()
                    .any(|record| record.rect.iter().any(|number| number.fract() != 0.0)),
                "fixture must contain fractional boxes"
            );
            assert!(
                layout.runs.len() > 1,
                "fixture must contain several glyph runs"
            );
            assert!(
                layout.runs.iter().any(|run| !run.text.is_ascii()),
                "fixture must exercise UTF-8 run text"
            );
            if native_links {
                assert!(layout.links.is_empty());
                json_token = reference["nativeLinkFrame"]
                    .as_u64()
                    .ok_or("JSON frame has no link token")?;
                binary_token = actual["nativeLinkFrame"]
                    .as_u64()
                    .ok_or("binary frame has no link token")?;
                assert!(
                    !last_hits.is_empty(),
                    "fixture must have a visible link at this scroll"
                );
                for (point, expected) in &last_hits {
                    let a = json_page.native_link_hit(json_token, point[0], point[1])?;
                    let b = binary_page.native_link_hit(binary_token, point[0], point[1])?;
                    assert_eq!(&a, expected, "{label}: JSON native hit at {point:?}");
                    assert_eq!(b, a, "{label}: binary native hit at {point:?}");
                }
            } else {
                assert!(!layout.links.is_empty());
                last_hits = layout
                    .links
                    .iter()
                    .filter_map(|link| {
                        let [x, y, width, height] = link.rect;
                        let point = [
                            (x + width / 2.0).round() as i32,
                            (y + height / 2.0).round() as i32,
                        ];
                        (width > 2.0
                            && height > 2.0
                            && point[0] >= 0
                            && point[0] < viewport.size[0] as i32
                            && point[1] >= viewport.size[1] as i32 / 2
                            && point[1] < viewport.size[1] as i32)
                            .then(|| (point, json!({"sourceNode":link.source,"href":link.href})))
                    })
                    .collect();
            }
        }
    }
    Ok(())
}

/// Exercise both sides of the engine's animation decision. Transform/opacity
/// may use its compositor snapshot; a width animation must still receive the
/// values sampled by a presentation turn. Both keep ordinary browser chrome.
#[test]
#[ignore = "set FOAFNAUT_TEST_ENGINE to the matching libweb-render"]
fn browser_presentation_animates_html_and_svg_with_layout_fallback() -> Result<(), Box<dyn Error>> {
    use bubblepop_native_core::presentation::ScriptPresentation;

    let engine = Engine::open(Path::new(&std::env::var("FOAFNAUT_TEST_ENGINE")?))?;
    let cases = [
        (
            "HTML transform",
            "transform:translateX(0px)",
            "transform:translateX(80px)",
            "<div id='box' style='width:80px;height:40px;background:blue'>Moving text</div>",
        ),
        (
            "SVG opacity",
            "opacity:1",
            "opacity:0.25",
            "<svg width='160' height='100'><rect id='box' width='80' height='60' fill='blue'/></svg>",
        ),
        (
            "HTML layout",
            "width:40px",
            "width:140px",
            "<div id='box' style='width:40px;height:40px;background:blue'></div>",
        ),
    ];
    for (name, from, to, content) in cases {
        let source = format!(
            "<style>body {{ margin:0 }} @keyframes motion {{ from {{ {from} }} to {{ {to} }} }} #box {{ animation:motion 1s linear forwards }}</style>{content}<a href='/next'>A normal link</a><script>console.log('started')</script>"
        );
        let mut document = Document::internal(source, "https://example.test/animation".into());
        let viewport = Viewport::unscaled([480, 360]);
        let mut page = engine.session()?;
        let mut browser = navigation::Browser::open(&mut page, &document.url, Some(1))?;
        let mut json_page = engine.session()?;
        let mut json_browser = navigation::Browser::open(&mut json_page, &document.url, Some(1))?;
        let start = start_document(&mut page, &mut document, 1, false, viewport)?
            .ok_or("animation fixture did not start")?;
        let json_start = start_document(&mut json_page, &mut document, 1, false, viewport)?
            .ok_or("JSON animation fixture did not start")?;
        check_turn(&start)?;
        check_turn(&json_start)?;
        let session = start["session"].clone();
        let json_session = json_start["session"].clone();
        let mut commands = start["commands"].clone();
        let mut json_commands = json_start["commands"].clone();
        let mut presentation = ScriptPresentation::new(&start)?;
        let mut json_presentation = ScriptPresentation::new(&json_start)?;
        let start_clock = presentation.clock;
        assert_eq!(start_clock, json_presentation.clock);
        let mut frames = Vec::new();
        let mut initial_target = Value::Null;
        // Follow engine wakes at display cadence. A single artificial jump of
        // 500ms coalesces pending animation-frame callbacks; it does not model
        // the browser loop for layout-affecting animations.
        for ms in (0..=1024).step_by(16) {
            let now = start_clock + ms;
            if !presentation.initialized() || presentation.next_wake.is_some_and(|due| now >= due) {
                let turn = page.call("", &presentation.request(&session, now), viewport.size)?;
                check_turn(&turn)?;
                presentation.observe(&turn)?;
                presentation.presented();
                if let Some(updated) = turn.get("commands") {
                    commands = updated.clone();
                }
            }
            if !json_presentation.initialized()
                || json_presentation.next_wake.is_some_and(|due| now >= due)
            {
                let turn = json_page.call(
                    "",
                    &json_presentation.request(&json_session, now),
                    viewport.size,
                )?;
                check_turn(&turn)?;
                json_presentation.observe(&turn)?;
                json_presentation.presented();
                if let Some(updated) = turn.get("commands") {
                    json_commands = updated.clone();
                }
            }
            let mut request = frame_request(
                &mut page,
                &document,
                &commands,
                viewport,
                browser.shell(),
                None,
                FrameDetails {
                    link_frame: Some(browser.link_frame()),
                    follow_animation: true,
                    ..FrameDetails::default()
                },
            )?;
            let sampled = presentation.frame(now);
            sampled.fields(&mut request);
            request["layoutSections"] = json!(true);
            let mut json_request = frame_request(
                &mut json_page,
                &document,
                &json_commands,
                viewport,
                json_browser.shell(),
                None,
                FrameDetails {
                    link_frame: Some(json_browser.link_frame()),
                    follow_animation: true,
                    ..FrameDetails::default()
                },
            )?;
            json_presentation.frame(now).fields(&mut json_request);
            let reference = document.request(&mut json_page, &json_request, viewport.size)?;
            let (receipt, scene, layout) =
                inspected_frame(&document, &mut page, &request, viewport.size)?;
            same_frame(&reference, &receipt, &scene, &layout)
                .map_err(|error| format!("{name}, {ms}ms: {error}"))?;
            check_frame_links(&reference, Some(json_browser.link_frame()))?;
            check_frame_links(&receipt, Some(browser.link_frame()))?;
            let token = receipt["nativeLinkFrame"]
                .as_u64()
                .ok_or("missing frame token")?;
            browser.shown(token, viewport.size);
            json_browser.shown(
                reference["nativeLinkFrame"]
                    .as_u64()
                    .ok_or("JSON frame has no link token")?,
                viewport.size,
            );
            if name == "HTML layout" {
                let hit = |page: &mut Session<'_>, point, animation| {
                    presented_node_at(
                        page,
                        &document,
                        &commands,
                        viewport,
                        browser.displayed_shell(),
                        point,
                        animation,
                    )
                };
                if ms == 0 {
                    initial_target = hit(&mut page, [10, 50], &sampled)?["node"].clone();
                    assert!(initial_target.is_u64(), "initial HTML target");
                } else if ms == 512 {
                    // The expanded part was not inside the original 40px box.
                    // The pointer must use the exact sample that was shown.
                    assert_eq!(hit(&mut page, [70, 50], &sampled)?["node"], initial_target);
                    assert_ne!(
                        hit(&mut page, [70, 50], &Default::default())?["node"],
                        initial_target
                    );
                }
            }
            if ms % 512 == 0 {
                frames.push(scene.data);
            }
        }
        assert!(frames[0] != frames[1], "{name} did not change at 512ms");
        assert!(
            frames[1] != frames[2],
            "{name} did not change again by 1024ms"
        );
    }
    Ok(())
}
