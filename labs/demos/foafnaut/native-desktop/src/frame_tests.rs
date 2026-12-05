//! Differential checks of the browser's real JSON and binary frame calls.
//! Two sessions receive the same requests: the second call in one session is
//! not an independent reference for its cache and frame-token behaviour.
use crate::*;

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
        .find(|(_, (a, b))| a != b)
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
    for field in ["data", "tiles", "dataSection", "tilesSection"] {
        fields.remove(field);
    }
    frame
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
                let (actual, scene) = binary_frame_with_shell(
                    &mut binary_page,
                    &document,
                    &commands,
                    viewport,
                    binary_browser.shell(),
                    wheel,
                    details(binary_browser.link_frame()),
                )?;
                same_scene(&reference, &scene)
                    .map_err(|error| format!("page {html}, scale {scale}, step {step}: {error}"))?;
                assert_eq!(
                    metadata(actual.clone()),
                    metadata(reference.clone()),
                    "scale {scale}, step {step}"
                );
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
        let document = Document::internal(source, "https://example.test/animation".into());
        let viewport = Viewport::unscaled([480, 360]);
        let mut page = engine.session()?;
        let mut browser = navigation::Browser::open(&mut page, &document.url, Some(1))?;
        let start = start_document(&mut page, &document, 1, false, viewport)?
            .ok_or("animation fixture did not start")?;
        check_turn(&start)?;
        let session = start["session"].clone();
        let mut commands = start["commands"].clone();
        let mut presentation = ScriptPresentation::new(&start)?;
        let start_clock = presentation.clock;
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
            let (receipt, scene) = document.frame(&mut page, &request, viewport.size)?;
            check_frame_links(&receipt, Some(browser.link_frame()))?;
            let token = receipt["nativeLinkFrame"]
                .as_u64()
                .ok_or("missing frame token")?;
            browser.shown(token, viewport.size);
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
