//! Ordinary CSS-only documents must acquire their animation runtime through
//! Lean's final-resource plan. These checks execute the real startup and frame
//! transports; they do not create a window or claim displayed-frame cadence.

use super::*;
use crate::{
    FrameDetails, Tab, check_frame_links, check_turn, finish_document_turn, frame_request,
    start_document,
};
use bubblepop_native_core::runtime::plan_for_start;

const STANDALONE_SVG: &str = concat!(
    "<svg xmlns='http://www.w3.org/2000/svg' width='160' height='100'>",
    "<style>@keyframes motion{from{opacity:1}to{opacity:0.25}}",
    "#box{animation:motion 1s linear forwards}</style>",
    "<rect id='box' width='80' height='60' fill='blue'/></svg>",
);

fn runtime_engine() -> Result<Engine> {
    let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
    Engine::open(Path::new(&library))
}

fn assert_scriptless(
    page: &mut Session<'_>,
    document: &Document,
    viewport: Viewport,
) -> Result<()> {
    let description = document.describe(page, viewport.size)?;
    assert_eq!(description.scripts, 0);
    assert!(!description.has_form);
    Ok(())
}

/// Drive the same engine wake and sampled-frame contracts as the host. Cadence
/// matters: a single jump coalesces callbacks for layout-affecting animations.
pub(super) fn assert_runtime_motion(tab: &mut Tab<'_>, label: &str) -> Result<()> {
    let page_size = tab
        .browser
        .as_ref()
        .map_or(Ok(tab.viewport.size), |browser| {
            browser.page_size(&mut tab.page, tab.viewport.size)
        })?;
    // The session sees the page area; a frame with a shell uses the full window
    // and lets the engine subtract that shell exactly once.
    let viewport = tab.viewport;
    let start_clock = tab
        .scripting
        .as_ref()
        .ok_or("CSS runtime did not start")?
        .1
        .presentation
        .clock;
    let mut frames = Vec::new();
    let mut initial_target = Value::Null;
    let mut svg_work = None;
    for elapsed in (0u64..=1024).step_by(16) {
        let now = start_clock + elapsed;
        let (session, wake) = tab.scripting.as_mut().ok_or("CSS runtime disappeared")?;
        if !wake.presentation.initialized()
            || wake.presentation.next_wake.is_some_and(|due| now >= due)
        {
            let turn = tab
                .page
                .call("", &wake.presentation.request(session, now), page_size)?;
            let turn = finish_document_turn(&mut tab.page, turn, page_size, tab.document.remote)?;
            check_turn(&turn)?;
            assert_eq!(turn["logs"], json!([]), "CSS must not need author code");
            wake.observe(&turn)?;
            wake.presentation.presented();
            if let Some(commands) = turn.get("commands") {
                tab.commands = commands.clone();
            }
        }
        let sample = wake.presentation.frame(now);
        let previous = tab.browser.as_ref().map(|browser| browser.link_frame());
        let shell = tab.browser.as_ref().and_then(|browser| browser.shell());
        let mut request = frame_request(
            &mut tab.page,
            &tab.document,
            &tab.commands,
            viewport,
            shell,
            None,
            FrameDetails {
                link_frame: previous,
                follow_animation: true,
                ..Default::default()
            },
        )?;
        sample.fields(&mut request);
        let (receipt, scene) = tab.document.frame(&mut tab.page, &request, viewport.size)?;
        check_frame_links(&receipt, previous)?;
        if let Some(browser) = &mut tab.browser {
            let token = receipt["nativeLinkFrame"]
                .as_u64()
                .ok_or("missing native link frame")?;
            browser.shown(token, viewport.size);
        }
        if label == "HTML layout" {
            let scale = i32::try_from(viewport.backing_scale)?;
            let top = viewport.size[1]
                .checked_sub(page_size[1])
                .ok_or("the engine's page area exceeds the full viewport")?;
            let y = i32::try_from(top)? + 10 * scale;
            let mut hit = |x, animation| {
                crate::presented_node_at(
                    &mut tab.page,
                    &tab.document,
                    &tab.commands,
                    viewport,
                    tab.browser
                        .as_ref()
                        .and_then(|browser| browser.displayed_shell()),
                    [x * scale, y],
                    animation,
                )
            };
            if elapsed == 0 {
                initial_target = hit(10, &sample)?["node"].clone();
                assert!(
                    initial_target.is_u64(),
                    "the initial box must have a presented target"
                );
            } else if elapsed == 512 {
                assert_eq!(
                    hit(70, &sample)?["node"],
                    initial_target,
                    "input must hit the animated expansion below the browser chrome"
                );
                assert_ne!(
                    hit(70, &Default::default())?["node"],
                    initial_target,
                    "this point must depend on the actual presented animation sample"
                );
            }
        }
        if elapsed % 512 == 0 {
            frames.push(scene.data);
        }
        if label.contains("SVG") && matches!(elapsed, 16 | 32) {
            let work = tab.page.call("", &json!({"op":"frameWork"}), page_size)?;
            let layouts = work["layouts"].as_u64().ok_or("missing layout counter")?;
            let paints = work["paintOnly"].as_u64().ok_or("missing paint counter")?;
            if let Some((previous_layouts, previous_paints)) = svg_work {
                assert_eq!(
                    layouts, previous_layouts,
                    "{label}: opacity caused a layout"
                );
                assert!(
                    paints > previous_paints,
                    "{label}: opacity did not use its paint slot"
                );
            }
            svg_work = Some((layouts, paints));
        }
    }
    if frames[0] == frames[1] {
        return Err(format!("{label}: no change at 512ms").into());
    }
    if frames[1] == frames[2] {
        return Err(format!("{label}: no later change at 1024ms").into());
    }
    Ok(())
}

/// The SVG's page-relative box retains its CSS size. A separate window-space hit
/// below the actual shell must reach a painted primitive, not an empty box.
fn assert_svg_browser_layout(tab: &mut Tab<'_>) -> Result<()> {
    let page_size = tab
        .browser
        .as_ref()
        .ok_or("SVG test needs browser chrome")?
        .page_size(&mut tab.page, tab.viewport.size)?;
    let top = tab.viewport.size[1]
        .checked_sub(page_size[1])
        .ok_or("invalid SVG page viewport")?;
    let request = frame_request(
        &mut tab.page,
        &tab.document,
        &tab.commands,
        tab.viewport,
        tab.browser.as_ref().and_then(|browser| browser.shell()),
        None,
        FrameDetails {
            diagnostics: true,
            ..Default::default()
        },
    )?;
    let rendered = tab
        .document
        .request(&mut tab.page, &request, tab.viewport.size)?;
    // WebDocument.withDiagnostics omits the member when both diagnostics and
    // limits are empty, even for diagnostics:true. A present malformed value
    // or any diagnostic remains a failure.
    match rendered.get("diagnostics") {
        None => {}
        Some(Value::Array(diagnostics)) if diagnostics.is_empty() => {}
        Some(diagnostics) => return Err(format!("SVG render diagnostics: {diagnostics}").into()),
    }
    let scale = f64::from(tab.viewport.backing_scale);
    let boxes = rendered["webRender"]["boxes"]
        .as_array()
        .ok_or("missing SVG layout boxes")?;
    // WebRender.layoutHead serialises the original page boxes. plainArtifact
    // composes chrome into the scene but passes those boxes through unchanged.
    assert!(
        boxes.iter().any(|record| record[1].as_f64() == Some(0.0)
            && record[2].as_f64() == Some(0.0)
            && record[3].as_f64() == Some(160.0 * scale)
            && record[4].as_f64() == Some(100.0 * scale)),
        "SVG page-relative box does not retain its CSS viewport: {boxes:?}"
    );
    // WebHit.svgTarget resolves a shape from painted scene primitives. An
    // omitted SVG can retain its outer layout box, but cannot hit this rect.
    let inspected = tab.document.request(
        &mut tab.page,
        &json!({"op":"inspect", "url":tab.document.url}),
        tab.viewport.size,
    )?;
    let rect = inspected["nodes"]
        .as_array()
        .ok_or("missing SVG inspection nodes")?
        .iter()
        .find(|node| node["attributes"]["id"] == "box")
        .and_then(|node| node["id"].as_u64())
        .ok_or("missing source SVG rect")?;
    let inset = i32::try_from(10 * tab.viewport.backing_scale)?;
    let hit = crate::presented_node_at(
        &mut tab.page,
        &tab.document,
        &tab.commands,
        tab.viewport,
        tab.browser.as_ref().and_then(|browser| browser.shell()),
        [inset, i32::try_from(top)? + inset],
        &Default::default(),
    )?;
    assert_eq!(
        hit["node"].as_u64(),
        Some(rect),
        "the actual SVG scene must paint the source rectangle below chrome"
    );
    Ok(())
}

#[test]
#[ignore = "set FOAFNAUT_TEST_ENGINE to the engine with documentRuntimePlan"]
fn css_runtime_starts_scriptless_html_and_standalone_svg_through_normal_load() -> Result<()> {
    let engine = runtime_engine()?;
    let cases = [
        (
            "HTML transform",
            "https://example.test/css-only.html",
            concat!(
                "<style>body{margin:0}@keyframes motion{from{transform:translateX(0px)}to{transform:translateX(80px)}}",
                "#box{animation:motion 1s linear forwards;width:80px;height:40px;background:blue}</style>",
                "<div id=box>Moving text</div><a href='/next'>Normal link</a>",
            ),
        ),
        (
            "HTML layout",
            "https://example.test/css-layout.html",
            concat!(
                "<style>body{margin:0}@keyframes motion{from{width:40px}to{width:140px}}",
                "#box{animation:motion 1s linear forwards;width:40px;height:40px;background:blue}</style>",
                "<div id=box></div>",
            ),
        ),
        (
            "standalone SVG opacity",
            "https://example.test/css-only.svg",
            STANDALONE_SVG,
        ),
    ];
    for scale in [1, 2] {
        let viewport = Viewport {
            size: [480 * scale, 360 * scale],
            backing_scale: scale,
            text_scale: None,
        };
        for (name, url, source) in cases {
            let document = Document::embedded(source, url);
            let mut page = engine.session()?;
            assert_scriptless(&mut page, &document, viewport)?;
            // Tab::new uses the real start_document with the description's zero
            // author-script count. No test-only or fabricated script is added.
            let mut tab = Tab::new(&engine, page, document, None, true, viewport)?;
            assert!(tab.scripting.is_some(), "{name} at {scale}x");
            assert_runtime_motion(&mut tab, name)
                .map_err(|error| format!("{name} at {scale}x: {error}"))?;
        }
    }
    Ok(())
}

/// Load the actual SVG URL path, including the host's liberal document mode.
/// The fixture uses a loopback response; no public service is contacted.
fn svg_url_document(
    engine: &Engine,
    page: &mut Session<'_>,
    viewport: Viewport,
) -> Result<Document> {
    url_document(
        engine,
        page,
        viewport,
        "/css-only.svg",
        "image/svg+xml",
        STANDALONE_SVG,
    )
}

/// Exercise the production URL loader against one bounded loopback response.
pub(super) fn url_document(
    engine: &Engine,
    page: &mut Session<'_>,
    viewport: Viewport,
    path: &'static str,
    content_type: &'static str,
    source: &'static str,
) -> Result<Document> {
    use std::io::{BufRead, BufReader, Write};
    use std::net::TcpListener;

    let listener = TcpListener::bind(("127.0.0.1", 0))?;
    listener.set_nonblocking(true)?;
    let address = listener.local_addr()?;
    let server = std::thread::spawn(move || -> std::io::Result<()> {
        let deadline = Instant::now() + Duration::from_secs(3);
        let socket = loop {
            match listener.accept() {
                Ok((socket, _)) => break socket,
                Err(error) if error.kind() == std::io::ErrorKind::WouldBlock => {
                    if Instant::now() >= deadline {
                        return Err(std::io::Error::new(
                            std::io::ErrorKind::TimedOut,
                            "document fixture received no request",
                        ));
                    }
                    std::thread::sleep(Duration::from_millis(2));
                }
                Err(error) => return Err(error),
            }
        };
        socket.set_read_timeout(Some(Duration::from_secs(3)))?;
        socket.set_write_timeout(Some(Duration::from_secs(3)))?;
        let mut wire = BufReader::new(socket);
        let mut line = String::new();
        wire.read_line(&mut line)?;
        assert_eq!(line, format!("GET {path} HTTP/1.1\r\n"));
        loop {
            line.clear();
            if wire.read_line(&mut line)? == 0 || line == "\r\n" {
                break;
            }
        }
        write!(
            wire.get_mut(),
            "HTTP/1.1 200 OK\r\nContent-Type: {content_type}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
            source.len(),
            source,
        )?;
        wire.get_mut().flush()
    });
    let url = format!("http://{address}{path}");
    let result = pollster::block_on(Document::navigate(
        engine,
        page,
        network::NavigationRequest {
            url: &url,
            initiator: "",
            post: None,
        },
        false,
        false,
        Some((viewport, 1)),
        false,
    ));
    server.join().expect("document fixture server panicked")?;
    let Navigation::Page(document) = result? else {
        return Err("document URL became a download".into());
    };
    assert!(document.remote);
    assert_eq!(document.url, url);
    Ok(document)
}

#[test]
#[ignore = "set FOAFNAUT_TEST_ENGINE to the engine with standalone SVG CSS runtime support"]
fn css_runtime_animates_url_loaded_standalone_svg_at_both_scales() -> Result<()> {
    let engine = runtime_engine()?;
    let mut failures = Vec::new();
    for scale in [1, 2] {
        let viewport = Viewport {
            size: [480 * scale, 360 * scale],
            backing_scale: scale,
            text_scale: None,
        };
        let mut page = engine.session()?;
        let document = svg_url_document(&engine, &mut page, viewport)?;
        assert_scriptless(&mut page, &document, viewport)?;
        let mut tab = Tab::new(&engine, page, document, None, true, viewport)?;
        assert!(tab.scripting.is_some(), "URL-loaded SVG at {scale}x");
        assert_svg_browser_layout(&mut tab)?;
        if let Err(error) = assert_runtime_motion(&mut tab, "URL-loaded standalone SVG") {
            failures.push(format!("{scale}x: {error}"));
        }
    }
    if !failures.is_empty() {
        return Err(failures.join("; ").into());
    }
    Ok(())
}

#[test]
#[ignore = "set FOAFNAUT_TEST_ENGINE to the engine with standalone SVG CSS runtime support"]
fn css_runtime_animates_selected_local_svg_at_both_scales() -> Result<()> {
    use std::io::Write;
    let engine = runtime_engine()?;
    let nonce = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)?
        .as_nanos();
    let path = std::env::temp_dir().join(format!(
        "foafnaut-css-only-{}-{nonce}.svg",
        std::process::id()
    ));
    let mut file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&path)?;
    file.write_all(STANDALONE_SVG.as_bytes())?;
    drop(file);
    let checked = (|| -> Result<()> {
        let grant = LocalFile::select(&path)?;
        for scale in [1, 2] {
            let viewport = Viewport {
                size: [480 * scale, 360 * scale],
                backing_scale: scale,
                text_scale: None,
            };
            // Read the actual selected bytes through the production local-file
            // path on each scale. The original file remains available, and no
            // reconstructed document or liberal override is substituted.
            let document = grant.read(&engine, false)?;
            assert!(!document.remote);
            assert!(document.url.starts_with("file://") && document.url.ends_with(".svg"));
            let mut page = engine.session()?;
            assert_scriptless(&mut page, &document, viewport)?;
            let mut tab = Tab::new(&engine, page, document, None, true, viewport)?;
            assert!(tab.scripting.is_some(), "selected local SVG at {scale}x");
            assert_svg_browser_layout(&mut tab)?;
            assert_runtime_motion(&mut tab, "selected local SVG")
                .map_err(|error| format!("selected local SVG at {scale}x: {error}"))?;
        }
        Ok(())
    })();
    std::fs::remove_file(path)?;
    checked
}

#[test]
#[ignore = "set FOAFNAUT_TEST_ENGINE to the engine with documentRuntimePlan"]
fn css_runtime_waits_for_final_linked_and_imported_styles_at_two_x() -> Result<()> {
    let engine = runtime_engine()?;
    let viewport = Viewport {
        size: [960, 720],
        backing_scale: 2,
        text_scale: None,
    };
    let sheet = concat!(
        "@keyframes motion{from{transform:translateX(0px)}to{transform:translateX(80px)}}",
        "@media(min-width:400px){#box{animation:motion 1s linear forwards}}",
    );
    let resource = format!("data:text/css;base64,{}", STANDARD.encode(sheet));
    for imported in [false, true] {
        let sheet_tag = if imported {
            format!("<style>@import url('{resource}');</style>")
        } else {
            format!("<link rel=stylesheet href='{resource}'>")
        };
        let mut document = Document::internal(
            format!(
                "<style>body{{margin:0}}#box{{width:80px;height:40px;background:blue}}</style>{sheet_tag}<div id=box></div>"
            ),
            "https://example.test/final-css".into(),
        );
        document.remote = true;
        let mut page = engine.session()?;
        assert_scriptless(&mut page, &document, viewport)?;
        assert!(
            start_document(&mut page, &mut document, 0, false, viewport)?.is_none(),
            "a missing sheet must not be treated as an installed animation"
        );
        pollster::block_on(document.load_external(&mut page, false, None))?;
        if imported {
            assert_eq!(document.imported_stylesheets.len(), 1);
        } else {
            assert_eq!(document.stylesheet_count(), 1);
        }
        let mut tab = Tab::new(&engine, page, document, None, false, viewport)?;
        assert!(
            tab.scripting.is_some(),
            "the final loaded sheet must reach the Lean plan"
        );
        assert_runtime_motion(
            &mut tab,
            if imported {
                "imported CSS"
            } else {
                "linked CSS"
            },
        )?;
    }
    Ok(())
}

#[test]
#[ignore = "set FOAFNAUT_TEST_ENGINE to the engine with documentRuntimePlan"]
fn css_runtime_starts_when_a_real_scaled_resize_enables_the_first_animation() -> Result<()> {
    const PAGE: &str = concat!(
        "<style>body{margin:0}#box{width:80px;height:40px;background:blue}",
        "@keyframes motion{from{transform:translateX(0px)}to{transform:translateX(80px)}}",
        "@media(min-width:400px){#box{animation:motion 1s linear forwards}}</style><div id=box></div>",
    );
    let engine = runtime_engine()?;
    let mut page = engine.session()?;
    let document = Document::embedded(PAGE, "https://example.test/media-runtime");
    let initial = Viewport::unscaled([320, 240]);
    assert_scriptless(&mut page, &document, initial)?;
    let mut tab = Tab::new(&engine, page, document, None, false, initial)?;
    assert!(tab.scripting.is_none());
    tab.resize(
        &engine,
        Viewport {
            size: [640, 480],
            backing_scale: 2,
            text_scale: None,
        },
    )?;
    assert!(
        tab.scripting.is_none(),
        "640 device pixels at 2x remain a 320 CSS-pixel viewport"
    );
    tab.resize(
        &engine,
        Viewport {
            size: [960, 480],
            backing_scale: 2,
            text_scale: None,
        },
    )?;
    assert!(
        tab.scripting.is_some(),
        "480 CSS pixels enable the first animation"
    );
    assert_runtime_motion(&mut tab, "media-enabled animation")?;
    Ok(())
}

#[test]
#[ignore = "set FOAFNAUT_TEST_ENGINE to the engine with documentRuntimePlan"]
fn css_runtime_keeps_static_unknown_and_transition_only_documents_session_free() -> Result<()> {
    let engine = runtime_engine()?;
    let viewport = Viewport::unscaled([480, 360]);
    for source in [
        "<p>Static page</p>",
        "<style>#box{animation:none}</style><div id=box>None</div>",
        "<style>#box{animation:unknown 1s linear infinite}</style><div id=box>Unknown</div>",
        "<style>#box{transition:opacity 1s linear;opacity:0.5}</style><div id=box>Transition</div>",
        "<style>@keyframes motion{to{opacity:0.5}}#absent{animation:motion 1s linear infinite}</style><p>Unmatched selector</p>",
    ] {
        let mut page = engine.session()?;
        let mut document = Document::embedded(source, "https://example.test/static-css");
        assert_scriptless(&mut page, &document, viewport)?;
        assert!(
            start_document(&mut page, &mut document, 0, false, viewport)?.is_none(),
            "{source}"
        );
    }
    Ok(())
}

/// The pre-runtime-plan no-session path: use the real cached ordinary plan, or
/// ask scriptPlan with the inspected counts, then stop when it says run:false.
/// This is a measurement reference only; no CSS decision is duplicated in Rust.
fn legacy_no_session_plan(
    page: &mut Session<'_>,
    document: &Document,
    description: &Description,
    viewport: Viewport,
) -> Result<()> {
    let preferences = page.runtime_preferences();
    let plan = plan_for_start(
        page,
        &preferences,
        document.startup_plan(),
        description.scripts,
        description.has_form,
        viewport.size,
    )?;
    assert!(
        !plan.run,
        "the cost fixture must take the no-session branch"
    );
    Ok(())
}

fn decision_sample(
    page: &mut Session<'_>,
    document: &mut Document,
    description: &Description,
    viewport: Viewport,
    include_runtime_plan: bool,
) -> Result<u128> {
    let began = Instant::now();
    if include_runtime_plan {
        assert!(
            start_document(
                page,
                document,
                description.scripts,
                description.has_form,
                viewport
            )?
            .is_none(),
            "the static cost fixture must not acquire a runtime"
        );
    } else {
        legacy_no_session_plan(page, document, description, viewport)?;
    }
    Ok(began.elapsed().as_nanos())
}

fn decision_distribution(mut samples: Vec<u128>) -> Value {
    samples.sort_unstable();
    // Nearest-rank percentiles describe these 21 observations only. In
    // particular, p99 is their maximum, not a reliable tail-latency estimate.
    let percentile = |percent: usize| samples[(samples.len() * percent).div_ceil(100) - 1];
    json!({"samples":samples.len(),"min":samples[0],
        "median":samples[samples.len()/2],"p95":percentile(95),
        "p99":percentile(99),"max":samples[samples.len()-1]})
}

#[test]
#[ignore = "measurement: use the matching documentRuntimePlan engine on an otherwise idle host"]
fn css_runtime_measure_static_startup_decision_cost() -> Result<()> {
    const WARM_SAMPLES: usize = 21;
    const LONG_TEXT: &str = include_str!("../../../../../../tools/ios/fixtures/long-text.html");
    let engine = runtime_engine()?;
    for scale in [1, 2] {
        let viewport = Viewport {
            size: [480 * scale, 360 * scale],
            backing_scale: scale,
            text_scale: None,
        };
        for (label, source, cached) in [
            (
                "short_static",
                "<p>A static page with an ordinary link.</p><a href='/next'>Next</a>",
                false,
            ),
            ("long_text", LONG_TEXT, false),
            (
                "standalone_editors",
                "<input><textarea></textarea><div contenteditable>Editable text</div>",
                false,
            ),
            (
                "cached_image_plan",
                "<p>Static image page</p><img src='https://example.test/image.png' alt='pending'>",
                true,
            ),
        ] {
            let mut page = engine.session()?;
            let mut document = Document::embedded(source, "https://example.test/startup-cost");
            document.remote = cached;
            let description = document.describe(&mut page, viewport.size)?;
            assert_eq!(description.scripts, 0);
            assert!(!description.has_form);
            if cached {
                // Obtain the actual deferred-image startup decision, preserving
                // its native cache shape without starting a network transfer.
                let inspected = document.request(
                    &mut page,
                    &json!({"op":"inspect","url":document.url}),
                    viewport.size,
                )?;
                let mut request = page
                    .runtime_preferences()
                    .script_plan_request(description.scripts, description.has_form);
                request["windowImageGeneration"] = json!(7);
                request["windowImages"] = inspected["images"].clone();
                let mut plan = page.call("", &request, viewport.size)?;
                assert!(plan["deferredImages"].is_object());
                let _ = plan["deferredImages"].take();
                document.startup_plan = Some(CachedScriptPlan::new(
                    &page.runtime_preferences(),
                    ScriptPlan::from_reply(&plan)?,
                ));
            }
            let first_ordinary =
                decision_sample(&mut page, &mut document, &description, viewport, false)?;
            let first_runtime =
                decision_sample(&mut page, &mut document, &description, viewport, true)?;
            let mut ordinary = Vec::with_capacity(WARM_SAMPLES);
            let mut runtime = Vec::with_capacity(WARM_SAMPLES);
            for i in 0..WARM_SAMPLES {
                // Alternate order on the same prepared document to reduce the
                // systematic advantage of always measuring one path first.
                for include_runtime_plan in if i % 2 == 0 {
                    [false, true]
                } else {
                    [true, false]
                } {
                    let elapsed = decision_sample(
                        &mut page,
                        &mut document,
                        &description,
                        viewport,
                        include_runtime_plan,
                    )?;
                    if include_runtime_plan {
                        runtime.push(elapsed);
                    } else {
                        ordinary.push(elapsed);
                    }
                }
            }
            // This existing operation distinguishes no realm from a wrong ID
            // in an already-created realm. It is outside the timed samples.
            let absent = page
                .call(
                    "",
                    &json!({"op":"scriptSession","action":"advance",
                "session":0,"ms":0}),
                    viewport.size,
                )
                .expect_err("a static plan created a session");
            assert!(
                absent.to_string().contains("scriptSession: no session"),
                "{absent}"
            );
            eprintln!(
                "{}",
                json!({"measurement":"css_runtime_static_startup_decision",
                "fixture":label,"sourceBytes":source.len(),"backingScale":scale,
                "cachedOrdinaryPlan":document.startup_plan().is_some(),
                "firstAfterDescriptionNs":{"ordinaryPlanOnly":first_ordinary,
                    "productionStarter":first_runtime},
                "warmNs":{"ordinaryPlanOnly":decision_distribution(ordinary),
                    "productionStarter":decision_distribution(runtime)},
                "sessionCreated":false})
            );
        }
    }
    // Form-owned input is an existing positive ordinary plan, not part of the
    // no-session cost comparison and not a reason to issue the new CSS lookup.
    let mut page = engine.session()?;
    let form = Document::embedded(
        "<form><input name=q></form>",
        "https://example.test/form-cost-control",
    );
    let description = form.describe(&mut page, [480, 360])?;
    assert_eq!(description.scripts, 0);
    assert!(description.has_form);
    let plan = page.call(
        "",
        &page
            .runtime_preferences()
            .script_plan_request(description.scripts, description.has_form),
        [480, 360],
    )?;
    assert_eq!(plan["run"], true);
    eprintln!(
        "{}",
        json!({"measurement":"css_runtime_form_plan_control",
        "ordinaryPlanRun":true,"includedInNoSessionTimings":false})
    );
    Ok(())
}
