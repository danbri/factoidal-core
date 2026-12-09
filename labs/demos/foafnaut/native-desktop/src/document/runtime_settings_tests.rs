//! Settings transport through actual document startup and the shared engine.
//! Profile/route reduction is tested separately; these canonical values isolate
//! pending loads, committed pages and new-session permission lifetime.

use super::*;
use crate::{Tab, check_turn, frame_at, start_default_input_session, start_document};
use bubblepop_native_core::presentation::AnimationFrame;
use bubblepop_native_core::runtime::RuntimePreferences;

const URL: &str = "file:///runtime-settings.html";
const SIZE: [u32; 2] = [480, 300];
const IMAGE_PNG: &str =
    "iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAIAAACQd1PeAAAADElEQVR4nGNQCFgAAAGkARElzLOcAAAAAElFTkSuQmCC";
const AUTHOR: &str = "<!doctype html><p id=content>Original content</p><script>console.log('author started');setTimeout(()=>console.log('old session still runs'),20)</script>";

fn engine() -> Result<Engine> {
    let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
    Engine::open(Path::new(&library))
}

fn choose(page: &Session<'_>, scripts: &str, permit_audio: bool) {
    page.set_runtime_preferences(RuntimePreferences {
        scripts: scripts.to_owned(),
        permit_audio,
        sound: None,
    });
}

fn text(page: &mut Session<'_>, document: &Document, commands: &Value) -> Result<String> {
    let answer = document.request(
        page,
        &json!({"op":"selectedText","url":document.url,"commands":commands,"selection":"all"}),
        SIZE,
    )?;
    Ok(answer["text"]
        .as_str()
        .ok_or("missing selected text")?
        .to_owned())
}

fn no_session(page: &mut Session<'_>) -> Result<()> {
    let error = page
        .call(
            "",
            &json!({"op":"scriptSession","action":"advance","session":0,"ms":0}),
            SIZE,
        )
        .expect_err("the declined document acquired a session");
    assert!(
        error.to_string().contains("scriptSession: no session"),
        "{error}"
    );
    Ok(())
}

/// Serve actual page/image responses so inspection creates the production
/// cached image plan. Data URLs are decoded by Lean and never enter that path.
struct ImageFixture {
    url: String,
    requests: std::sync::Arc<std::sync::Mutex<Vec<String>>>,
    stop: std::sync::Arc<std::sync::atomic::AtomicBool>,
    server: Option<std::thread::JoinHandle<std::io::Result<()>>>,
}

impl ImageFixture {
    fn new(source: String) -> Result<Self> {
        use std::io::{self, BufRead, BufReader, Write};
        use std::net::TcpListener;
        use std::sync::atomic::Ordering;
        use std::sync::{Arc, Mutex};

        let image = STANDARD.decode(IMAGE_PNG)?;
        let listener = TcpListener::bind(("127.0.0.1", 0))?;
        listener.set_nonblocking(true)?;
        let address = listener.local_addr()?;
        let requests = Arc::new(Mutex::new(Vec::new()));
        let observed = Arc::clone(&requests);
        let stop = Arc::new(std::sync::atomic::AtomicBool::new(false));
        let stopped = Arc::clone(&stop);
        let server = std::thread::spawn(move || -> io::Result<()> {
            let deadline = Instant::now() + Duration::from_secs(5);
            while !stopped.load(Ordering::Relaxed) {
                let (socket, _) = match listener.accept() {
                    Ok(accepted) => accepted,
                    Err(error) if error.kind() == io::ErrorKind::WouldBlock => {
                        if Instant::now() >= deadline {
                            return Err(io::Error::new(
                                io::ErrorKind::TimedOut,
                                "image fixture exceeded its deadline",
                            ));
                        }
                        std::thread::sleep(Duration::from_millis(1));
                        continue;
                    }
                    Err(error) => return Err(error),
                };
                socket.set_read_timeout(Some(Duration::from_secs(3)))?;
                socket.set_write_timeout(Some(Duration::from_secs(3)))?;
                let mut wire = BufReader::new(socket);
                let mut line = String::new();
                wire.read_line(&mut line)?;
                let path = line
                    .strip_prefix("GET ")
                    .and_then(|line| line.strip_suffix(" HTTP/1.1\r\n"))
                    .ok_or_else(|| io::Error::other("unexpected image fixture request"))?
                    .to_owned();
                loop {
                    line.clear();
                    if wire.read_line(&mut line)? == 0 {
                        return Err(io::Error::other("incomplete image fixture request"));
                    }
                    if line == "\r\n" {
                        break;
                    }
                }
                let (content_type, body) = match path.as_str() {
                    "/runtime-settings.html" => ("text/html", source.as_bytes()),
                    "/pixel.png" => ("image/png", image.as_slice()),
                    _ => return Err(io::Error::other("unexpected image fixture path")),
                };
                observed
                    .lock()
                    .map_err(|_| io::Error::other("image fixture request lock poisoned"))?
                    .push(path);
                write!(
                    wire.get_mut(),
                    "HTTP/1.1 200 OK\r\nContent-Type: {content_type}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
                    body.len(),
                )?;
                wire.get_mut().write_all(body)?;
                wire.get_mut().flush()?;
            }
            Ok(())
        });
        Ok(Self {
            url: format!("http://{address}/runtime-settings.html"),
            requests,
            stop,
            server: Some(server),
        })
    }

    fn navigate(
        &self,
        engine: &Engine,
        page: &mut Session<'_>,
        viewport: Viewport,
        generation: u64,
    ) -> Result<Document> {
        let loaded = pollster::block_on(Document::navigate(
            engine,
            page,
            network::NavigationRequest {
                url: &self.url,
                initiator: "",
                post: None,
            },
            false,
            false,
            Some((viewport, generation)),
            false,
        ))?;
        let Navigation::Page(document) = loaded else {
            return Err("image fixture page became a download".into());
        };
        assert!(document.remote);
        assert_eq!(document.url, self.url);
        Ok(document)
    }

    fn requests(&self) -> Result<Vec<String>> {
        Ok(self
            .requests
            .lock()
            .map_err(|_| "image fixture request lock poisoned")?
            .clone())
    }

    fn finish(mut self) -> Result<Vec<String>> {
        self.stop.store(true, std::sync::atomic::Ordering::Relaxed);
        self.server
            .take()
            .ok_or("image fixture already stopped")?
            .join()
            .map_err(|_| "image fixture server panicked")??;
        self.requests()
    }
}

impl Drop for ImageFixture {
    fn drop(&mut self) {
        self.stop.store(true, std::sync::atomic::Ordering::Relaxed);
        if let Some(server) = self.server.take() {
            let _ = server.join();
        }
    }
}

#[test]
#[ignore = "set FOAFNAUT_TEST_ENGINE to the matching native Settings engine"]
fn pending_image_plan_uses_the_latest_script_choice_without_repeating_image_effects() -> Result<()>
{
    let engine = engine()?;
    let viewport = Viewport::unscaled(SIZE);
    for (before, after, runs) in [("none", "bubblepop", true), ("bubblepop", "none", false)] {
        let mut page = engine.session()?;
        choose(&page, before, false);
        let fixture = ImageFixture::new(format!("{AUTHOR}<img src='/pixel.png' alt='one pixel'>"))?;
        let mut document = fixture.navigate(&engine, &mut page, viewport, 17)?;
        assert_eq!(document.image_count(), 1);
        assert_eq!(
            fixture.requests()?,
            ["/runtime-settings.html", "/pixel.png"]
        );
        let description = document.describe(&mut page, SIZE)?;
        assert_eq!(description.scripts, 1);
        assert!(document.startup_plan().is_some());
        let prior = page.runtime_preferences();
        let cached = document
            .startup_plan()
            .unwrap()
            .for_preferences(&prior)
            .unwrap();
        assert_eq!(cached.run, before != "none");
        choose(&page, after, false);
        let current = page.runtime_preferences();
        assert!(
            document
                .startup_plan()
                .unwrap()
                .for_preferences(&current)
                .is_none()
        );
        let started = start_document(
            &mut page,
            &mut document,
            description.scripts,
            description.has_form,
            viewport,
        )?;
        assert_eq!(started.is_some(), runs);
        assert_eq!(document.startup().unwrap().preferences, current);
        assert_eq!(document.startup().unwrap().plan.engine, after);
        if let Some(turn) = started {
            check_turn(&turn)?;
            assert_eq!(turn["logs"], json!(["author started"]));
        } else {
            no_session(&mut page)?;
            assert!(text(&mut page, &document, &json!([]))?.contains("Original content"));
        }
        // A declined render must not erase the original script evidence used
        // by a later description/start decision.
        let inspected =
            document.request(&mut page, &json!({"op":"inspect","url":document.url}), SIZE)?;
        assert_eq!(inspected["startupScripts"].as_u64(), Some(1));
        assert_eq!(document.image_count(), 1);
        assert!(document.presented_images(&page, 17).is_none());
        assert_eq!(
            fixture.finish()?,
            ["/runtime-settings.html", "/pixel.png"],
            "revalidating the script plan must not fetch the initial image again"
        );
    }

    let mut page = engine.session()?;
    choose(&page, "none", false);
    let fixture =
        ImageFixture::new("<p>Deferred image</p><img src='/pixel.png' alt='pending'>".to_owned())?;
    let mut document = fixture.navigate(&engine, &mut page, viewport, 19)?;
    assert_eq!(document.image_count(), 0);
    assert_eq!(fixture.requests()?, ["/runtime-settings.html"]);
    let requests = serde_json::to_value(
        &document
            .late_image_plan
            .as_ref()
            .ok_or("missing deferred image plan")?
            .requests,
    )?;
    assert!(!requests.as_array().unwrap().is_empty());
    choose(&page, "bubblepop", false);
    assert!(start_document(&mut page, &mut document, 0, false, viewport)?.is_none());
    assert_eq!(
        serde_json::to_value(&document.late_image_plan.as_ref().unwrap().requests)?,
        requests
    );
    assert_eq!(document.image_count(), 0);
    assert_eq!(fixture.requests()?, ["/runtime-settings.html"]);
    let first_frame = frame_at(&mut page, &document, &json!([]), SIZE)?;
    assert!(!first_frame["data"].as_array().unwrap().is_empty());
    let mut images = document
        .presented_images(&page, 19)
        .ok_or("missing image effect after the first frame")?;
    assert!(
        document.presented_images(&page, 19).is_none(),
        "the initial image effect must remain one-shot"
    );
    let deadline = Instant::now() + Duration::from_secs(3);
    let mut context = Context::from_waker(std::task::Waker::noop());
    let mut changes = 0;
    loop {
        let (more, changed) = images.advance(&mut page, 19, &mut document, &mut context);
        changes += usize::from(changed);
        if !more {
            break;
        }
        assert!(Instant::now() < deadline, "deferred image did not complete");
        std::thread::sleep(Duration::from_millis(1));
    }
    assert_eq!(changes, 1);
    assert_eq!(document.image_count(), 1);
    assert_eq!(
        images.advance(&mut page, 19, &mut document, &mut context),
        (false, false)
    );
    assert_eq!(
        fixture.finish()?,
        ["/runtime-settings.html", "/pixel.png"],
        "the deferred effect must make exactly one image request"
    );
    Ok(())
}

#[test]
#[ignore = "set FOAFNAUT_TEST_ENGINE to the matching native Settings engine"]
fn existing_page_keeps_its_session_and_marker_while_a_new_page_uses_none() -> Result<()> {
    let engine = engine()?;
    let page = engine.session()?;
    choose(&page, "bubblepop", false);
    let mut first = Tab::new(
        &engine,
        page,
        Document::embedded(AUTHOR, URL),
        None,
        true,
        Viewport::unscaled(SIZE),
    )?;
    let original_page = first.page.identity();
    let script = first
        .scripting
        .as_ref()
        .ok_or("first page did not start")?
        .0
        .clone();
    let marker = first.browser.as_ref().unwrap().shell().unwrap()["script"].clone();
    assert_eq!(marker, "JS BUBBLEPOP");

    let next_page = engine.session()?;
    choose(&next_page, "none", false);
    let second = Tab::new(
        &engine,
        next_page,
        Document::embedded(AUTHOR, URL),
        None,
        true,
        Viewport::unscaled(SIZE),
    )?;
    assert!(second.scripting.is_none());
    assert_eq!(
        second.browser.as_ref().unwrap().shell().unwrap()["script"],
        "JS OFF"
    );
    assert_eq!(first.page.identity(), original_page);
    assert_eq!(
        first.browser.as_ref().unwrap().shell().unwrap()["script"],
        marker
    );
    assert_eq!(first.document.startup().unwrap().plan.engine, "bubblepop");
    let continued = first.page.call(
        "",
        &json!({
            "op":"scriptSession","action":"advance","session":script,"ms":20
        }),
        SIZE,
    )?;
    check_turn(&continued)?;
    assert!(
        continued["logs"]
            .as_array()
            .unwrap()
            .iter()
            .any(|line| line == "old session still runs")
    );

    // Reopening keeps the archived history, but creates a fresh blank document
    // while its reload is pending. Its chrome cannot claim the closed runtime
    // is still active, including when the subsequent reload eventually fails.
    let mut tabs = vec![first, second];
    let preferences = crate::settings::Preferences::default();
    let mut closed = Vec::new();
    let viewport = Viewport::unscaled(SIZE);
    assert_eq!(
        crate::apply_tab_intent(
            &engine,
            &mut tabs,
            crate::navigation::TabIntent {
                change: crate::navigation::TabChange::Close {
                    index: 0,
                    active: 0,
                    retain: 2,
                },
                destination: None,
            },
            viewport,
            None,
            &preferences,
            &mut closed,
        )?,
        Some(0)
    );
    assert_eq!(closed[0].browser.script_marker, "JS BUBBLEPOP");
    assert_eq!(
        crate::apply_tab_intent(
            &engine,
            &mut tabs,
            crate::navigation::TabIntent {
                change: crate::navigation::TabChange::Reopen {
                    index: 0,
                    active: 1,
                },
                destination: None,
            },
            viewport,
            None,
            &preferences,
            &mut closed,
        )?,
        Some(1)
    );
    let reopened = &tabs[1];
    assert_eq!(reopened.document.url, BLANK_URL);
    assert!(reopened.scripting.is_none());
    assert!(reopened.pending.is_some());
    let fresh_marker = &reopened.document.startup().unwrap().plan.marker;
    assert!(fresh_marker.is_empty());
    let shell = reopened.browser.as_ref().unwrap().shell().unwrap();
    assert_eq!(shell["script"], fresh_marker.as_str());
    assert_ne!(shell["script"], marker);
    Ok(())
}

#[test]
#[ignore = "set FOAFNAUT_TEST_ENGINE to the matching native Settings engine"]
fn none_keeps_author_evidence_and_cannot_be_bypassed_by_a_stale_zero_form_count() -> Result<()> {
    let engine = engine()?;
    let mut page = engine.session()?;
    choose(&page, "none", false);
    let viewport = Viewport::unscaled(SIZE);
    let mut document = Document::embedded(
        "<form><input oninput=\"console.log('handler ran')\"></form>",
        URL,
    );
    let description = document.describe(&mut page, SIZE)?;
    assert!(description.has_form);
    assert_eq!(
        description.scripts, 1,
        "ordinary native inspection counts the handler flag"
    );
    assert!(
        start_document(
            &mut page,
            &mut document,
            description.scripts,
            true,
            viewport
        )?
        .is_none()
    );
    assert!(
        start_document(&mut page, &mut document, 0, true, viewport)?.is_none(),
        "deliberately stale zero is not the ordinary inspection path"
    );
    no_session(&mut page)?;
    let event = crate::window::Event {
        kind: 2,
        a: 20,
        b: 20,
        ..Default::default()
    };
    assert!(start_default_input_session(&mut page, &document, &event, false, viewport)?.is_none());
    let direct = document
        .request(
            &mut page,
            &json!({
                "op":"scriptSession","action":"start","engine":"bubblepop","inputOnly":true,
                "url":URL,"width":SIZE[0],"height":SIZE[1]
            }),
            SIZE,
        )
        .expect_err("render skip incorrectly admitted an author-bearing input-only source");
    assert!(
        direct
            .to_string()
            .contains("default input requires a scriptless document without frames"),
        "{direct}"
    );
    Ok(())
}

#[test]
#[ignore = "set FOAFNAUT_TEST_ENGINE to the matching native Settings engine"]
fn none_retains_source_admitted_editing_and_css_runtime() -> Result<()> {
    let engine = engine()?;
    let mut page = engine.session()?;
    choose(&page, "none", false);
    let viewport = Viewport::unscaled(SIZE);
    let mut document = Document::embedded("<input id=target>", URL);
    assert!(start_document(&mut page, &mut document, 0, false, viewport)?.is_none());
    let event = crate::window::Event {
        kind: 5,
        a: 48,
        ..Default::default()
    };
    let first = start_default_input_session(&mut page, &document, &event, false, viewport)?
        .ok_or("None incorrectly prevented source-admitted editing")?;
    check_turn(&first)?;
    let session = first["session"].clone();
    let mut commands = first["commands"].clone();
    let focused = page.call(
        "",
        &json!({
            "op":"scriptSession","action":"key","session":session,"key":"Tab"
        }),
        SIZE,
    )?;
    check_turn(&focused)?;
    if let Some(updated) = focused.get("commands") {
        commands = updated.clone();
    }
    let edited = page.call(
        "",
        &json!({
            "op":"scriptSession","action":"key","session":session,"text":"X"
        }),
        SIZE,
    )?;
    check_turn(&edited)?;
    if let Some(updated) = edited.get("commands") {
        commands = updated.clone();
    }
    assert!(text(&mut page, &document, &commands)?.contains('X'));
    assert_eq!(document.startup().unwrap().plan.engine, "none");

    let css = Document::embedded(
        concat!(
            "<style>body{margin:0}@keyframes move{from{width:40px}to{width:120px}}",
            "#box{width:40px;height:24px;background:blue;animation:move 1s linear forwards}</style><div id=box></div>"
        ),
        URL,
    );
    let mut tab = Tab::new(&engine, engine.session()?, css, None, false, viewport)?;
    assert!(
        tab.scripting.is_some(),
        "None incorrectly prevented CSS runtime"
    );
    super::css_runtime_tests::assert_runtime_motion(&mut tab, "HTML layout")?;
    assert_eq!(tab.document.startup().unwrap().plan.engine, "none");
    Ok(())
}

#[test]
#[ignore = "set FOAFNAUT_TEST_ENGINE to the matching native Settings engine"]
fn unavailable_quickjs_keeps_html_and_svg_visible_with_lean_notice_and_no_fallback() -> Result<()> {
    let engine = engine()?;
    let viewport = Viewport::unscaled(SIZE);
    for (source, path, content_type, html) in [
        (
            "<div style='width:80px;height:24px;background:blue'></div><script>console.log('unexpected fallback')</script>",
            "/runtime-settings.html",
            "text/html",
            true,
        ),
        (
            "<svg xmlns='http://www.w3.org/2000/svg' width='100' height='50'><rect width='80' height='24' fill='blue'/><script>console.log('unexpected fallback')</script></svg>",
            "/runtime-settings.svg",
            "image/svg+xml",
            false,
        ),
    ] {
        for remote in [false, true] {
            let mut page = engine.session()?;
            choose(&page, "quickjs", false);
            let selected = if remote {
                None
            } else {
                Some(SelectedFixture::new(source, path)?)
            };
            let document = if let Some(selected) = &selected {
                let grant = LocalFile::select(&selected.path)?;
                let document = grant.read(&engine, false)?;
                assert!(!document.remote);
                assert_eq!(document.url, grant.url());
                document
            } else {
                super::css_runtime_tests::url_document(
                    &engine,
                    &mut page,
                    viewport,
                    path,
                    content_type,
                    source,
                )?
            };
            let url = document.url.clone();
            let mut tab = Tab::new(&engine, page, document, None, true, viewport)?;
            assert!(tab.scripting.is_none());
            no_session(&mut tab.page)?;
            let plan = &tab.document.startup().unwrap().plan;
            assert_eq!(plan.engine, "quickjs");
            assert!(!plan.run);
            assert_eq!(plan.marker, "JS REFUSED");
            let notice = plan.notice.clone();
            assert!(!notice.is_empty());
            assert_eq!(
                tab.browser.as_ref().unwrap().shell().unwrap()["script"],
                plan.marker
            );
            let frame = frame_at(&mut tab.page, &tab.document, &tab.commands, SIZE)?;
            assert!(
                !frame["data"]
                    .as_array()
                    .ok_or("missing visible scene")?
                    .is_empty()
            );
            // A second session consumes the committed opaque render receipt
            // through the binary transport, including HTML notice-only fonts.
            let mut binary_page = engine.session()?;
            let request = crate::frame_request(
                &mut binary_page,
                &tab.document,
                &tab.commands,
                viewport,
                None,
                None,
                crate::FrameDetails::default(),
            )?;
            let (header, scene) = tab.document.frame(&mut binary_page, &request, SIZE)?;
            super::tests::assert_binary_scene(&frame, &scene)?;
            for field in ["boxes", "glyphRuns", "links"] {
                assert_eq!(
                    header["webRender"][field], frame["webRender"][field],
                    "{field}"
                );
            }
            if html {
                assert!(
                    text(&mut tab.page, &tab.document, &tab.commands)?.contains(&notice),
                    "HTML notice must be laid out even when the author page had no text"
                );
            }
            tab.console.show(
                &engine,
                &mut tab.page,
                crate::console::Context {
                    url: &url,
                    title: &tab.title,
                },
                "open",
            )?;
            assert!(
                tab.console
                    .view
                    .as_ref()
                    .ok_or("Console did not open")?
                    .document
                    .html
                    .contains(&notice)
            );
            let inspected =
                tab.document
                    .request(&mut tab.page, &json!({"op":"inspect","url":url}), SIZE)?;
            assert_eq!(inspected["startupScripts"].as_u64(), Some(1));
            let event = crate::window::Event {
                kind: 2,
                ..crate::window::Event::default()
            };
            let admission = tab.document.request(
                &mut tab.page,
                &json!({"op":"defaultInputSessionPlan","url":url,
                    "event":event,"presentedLink":false}),
                SIZE,
            )?;
            assert_eq!(admission["startSession"], false);
            assert_eq!(admission["runPageScripts"], false);
            no_session(&mut tab.page)?;
        }
    }
    Ok(())
}

/// Keep the selected bytes present through the real browser startup and render.
struct SelectedFixture {
    path: PathBuf,
}

impl SelectedFixture {
    fn new(source: &str, suffix: &str) -> Result<Self> {
        use std::io::Write;
        let nonce = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)?
            .as_nanos();
        let path = std::env::temp_dir().join(format!(
            "foafnaut-settings-{}-{nonce}-{}",
            std::process::id(),
            suffix.trim_start_matches('/')
        ));
        let mut file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&path)?;
        let selected = Self { path };
        file.write_all(source.as_bytes())?;
        Ok(selected)
    }
}

impl Drop for SelectedFixture {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.path);
    }
}

const AUDIO: &str = concat!(
    "<!doctype html><style>body{margin:0}#pad{width:160px;height:80px}</style><div id=pad>Activate</div>",
    "<script>const ac=new AudioContext();console.log('made '+ac.state);",
    "ac.onstatechange=()=>console.log('statechange '+ac.state);",
    "ac.resume().then(()=>console.log('resumed '+ac.state));</script>"
);

fn logs(turn: &Value) -> Result<Vec<String>> {
    check_turn(turn)?;
    Ok(serde_json::from_value(turn["logs"].clone())?)
}

fn audio_run(page: &mut Session<'_>) -> Result<(u64, Value)> {
    let answer = page.call("", &json!({"op":"audioRuns"}), SIZE)?;
    assert_eq!(
        answer["spec"], "null",
        "the fixture requires the explicit null sink"
    );
    let items = answer["items"].as_array().ok_or("missing audio runs")?;
    let mut read = 0;
    for item in items {
        assert!(
            item["sinkError"].as_str().unwrap_or_default().is_empty(),
            "{item}"
        );
        read += item["read"]
            .as_u64()
            .ok_or("missing consumed audio frames")?;
    }
    Ok((read, answer))
}

fn await_audio(page: &mut Session<'_>, session: &Value, seen: &mut Vec<String>) -> Result<()> {
    let deadline = Instant::now() + Duration::from_secs(3);
    let mut previous = Instant::now();
    while Instant::now() < deadline {
        if seen.iter().any(|line| line == "resumed running") && audio_run(page)?.0 > 0 {
            return Ok(());
        }
        std::thread::sleep(Duration::from_millis(10));
        let now = Instant::now();
        let ms = u64::try_from(now.duration_since(previous).as_millis())?.max(1);
        previous = now;
        let turn = page.call(
            "",
            &json!({
                "op":"scriptSession","action":"advance","session":session,"ms":ms
            }),
            SIZE,
        )?;
        seen.extend(logs(&turn)?);
    }
    Err(format!("audio did not resume and deliver null-sink frames: {seen:?}").into())
}

#[test]
#[ignore = "set FOAFNAUT_TEST_ENGINE to the matching Settings engine and FOAFNAUT_AUDIO_SINK=null"]
fn audio_permission_applies_to_new_sessions_and_keeps_trusted_activation() -> Result<()> {
    assert_eq!(std::env::var("FOAFNAUT_AUDIO_SINK").as_deref(), Ok("null"));
    let engine = engine()?;
    let viewport = Viewport::unscaled(SIZE);
    let mut old = engine.session()?;
    choose(&old, "bubblepop", false);
    let mut old_document = Document::embedded(AUDIO, URL);
    let old_start = start_document(&mut old, &mut old_document, 1, false, viewport)?
        .ok_or("missing audio session")?;
    let mut old_logs = logs(&old_start)?;
    assert!(old_logs.iter().any(|line| line == "made suspended"));
    assert!(old_start["nextWake"].is_null());
    assert_eq!(audio_run(&mut old)?.0, 0);

    let mut permitted = engine.session()?;
    choose(&permitted, "bubblepop", true);
    let mut permitted_document = Document::embedded(AUDIO, URL);
    let permitted_start =
        start_document(&mut permitted, &mut permitted_document, 1, false, viewport)?
            .ok_or("missing permitted session")?;
    let mut permitted_logs = logs(&permitted_start)?;
    await_audio(
        &mut permitted,
        &permitted_start["session"],
        &mut permitted_logs,
    )?;

    // Updating global preferences cannot release an already suspended session.
    let still_waiting = old.call(
        "",
        &json!({
            "op":"scriptSession","action":"advance","session":old_start["session"],"ms":100
        }),
        SIZE,
    )?;
    old_logs.extend(logs(&still_waiting)?);
    assert!(
        !old_logs
            .iter()
            .any(|line| line.starts_with("resumed") || line.starts_with("statechange"))
    );
    assert!(still_waiting["nextWake"].is_null());
    assert_eq!(audio_run(&mut old)?.0, 0);

    let mut disabled = engine.session()?;
    choose(&disabled, "bubblepop", false);
    let mut disabled_document = Document::embedded(AUDIO, URL);
    let disabled_start = start_document(&mut disabled, &mut disabled_document, 1, false, viewport)?
        .ok_or("missing later session")?;
    assert!(disabled_start["nextWake"].is_null());
    assert_eq!(audio_run(&mut disabled)?.0, 0);
    let continued = permitted.call(
        "",
        &json!({
            "op":"scriptSession","action":"advance","session":permitted_start["session"],"ms":25
        }),
        SIZE,
    )?;
    check_turn(&continued)?;
    assert!(
        continued["nextWake"].as_u64().is_some(),
        "turning permission off must not stop a prior running session"
    );

    // The existing displayed-hit pointer route still activates the original
    // default-denied session while the global permission remains off.
    for (kind, buttons) in [("down", 1), ("up", 0)] {
        let mut hit = crate::presented_node_at(
            &mut old,
            &old_document,
            &old_start["commands"],
            viewport,
            None,
            [20, 20],
            &AnimationFrame::default(),
        )?;
        assert!(hit["node"].is_u64());
        hit["op"] = json!("scriptSession");
        hit["action"] = json!("pointer");
        hit["session"] = old_start["session"].clone();
        hit["kind"] = json!(kind);
        hit["button"] = json!(0);
        hit["buttons"] = json!(buttons);
        hit["pointerType"] = json!("mouse");
        old_logs.extend(logs(&old.call("", &hit, SIZE)?)?);
    }
    await_audio(&mut old, &old_start["session"], &mut old_logs)?;
    for page in [&mut old, &mut permitted, &mut disabled] {
        page.call("", &json!({"op":"scriptSession","action":"close"}), SIZE)?;
        assert_eq!(page.call("", &json!({"op":"audioRuns"}), SIZE)?["runs"], 0);
    }
    Ok(())
}
