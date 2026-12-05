//! Matching-engine checks for the lazy, Lean-admitted default-input session.
//!
//! These use the production starter, key transport, presented hit testing and
//! first-frame queue. They do not create a window or assert physical delivery.

use super::*;
use bubblepop_native_core::input::FirstFrameInput;
use bubblepop_native_core::presentation::AnimationFrame;
use window::Event;

const INPUT_URL: &str = "https://example.test/default-input";
const INPUT_SIZE: [u32; 2] = [480, 240];
const INPUT_STYLE: &str = "<style>body{margin:0}#target{display:block;width:160px;height:40px;margin:0;padding:0}</style>";

fn input_engine() -> Result<Engine, Box<dyn Error>> {
    let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
    Engine::open(Path::new(&library))
}

fn input_document(content: &str) -> Document {
    Document::internal(format!("{INPUT_STYLE}{content}"), INPUT_URL.into())
}

fn input_event(kind: u32, a: i32, time: u32) -> Event {
    Event {
        kind,
        a,
        b: 0,
        time,
        flags: 0,
    }
}

fn pointer_event(kind: u32, time: u32) -> Event {
    Event {
        b: 13,
        ..input_event(kind, 30, time)
    }
}

fn retain_input_commands(turn: &Value, commands: &mut Value) -> Result<(), Box<dyn Error>> {
    check_turn(turn)?;
    assert_eq!(
        turn["logs"],
        json!([]),
        "input must not execute author code"
    );
    if let Some(updated) = turn.get("commands") {
        *commands = updated.clone();
    }
    Ok(())
}

/// Replay the raw pointer through the same presented-hit and pointer contract
/// as the window loop, without replacing the event that initiated startup.
fn replay_input_pointer(
    page: &mut Session<'_>,
    document: &Document,
    session: &Value,
    commands: &Value,
    event: &Event,
    viewport: Viewport,
) -> Result<Value, Box<dyn Error>> {
    let mut hit = presented_node_at(
        page,
        document,
        commands,
        viewport,
        None,
        [event.a, event.b],
        &AnimationFrame::default(),
    )?;
    assert!(hit["node"].is_u64(), "the fixture must hit an actual node");
    let down = event.kind == 2;
    assert!(down || event.kind == 4);
    hit["op"] = json!("scriptSession");
    hit["action"] = json!("pointer");
    hit["session"] = session.clone();
    hit["kind"] = json!(if down { "down" } else { "up" });
    hit["button"] = json!(0);
    hit["buttons"] = json!(u32::from(down));
    hit["pressure"] = json!(if down { 0.5 } else { 0.0 });
    hit["pointerType"] = json!("mouse");
    hit["modifiers"] = json!(event.flags & 15);
    let turn = page.call("", &hit, viewport.size)?;
    finish_document_turn(page, turn, viewport.size, document.remote)
}

fn input_text(
    page: &mut Session<'_>,
    document: &Document,
    commands: &Value,
) -> Result<String, Box<dyn Error>> {
    let text = document.request(
        page,
        &json!({"op":"selectedText", "url":document.url, "commands":commands,
            "selection":"all"}),
        INPUT_SIZE,
    )?;
    Ok(text["text"]
        .as_str()
        .ok_or("missing selected text")?
        .trim()
        .to_owned())
}

#[test]
#[ignore = "set FOAFNAUT_TEST_ENGINE to the matching libweb-render"]
fn default_input_replays_first_press_release_and_text_after_presentation()
-> Result<(), Box<dyn Error>> {
    let engine = input_engine()?;
    let viewport = Viewport::unscaled(INPUT_SIZE);
    for target in [
        "<input id=target>",
        "<textarea id=target></textarea>",
        "<div id=target contenteditable></div>",
        "<script type=application/json>console.log('author code')</script><input id=target>",
    ] {
        let mut page = engine.session()?;
        let mut document = input_document(target);
        let description = document.describe(&mut page, INPUT_SIZE)?;
        assert_eq!(description.scripts, 0, "{target}");
        assert!(!description.has_form, "{target}");
        assert!(start_document(&mut page, &mut document, 0, false, viewport)?.is_none());

        let original = vec![
            pointer_event(2, 11),
            pointer_event(4, 12),
            input_event(9, 'X' as i32, 13),
        ];
        let mut input = FirstFrameInput::default();
        let held = input.admit(false, original.clone(), |request| {
            page.call("", request, INPUT_SIZE)
        })?;
        assert!(held.ready.is_empty());
        assert_eq!(held.refused, 0);
        assert!(input.waiting());
        let admitted = input.admit(true, vec![], |request| page.call("", request, INPUT_SIZE))?;
        let ready: Vec<_> = admitted.ready.into_iter().collect();
        assert_eq!(ready, original, "startup must preserve the entire raw FIFO");

        let mut session = None;
        let mut commands = json!([]);
        for event in ready {
            if session.is_none() {
                let started =
                    start_default_input_session(&mut page, &document, &event, false, viewport)?
                        .ok_or("the first primary press did not start input")?;
                retain_input_commands(&started, &mut commands)?;
                session = Some(started["session"].clone());
            }
            let session = session.as_ref().unwrap();
            let turn = if matches!(event.kind, 2 | 4) {
                replay_input_pointer(&mut page, &document, session, &commands, &event, viewport)?
            } else {
                script_window_key(&mut page, session, &event, INPUT_SIZE, false)?
            };
            retain_input_commands(&turn, &mut commands)?;
        }
        assert_eq!(
            input_text(&mut page, &document, &commands)?,
            "X",
            "{target}"
        );
    }
    Ok(())
}

#[test]
#[ignore = "set FOAFNAUT_TEST_ENGINE to the matching libweb-render"]
fn default_input_replays_first_tab_from_both_native_key_bridges() -> Result<(), Box<dyn Error>> {
    let engine = input_engine()?;
    let viewport = Viewport::unscaled(INPUT_SIZE);
    for (kind, code, release) in [(5, 48, 17), (16, 9, 18)] {
        let mut page = engine.session()?;
        let document = input_document("<input id=target>");
        let tab = Event {
            flags: 2,
            ..input_event(kind, code, 21)
        };
        let start = start_default_input_session(&mut page, &document, &tab, false, viewport)?
            .ok_or("Tab-first input did not start")?;
        let session = &start["session"];
        let mut commands = json!([]);
        retain_input_commands(&start, &mut commands)?;
        for event in [
            tab,
            input_event(release, code, 22),
            input_event(9, 'X' as i32, 23),
        ] {
            let turn = script_window_key(&mut page, session, &event, INPUT_SIZE, false)?;
            retain_input_commands(&turn, &mut commands)?;
        }
        assert_eq!(
            input_text(&mut page, &document, &commands)?,
            "X",
            "native kind {kind}"
        );
    }

    // Committed text can create the default session, but does not invent focus.
    let mut page = engine.session()?;
    let document = input_document("<input id=target>");
    let text = input_event(9, 'Q' as i32, 31);
    let start = start_default_input_session(&mut page, &document, &text, false, viewport)?
        .ok_or("committed text did not start input")?;
    let session = &start["session"];
    let mut commands = start["commands"].clone();
    let turn = script_window_key(&mut page, session, &text, INPUT_SIZE, false)?;
    retain_input_commands(&turn, &mut commands)?;
    assert_eq!(input_text(&mut page, &document, &commands)?, "");
    for event in [input_event(16, 9, 32), input_event(9, 'X' as i32, 33)] {
        let turn = script_window_key(&mut page, session, &event, INPUT_SIZE, false)?;
        retain_input_commands(&turn, &mut commands)?;
    }
    assert_eq!(input_text(&mut page, &document, &commands)?, "X");
    Ok(())
}

#[test]
#[ignore = "set FOAFNAUT_TEST_ENGINE to the matching libweb-render"]
fn default_input_preserves_link_presses_and_ignores_non_starting_events()
-> Result<(), Box<dyn Error>> {
    let engine = input_engine()?;
    let mut page = engine.session()?;
    let viewport = Viewport::unscaled(INPUT_SIZE);
    let document = input_document("<a id=target href='/next'>Next page</a><input>");
    let mut browser = navigation::Browser::open(&mut page, INPUT_URL, None)?;
    let framed = frame_with_shell(
        &mut page,
        &document,
        &json!([]),
        viewport,
        None,
        None,
        FrameDetails {
            link_frame: Some(browser.link_frame()),
            ..FrameDetails::default()
        },
    )?;
    browser.shown(
        framed["nativeLinkFrame"]
            .as_u64()
            .ok_or("missing link frame")?,
        INPUT_SIZE,
    );
    let event = Event {
        a: 5,
        b: 8,
        ..pointer_event(2, 41)
    };
    let hit = page.native_link_hit(browser.link_frame(), event.a, event.b)?;
    assert_eq!(hit["href"], "/next");
    assert!(
        browser
            .input(&mut page, INPUT_URL, INPUT_URL, &event, false, None)?
            .is_none()
    );
    assert!(
        start_default_input_session(
            &mut page,
            &document,
            &event,
            hit["href"].is_string(),
            viewport
        )?
        .is_none()
    );
    let release = Event {
        kind: 4,
        time: 42,
        ..event
    };
    let Some(navigation::LinkAction::Navigate(destination)) =
        browser.input(&mut page, INPUT_URL, INPUT_URL, &release, false, None)?
    else {
        return Err("the non-starting link press did not navigate on release".into());
    };
    assert_eq!(destination.url, "https://example.test/next");

    for event in [
        pointer_event(3, 43),
        pointer_event(4, 44),
        input_event(14, 0, 45),
        input_event(17, 0, 46),
        input_event(18, 0, 47),
        input_event(1, 480, 48),
        Event {
            flags: 1 << 16,
            ..pointer_event(2, 49)
        },
        Event {
            flags: 2 << 16,
            ..pointer_event(2, 50)
        },
    ] {
        assert!(
            start_default_input_session(&mut page, &document, &event, false, viewport)?.is_none(),
            "unexpected start for {event:?}"
        );
    }
    Ok(())
}

#[test]
#[ignore = "set FOAFNAUT_TEST_ENGINE to the matching libweb-render"]
fn default_input_keeps_link_press_owner_across_lazy_key_start() -> Result<(), Box<dyn Error>> {
    let engine = input_engine()?;
    let mut page = engine.session()?;
    let viewport = Viewport::unscaled(INPUT_SIZE);
    let document = input_document("<a id=target href='/next'>Next page</a><input>");
    let mut browser = navigation::Browser::open(&mut page, INPUT_URL, None)?;
    let framed = frame_with_shell(
        &mut page,
        &document,
        &json!([]),
        viewport,
        None,
        None,
        FrameDetails {
            link_frame: Some(browser.link_frame()),
            ..FrameDetails::default()
        },
    )?;
    browser.shown(
        framed["nativeLinkFrame"]
            .as_u64()
            .ok_or("missing link frame")?,
        INPUT_SIZE,
    );
    let down = Event {
        a: 5,
        b: 8,
        ..pointer_event(2, 51)
    };
    let hit = page.native_link_hit(browser.link_frame(), down.a, down.b)?;
    assert!(hit["href"].is_string());
    assert!(
        browser
            .input(&mut page, INPUT_URL, INPUT_URL, &down, false, None)?
            .is_none()
    );
    assert!(start_default_input_session(&mut page, &document, &down, true, viewport)?.is_none());

    // This event creates a session, but that session never received link-down.
    let key = input_event(9, 'Q' as i32, 52);
    let start = start_default_input_session(&mut page, &document, &key, false, viewport)?
        .ok_or("the intervening key did not start default input")?;
    let mut commands = json!([]);
    retain_input_commands(&start, &mut commands)?;
    let typed = script_window_key(&mut page, &start["session"], &key, INPUT_SIZE, false)?;
    retain_input_commands(&typed, &mut commands)?;

    let up = Event {
        kind: 4,
        time: 53,
        ..down
    };
    let Some(navigation::LinkAction::Navigate(destination)) =
        browser.input(&mut page, INPUT_URL, INPUT_URL, &up, true, None)?
    else {
        return Err("lazy key startup stole a link press it never received".into());
    };
    assert_eq!(destination.url, "https://example.test/next");
    Ok(())
}

#[test]
#[ignore = "set FOAFNAUT_TEST_ENGINE to the matching libweb-render"]
fn default_input_rechecks_author_code_and_child_frames_at_start() -> Result<(), Box<dyn Error>> {
    let engine = input_engine()?;
    let viewport = Viewport::unscaled(INPUT_SIZE);
    for content in [
        "<script>console.log('author code')</script><input>",
        "<script type=' '>console.log('author code')</script><input>",
        "<script type=module>console.log('author code')</script><input>",
        "<input onfocus=\"console.log('author code')\">",
        "<svg onload=\"console.log('author code')\"></svg><input>",
        "<template><script>console.log('author code')</script></template><input>",
        "<iframe src='/child'></iframe><input>",
        "<iframe sandbox=allow-scripts srcdoc=\"<script>console.log('author code')</script>\"></iframe><input>",
    ] {
        let mut page = engine.session()?;
        let document = input_document(content);
        assert!(
            start_default_input_session(
                &mut page,
                &document,
                &pointer_event(2, 61),
                false,
                viewport
            )?
            .is_none(),
            "{content}"
        );
        // A caller cannot bypass Lean admission by forging a positive plan.
        let result = document.request(
            &mut page,
            &json!({"op":"scriptSession", "action":"start",
            "url":INPUT_URL, "engine":"bubblepop", "inputOnly":true}),
            INPUT_SIZE,
        );
        let error = result.expect_err("forced input-only startup admitted author code or frames");
        assert!(
            error
                .to_string()
                .contains("default input requires a scriptless document without frames"),
            "{content}: {error}"
        );
    }
    let mut page = engine.session()?;
    let document = input_document("<input>");
    let error = document
        .request(
            &mut page,
            &json!({"op":"scriptSession", "action":"start",
        "url":INPUT_URL, "engine":"quickjs", "inputOnly":true}),
            INPUT_SIZE,
        )
        .expect_err("input-only startup selected an external engine");
    assert!(
        error
            .to_string()
            .contains("default input uses the built-in engine")
    );
    Ok(())
}

#[test]
#[ignore = "set FOAFNAUT_TEST_ENGINE to the matching libweb-render"]
fn default_input_keeps_script_urls_and_data_blocks_inert() -> Result<(), Box<dyn Error>> {
    let engine = input_engine()?;
    let viewport = Viewport::unscaled(INPUT_SIZE);
    for content in [
        "<a id=target href=\"javascript:console.log('author code')\">Link</a>",
        "<form action=\"javascript:console.log('author code')\"><input id=target></form>",
        "<form action='/safe'><button id=target formaction=\"javascript:console.log('author code')\">Go</button></form>",
        "<script type=application/json>console.log('author code')</script><input id=target value=\"console.log('text only')\">",
    ] {
        let mut page = engine.session()?;
        let document = input_document(content);
        let tab = input_event(16, 9, 71);
        let start = start_default_input_session(&mut page, &document, &tab, false, viewport)?
            .ok_or("an inert attribute or data block prevented input")?;
        let session = &start["session"];
        let mut commands = json!([]);
        retain_input_commands(&start, &mut commands)?;
        for event in [tab, input_event(5, 36, 72)] {
            let turn = script_window_key(&mut page, session, &event, INPUT_SIZE, false)?;
            retain_input_commands(&turn, &mut commands)?;
            assert!(
                turn["navigate"].is_null(),
                "an inert URL unexpectedly navigated: {turn}"
            );
        }
        for event in [pointer_event(2, 73), pointer_event(4, 74)] {
            let turn =
                replay_input_pointer(&mut page, &document, session, &commands, &event, viewport)?;
            retain_input_commands(&turn, &mut commands)?;
            assert!(
                turn["navigate"].is_null(),
                "an inert URL unexpectedly navigated: {turn}"
            );
            if let Some(href) = turn["clickHref"].as_str() {
                let route = page.call(
                    "",
                    &json!({"op":"shellRoute", "document":INPUT_URL,
                    "base":INPUT_URL, "href":href}),
                    INPUT_SIZE,
                )?;
                assert_ne!(
                    route["route"], "navigate",
                    "script URL was followed: {route}"
                );
            }
        }
    }
    Ok(())
}

#[test]
#[ignore = "set FOAFNAUT_TEST_ENGINE to the matching libweb-render"]
fn default_input_plan_and_start_share_url_inferred_xml_syntax() -> Result<(), Box<dyn Error>> {
    let engine = input_engine()?;
    let mut page = engine.session()?;
    let viewport = Viewport::unscaled(INPUT_SIZE);
    // XML element names are case sensitive. An HTML parse would turn this
    // inert SCRIPT element into executable script and refuse the same source.
    let source = "<html xmlns='http://www.w3.org/1999/xhtml'><body style='margin:0'><SCRIPT style='display:none'>console.log('inert XML')</SCRIPT><input id='target' style='display:block;width:160px;height:40px'/></body></html>";
    let document = Document::internal(source.into(), "https://example.test/controls.xhtml".into());
    assert_eq!(document.describe(&mut page, INPUT_SIZE)?.scripts, 0);
    let tab = input_event(16, 9, 81);
    let start = start_default_input_session(&mut page, &document, &tab, false, viewport)?
        .ok_or("the plan did not retain the document's XML syntax")?;
    let session = &start["session"];
    let mut commands = json!([]);
    retain_input_commands(&start, &mut commands)?;
    for event in [tab, input_event(9, 'X' as i32, 82)] {
        let turn = script_window_key(&mut page, session, &event, INPUT_SIZE, false)?;
        retain_input_commands(&turn, &mut commands)?;
    }
    assert_eq!(input_text(&mut page, &document, &commands)?, "X");

    let mut page = engine.session()?;
    let executable = Document::internal(
        source.replace("SCRIPT", "script"),
        "https://example.test/controls.xhtml".into(),
    );
    assert!(start_default_input_session(&mut page, &executable, &tab, false, viewport)?.is_none());
    Ok(())
}
