use std::collections::VecDeque;
use std::rc::Rc;

use super::*;

#[derive(Clone)]
struct Grant {
    url: &'static str,
    identity: Rc<()>,
}

impl FileGrant for Grant {
    fn url(&self) -> &str {
        self.url
    }
}

struct TestHost;

impl Host for TestHost {
    const PLATFORM: &'static str = "other";
    const STORAGE_ROOT_FORM: bool = false;

    fn field_key(_: &Event) -> Option<(i32, i32)> {
        None
    }

    fn command_key(_: &Event) -> Option<CommandKey> {
        None
    }
}

struct CapableHost;

impl Host for CapableHost {
    const PLATFORM: &'static str = "mac";
    const STORAGE_ROOT_FORM: bool = false;
    const NATIVE_CONSOLE: bool = true;
    const NATIVE_PROFILE: bool = true;
    const NATIVE_OUTSIDE: bool = true;

    fn field_key(_: &Event) -> Option<(i32, i32)> {
        None
    }

    fn command_key(event: &Event) -> Option<CommandKey> {
        match event.kind {
            5 => Some(CommandKey::Native {
                key: event.a,
                modifiers: event.b,
            }),
            16 => Some(CommandKey::Named {
                key: "l",
                modifier: "Shift+Control".to_owned(),
            }),
            _ => None,
        }
    }
}

struct Replies {
    pending: VecDeque<Value>,
    requests: Vec<Value>,
}

impl Replies {
    fn new(replies: impl IntoIterator<Item = Value>) -> Self {
        Self {
            pending: replies.into_iter().collect(),
            requests: Vec::new(),
        }
    }

    fn done(&self) {
        assert!(self.pending.is_empty(), "unused engine reply");
    }
}

impl EngineQuery for Replies {
    fn call(&mut self, html: &str, request: &Value, size: [u32; 2]) -> Result<Value> {
        assert_eq!(html, "");
        assert_eq!(size, [1, 1]);
        self.requests.push(request.clone());
        self.pending
            .pop_front()
            .ok_or_else(|| "unexpected engine call".into())
    }
}

fn history(url: &str, entries: &[&str], index: usize) -> Value {
    json!({
        "history":{"entries":entries,"index":index},
        "url":url,"canBack":index > 0,"canForward":index + 1 < entries.len()
    })
}

#[test]
fn shell_routes_and_startup_report_only_the_hosts_available_services() -> Result<()> {
    fn trace<H: Host>(enabled: bool) -> Result<()> {
        const START: &str = "https://example.test/";
        const NEXT: &str = "https://example.test/next";
        let mut replies = Replies::new([
            history(START, &[START], 0),
            json!({"focus":"page"}),
            json!({"route":"navigate","url":NEXT}),
            json!({"route":"navigate","url":START}),
        ]);
        let browser = Browser::<Grant, H>::open(&mut replies, START, Some(1))?;
        assert_eq!(browser.shell().unwrap()["nativeConsole"], enabled);
        assert!(matches!(
            browser.follow_link(&mut replies, START, START, &json!(NEXT), None)?,
            Some(LinkAction::Navigate(_))
        ));
        assert_eq!(startup_web_address::<H>(&mut replies, START)?, START);
        for request in &replies.requests[2..] {
            assert_eq!(request["op"], "shellRoute");
            assert_eq!(request["nativeProfile"], enabled);
            assert_eq!(request["nativeOutside"], enabled);
            assert_eq!(request["files"], false);
        }
        assert_eq!(replies.requests[2]["href"], NEXT);
        assert_eq!(replies.requests[3]["address"], START);
        replies.done();
        Ok(())
    }

    trace::<TestHost>(false)?;
    trace::<CapableHost>(true)
}

#[test]
fn native_and_named_key_facts_keep_their_original_request_fields() -> Result<()> {
    let mut replies = Replies::new([json!({"command":17}), json!({"command":19})]);
    let native = Event {
        kind: 5,
        a: 37,
        b: 1 << 20,
        ..Event::default()
    };
    assert_eq!(command_for::<CapableHost>(&mut replies, &native)?, Some(17));
    let named = Event {
        kind: 16,
        a: 108,
        ..Event::default()
    };
    assert_eq!(command_for::<CapableHost>(&mut replies, &named)?, Some(19));
    assert_eq!(
        replies.requests,
        [
            json!({"op":"pageKey","key":37,"modifiers":1 << 20}),
            json!({"op":"keyCommand","platform":"mac","modifier":"Shift+Control","key":"l"}),
        ]
    );

    // A native menu command already carries the engine's command number and
    // therefore must not be queried or remapped through either key ABI.
    let menu = Event {
        kind: 10,
        a: 23,
        ..native
    };
    assert_eq!(command_for::<CapableHost>(&mut replies, &menu)?, Some(23));
    assert_eq!(command_for::<TestHost>(&mut replies, &native)?, None);
    assert_eq!(replies.requests.len(), 2);
    replies.done();
    Ok(())
}

#[test]
fn selected_grant_is_retained_by_identity_only_for_its_history() -> Result<()> {
    const START: &str = "https://example.test/";
    const FILE: &str = "file:///picked/page.html";
    let identity = Rc::new(());
    let grant = Grant {
        url: FILE,
        identity: identity.clone(),
    };
    let route = json!({"route":"navigate","url":FILE});
    let file_history = history(FILE, &[START, FILE], 1);
    let mut replies = Replies::new([
        history(START, &[START], 0),
        route.clone(),
        file_history.clone(),
    ]);
    let mut browser = Browser::<Grant, TestHost>::open(&mut replies, START, None)?;
    let destination = browser.selected_file(&mut replies, START, grant)?;
    assert!(Rc::ptr_eq(
        &destination.local_file.as_ref().unwrap().identity,
        &identity
    ));
    assert_eq!(replies.requests[1]["files"], true);
    browser.committed(&mut replies, FILE, destination)?;

    // A page/address route with the same URL does not recover the picker's grant.
    let addressed = route_destination::<Grant>(&route).ok_or("missing test destination")?;
    assert!(addressed.local_file.is_none());
    assert!(browser.history_file(&addressed).is_none());

    let mut reload = file_history;
    reload["action"] = json!("reload");
    let reload = history_destination::<Grant>(reload)?.ok_or("missing reload")?;
    let retained = browser
        .history_file(&reload)
        .ok_or("missing retained grant")?;
    assert!(Rc::ptr_eq(&retained.identity, &identity));

    // When the engine's committed history no longer contains the URL, its grant
    // must leave the controller too. A later matching string cannot restore it.
    let mut pruned = history(START, &[START], 0);
    pruned["action"] = json!("back");
    let pruned = history_destination::<Grant>(pruned)?.ok_or("missing back destination")?;
    browser.committed(&mut replies, START, pruned)?;
    assert!(browser.history_file(&reload).is_none());
    replies.done();
    Ok(())
}

#[test]
fn a_reply_for_another_url_cannot_acquire_the_selected_grant() -> Result<()> {
    const START: &str = "https://example.test/";
    let mut replies = Replies::new([
        history(START, &[START], 0),
        json!({"route":"navigate","url":"file:///another.html"}),
    ]);
    let browser = Browser::<Grant, TestHost>::open(&mut replies, START, None)?;
    let grant = Grant {
        url: "file:///picked.html",
        identity: Rc::new(()),
    };
    assert!(browser.selected_file(&mut replies, START, grant).is_err());
    assert!(browser.local_files.is_empty());
    replies.done();
    Ok(())
}

#[test]
fn link_release_keeps_the_original_press_owner_across_session_changes() -> Result<()> {
    const START: &str = "https://example.test/";
    const NEXT: &str = "https://example.test/next";
    for (down_scripted, up_scripted) in [(false, true), (true, true), (true, false)] {
        let page_owns_press = down_scripted && up_scripted;
        let target = json!({"href":NEXT,"sourceNode":7});
        let mut answers = vec![
            history(START, &[START], 0),
            target.clone(),
            json!({"action":"click"}),
        ];
        if !page_owns_press {
            answers.push(target);
        }
        answers.push(json!({"gesture":"follow"}));
        if !page_owns_press {
            answers.push(json!({"route":"navigate","url":NEXT}));
        }
        let mut replies = Replies::new(answers);
        let mut browser = Browser::<Grant, TestHost>::open(&mut replies, START, None)?;
        browser.shown(41, [320, 480]);
        let down = Event {
            kind: 2,
            a: 10,
            b: 20,
            flags: 1 << 8,
            ..Event::default()
        };
        let up = Event { kind: 4, ..down };
        assert!(
            browser
                .input(&mut replies, START, START, &down, down_scripted, None)?
                .is_none()
        );
        let action = browser.input(&mut replies, START, START, &up, up_scripted, None)?;
        match (page_owns_press, action) {
            (true, Some(LinkAction::PageClick(click))) => assert_eq!(click.source_node, 7),
            (false, Some(LinkAction::Navigate(destination))) => {
                assert_eq!(destination.url, NEXT);
                assert_eq!(destination.initiator, START);
            }
            _ => panic!("release changed ownership of the original press"),
        }
        let operations: Vec<_> = replies
            .requests
            .iter()
            .map(|request| request["op"].as_str().unwrap())
            .collect();
        if page_owns_press {
            assert_eq!(
                operations,
                ["historyPush", "nativeLinkHit", "pointerUp", "linkGesture"]
            );
        } else {
            assert_eq!(
                operations,
                [
                    "historyPush",
                    "nativeLinkHit",
                    "pointerUp",
                    "nativeLinkHit",
                    "linkGesture",
                    "shellRoute"
                ]
            );
        }
        replies.done();
    }
    Ok(())
}

#[test]
fn second_press_in_the_focused_address_field_places_the_caret() -> Result<()> {
    const START: &str = "https://example.test/";
    let mut replies = Replies::new([
        history(START, &[START], 0),
        json!({"focus":null}),
        json!({"control":"address"}),
        json!({"control":"address"}),
        json!({"address":START,"sel":[0,21]}),
        json!({"control":"address"}),
        json!({"address":START,"sel":[5,5]}),
    ]);
    let mut browser = Browser::<Grant, TestHost>::open(&mut replies, START, Some(2))?;
    browser.shown(1, [320, 480]);
    struct NoClipboard;
    impl Clipboard for NoClipboard {
        fn read(&self) -> String {
            String::new()
        }
        fn write(&self, _: &str) {}
    }
    let clipboard = NoClipboard;
    let press = Event {
        kind: 2,
        a: 77,
        b: 10,
        ..Event::default()
    };
    let release = Event { kind: 4, ..press };
    browser.address_input(&mut replies, START, START, &press, &clipboard)?;
    let outcome = browser
        .address_input(&mut replies, START, START, &release, &clipboard)?
        .expect("release focuses");
    assert!(outcome.address_focused && browser.address_focused());
    let outcome = browser
        .address_input(&mut replies, START, START, &press, &clipboard)?
        .expect("press places");
    assert!(outcome.redraw && outcome.consumed);
    let place = replies.requests.last().unwrap();
    assert_eq!(place["op"], "shellPlace");
    assert_eq!(place["x"], 77);
    assert_eq!(place["width"], 320);
    assert_eq!(place["extend"], false);
    assert_eq!(place["clicks"], 1);
    assert_eq!(browser.shell().unwrap()["sel"], json!([5, 5]));
    replies.done();
    Ok(())
}

#[test]
fn a_double_and_a_triple_tap_in_the_focused_field_give_their_count_to_the_engine() -> Result<()> {
    // iOS Safari and Firefox: a double tap or click selects a word, a triple one all the text.
    // The host gives the count in bits 8 to 15; the engine decides (`Shell.placeClicks`).
    const START: &str = "https://example.test/";
    let mut replies = Replies::new([
        history(START, &[START], 0),
        json!({"focus":null}),
        json!({"control":"address"}),
        json!({"address":START,"sel":[8,15]}),
        json!({"control":"address"}),
        json!({"address":START,"sel":[0,21]}),
    ]);
    let mut browser = Browser::<Grant, TestHost>::open(&mut replies, START, Some(2))?;
    browser.shown(1, [320, 480]);
    browser.chrome.as_mut().unwrap().focused = true;
    struct NoClipboard;
    impl Clipboard for NoClipboard {
        fn read(&self) -> String {
            String::new()
        }
        fn write(&self, _: &str) {}
    }
    for (clicks, sel) in [(2, json!([8, 15])), (3, json!([0, 21]))] {
        let press = Event { kind: 2, a: 90, b: 10, flags: clicks << 8, ..Event::default() };
        browser.address_input(&mut replies, START, START, &press, &NoClipboard)?;
        let place = replies.requests.last().unwrap();
        assert_eq!((place["op"].as_str(), place["clicks"].as_u64()), (Some("shellPlace"), Some(u64::from(clicks))));
        assert_eq!(browser.shell().unwrap()["sel"], sel);
    }
    replies.done();
    Ok(())
}

#[test]
fn the_text_input_system_sets_the_selection_only_in_a_focused_field() -> Result<()> {
    const START: &str = "https://example.test/";
    let mut replies = Replies::new([
        history(START, &[START], 0),
        json!({"focus":null}),
        json!({"address":START,"cursor":3,"anchor":1}),
        json!({"address":"hx y","cursor":3,"anchor":3}),
    ]);
    let mut browser = Browser::<Grant, TestHost>::open(&mut replies, START, Some(2))?;
    assert_eq!(browser.address_field().unwrap()["focused"], false);
    // No focus: no engine call.
    assert!(!browser.address_select(&mut replies, 1, 3, None)?);
    browser.chrome.as_mut().unwrap().focused = true;
    assert!(browser.address_select(&mut replies, 1, 3, None)?);
    let select = replies.requests.last().unwrap();
    assert_eq!(select["op"], "shellSelect");
    assert_eq!((select["anchor"].as_u64(), select["cursor"].as_u64()), (Some(1), Some(3)));
    assert!(select.get("text").is_none());
    assert_eq!(browser.address_field().unwrap()["cursor"], 3);
    assert!(browser.address_select(&mut replies, 1, 3, Some("x y"))?);
    assert_eq!(replies.requests.last().unwrap()["text"], "x y");
    let field = browser.address_field().unwrap();
    assert_eq!((field["address"].as_str(), field["focused"].as_bool()), (Some("hx y"), Some(true)));
    replies.done();
    Ok(())
}

#[test]
fn the_bookmark_star_and_the_tab_list_carry_the_engines_answers() -> Result<()> {
    const START: &str = "https://example.test/";
    let mut replies = Replies::new([history(START, &[START], 0), json!({"focus":"page"})]);
    let mut browser = Browser::<Grant, TestHost>::open(&mut replies, START, Some(1))?;
    let shell = browser.shell().ok_or("no shell")?;
    assert!(shell.get("bookmarks").is_none(), "no store: no star");
    browser.bookmarked = Some(true);
    let shell = browser.shell().ok_or("no shell")?;
    assert_eq!((shell["bookmarks"].clone(), shell["bookmarked"].clone()), (json!(true), json!(true)));
    let press = |kind| Event { kind, a: 40, b: 10, flags: 1 << 8, ..Event::default() };
    let clipboard = MemoryClip::default();
    replies = Replies::new([
        json!({"control":"bookmark","bookmarkAction":"unbookmark"}),
        json!({"control":"bookmark","bookmarkAction":"unbookmark"}),
    ]);
    assert!(browser.address_input(&mut replies, START, START, &press(2), &clipboard)?.is_some());
    let outcome = browser.address_input(&mut replies, START, START, &press(4), &clipboard)?.ok_or("no outcome")?;
    assert_eq!(replies.requests[0]["platform"], "other");
    assert_eq!(outcome.bookmark.as_deref(), Some("unbookmark"));
    replies.done();
    // The tabs control on a touch screen: the engine opens its list of tabs (`shellPopup` tabs),
    // a touch menu drawn over the page; the host shows no sheet of its own (issue 1473).
    let tabs = json!({"control":"tabs","tabList":true});
    replies = Replies::new([tabs.clone(), tabs, json!({"address":START,"popup":true,"popupTabs":true,"handled":true})]);
    browser.address_input(&mut replies, START, START, &press(2), &clipboard)?;
    let outcome = browser.address_input(&mut replies, START, START, &press(4), &clipboard)?.ok_or("no outcome")?;
    assert!(outcome.redraw && outcome.tab.is_none() && outcome.bookmark.is_none());
    assert_eq!((replies.requests[2]["op"].clone(), replies.requests[2]["action"].clone()), (json!("shellPopup"), json!("tabs")));
    let shell = browser.shell().ok_or("no shell")?;
    assert_eq!((shell["popupTabs"].clone(), shell.get("handled")), (json!(true), None));
    replies.done();
    // A row of the list: the engine's tab change; the engine closes the menu.
    let row = json!({"control":"popupNewTab","popupAction":{"action":"tab","tabChange":{"action":"open","active":1}}});
    replies = Replies::new([row.clone(), row, json!({"address":START,"popup":false,"handled":true})]);
    browser.address_input(&mut replies, START, START, &press(2), &clipboard)?;
    let outcome = browser.address_input(&mut replies, START, START, &press(4), &clipboard)?.ok_or("no outcome")?;
    assert!(matches!(outcome.tab.as_ref().map(|t| &t.change), Some(TabChange::Open { active: 1, .. })));
    assert_eq!((replies.requests[2]["op"].clone(), replies.requests[2]["action"].clone()), (json!("shellPopup"), json!("close")));
    assert_eq!(browser.shell().ok_or("no shell")?["popup"], false);
    replies.done();
    Ok(())
}

#[derive(Default)]
struct MemoryClip(std::cell::RefCell<String>);

impl Clipboard for MemoryClip {
    fn read(&self) -> String {
        self.0.borrow().clone()
    }

    fn write(&self, text: &str) {
        *self.0.borrow_mut() = text.to_owned();
    }
}

#[test]
fn every_built_in_page_route_gives_a_destination() -> Result<()> {
    // A typed `foafnaut://offline` did nothing on the iPhone (2026-12-07): the route was dropped
    // here. Each page that the engine routes reaches the host, which loads it or fails visibly.
    for (name, url) in [
        ("offline", "foafnaut://offline"),
        ("app", "foafnaut://app/first"),
        ("settings", "foafnaut://settings"),
        ("accessibility", "foafnaut://accessibility"),
    ] {
        let route = json!({"route":"page","name":name,"url":url});
        let destination = route_destination::<Grant>(&route).ok_or("no destination")?;
        assert_eq!(destination.page.as_deref(), Some(name));
        assert_eq!(destination.url, url);
    }
    assert!(route_destination::<Grant>(&json!({"route":"page","url":"foafnaut://x"})).is_none());
    Ok(())
}

#[test]
fn a_form_post_reaches_the_navigation_request_with_lean_s_method_bytes_and_type() -> Result<()> {
    use base64::Engine as _;
    use base64::engine::general_purpose::STANDARD;
    const START: &str = "https://example.test/form.html";
    const ACTION: &str = "https://example.test/submit";
    // multipart/form-data with a byte above 0x7F (U+00E9 in UTF-8): the host passes the
    // engine's bytes; it neither encodes the form nor converts the body.
    let bytes: &[u8] = b"--b\r\nContent-Disposition: form-data; name=\"n\"\r\n\r\n\xc3\xa9\r\n--b--\r\n";
    let encoded = STANDARD.encode(bytes);
    let content_type = "multipart/form-data; boundary=b";
    // the script turn's `navigate` (Lean: WebScripts.navFields)
    let nav = json!({"url":ACTION,"method":"post","bodyBase64":encoded,"contentType":content_type});
    let mut replies = Replies::new([
        history(START, &[START], 0),
        // Lean's shellRoute answer for that form (WebDocument, op shellRoute with `form`)
        json!({"route":"navigate","url":ACTION,"post":{"bodyBase64":encoded,"bodyType":content_type}}),
    ]);
    let browser = Browser::<Grant, TestHost>::open(&mut replies, START, None)?;
    let Some(LinkAction::Navigate(destination)) =
        browser.form_input(&mut replies, START, START, nav.clone(), true)?
    else {
        return Err("the form gave no navigation".into());
    };
    // the request to Lean carries the turn's `navigate` unchanged
    assert_eq!(replies.requests[1]["op"], "shellRoute");
    assert_eq!(replies.requests[1]["form"], nav);
    let post = destination.post.as_deref().ok_or("the navigation lost its POST")?;
    let start = crate::loading::NavigationRequest {
        url: &destination.url,
        initiator: &destination.initiator,
        post: Some(post),
    }
    .start();
    assert_eq!(start["method"], "POST");
    assert_eq!(start["url"], ACTION);
    assert_eq!(start["initiator"], START);
    assert_eq!(start["bodyType"], content_type);
    let sent = STANDARD.decode(start["bodyBase64"].as_str().ok_or("no body")?)?;
    assert_eq!(sent, bytes);
    // a GET route gives a GET request with no body
    let get = crate::loading::NavigationRequest::get(ACTION, START).start();
    assert_eq!(get["method"], "GET");
    assert!(get.get("bodyBase64").is_none());
    replies.done();
    Ok(())
}
