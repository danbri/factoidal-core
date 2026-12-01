mod console;
mod context_menu;
mod document;
mod download;
mod engine;
mod gpu;
mod http1;
mod navigation;
mod network;
mod profile;
mod selection;
mod settings;
mod socket_http1;
mod tls;
mod window;

use std::error::Error;
use std::future::Future;
use std::path::Path;
use std::pin::Pin;
use std::task::{Context, Poll, Waker};
use std::time::{Duration, Instant};

use document::Document;
use download::Navigation;
use engine::{DeviceLimits, Engine, FontRequest, Session};
use gpu::{Gpu, Scene};
use profile::ProfileStore;
use serde_json::{Value, json};
use window::Window;

const FIXTURE: &str = include_str!("../click.html");
const AUDIO_PAGE: &str = r#"<!doctype html>
<style>body{margin:0} button{width:200px;height:80px}</style>
<button id="go">Play</button>
<script>
const ctx = new AudioContext();
document.getElementById('go').addEventListener('click', () => {
  const tone = new OscillatorNode(ctx, {frequency: 440});
  tone.connect(ctx.destination);
  tone.onended = () => ctx.close().then(() => console.log('audio closed'));
  tone.start();
  tone.stop(ctx.currentTime + 0.10);
  ctx.resume().then(() => console.log('audio running'));
});
</script>"#;
const URL: &str = "file:///click.html";
const SIZE: [u32; 2] = [480, 240];

#[derive(Clone, Copy, PartialEq, Eq)]
struct Viewport {
    size: [u32; 2],
    backing_scale: u32,
}

impl Viewport {
    fn unscaled(size: [u32; 2]) -> Self {
        Self {
            size,
            backing_scale: 1,
        }
    }

    fn apply_scale(self, request: &mut Value) {
        if self.backing_scale != 1 {
            // The engine's device ratio and default text zoom use percent units.
            let percent = self.backing_scale * 100;
            request["zoomUnit"] = json!(percent);
            request["textScalePercent"] = json!(percent);
        }
    }

    fn apply_script_viewport(self, request: &mut Value) {
        request["width"] = json!(self.size[0]);
        request["height"] = json!(self.size[1]);
        self.apply_scale(request);
    }

    fn apply_script_layout(self, document: &Document, request: &mut Value) {
        let mut layout = document.layout_options().unwrap_or_else(|| json!({}));
        self.apply_scale(&mut layout);
        // An empty object also clears a retained layout when moving from 2x to 1x.
        request["layout"] = layout;
    }
}

fn start(page: &mut Session<'_>, size: [u32; 2]) -> Result<Value, Box<dyn Error>> {
    start_fixture(page, FIXTURE, size)
}

fn start_fixture(
    page: &mut Session<'_>,
    html: &'static str,
    size: [u32; 2],
) -> Result<Value, Box<dyn Error>> {
    let turn = start_document(
        page,
        &Document::embedded(html, URL),
        1,
        false,
        Viewport::unscaled(size),
    )?
    .ok_or("the engine declined to run the fixture scripts")?;
    check_turn(&turn)?;
    Ok(turn)
}

fn start_document(
    page: &mut Session<'_>,
    document: &Document,
    scripts: u64,
    has_form: bool,
    viewport: Viewport,
) -> Result<Option<Value>, Box<dyn Error>> {
    let mut request = json!({"op":"scriptPlan","setting":"","scripts":scripts,"host":"native"});
    if has_form {
        request["formInput"] = json!(true);
    }
    let plan = page.call("", &request, viewport.size)?;
    if !plan["run"]
        .as_bool()
        .ok_or("the engine returned no script decision")?
    {
        return Ok(None);
    }
    if plan["engine"] != "bubblepop" {
        return Err(format!("unexpected fresh page-script setting: {plan}").into());
    }
    prepare_fonts(page, document, &json!([]), viewport, None)?;
    let mut start = json!({
        "op":"scriptSession","action":"start","url":document.url,"resources":document.scripts,
        "engine":plan["engine"],"tabTitleHint":true
    });
    viewport.apply_script_viewport(&mut start);
    viewport.apply_script_layout(document, &mut start);
    let turn = document.request(page, &start, viewport.size)?;
    finish_script_start(turn, |answer| page.call("", &answer, viewport.size)).map(Some)
}

const MAX_DECLINED_START_REQUESTS: usize = 64;

/// A suspended script start needs a reply before it can yield a script turn.
/// Native startup supplies no script networking. Status zero is Lean's
/// transport-failure answer, so the engine can continue startup after a failed fetch.
fn finish_script_start(
    mut turn: Value,
    mut continue_start: impl FnMut(Value) -> Result<Value, Box<dyn Error>>,
) -> Result<Value, Box<dyn Error>> {
    let mut suspended_session = None;
    for declines in 0..=MAX_DECLINED_START_REQUESTS {
        let session = turn["session"].as_u64();
        if suspended_session.is_some() && suspended_session != session {
            return Err("script start changed session during a continuation".into());
        }
        let Some(request) = turn.get("netSync") else {
            validate_turn(&turn)?;
            return Ok(turn);
        };
        let Some(session) = session else {
            return Err("malformed engine script continuation".into());
        };
        let Some(id) = request["id"].as_u64() else {
            return Err("malformed engine script continuation".into());
        };
        let resolve = request["resolve"] == true;
        if !turn.as_object().is_some_and(|fields| {
            fields
                .keys()
                .all(|key| matches!(key.as_str(), "session" | "netSync" | "nextSession"))
        }) || turn.get("nextSession").is_some_and(|value| !value.is_u64())
            || request
                .get("resolve")
                .is_some_and(|value| !value.is_boolean())
            || !request["method"]
                .as_str()
                .is_some_and(|method| method.is_empty() == resolve)
            || !request["url"].as_str().is_some_and(|url| !url.is_empty())
            || !request["headers"].as_array().is_some_and(|headers| {
                headers.iter().all(|field| {
                    field
                        .as_array()
                        .is_some_and(|pair| pair.len() == 2 && pair.iter().all(Value::is_string))
                })
            })
        {
            return Err("malformed engine script continuation".into());
        }
        if declines == MAX_DECLINED_START_REQUESTS {
            break;
        }
        suspended_session = Some(session);
        turn = continue_start(json!({
            "op":"scriptSession","action":"syncAnswer","session":session,
            "answer":{"id":id,"status":0}
        }))?;
    }
    Err("engine script start exceeded the continuation limit".into())
}

fn validate_turn(turn: &Value) -> Result<(), Box<dyn Error>> {
    let string_list = |key: &str| {
        turn[key]
            .as_array()
            .is_some_and(|items| items.iter().all(Value::is_string))
    };
    let changed = turn["changed"].as_bool();
    if turn.get("error").is_some()
        || turn.get("netSync").is_some()
        || turn["session"].as_u64().is_none()
        || turn["clock"].as_u64().is_none()
        || !turn
            .get("nextWake")
            .is_some_and(|wake| wake.is_null() || wake.as_u64().is_some())
        || changed.is_none()
        || !string_list("logs")
        || !string_list("errors")
        || match turn.get("commands") {
            Some(commands) => !commands.is_array(),
            None => changed == Some(true),
        }
    {
        return Err("malformed engine script turn".into());
    }
    Ok(())
}

// Explicit smoke fixtures require the page script to finish without an error.
fn check_turn(turn: &Value) -> Result<(), Box<dyn Error>> {
    validate_turn(turn)?;
    if turn["errors"] != json!([]) {
        return Err(format!("script fixture reported errors: {}", turn["errors"]).into());
    }
    Ok(())
}

fn report_page_errors(url: &str, turn: &Value) {
    if turn["errors"]
        .as_array()
        .is_some_and(|errors| !errors.is_empty())
    {
        eprintln!(
            "{}",
            json!({"type":"foafnaut-native-page-errors","url":url,"errors":turn["errors"]})
        );
    }
}

// The engine gives both numbers in its own clock. The host only maps elapsed
// monotonic time to that clock and reports it back when Lean asks for a turn.
struct Wake {
    origin: Instant,
    initial_clock: u64,
    clock: u64,
    due: Option<u64>,
}

impl Wake {
    fn new(turn: &Value) -> Result<Self, Box<dyn Error>> {
        let mut wake = Self {
            origin: Instant::now(),
            initial_clock: 0,
            clock: 0,
            due: None,
        };
        wake.observe(turn)?;
        wake.initial_clock = wake.clock;
        Ok(wake)
    }

    fn observe(&mut self, turn: &Value) -> Result<(), Box<dyn Error>> {
        self.clock = turn["clock"].as_u64().ok_or("script answer has no clock")?;
        self.due = match turn.get("nextWake") {
            Some(Value::Null) => None,
            Some(value) => Some(value.as_u64().ok_or("invalid script wake time")?),
            None => return Err("script answer has no wake time".into()),
        };
        Ok(())
    }

    fn elapsed(&self) -> u64 {
        self.initial_clock
            .saturating_add(u64::try_from(self.origin.elapsed().as_millis()).unwrap_or(u64::MAX))
    }

    fn wait(&self) -> Duration {
        let wait = self
            .due
            .map_or(250, |due| due.saturating_sub(self.elapsed()).min(250));
        Duration::from_millis(wait)
    }

    fn advance(
        &mut self,
        page: &mut Session<'_>,
        session: &Value,
        size: [u32; 2],
    ) -> Result<Option<Value>, Box<dyn Error>> {
        let elapsed = self.elapsed();
        if !self.due.is_some_and(|due| elapsed >= due) {
            return Ok(None);
        }
        let turn = page.call(
            "",
            &json!({
                "op":"scriptSession","action":"advance","session":session,
                "ms":elapsed.saturating_sub(self.clock)
            }),
            size,
        )?;
        validate_turn(&turn)?;
        self.observe(&turn)?;
        Ok(Some(turn))
    }
}

fn check_timer(engine: &Engine) -> Result<(), Box<dyn Error>> {
    let mut page = engine.session()?;
    let start = start_fixture(
        &mut page,
        "<!doctype html><script>setTimeout(() => console.log('timer fired'), 20);</script>",
        SIZE,
    )?;
    let mut wake = Wake::new(&start)?;
    if wake.due.is_none() || start["logs"] != json!([]) {
        return Err("engine did not schedule the fixture timer".into());
    }
    let deadline = Instant::now() + Duration::from_secs(2);
    loop {
        std::thread::sleep(wake.wait());
        if let Some(turn) = wake.advance(&mut page, &start["session"], SIZE)? {
            check_turn(&turn)?;
            if turn["logs"] == json!(["timer fired"]) && wake.due.is_none() {
                return Ok(());
            }
            return Err(format!("unexpected timer turn: {turn}").into());
        }
        if Instant::now() >= deadline {
            return Err("engine timer did not become due".into());
        }
    }
}

fn check_audio(library: &Path) -> Result<(), Box<dyn Error>> {
    let sink = match std::env::var("FOAFNAUT_AUDIO_SINK").as_deref() {
        Ok("null") => "null",
        Ok("coreaudio") if cfg!(target_os = "macos") => "coreaudio",
        _ => return Err("set FOAFNAUT_AUDIO_SINK=null, or coreaudio on macOS".into()),
    };
    let engine = Engine::open(library)?;
    let mut page = engine.session()?;
    let start = start_fixture(&mut page, AUDIO_PAGE, SIZE)?;
    let mut wake = Wake::new(&start)?;
    if wake.due.is_some() {
        return Err("audio scheduled a wake before activation".into());
    }
    let target = page.call(
        AUDIO_PAGE,
        &json!({
            "op":"nodeAt","url":URL,"commands":start["commands"],"x":30,"y":30
        }),
        SIZE,
    )?;
    let node = target["node"]
        .as_u64()
        .ok_or("engine found no audio button")?;
    let click = page.call(
        "",
        &json!({
            "op":"scriptSession","action":"click","session":start["session"],"node":node
        }),
        SIZE,
    )?;
    check_turn(&click)?;
    wake.observe(&click)?;

    let mut frames_read = 0;
    let mut running = false;
    let mut turn = click;
    let deadline = Instant::now() + Duration::from_secs(5);
    while Instant::now() < deadline {
        let audio = page.call("", &json!({"op":"audioRuns"}), SIZE)?;
        let items = audio["items"]
            .as_array()
            .ok_or("engine returned no audio runs")?;
        for item in items {
            if let Some(error) = item["sinkError"].as_str().filter(|error| !error.is_empty()) {
                return Err(format!("audio sink refused: {error}").into());
            }
            frames_read = frames_read.max(
                item["read"]
                    .as_u64()
                    .ok_or("audio run has no frame count")?,
            );
        }
        let logs = turn["logs"].as_array().ok_or("script answer has no logs")?;
        running |= logs.iter().any(|line| line == "audio running");
        if logs.iter().any(|line| line == "audio closed") {
            if !running || frames_read == 0 {
                return Err(
                    "the audio closed without reporting running and delivering frames".into(),
                );
            }
            if audio["spec"] != sink {
                return Err(
                    format!("the engine selected a different audio output: {audio}").into(),
                );
            }
            let device = &audio["device"];
            if sink == "coreaudio"
                && (device["rate"].as_u64().unwrap_or(0) == 0
                    || device["channels"].as_u64().unwrap_or(0) == 0)
            {
                return Err("CoreAudio reported no output device".into());
            }
            println!(
                "{}",
                json!({
                    "audioSink":sink,"activated":true,"consumedFrames":true,
                    "framesRead":frames_read,"device":device,"closed":true
                })
            );
            return Ok(());
        }
        std::thread::sleep(wake.wait());
        if let Some(next) = wake.advance(&mut page, &start["session"], SIZE)? {
            check_turn(&next)?;
            turn = next;
        }
    }
    Err(format!("audio smoke timed out after turn {turn}").into())
}

fn frame_at(
    page: &mut Session<'_>,
    document: &Document,
    commands: &Value,
    size: [u32; 2],
) -> Result<Value, Box<dyn Error>> {
    frame_with_shell(
        page,
        document,
        commands,
        Viewport::unscaled(size),
        None,
        None,
        FrameDetails::default(),
    )
}

fn prepare_fonts(
    page: &mut Session<'_>,
    document: &Document,
    commands: &Value,
    viewport: Viewport,
    shell: Option<&Value>,
) -> Result<(), Box<dyn Error>> {
    let with_shell = shell.is_some();
    if page
        .font_plan
        .as_ref()
        .is_some_and(|(had_shell, previous_viewport, previous)| {
            *had_shell == with_shell && *previous_viewport == viewport && previous == commands
        })
    {
        return Ok(());
    }
    let mut request = json!({"op":"bundledFonts","url":document.url,"commands":commands});
    viewport.apply_scale(&mut request);
    if let Some(shell) = shell {
        request["shell"] = shell.clone();
    }
    let mut answer = document.request(page, &request, viewport.size)?;
    let fonts: Vec<FontRequest> = serde_json::from_value(answer["fonts"].take())?;
    for font in fonts {
        page.load_font(font)?;
    }
    page.font_plan = Some((with_shell, viewport, commands.clone()));
    Ok(())
}

#[derive(Default)]
struct WindowFind {
    wire: Value,
}

impl WindowFind {
    fn apply(
        &mut self,
        page: &mut Session<'_>,
        mut request: Value,
    ) -> Result<(bool, bool), Box<dyn Error>> {
        request["op"] = json!("findWindow");
        request["state"] = self.wire["state"].take();
        let answer = page.call("", &request, [1, 1])?;
        let redraw = answer["shell"] != self.wire["shell"] || answer["effect"] != "none";
        let handled = answer["handled"]
            .as_bool()
            .ok_or("missing Find handling answer")?;
        self.wire = answer;
        Ok((handled, redraw))
    }

    fn open(&self) -> bool {
        self.wire["state"]["open"] == true
    }

    fn focused(&self) -> bool {
        self.wire["state"]["focused"] == true
    }

    fn key(event: &window::Event) -> Option<Value> {
        if event.kind == 9 {
            let text = char::from_u32(u32::try_from(event.a).ok()?)?;
            return Some(json!({"action":"input","text":text}));
        }
        let (key, modifiers) = navigation::field_key(event)?;
        Some(json!({"action":"input","key":key,"modifiers":modifiers}))
    }

    fn render(&self) -> Option<&Value> {
        self.wire.get("render").filter(|value| !value.is_null())
    }

    fn refresh(
        &mut self,
        page: &mut Session<'_>,
        document: &Document,
        commands: &Value,
        viewport: Viewport,
        browser: &mut navigation::Browser,
    ) -> Result<(), Box<dyn Error>> {
        browser.set_find_shell(&self.wire["shell"]);
        let (Some(query), Some(effect @ ("refresh" | "reveal"))) =
            (self.render(), self.wire["effect"].as_str())
        else {
            return Ok(());
        };
        let shell = browser.shell();
        prepare_fonts(page, document, commands, viewport, shell.as_ref())?;
        let mut request = json!({"op":"findInPage","url":document.url,"commands":commands,
            "shell":shell,"find":query,"revealFind":effect=="reveal"});
        viewport.apply_scale(&mut request);
        let answer = document.request(page, &request, viewport.size)?;
        let count = answer["count"].as_u64().ok_or("missing Find match count")?;
        self.apply(page, json!({"action":"found","count":count}))?;
        browser.set_find_shell(&self.wire["shell"]);
        browser.rendered_scroll(answer["scroll"].as_u64());
        Ok(())
    }
}

#[derive(Default)]
struct FrameDetails<'a> {
    find: Option<&'a Value>,
    selection: Option<selection::Selection>,
    diagnostics: bool,
    link_frame: Option<u64>,
}

fn frame_with_shell(
    page: &mut Session<'_>,
    document: &Document,
    commands: &Value,
    viewport: Viewport,
    shell: Option<Value>,
    wheel_motion: Option<i32>,
    details: FrameDetails<'_>,
) -> Result<Value, Box<dyn Error>> {
    prepare_fonts(page, document, commands, viewport, shell.as_ref())?;
    let mut request = json!({"url":document.url,"commands":commands,"checks":false});
    if details.diagnostics {
        request["diagnostics"] = json!(true);
    }
    viewport.apply_scale(&mut request);
    if let Some(shell) = shell {
        request["shell"] = shell;
        request["nativeScroll"] = json!(true);
        if let Some(motion) = wheel_motion {
            request["wheelMotion"] = json!(motion);
        }
    }
    if let Some(find) = details.find {
        request["find"] = find.clone();
    }
    if let Some(selection) = details.selection {
        selection.fields(&mut request);
    }
    if let Some(frame) = details.link_frame {
        request["nativeLinkFrame"] = json!(frame);
    }
    let answer = document.request(page, &request, viewport.size)?;
    if answer["data"].as_array().is_none_or(Vec::is_empty) {
        return Err("native engine returned no scene data".into());
    }
    if details.link_frame.is_some()
        && answer["nativeLinkFrame"]
            .as_u64()
            .is_none_or(|frame| frame == 0)
    {
        return Err("native engine returned no link frame token".into());
    }
    Ok(answer)
}

fn copy_page_selection(
    page: &mut Session<'_>,
    browser: &navigation::Browser,
    document: &Document,
    commands: &Value,
    viewport: Viewport,
    clipboard: &impl navigation::Clipboard,
) -> Result<(), Box<dyn Error>> {
    let Some(selection) = browser.selection.selected else {
        return Ok(());
    };
    let shell = browser.displayed_shell();
    prepare_fonts(page, document, commands, viewport, shell.as_ref())?;
    let mut request =
        json!({"op":"selectedText","url":document.url,"commands":commands,"shell":shell});
    viewport.apply_scale(&mut request);
    selection.fields(&mut request);
    let reply = document.request(page, &request, viewport.size)?;
    if let Some(text) = reply["text"].as_str().filter(|text| !text.is_empty()) {
        clipboard.write(text);
    }
    Ok(())
}

fn frame(page: &mut Session<'_>, commands: &Value) -> Result<Value, Box<dyn Error>> {
    frame_at(page, &Document::embedded(FIXTURE, URL), commands, SIZE)
}

fn check_fonts(engine: &Engine) -> Result<(), Box<dyn Error>> {
    let html = "<p>Times-like text</p><p style='font-family:sans-serif'>Noto Sans Բ</p><pre>Fixed width</pre>";
    let document = Document::embedded(html, URL);
    let mut page = engine.session()?;
    let options = json!({"url":URL,"checks":false});
    let bitmap = document.request(&mut page, &options, SIZE)?;
    let font_options = json!({"op":"bundledFonts","url":URL});
    let planned = document.request(&mut page, &font_options, SIZE)?;
    let modes: Vec<_> = planned["fonts"]
        .as_array()
        .ok_or("missing font plan")?
        .iter()
        .map(|font| font["mode"].as_u64())
        .collect();
    let loaded = frame_at(&mut page, &document, &json!([]), SIZE)?;
    if bitmap["data"] == loaded["data"]
        || loaded["wantsSerif"] == true
        || loaded["wantsMono"] == true
        || modes != [Some(0), Some(3), Some(4), Some(1)]
        || document.request(&mut page, &font_options, SIZE)?["fonts"] != json!([])
    {
        return Err(
            "the native scene did not use the bundled sans, serif and monospace faces".into(),
        );
    }
    Ok(())
}

fn check_viewport(engine: &Engine) -> Result<(), Box<dyn Error>> {
    let document = Document::embedded(
        r#"<!doctype html><style>body{margin:0}a{display:block;width:60px;height:32px}</style>
<a href="b">Page link</a><script>
const dimensions = () => console.log(innerWidth + 'x' + innerHeight);
dimensions();
addEventListener('resize', dimensions);
</script>"#,
        URL,
    );
    let mut page = engine.session()?;
    let one = Viewport::unscaled(SIZE);
    let two = Viewport {
        size: [960, 480],
        backing_scale: 2,
    };
    let mut first_hit = None;
    for viewport in [one, two] {
        let mut render = json!({"url":URL,"checks":false});
        viewport.apply_scale(&mut render);
        let scene = document.request(&mut page, &render, viewport.size)?;
        let mut hit = json!({
            "op":"nodeAt","url":URL,"x":20 * viewport.backing_scale,"y":12 * viewport.backing_scale
        });
        viewport.apply_scale(&mut hit);
        let hit = document.request(&mut page, &hit, viewport.size)?;
        let scale = f64::from(viewport.backing_scale);
        let boxes = scene["webRender"]["boxes"]
            .as_array()
            .ok_or("render returned no layout boxes")?;
        if !boxes
            .iter()
            .any(|b| b[3].as_f64() == Some(60.0 * scale) && b[4].as_f64() == Some(32.0 * scale))
            || hit["clientX"].as_f64() != Some(20.0)
            || hit["clientY"].as_f64() != Some(12.0)
            || hit["node"].as_u64().is_none()
        {
            return Err(format!("inconsistent device and CSS geometry at {scale}x: {hit}").into());
        }
        if let Some(node) = first_hit.replace(hit["node"].clone())
            && node != hit["node"]
        {
            return Err("device ratio changed the hit node".into());
        }
    }

    let mut start = json!({"op":"scriptSession","action":"start","engine":"bubblepop","url":URL});
    two.apply_script_viewport(&mut start);
    two.apply_script_layout(&document, &mut start);
    let turn = document.request(&mut page, &start, two.size)?;
    check_turn(&turn)?;
    if turn["logs"] != json!(["480x240"]) {
        return Err(format!("incorrect Retina script viewport: {}", turn["logs"]).into());
    }

    let next = Viewport::unscaled([640, 320]);
    let mut resize = json!({"op":"scriptSession","action":"resize","session":turn["session"]});
    next.apply_script_viewport(&mut resize);
    next.apply_script_layout(&document, &mut resize);
    let turn = page.call("", &resize, next.size)?;
    check_turn(&turn)?;
    if turn["logs"] != json!(["640x320"]) {
        return Err(format!("incorrect 1x script viewport: {}", turn["logs"]).into());
    }
    Ok(())
}

fn click_once(page: &mut Session<'_>, turn: &Value) -> Result<Value, Box<dyn Error>> {
    let hit = page.call(
        FIXTURE,
        &json!({
            "op":"nodeAt","url":URL,"commands":turn["commands"],"x":30,"y":30
        }),
        SIZE,
    )?;
    let node = hit["node"].as_u64().ok_or("engine found no click target")?;
    let click = page.call(
        "",
        &json!({
            "op":"scriptSession","action":"click","session":turn["session"],"node":node
        }),
        SIZE,
    )?;
    check_turn(&click)?;
    if click["logs"] != json!(["click 1"]) {
        return Err(format!("unexpected script state before its first click: {click}").into());
    }
    Ok(click)
}

fn smoke(library: &Path) -> Result<(), Box<dyn Error>> {
    let started = Instant::now();
    let engine = Engine::open(library)?;
    let mut first = engine.session()?;
    let mut second = engine.session()?;
    let first_start = start(&mut first, SIZE)?;
    let second_start = start(&mut second, SIZE)?;
    let before = frame(&mut first, &first_start["commands"])?;
    let first_frame_ms = started.elapsed().as_secs_f64() * 1000.0;
    let other_before = frame(&mut second, &second_start["commands"])?;
    if before["data"] != other_before["data"] {
        return Err("identical pages in separate sessions produced different scenes".into());
    }

    let click = click_once(&mut first, &first_start)?;
    let after = frame(&mut first, &click["commands"])?;
    if click["changed"] != true || before["data"] == after["data"] {
        return Err("the scripted click did not change the scene".into());
    }

    let other = second.call(
        "",
        &json!({
            "op":"scriptSession","action":"advance","session":second_start["session"],"ms":0
        }),
        SIZE,
    )?;
    check_turn(&other)?;
    if other["changed"] != false {
        return Err("the script in the second session changed without a click".into());
    }
    drop(first);
    let other_after = frame(&mut second, &second_start["commands"])?;
    if other_before["data"] != other_after["data"] {
        return Err("the second session's scene changed after closing the first".into());
    }

    let second_click = click_once(&mut second, &second_start)?;
    let second_clicked = frame(&mut second, &second_click["commands"])?;
    if after["data"] != second_clicked["data"] {
        return Err("the second session produced a different first click".into());
    }

    check_timer(&engine)?;
    check_fonts(&engine)?;
    check_viewport(&engine)?;
    println!(
        "{}",
        json!({
            "engine":"bubblepop","sessions":2,"clickChangedScene":true,"timerFired":true,
            "secondSessionUnchanged":true,"firstSceneMs":first_frame_ms,"bundledFonts":true
        })
    );
    Ok(())
}

fn check_render_plan(library: &Path) -> Result<(), Box<dyn Error>> {
    let engine = Engine::open(library)?;
    let mut session = engine.session()?;
    let start = start(&mut session, SIZE)?;
    let scene = frame(&mut session, &start["commands"])?;
    let floats = u32::try_from(scene["data"].as_array().ok_or("missing scene data")?.len())?;
    let limits = DeviceLimits {
        uniform_bytes: 16,
        texture_dimension: 4096,
        storage_bytes: 16 * 1024 * 1024,
        buffer_bytes: 16 * 1024 * 1024,
    };
    let plan = engine.render_plan(c"svg-window", c"bgra8unorm", SIZE, floats, &limits)?;
    // This is a smoke-test assertion for fixed inputs. The renderer will execute
    // the engine's returned descriptors and commands.
    if plan["abi"] != "lean-render-plan-v1"
        || plan["mode"] != "svg-window"
        || plan["format"] != "bgra8unorm"
        || plan["width"] != SIZE[0]
        || plan["height"] != SIZE[1]
        || plan["uniform"]["bindingType"] != "read-only-storage"
        || plan["uniform"]["floatCount"] != floats
        || plan["surface"]["usage"] != json!(["render-attachment"])
        || plan.get("readback").is_some()
        || plan["commands"]
            != json!([
                "beginPass",
                "setPipeline",
                "setBindGroup",
                "draw",
                "endPass",
                "submit",
                "present"
            ])
    {
        return Err(format!("unexpected window plan: {plan}").into());
    }
    let limited = DeviceLimits {
        storage_bytes: 0,
        ..limits
    };
    match engine.render_plan(c"svg-window", c"bgra8unorm", SIZE, floats, &limited) {
        Err(error) if error.to_string() == "storage bytes exceed device limit" => {}
        result => return Err(format!("expected a storage limit refusal, got {result:?}").into()),
    }
    println!(
        "{}",
        json!({"nativeRenderPlan": "svg-window", "storageLimitRefused": true})
    );
    Ok(())
}

fn show_fixture(
    library: &Path,
    window_library: &Path,
    html: &'static str,
) -> Result<(), Box<dyn Error>> {
    let engine = Engine::open(library)?;
    let page = engine.session()?;
    show_document(
        &engine,
        page,
        window_library,
        |_, _| Ok(Document::embedded(html, URL)),
        Some(1),
        false,
    )
}

type PageLoad<'a> =
    Pin<Box<dyn Future<Output = Result<Navigation<LoadedPage<'a>>, Box<dyn Error>>> + 'a>>;

fn build_request(op: &str) -> Value {
    let version = option_env!("FOAFNAUT_HOST_VERSION").filter(|text| !text.is_empty());
    let commit = option_env!("FOAFNAUT_HOST_COMMIT").filter(|text| !text.is_empty());
    json!({
        "op": op,
        "host": {
            "version": version,
            "commit": commit,
            "rows": [
                ["Desktop host", "BubbleWrap"],
                ["Desktop source commit", commit.unwrap_or("Unrecorded")],
            ],
        },
    })
}

fn print_version(library: &Path) -> Result<(), Box<dyn Error>> {
    let engine = Engine::open(library)?;
    let mut page = engine.session()?;
    let reply = page.call("", &build_request("engineBuild"), [1, 1])?;
    println!(
        "{}",
        reply["line"]
            .as_str()
            .ok_or("missing engine version line")?
    );
    if let Some(mismatch) = reply["mismatch"].as_str() {
        println!("{mismatch}");
    }
    Ok(())
}

struct LoadedPage<'a> {
    document: Document,
    session: Session<'a>,
    destination: navigation::Destination,
}

async fn load_page<'a>(
    engine: &'a Engine,
    destination: navigation::Destination,
    profile: Option<ProfileStore>,
    edit_context: Option<(String, String)>,
    viewport: Option<Viewport>,
) -> Result<Navigation<LoadedPage<'a>>, Box<dyn Error>> {
    let mut session = engine.session()?;
    let document = match destination.page.as_deref() {
        Some("about") => {
            let reply = session.call("", &build_request("aboutPage"), [1, 1])?;
            Document::internal(
                reply["source"]
                    .as_str()
                    .ok_or("missing About source")?
                    .to_owned(),
                destination.url.clone(),
            )
        }
        Some("settings") => {
            let theme = settings::read_theme(&mut session, profile.as_ref());
            Document::internal(
                settings::source(&mut session, profile.is_some(), &theme)?,
                destination.url.clone(),
            )
        }
        Some("source") => Document::internal(
            destination
                .source
                .clone()
                .ok_or("no saved source for this tab")?,
            destination.url.clone(),
        ),
        Some(page @ ("bookmarks" | "history")) => {
            let store = profile.ok_or("browser profile is off")?;
            let mut request = destination
                .profile_edit
                .clone()
                .unwrap_or_else(|| json!({"action":"show"}));
            request["page"] = json!(page);
            if let Some((url, title)) = edit_context {
                request["url"] = json!(url);
                request["title"] = json!(title);
            }
            let reply = store.transact(&mut session, request)?;
            Document::internal(
                reply["source"]
                    .as_str()
                    .ok_or("missing profile page source")?
                    .to_owned(),
                destination.url.clone(),
            )
        }
        Some(page) => return Err(format!("unsupported built-in page {page}").into()),
        None if destination.url == document::BLANK_URL => {
            Document::embedded("", document::BLANK_URL)
        }
        None => {
            match Document::navigate(
                engine,
                &mut session,
                &destination.url,
                &destination.initiator,
                true,
                true,
                viewport,
            )
            .await?
            {
                Navigation::Page(document) => document,
                Navigation::Download(download) => return Ok(Navigation::Download(download)),
            }
        }
    };
    Ok(Navigation::Page(LoadedPage {
        document,
        session,
        destination,
    }))
}

type ScriptWake = Option<(Value, Wake)>;

struct PendingPage<'a> {
    serial: u64,
    load: PageLoad<'a>,
}

fn begin_navigation<'a>(
    engine: &'a Engine,
    page: &mut Session<'_>,
    browser: &mut navigation::Browser,
    (committed, title): (&str, &str),
    profile: Option<&ProfileStore>,
    mut destination: navigation::Destination,
    viewport: Viewport,
) -> Result<PendingPage<'a>, Box<dyn Error>> {
    if destination.source.is_none() {
        destination.source = browser.source_history(&destination);
    }
    let serial = browser.begin_navigation(page, committed, &destination.url)?;
    let edit_context = destination
        .profile_edit
        .as_ref()
        .map(|_| (committed.to_owned(), title.to_owned()));
    let profile = destination.page.as_ref().and(profile).cloned();
    Ok(PendingPage {
        serial,
        load: Box::pin(load_page(
            engine,
            destination,
            profile,
            edit_context,
            Some(viewport),
        )),
    })
}

struct Tab<'a> {
    page: Session<'a>,
    browser: Option<navigation::Browser>,
    document: Document,
    title: String,
    scripting: ScriptWake,
    has_form: bool,
    commands: Value,
    pending: Option<PendingPage<'a>>,
    console: console::Console<'a>,
    viewport: Viewport,
}

fn update_script_title(title: &mut String, turn: &Value) -> bool {
    let Some(next) = turn["tabTitle"]
        .as_str()
        .filter(|next| *next != title.as_str())
    else {
        return false;
    };
    next.clone_into(title);
    true
}

fn page_scripting(
    initial: Option<Value>,
    url: &str,
) -> Result<(ScriptWake, Value), Box<dyn Error>> {
    if let Some(turn) = &initial {
        report_page_errors(url, turn);
    }
    let wake = initial
        .as_ref()
        .map(|turn| Wake::new(turn).map(|wake| (turn["session"].clone(), wake)))
        .transpose()?;
    let commands = initial.map_or_else(
        || Value::Array(Vec::new()),
        |mut turn| turn["commands"].take(),
    );
    Ok((wake, commands))
}

impl<'a> Tab<'a> {
    fn new(
        engine: &'a Engine,
        mut page: Session<'a>,
        document: Document,
        known_scripts: Option<u64>,
        chrome: bool,
        viewport: Viewport,
    ) -> Result<Self, Box<dyn Error>> {
        let browser = (chrome || document.remote)
            .then(|| {
                navigation::Browser::open(
                    &mut page,
                    &document.url,
                    chrome.then_some(viewport.backing_scale),
                )
            })
            .transpose()?;
        let mut details = match known_scripts {
            Some(scripts) => document::Description {
                scripts,
                has_form: false,
                tab_title: String::new(),
            },
            None => document.describe(&mut page, viewport.size)?,
        };
        let page_size = browser.as_ref().map_or(Ok(viewport.size), |browser| {
            browser.page_size(&mut page, viewport.size)
        })?;
        let initial = start_document(
            &mut page,
            &document,
            details.scripts,
            details.has_form,
            Viewport {
                size: page_size,
                ..viewport
            },
        )?;
        if let Some(turn) = &initial {
            update_script_title(&mut details.tab_title, turn);
        }
        let mut console = console::Console::default();
        if chrome && let Some(turn) = &initial {
            console.record(
                engine,
                &mut page,
                console::Context {
                    url: &document.url,
                    title: &details.tab_title,
                },
                turn,
            )?;
        }
        let (scripting, commands) = page_scripting(initial, &document.url)?;
        Ok(Self {
            page,
            browser,
            document,
            title: details.tab_title,
            scripting,
            has_form: details.has_form,
            commands,
            pending: None,
            console,
            viewport,
        })
    }

    fn sync_window(&self, window: &Window) {
        window.set_title(&self.title);
        if let Some(browser) = &self.browser {
            window.set_history(browser.history.can_back, browser.history.can_forward);
        }
    }

    fn resize(&mut self, engine: &'a Engine, viewport: Viewport) -> Result<bool, Box<dyn Error>> {
        if self.viewport == viewport {
            return Ok(false);
        }
        let mut title_changed = false;
        if let Some(browser) = &mut self.browser {
            browser.selection = selection::State::default();
            if let Some(chrome) = &mut browser.chrome {
                chrome.set_scale(viewport.backing_scale);
            }
        }
        if let Some((session, wake)) = &mut self.scripting {
            let page_size = self.browser.as_ref().map_or(Ok(viewport.size), |browser| {
                browser.page_size(&mut self.page, viewport.size)
            })?;
            let viewport = Viewport {
                size: page_size,
                ..viewport
            };
            let mut request = json!({"op":"scriptSession","action":"resize","session":session});
            viewport.apply_script_viewport(&mut request);
            if viewport.backing_scale != self.viewport.backing_scale {
                viewport.apply_script_layout(&self.document, &mut request);
            }
            let resize = self.page.call("", &request, page_size)?;
            validate_turn(&resize)?;
            wake.observe(&resize)?;
            title_changed = update_script_title(&mut self.title, &resize);
            report_page_errors(&self.document.url, &resize);
            if self
                .browser
                .as_ref()
                .is_some_and(|browser| browser.chrome.is_some())
            {
                self.console.record(
                    engine,
                    &mut self.page,
                    console::Context {
                        url: &self.document.url,
                        title: &self.title,
                    },
                    &resize,
                )?;
            }
            if let Some(updated) = resize.get("commands") {
                self.commands = updated.clone();
            }
        }
        self.viewport = viewport;
        Ok(title_changed)
    }

    fn switch_away(&mut self) {
        if let Some(browser) = &mut self.browser {
            browser.switch_away();
        }
    }
}

fn apply_tab_intent<'a>(
    engine: &'a Engine,
    tabs: &mut Vec<Tab<'a>>,
    tab: navigation::TabIntent,
    viewport: Viewport,
    profile: Option<&ProfileStore>,
) -> Result<Option<usize>, Box<dyn Error>> {
    use navigation::TabChange;
    let next = match tab.change {
        TabChange::CloseWindow => return Ok(None),
        TabChange::Open { active } => {
            let blank = Document::embedded("", document::BLANK_URL);
            let mut open = Tab::new(engine, engine.session()?, blank, Some(0), true, viewport)?;
            if let Some(initial) = tabs.first().and_then(|tab| tab.browser.as_ref())
                && let Some(browser) = &mut open.browser
            {
                browser.home.clone_from(&initial.home);
            }
            if let Some(destination) = tab.destination
                && let Some(browser) = &mut open.browser
            {
                open.pending = Some(begin_navigation(
                    engine,
                    &mut open.page,
                    browser,
                    (&open.document.url, &open.title),
                    profile,
                    destination,
                    viewport,
                )?);
            }
            tabs.push(open);
            active
        }
        TabChange::Select { active } => active,
        TabChange::Close { index, active } => {
            if index >= tabs.len() {
                return Err("invalid tab removal from the engine".into());
            }
            tabs.remove(index);
            active
        }
    };
    if next >= tabs.len() {
        return Err("invalid active tab from the engine".into());
    }
    Ok(Some(next))
}

fn sync_tab_strip(tabs: &mut [Tab<'_>], active: usize) {
    let strip = Value::Array(tabs.iter().map(|tab| json!({"title":tab.title})).collect());
    if let Some(browser) = &mut tabs[active].browser {
        browser.set_tabs(strip, active);
    }
}

fn wheel_run(
    mut motion: i32,
    mut next: impl FnMut() -> Option<window::Event>,
) -> (i32, Option<window::Event>) {
    while let Some(event) = next() {
        // BubbleWrap has no horizontal gesture handler. AppKit interleaves phase
        // events with the vertical samples, including during momentum.
        if event.kind == 12 || (event.kind == 11 && event.a == 0) {
            continue;
        }
        if event.kind == 11
            && motion.signum() == event.a.signum()
            && let Some(sum) = motion.checked_add(event.a)
        {
            motion = sum;
        } else {
            return (motion, Some(event));
        }
    }
    (motion, None)
}

fn record_profile_visit(
    store: &ProfileStore,
    page: &mut Session<'_>,
    url: &str,
    title: &str,
    from: &str,
) {
    if let Err(error) = store.visit(page, url, title, from) {
        eprintln!("Foafnaut could not save a visit: {error}");
    }
}

fn source_intent(
    page: &mut Session<'_>,
    browser: &navigation::Browser,
    document: &Document,
) -> Option<navigation::TabIntent> {
    match browser.view_source(page, &document.url, &document.html) {
        Ok(intent) => intent,
        Err(error) => {
            eprintln!("Foafnaut could not show the page source: {error}");
            None
        }
    }
}

fn show_document<'a>(
    engine: &'a Engine,
    mut page: Session<'a>,
    window_library: &Path,
    initial: impl FnOnce(&mut Session<'a>, Viewport) -> Result<Document, Box<dyn Error>>,
    known_scripts: Option<u64>,
    chrome: bool,
) -> Result<(), Box<dyn Error>> {
    let measure = std::env::var_os("FOAFNAUT_NATIVE_PERF").is_some();
    let window = Window::open(window_library, SIZE, measure, chrome)?;
    let mut gpu = Gpu::open(&window)?;
    let mut size = SIZE;
    let mut backing_scale = window.backing_scale();
    // Both bridges queue the initial physical backing size on window creation.
    while let Some(event) = window.next() {
        if event.kind == 1 && event.a > 0 && event.b > 0 {
            size = [u32::try_from(event.a)?, u32::try_from(event.b)?];
        }
    }
    let viewport = Viewport {
        size,
        backing_scale,
    };
    let document = initial(&mut page, viewport)?;
    let mut active = 0;
    let mut tabs = vec![Tab::new(
        engine,
        page,
        document,
        known_scripts,
        chrome,
        viewport,
    )?];
    let profile = chrome.then(ProfileStore::discover).flatten();
    let start = &mut tabs[active];
    let mut window_theme = settings::read_theme(&mut start.page, profile.as_ref());
    if start.document.remote
        && let Some(store) = &profile
    {
        record_profile_visit(
            store,
            &mut start.page,
            &start.document.url,
            &start.title,
            "",
        );
    }
    start.sync_window(&window);
    let mut dirty = true;
    let mut down = false;
    let mut popup_release = false;
    let mut last_pointer = None;
    let mut frame = 0u64;
    let mut queued_releases = Vec::new();
    let mut queued_wheel = None;
    let mut context = Context::from_waker(Waker::noop());
    let mut wheel_motion = None;
    let mut deferred_input = None;
    let mut find = WindowFind::default();

    loop {
        let viewport = Viewport {
            size,
            backing_scale,
        };
        if dirty && let Some(browser) = &mut tabs[active].browser {
            browser.theme.clone_from(&window_theme);
        }
        if tabs[active].resize(engine, viewport)? {
            window.set_title(&tabs[active].title);
            dirty = true;
        }
        if chrome && dirty {
            sync_tab_strip(&mut tabs, active);
        }
        let Tab {
            page,
            browser,
            document,
            title,
            scripting,
            has_form,
            commands,
            pending,
            console,
            ..
        } = &mut tabs[active];
        let mut retry_present = false;
        if dirty {
            let frame_start = measure.then(Instant::now);
            if chrome && let Some(browser) = browser.as_mut() {
                if console.view.is_some() {
                    browser.set_find_shell(&Value::Null);
                } else {
                    find.refresh(page, document, commands, viewport, browser)?;
                }
            }
            let shell = browser.as_ref().and_then(navigation::Browser::shell);
            let motion = wheel_motion.take();
            let frame_answer = if let Some(view) = &mut console.view {
                let shell = shell.map(|mut shell| {
                    shell["scroll"] = json!(view.scroll);
                    shell
                });
                frame_with_shell(
                    &mut view.page,
                    &view.document,
                    &json!([]),
                    viewport,
                    shell,
                    motion,
                    FrameDetails::default(),
                )?
            } else {
                frame_with_shell(
                    page,
                    document,
                    commands,
                    viewport,
                    shell,
                    motion,
                    FrameDetails {
                        find: find.render(),
                        selection: browser
                            .as_ref()
                            .and_then(|browser| browser.selection.selected),
                        diagnostics: chrome && !console.inspected,
                        link_frame: browser.as_ref().map(navigation::Browser::link_frame),
                    },
                )?
            };
            let scroll = frame_answer["scrollPosition"].as_u64();
            if motion.is_some() && scroll.is_none() {
                return Err("the native wheel frame has no scroll position".into());
            }
            if let Some(view) = &mut console.view {
                if let Some(position) = scroll {
                    view.scroll = position;
                }
            } else if let Some(browser) = browser.as_mut() {
                browser.rendered_scroll(scroll);
                if chrome && !console.inspected {
                    console.inspected = true;
                    console.record(
                        engine,
                        page,
                        console::Context {
                            url: &document.url,
                            title,
                        },
                        &frame_answer,
                    )?;
                }
            }
            let link_frame = frame_answer["nativeLinkFrame"].as_u64().unwrap_or(0);
            let scene: Scene = serde_json::from_value(frame_answer)?;
            let prepared_at = frame_start
                .filter(|_| queued_wheel.is_some())
                .map(|_| Instant::now());
            let presented = gpu.present(engine, scene)?;
            if presented && let Some(browser) = browser.as_mut() {
                browser.shown(link_frame, size);
            }
            if presented && let Some(frame_start) = frame_start {
                let total_ms = frame_start.elapsed().as_secs_f64() * 1000.0;
                let presented_at = window.event_time().ok_or("missing window event clock")?;
                frame += 1;
                println!(
                    "{}",
                    json!({
                        "type":"foafnaut-native-frame","frame":frame,
                        "width":size[0],"height":size[1],"totalMs":total_ms,"presented":true,"url":document.url
                    })
                );
                if let (Some(queued_at), Some(prepared_at)) = (queued_wheel.take(), prepared_at) {
                    let prepare_ms = prepared_at.duration_since(frame_start).as_secs_f64() * 1000.0;
                    println!(
                        "{}",
                        json!({
                            "type":"foafnaut-native-input-latency","kind":"wheel",
                            "ms":presented_at.wrapping_sub(queued_at),"from":"queued","frame":frame,
                            "prepareMs":prepare_ms,"presentMs":total_ms-prepare_ms,
                            "scrollPosition":scroll
                        })
                    );
                }
                for queued_at in queued_releases.drain(..) {
                    println!(
                        "{}",
                        json!({
                            "type":"foafnaut-native-input-latency","kind":"pointer-up",
                            "ms":presented_at.wrapping_sub(queued_at),"from":"queued","frame":frame
                        })
                    );
                }
            }
            dirty = !presented;
            retry_present = !presented;
        }
        let wait = scripting
            .as_ref()
            .map_or(Duration::from_millis(250), |(_, wake)| wake.wait());
        let wait = if retry_present {
            wait.clamp(Duration::from_millis(16), Duration::from_millis(50))
        } else {
            wait
        };
        let wait = if pending.is_some() {
            wait.min(Duration::from_millis(16))
        } else {
            wait
        };
        if deferred_input.is_none() {
            window.wait_and_pump(wait);
        }
        let mut tab_intent = None;
        let mut submission = None;
        while tab_intent.is_none()
            && let Some(mut event) = deferred_input.take().or_else(|| window.next())
        {
            if event.kind == 6 {
                return Ok(());
            }
            // The platform may expose the window after its first presentation.
            if event.kind == 8 && event.a != 0 {
                dirty = true;
                continue;
            }
            if event.kind == 1 && event.a > 0 && event.b > 0 {
                let next = [u32::try_from(event.a)?, u32::try_from(event.b)?];
                let next_scale = window.backing_scale();
                if next != size || next_scale != backing_scale {
                    size = next;
                    backing_scale = next_scale;
                    dirty = true;
                    // Process the next queued event against the resized frame.
                    break;
                }
                continue;
            }
            if event.kind == 11 {
                if event.a != 0 && chrome {
                    if measure {
                        queued_wheel.get_or_insert(event.time);
                    }
                    let (motion, boundary) = wheel_run(event.a, || window.next());
                    wheel_motion = Some(motion);
                    deferred_input = boundary;
                    dirty = true;
                    // Draw the new link positions before processing the deferred event.
                    break;
                }
                continue;
            }
            if event.kind == 2 {
                popup_release = false;
            }
            if event.kind == 4 && (event.flags >> 16) & 3 == 0 && std::mem::take(&mut popup_release)
            {
                continue;
            }
            // A secondary press or a primary press carrying the platform's
            // Control bit can be a context gesture. Lean decides which.
            if chrome
                && console.view.is_none()
                && window.supports_popup_menu()
                && (event.kind == 13 || (event.kind == 2 && event.flags & 8 != 0))
                && let Some(browser) = browser.as_ref()
            {
                match browser.popup_menu(page, &document.url, &document.base_url, &event) {
                    Ok(menu) if menu.handled => {
                        popup_release = event.kind == 2;
                        let selected = window.popup_menu(&event, &menu.labels());
                        match menu.choose(selected) {
                            Some(context_menu::Action::Copy { text }) if !text.is_empty() => {
                                navigation::Clipboard::write(&window, &text);
                            }
                            Some(context_menu::Action::CopySelection) => {
                                if let Err(error) = copy_page_selection(
                                    page, browser, document, commands, viewport, &window,
                                ) {
                                    eprintln!(
                                        "Foafnaut could not copy the page selection: {error}"
                                    );
                                }
                            }
                            Some(context_menu::Action::ViewSource) => {
                                tab_intent = source_intent(page, browser, document);
                            }
                            Some(context_menu::Action::OpenTab {
                                change,
                                destination,
                            }) => {
                                tab_intent = Some(navigation::Browser::popup_tab(
                                    change,
                                    &destination,
                                    &document.url,
                                )?);
                            }
                            _ => {}
                        }
                        continue;
                    }
                    Ok(_) => {}
                    Err(error) => eprintln!("Foafnaut could not open the context menu: {error}"),
                }
            }
            if console.view.is_none()
                && find.open()
                && let Some(request) = WindowFind::key(&event)
            {
                let (handled, redraw) = find.apply(page, request)?;
                dirty |= redraw;
                if handled {
                    if redraw {
                        break;
                    }
                    continue;
                }
            }
            if let Some(browser) = browser.as_mut() {
                if let Some(outcome) = browser.address_input(
                    page,
                    &document.url,
                    &document.base_url,
                    &event,
                    &window,
                )? {
                    dirty |= outcome.redraw;
                    if outcome.view_source {
                        tab_intent = source_intent(page, browser, document);
                        continue;
                    }
                    if let Some(action) = outcome.page_edit {
                        if console.view.is_none() && !find.focused() {
                            match action {
                                selection::Edit::SelectAll => {
                                    browser.switch_away();
                                    browser.selection.select_all();
                                    dirty = true;
                                    break;
                                }
                                selection::Edit::Copy => {
                                    if let Err(error) = copy_page_selection(
                                        page, browser, document, commands, viewport, &window,
                                    ) {
                                        eprintln!(
                                            "Foafnaut could not copy the page selection: {error}"
                                        );
                                    }
                                }
                            }
                        }
                        continue;
                    }
                    if let Some(effect) = outcome.preference {
                        settings::apply(
                            page,
                            profile.as_ref(),
                            &mut window_theme,
                            &mut document.html,
                            effect,
                        );
                        dirty = true;
                        break;
                    }
                    if let Some(action) = outcome.find {
                        if console.view.is_some() {
                            console.show(
                                engine,
                                page,
                                console::Context {
                                    url: &document.url,
                                    title,
                                },
                                "toggle",
                            )?;
                        }
                        find.apply(page, json!({"action":action}))?;
                        if find.focused() {
                            browser.focus_find(&document.url);
                        }
                        dirty = true;
                        break;
                    }
                    if outcome.address_focused && find.focused() {
                        let (_, redraw) = find.apply(page, json!({"action":"blur"}))?;
                        dirty |= redraw;
                    }
                    if let Some(action) = outcome.console {
                        console.show(
                            engine,
                            page,
                            console::Context {
                                url: &document.url,
                                title,
                            },
                            action,
                        )?;
                        browser.switch_away();
                        dirty = true;
                        down = false;
                        last_pointer = None;
                        break;
                    }
                    if let Some(tab) = outcome.tab {
                        tab_intent = Some(tab);
                        break;
                    }
                    if outcome.stop
                        && let Some(load) = pending.as_ref()
                        && browser.finish_navigation(
                            page,
                            load.serial,
                            &document.url,
                            navigation::NavigationEnd::Stopped,
                        )?
                    {
                        *pending = None;
                        dirty = true;
                    }
                    if let Some(destination) = outcome.destination {
                        *pending = Some(begin_navigation(
                            engine,
                            page,
                            browser,
                            (&document.url, title),
                            profile.as_ref(),
                            destination,
                            viewport,
                        )?);
                        dirty = true;
                    }
                    if outcome.consumed {
                        if event.kind != 4 || (!down && !browser.selection.dragging()) {
                            continue;
                        }
                        // A page drag released over chrome ends without a page click.
                        event.kind = 14;
                    }
                }
                if console.view.is_some() {
                    continue;
                }
                if matches!(event.kind, 2 | 3 | 4 | 14) {
                    dirty |= browser.selection_input(page, &event)?;
                }
                if !matches!(event.kind, 3 | 9) {
                    match browser.input(page, &document.url, &document.base_url, &event)? {
                        Some(navigation::LinkAction::Preference(effect)) if chrome => {
                            settings::apply(
                                page,
                                profile.as_ref(),
                                &mut window_theme,
                                &mut document.html,
                                effect,
                            );
                            dirty = true;
                            break;
                        }
                        Some(navigation::LinkAction::Preference(_)) => {}
                        Some(navigation::LinkAction::Console) if chrome => {
                            console.show(
                                engine,
                                page,
                                console::Context {
                                    url: &document.url,
                                    title,
                                },
                                "open",
                            )?;
                            browser.switch_away();
                            dirty = true;
                            down = false;
                            last_pointer = None;
                            break;
                        }
                        Some(navigation::LinkAction::Console) => {}
                        Some(navigation::LinkAction::Navigate(link)) => {
                            *pending = Some(begin_navigation(
                                engine,
                                page,
                                browser,
                                (&document.url, title),
                                profile.as_ref(),
                                link,
                                viewport,
                            )?);
                            dirty = true;
                        }
                        Some(navigation::LinkAction::Tab(tab)) => {
                            tab_intent = Some(tab);
                            if down && event.kind == 4 {
                                event.kind = 14;
                            } else {
                                break;
                            }
                        }
                        None => {}
                    }
                }
            }
            if event.kind == 2 && find.focused() {
                let (_, redraw) = find.apply(page, json!({"action":"blur"}))?;
                dirty |= redraw;
            }
            let Some((session, wake)) = scripting.as_mut() else {
                continue;
            };
            // Both platform bridges send committed Unicode scalars as event 9.
            // The engine decides focus, default editing and event dispatch.
            let page_key = if event.kind == 9 {
                u32::try_from(event.a)
                    .ok()
                    .and_then(char::from_u32)
                    .map(|text| json!({"text":text.to_string()}))
            } else if *has_form {
                navigation::field_key(&event)
                    .filter(|(key, _)| {
                        matches!(key, 36 | 48 | 51 | 76 | 115 | 117 | 119 | 123..=126)
                    })
                    .map(|(key, modifiers)| json!({"mac":key,"modifiers":modifiers}))
            } else {
                None
            };
            if let Some(mut request) = page_key {
                request["op"] = json!("scriptSession");
                request["action"] = json!("key");
                request["session"] = session.clone();
                let mut turn = page.call("", &request, size)?;
                validate_turn(&turn)?;
                wake.observe(&turn)?;
                report_page_errors(&document.url, &turn);
                if update_script_title(title, &turn) {
                    window.set_title(title);
                    dirty = true;
                }
                if chrome {
                    dirty |= console.record(
                        engine,
                        page,
                        console::Context {
                            url: &document.url,
                            title,
                        },
                        &turn,
                    )?;
                }
                if let Some(updated) = turn.get("commands") {
                    *commands = updated.clone();
                    dirty = true;
                }
                if let Some(nav) = turn
                    .as_object_mut()
                    .and_then(|object| object.remove("navigate"))
                {
                    submission = Some((nav, true));
                    break;
                }
                continue;
            }
            let kind = match event.kind {
                2 if (event.flags >> 16) & 3 == 0 => {
                    down = true;
                    "down"
                }
                3 => "move",
                4 if (event.flags >> 16) & 3 == 0 => {
                    down = false;
                    "up"
                }
                14 => {
                    down = false;
                    "cancel"
                }
                _ => continue,
            };
            let hit = if kind == "cancel" {
                last_pointer.take().unwrap_or(Value::Null)
            } else {
                let mut request = json!({
                    "op":"nodeAt","url":document.url,"commands":commands,
                    "x":event.a.max(0),"y":event.b.max(0)
                });
                Viewport {
                    size,
                    backing_scale,
                }
                .apply_scale(&mut request);
                if let Some(shell) = browser
                    .as_ref()
                    .and_then(navigation::Browser::displayed_shell)
                {
                    request["shell"] = shell;
                }
                document.request(page, &request, size)?
            };
            let Some(node) = hit["node"].as_u64() else {
                continue;
            };
            let mut request = hit.clone();
            request["op"] = json!("scriptSession");
            request["action"] = json!("pointer");
            request["session"] = session.clone();
            request["kind"] = json!(kind);
            request["node"] = json!(node);
            request["button"] = json!(0);
            request["buttons"] = json!(u32::from(down));
            request["pressure"] = json!(if down { 0.5 } else { 0.0 });
            request["pointerType"] = json!("mouse");
            if down {
                last_pointer = Some(hit);
            }
            let mut turn = page.call("", &request, size)?;
            validate_turn(&turn)?;
            wake.observe(&turn)?;
            report_page_errors(&document.url, &turn);
            if update_script_title(title, &turn) {
                window.set_title(title);
                dirty = true;
            }
            if chrome {
                dirty |= console.record(
                    engine,
                    page,
                    console::Context {
                        url: &document.url,
                        title,
                    },
                    &turn,
                )?;
            }
            if let Some(updated) = turn.get("commands") {
                *commands = updated.clone();
                dirty = true;
                if measure && kind == "up" {
                    queued_releases.push(event.time);
                }
            }
            if let Some(nav) = turn
                .as_object_mut()
                .and_then(|object| object.remove("navigate"))
            {
                submission = Some((nav, matches!(kind, "down" | "up")));
                break;
            }
        }
        if let Some((nav, activated)) = submission
            && let Some(browser) = browser.as_mut()
        {
            match browser.form_input(page, &document.url, &document.base_url, nav, activated)? {
                Some(navigation::LinkAction::Navigate(destination)) => {
                    *pending = Some(begin_navigation(
                        engine,
                        page,
                        browser,
                        (&document.url, title),
                        profile.as_ref(),
                        destination,
                        viewport,
                    )?);
                    dirty = true;
                }
                Some(navigation::LinkAction::Tab(intent)) => tab_intent = Some(intent),
                Some(navigation::LinkAction::Preference(effect)) if chrome => {
                    settings::apply(
                        page,
                        profile.as_ref(),
                        &mut window_theme,
                        &mut document.html,
                        effect,
                    );
                    dirty = true;
                }
                _ => {}
            }
        }
        if viewport
            == (Viewport {
                size,
                backing_scale,
            })
            && let Some(load) = pending.as_mut()
            && let Poll::Ready(result) = load.load.as_mut().poll(&mut context)
            && let Some(browser) = browser.as_mut()
        {
            let serial = load.serial;
            *pending = None;
            let result = match result {
                Ok(Navigation::Page(next)) => Ok(next),
                Ok(Navigation::Download(download)) => {
                    let name = download.name.clone();
                    let url = download.url.clone();
                    let (end, severity, message) = match download.save() {
                        Ok(()) => (
                            navigation::NavigationEnd::Stopped,
                            "info",
                            format!("Saved {name}"),
                        ),
                        Err(error) => {
                            eprintln!("Foafnaut download failed: {error}");
                            (
                                navigation::NavigationEnd::Failed,
                                "error",
                                format!("Could not save {name}: {error}"),
                            )
                        }
                    };
                    if browser.finish_navigation(page, serial, &document.url, end)? {
                        dirty = true;
                        if chrome {
                            console.record(engine, page, console::Context { url: &document.url, title }, &json!({
                                "diagnostics":[{"severity":severity,"message":message,"feature":"download","where":url}]
                            }))?;
                        }
                    }
                    continue;
                }
                Err(error) => Err(error),
            };
            let result = result.and_then(|mut next| {
                // The window may have been resized while the transfer was pending.
                let mut details = next.document.describe(&mut next.session, size)?;
                let page_size = browser.page_size(&mut next.session, size)?;
                let viewport = Viewport {
                    size: page_size,
                    backing_scale,
                };
                let scripting = start_document(
                    &mut next.session,
                    &next.document,
                    details.scripts,
                    details.has_form,
                    viewport,
                )?;
                if let Some(turn) = &scripting {
                    update_script_title(&mut details.tab_title, turn);
                }
                let mut next_console = console::Console::default();
                if chrome && let Some(turn) = &scripting {
                    next_console.record(
                        engine,
                        &mut next.session,
                        console::Context {
                            url: &next.document.url,
                            title: &details.tab_title,
                        },
                        turn,
                    )?;
                }
                let initial = page_scripting(scripting, &next.document.url)?;
                Ok((
                    next,
                    initial,
                    details.tab_title,
                    next_console,
                    details.has_form,
                ))
            });
            match result {
                Ok((mut next, initial_scripting, tab_title, next_console, next_has_form)) => {
                    if !browser.finish_navigation(
                        page,
                        serial,
                        &document.url,
                        navigation::NavigationEnd::Loaded(&next.document.url),
                    )? {
                        continue;
                    }
                    let new_visit = next.destination.history.is_none() && next.document.remote;
                    browser.committed(&mut next.session, &next.document.url, next.destination)?;
                    if new_visit && let Some(store) = &profile {
                        record_profile_visit(
                            store,
                            &mut next.session,
                            &next.document.url,
                            &tab_title,
                            &document.url,
                        );
                    }
                    if find.open() {
                        find.apply(&mut next.session, json!({"action":"documentChanged"}))?;
                        if find.focused() {
                            browser.focus_find(&next.document.url);
                        }
                    }
                    window.set_history(browser.history.can_back, browser.history.can_forward);
                    *document = next.document;
                    *page = next.session;
                    *title = tab_title;
                    window.set_title(title);
                    *console = next_console;
                    *has_form = next_has_form;
                    (*scripting, *commands) = initial_scripting;
                    wheel_motion = None;
                    dirty = true;
                    down = false;
                    last_pointer = None;
                    queued_releases.clear();
                    queued_wheel = None;
                }
                Err(error) => {
                    dirty |= browser.finish_navigation(
                        page,
                        serial,
                        &document.url,
                        navigation::NavigationEnd::Failed,
                    )?;
                    eprintln!("Foafnaut navigation failed: {error}");
                }
            }
        }
        if let Some((session, wake)) = scripting.as_mut()
            && let Some(turn) = wake.advance(page, session, size)?
        {
            report_page_errors(&document.url, &turn);
            if update_script_title(title, &turn) {
                window.set_title(title);
                dirty = true;
            }
            if chrome {
                dirty |= console.record(
                    engine,
                    page,
                    console::Context {
                        url: &document.url,
                        title,
                    },
                    &turn,
                )?;
            }
            if let Some(updated) = turn.get("commands") {
                *commands = updated.clone();
                dirty = true;
            }
        }
        if let Some(tab) = tab_intent {
            use navigation::TabChange;
            let changed = match &tab.change {
                TabChange::Open { active: selected } | TabChange::Select { active: selected } => {
                    *selected != active
                }
                TabChange::Close { index, .. } => *index == active,
                TabChange::CloseWindow => false,
            };
            tabs[active].switch_away();
            let Some(next) = apply_tab_intent(engine, &mut tabs, tab, viewport, profile.as_ref())?
            else {
                return Ok(());
            };
            active = next;
            if changed && find.open() {
                let tab = &mut tabs[active];
                find.apply(&mut tab.page, json!({"action":"documentChanged"}))?;
                if find.focused()
                    && let Some(browser) = &mut tab.browser
                {
                    browser.focus_find(&tab.document.url);
                }
            }
            tabs[active].sync_window(&window);
            wheel_motion = None;
            dirty = true;
            down = false;
            last_pointer = None;
            queued_releases.clear();
            queued_wheel = None;
        }
    }
}

fn open_file(library: &Path, path: &Path, window: Option<&Path>) -> Result<(), Box<dyn Error>> {
    let engine = Engine::open(library)?;
    let document = Document::open(&engine, path)?;
    let page = engine.session()?;
    show_or_check(&engine, page, document, window, false)
}

fn open_browser(library: &Path, window: &Path) -> Result<(), Box<dyn Error>> {
    let engine = Engine::open(library)?;
    let page = engine.session()?;
    let document = Document::embedded("", document::BLANK_URL);
    show_document(&engine, page, window, |_, _| Ok(document), None, true)
}

fn open_url(
    library: &Path,
    url: &str,
    window: Option<&Path>,
    chrome: bool,
) -> Result<(), Box<dyn Error>> {
    let engine = Engine::open(library)?;
    let mut page = engine.session()?;
    if let Some(window) = window {
        return show_document(
            &engine,
            page,
            window,
            |page, viewport| load_initial_url(&engine, page, url, chrome, Some(viewport)),
            None,
            chrome,
        );
    }
    let document = load_initial_url(&engine, &mut page, url, chrome, None)?;
    show_or_check(&engine, page, document, None, chrome)
}

fn load_initial_url(
    engine: &Engine,
    page: &mut Session<'_>,
    url: &str,
    chrome: bool,
    viewport: Option<Viewport>,
) -> Result<Document, Box<dyn Error>> {
    match pollster::block_on(Document::navigate(
        engine, page, url, "", false, chrome, viewport,
    ))? {
        Navigation::Page(document) => Ok(document),
        Navigation::Download(download) if chrome => {
            download.save()?;
            Ok(Document::embedded("", document::BLANK_URL))
        }
        Navigation::Download(_) => Err("the response is a download".into()),
    }
}

fn show_or_check<'a>(
    engine: &'a Engine,
    mut page: Session<'a>,
    document: Document,
    window: Option<&Path>,
    chrome: bool,
) -> Result<(), Box<dyn Error>> {
    if let Some(window) = window {
        return show_document(engine, page, window, |_, _| Ok(document), None, chrome);
    }
    let description = document.describe(&mut page, SIZE)?;
    let first = start_document(
        &mut page,
        &document,
        description.scripts,
        description.has_form,
        Viewport::unscaled(SIZE),
    )?;
    let empty_commands = Value::Array(Vec::new());
    let commands = first
        .as_ref()
        .map_or(&empty_commands, |turn| &turn["commands"]);
    let scene = frame_at(&mut page, &document, commands, SIZE)?;
    println!(
        "{}",
        json!({
            "url": document.url,
            "scriptRan": description.scripts != 0 && first.is_some(),
            "logs": first.as_ref().map(|turn| &turn["logs"]),
            "errors": first.as_ref().map(|turn| &turn["errors"]),
            "stylesheets": document.stylesheet_count(),
            "externalScripts": document.scripts.len(),
            "images": document.image_count(),
            "sceneFloats": scene["data"].as_array().map(Vec::len)
        })
    );
    Ok(())
}

fn main() -> Result<(), Box<dyn Error>> {
    const USAGE: &str = "Usage: foafnaut-native-desktop LIBWEB_RENDER [--version | --check-render-plan | --check-audio | --check-file HTML_FILE | --check-url URL | --window LIBNATIVE_WINDOW [--audio | --file HTML_FILE | --url URL | --browser [URL]]]";
    let mut args = std::env::args_os().skip(1);
    let library = args.next().ok_or(USAGE)?;
    let library = Path::new(&library);
    match (
        args.next().as_deref(),
        args.next(),
        args.next(),
        args.next(),
    ) {
        (None, None, None, None) => smoke(library),
        (Some(flag), None, None, None) if flag == "--version" => print_version(library),
        (Some(flag), None, None, None) if flag == "--check-render-plan" => {
            check_render_plan(library)
        }
        (Some(flag), None, None, None) if flag == "--check-audio" => check_audio(library),
        (Some(flag), Some(file), None, None) if flag == "--check-file" => {
            open_file(library, Path::new(&file), None)
        }
        (Some(flag), Some(url), None, None) if flag == "--check-url" => open_url(
            library,
            url.to_str().ok_or("URL must be UTF-8")?,
            None,
            false,
        ),
        (Some(flag), Some(window), None, None) if flag == "--window" => {
            show_fixture(library, Path::new(&window), FIXTURE)
        }
        (Some(flag), Some(window), Some(mode), None)
            if flag == "--window" && mode == "--browser" =>
        {
            open_browser(library, Path::new(&window))
        }
        (Some(flag), Some(window), Some(mode), None) if flag == "--window" && mode == "--audio" => {
            show_fixture(library, Path::new(&window), AUDIO_PAGE)
        }
        (Some(flag), Some(window), Some(mode), Some(file))
            if flag == "--window" && mode == "--file" && args.next().is_none() =>
        {
            open_file(library, Path::new(&file), Some(Path::new(&window)))
        }
        (Some(flag), Some(window), Some(mode), Some(url))
            if flag == "--window"
                && (mode == "--url" || mode == "--browser")
                && args.next().is_none() =>
        {
            open_url(
                library,
                url.to_str().ok_or("URL must be UTF-8")?,
                Some(Path::new(&window)),
                mode == "--browser",
            )
        }
        _ => Err(USAGE.into()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::RefCell;
    use window::Event;

    struct Clipboard(RefCell<String>);

    impl navigation::Clipboard for Clipboard {
        fn read(&self) -> String {
            self.0.borrow().clone()
        }

        fn write(&self, text: &str) {
            self.0.replace(text.to_owned());
        }
    }

    const SOURCE_FIXTURE: &str = "<p>Original markup</p><script>globalThis.bad = 1</script><img src='https://asset.invalid/leak'>";

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the packaged renderer"]
    fn packaged_engine_source_page_displays_held_markup_without_loading_it()
    -> Result<(), Box<dyn Error>> {
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = Engine::open(Path::new(&library))?;
        let mut page = engine.session()?;
        // The published renderer supplies the same Lean sourcePage generator.
        let original = "file:///can-not-exist/source-fixture.html";
        let mut preview = page.call(
            "",
            &json!({"op":"sourcePage","kind":"Source",
            "url":original,"source":SOURCE_FIXTURE}),
            [1, 1],
        )?;
        let Value::String(source) = preview["source"].take() else {
            return Err("missing packaged source page".into());
        };
        let destination = navigation::Destination {
            url: "foafnaut:source".to_owned(),
            page: Some("source".to_owned()),
            profile_edit: None,
            history: None,
            initiator: String::new(),
            source: Some(source),
        };
        let Navigation::Page(mut loaded) =
            pollster::block_on(load_page(&engine, destination, None, None, None))?
        else {
            return Err("source viewer did not load an internal document".into());
        };
        assert!(!loaded.document.remote);
        assert!(loaded.document.html.contains(original));
        let doc = &loaded.document;
        let inspect = doc.request(&mut loaded.session, &json!({"op":"inspect"}), SIZE)?;
        for field in ["scripts", "images", "stylesheets"] {
            assert!(
                inspect[field].as_array().is_some_and(Vec::is_empty),
                "{field}"
            );
        }
        let copied = doc.request(
            &mut loaded.session,
            &json!({"op":"selectedText","selection":"all"}),
            SIZE,
        )?;
        assert!(
            copied["text"]
                .as_str()
                .is_some_and(|text| text.contains("<script>globalThis.bad = 1</script>"))
        );
        Ok(())
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the exact renderer with nativeSourceView"]
    fn packaged_engine_view_source_opens_a_local_tab_and_reloads_its_snapshot()
    -> Result<(), Box<dyn Error>> {
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = Engine::open(Path::new(&library))?;
        let origin = "https://source-fixture.invalid/original.html";
        let doc = Document::embedded(SOURCE_FIXTURE, origin);
        let viewport = Viewport::unscaled([800, 400]);
        let mut tabs = vec![Tab::new(
            &engine,
            engine.session()?,
            doc,
            Some(0),
            true,
            viewport,
        )?];
        let tab = &mut tabs[0];
        let browser = tab.browser.as_mut().ok_or("missing source browser")?;
        let clipboard = Clipboard(RefCell::default());
        let open_key = if cfg!(target_os = "linux") {
            Event {
                kind: 16,
                a: 117,
                b: 8,
                ..Event::default()
            }
        } else {
            Event {
                kind: 10,
                a: 13,
                ..Event::default()
            }
        };
        let chrome = browser
            .address_input(&mut tab.page, origin, origin, &open_key, &clipboard)?
            .ok_or("View Source command missing")?;
        assert!(chrome.view_source);
        let frame = frame_with_shell(
            &mut tab.page,
            &tab.document,
            &json!([]),
            viewport,
            browser.shell(),
            None,
            FrameDetails {
                link_frame: Some(browser.link_frame()),
                ..FrameDetails::default()
            },
        )?;
        browser.shown(
            frame["nativeLinkFrame"]
                .as_u64()
                .ok_or("missing source toolbar frame")?,
            viewport.size,
        );
        let toolbar = (i32::try_from(viewport.size[0])? - 52, 43);
        let mut found_source = false;
        for kind in [2, 4] {
            let click = Event {
                kind,
                a: toolbar.0,
                b: toolbar.1,
                ..Event::default()
            };
            found_source |= browser
                .address_input(&mut tab.page, origin, origin, &click, &clipboard)?
                .is_some_and(|outcome| outcome.view_source);
        }
        assert!(found_source);
        let intent = source_intent(&mut tab.page, browser, &tab.document)
            .ok_or("View Source did not authorise a tab")?;
        let active = apply_tab_intent(&engine, &mut tabs, intent, viewport, None)?
            .ok_or("View Source requested closing the window")?;
        assert_eq!(active, 1);
        assert_eq!(tabs[0].document.url, origin);
        let viewer = &mut tabs[active];
        let pending = viewer
            .pending
            .take()
            .ok_or("source tab has no prepared load")?;
        let Navigation::Page(mut loaded) = pollster::block_on(pending.load)? else {
            return Err("source tab unexpectedly attempted a download".into());
        };
        assert_eq!(loaded.document.url, "foafnaut:source");
        let viewer_browser = viewer
            .browser
            .as_mut()
            .ok_or("source viewer has no browser")?;
        let source_url = loaded.document.url.to_string();
        viewer_browser.committed(&mut loaded.session, &source_url, loaded.destination)?;
        let reload = viewer_browser
            .address_input(
                &mut loaded.session,
                &source_url,
                &source_url,
                &Event {
                    kind: 10,
                    a: 8,
                    ..Event::default()
                },
                &clipboard,
            )?
            .and_then(|outcome| outcome.destination)
            .ok_or("source reload missing")?;
        let request = begin_navigation(
            &engine,
            &mut loaded.session,
            viewer_browser,
            (&source_url, "Source"),
            None,
            reload,
            viewport,
        )?;
        let Navigation::Page(replayed) = pollster::block_on(request.load)? else {
            return Err("source reload unexpectedly downloaded".into());
        };
        assert_eq!(replayed.document.html, loaded.document.html);
        assert_eq!(replayed.document.url, source_url);
        browser_tab_limit_is_respected(&engine, &replayed.document)?;
        Ok(())
    }

    fn browser_tab_limit_is_respected(
        engine: &Engine,
        doc: &Document,
    ) -> Result<(), Box<dyn Error>> {
        let mut session = engine.session()?;
        let cap = session.call(
            &doc.html,
            &json!({"op":"nativeSourceView", "url":doc.url,
            "active":0,"tabs":32}),
            [1, 1],
        )?;
        assert!(cap["tabChange"].is_null());
        assert!(cap["source"].is_null());
        Ok(())
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the packaged renderer with shellNativeMenu"]
    fn packaged_engine_offers_authorised_context_actions_from_the_presented_frame()
    -> Result<(), Box<dyn Error>> {
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = Engine::open(Path::new(&library))?;
        let mut page = engine.session()?;
        let url = "https://example.test/start";
        let mut browser = navigation::Browser::open(&mut page, url, Some(1))?;
        let document = Document::embedded(
            "<style>body{margin:0}a{display:block;height:30px}</style><a href='next'>Next page</a>             <a href='file:///fixture/must-not-read.html'>Local file</a>",
            url,
        );
        let viewport = Viewport::unscaled(SIZE);
        let frame = frame_with_shell(
            &mut page,
            &document,
            &json!([]),
            viewport,
            browser.shell(),
            None,
            FrameDetails {
                link_frame: Some(browser.link_frame()),
                ..FrameDetails::default()
            },
        )?;
        browser.shown(
            frame["nativeLinkFrame"]
                .as_u64()
                .ok_or("missing menu frame")?,
            SIZE,
        );
        let page_size = browser.page_size(&mut page, SIZE)?;
        let y = i32::try_from(SIZE[1] - page_size[1])?;
        let right = |a, b| Event {
            kind: 13,
            a,
            b,
            ..Event::default()
        };
        let original = browser.shell();
        let address = browser.popup_menu(&mut page, url, url, &right(140, 22))?;
        assert_eq!(address.labels(), ["Copy address"]);
        assert!(address.choose(None).is_none());
        assert_eq!(browser.shell(), original);

        let menu = browser.popup_menu(&mut page, url, url, &right(5, y + 10))?;
        assert_eq!(menu.labels(), ["Open link in new tab", "Copy link address"]);
        let Some(context_menu::Action::OpenTab {
            change,
            destination,
        }) = menu.choose(Some(0))
        else {
            return Err("expected an ordinary link tab effect".into());
        };
        let intent = navigation::Browser::popup_tab(change, &destination, url)?;
        assert!(matches!(
            intent.change,
            navigation::TabChange::Open { active: 1 }
        ));
        assert_eq!(
            intent.destination.ok_or("missing context link target")?.url,
            "https://example.test/next"
        );
        assert_eq!(browser.history.url.as_deref(), Some(url));

        let refused = browser.popup_menu(&mut page, url, url, &right(5, y + 40))?;
        assert_eq!(refused.labels(), ["Copy link address"]);
        browser.selection.select_all();
        let selected = browser.popup_menu(&mut page, url, url, &right(400, y + 120))?;
        assert_eq!(selected.labels(), ["View source", "Copy"]);
        assert!(matches!(
            selected.choose(Some(1)),
            Some(context_menu::Action::CopySelection)
        ));
        assert!(browser.selection.selected.is_some());

        let control = Event {
            kind: 2,
            a: 140,
            b: 22,
            flags: 8,
            ..Event::default()
        };
        let controlled = browser.popup_menu(&mut page, url, url, &control)?;
        assert_eq!(controlled.handled, cfg!(target_os = "macos"));
        Ok(())
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the packaged renderer"]
    fn packaged_engine_paints_and_copies_page_selection_without_activating_a_link()
    -> Result<(), Box<dyn Error>> {
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = Engine::open(Path::new(&library))?;
        let mut page = engine.session()?;
        let viewport = Viewport::unscaled(SIZE);
        let document = Document::embedded(
            "<style>body{margin:0}p,pre{margin:0;font-size:20px;line-height:30px}</style>             <p><a href='https://example.net/'>Alpha beta</a></p>             <pre>&lt;p&gt;source&lt;/p&gt;</pre>",
            URL,
        );
        let commands = json!([]);
        let clipboard = Clipboard(RefCell::default());
        let mut browser = navigation::Browser::open(&mut page, URL, Some(1))?;
        let render = |page: &mut Session<'_>, browser: &navigation::Browser| {
            frame_with_shell(
                page,
                &document,
                &commands,
                viewport,
                browser.shell(),
                None,
                FrameDetails {
                    selection: browser.selection.selected,
                    link_frame: Some(browser.link_frame()),
                    ..FrameDetails::default()
                },
            )
        };
        let original = render(&mut page, &browser)?;
        browser.shown(
            original["nativeLinkFrame"]
                .as_u64()
                .ok_or("missing initial frame")?,
            viewport.size,
        );
        let page_size = browser.page_size(&mut page, viewport.size)?;
        let y = i32::try_from(SIZE[1] - page_size[1] + 10)?;
        let event = |kind, x, clicks: u32| Event {
            kind,
            a: x,
            b: y,
            flags: clicks << 8,
            ..Event::default()
        };
        for pointer in [event(2, 5, 1), event(3, 200, 0), event(4, 200, 1)] {
            browser.selection_input(&mut page, &pointer)?;
            assert!(browser.input(&mut page, URL, URL, &pointer)?.is_none());
        }
        assert!(browser.selection.selected.is_some());
        let painted = render(&mut page, &browser)?;
        assert_eq!(original["width"], painted["width"]);
        assert_ne!(original["data"], painted["data"]);

        let menu = |a| Event {
            kind: 10,
            a,
            ..Event::default()
        };
        let copy = browser
            .address_input(&mut page, URL, URL, &menu(4), &clipboard)?
            .ok_or("Copy command was not routed")?;
        assert!(matches!(copy.page_edit, Some(selection::Edit::Copy)));
        copy_page_selection(
            &mut page, &browser, &document, &commands, viewport, &clipboard,
        )?;
        assert_eq!(*clipboard.0.borrow(), "Alpha beta");
        browser.switch_away();
        assert!(browser.selection.selected.is_some());
        let mut other_page = engine.session()?;
        let other_tab =
            navigation::Browser::open(&mut other_page, "https://example.test/", Some(1))?;
        assert!(other_tab.selection.selected.is_none());

        // Each endpoint carries the scroll of its own presented frame.
        browser.selection_input(&mut page, &event(2, 5, 1))?;
        browser.rendered_scroll(Some(40));
        browser.shown(browser.link_frame(), viewport.size);
        browser.selection_input(&mut page, &event(3, 200, 0))?;
        let mut fields = json!({});
        browser
            .selection
            .selected
            .ok_or("missing selection after a wheel turn")?
            .fields(&mut fields);
        assert_eq!(fields["selectionScroll"], json!([0, 40]));

        // Changing tabs cancels a drag. A fresh tap uses the new frame.
        browser.switch_away();
        assert!(browser.selection.selected.is_none());
        browser.rendered_scroll(Some(0));
        browser.shown(browser.link_frame(), viewport.size);

        // Double-click tracks the press click count, even if release omits it.
        for pointer in [event(2, 9, 2), event(4, 9, 0)] {
            browser.selection_input(&mut page, &pointer)?;
            assert!(browser.input(&mut page, URL, URL, &pointer)?.is_none());
        }
        copy_page_selection(
            &mut page, &browser, &document, &commands, viewport, &clipboard,
        )?;
        assert_eq!(*clipboard.0.borrow(), "Alpha");

        // An ordinary click still activates the link and clears the range.
        let pointer = event(2, 9, 1);
        browser.selection_input(&mut page, &pointer)?;
        assert!(browser.input(&mut page, URL, URL, &pointer)?.is_none());
        let pointer = event(4, 9, 1);
        browser.selection_input(&mut page, &pointer)?;
        assert!(matches!(browser.input(&mut page, URL, URL, &pointer)?,
            Some(navigation::LinkAction::Navigate(destination)) if destination.url == "https://example.net/"));
        assert!(browser.selection.selected.is_none());

        let select_all = browser
            .address_input(&mut page, URL, URL, &menu(5), &clipboard)?
            .ok_or("Select All command was not routed")?;
        assert!(matches!(
            select_all.page_edit,
            Some(selection::Edit::SelectAll)
        ));
        browser.selection.select_all();
        copy_page_selection(
            &mut page, &browser, &document, &commands, viewport, &clipboard,
        )?;
        assert_eq!(
            *clipboard.0.borrow(),
            "Alpha beta
<p>source</p>"
        );
        browser.address_input(&mut page, URL, URL, &menu(9), &clipboard)?;
        let address_copy = browser
            .address_input(&mut page, URL, URL, &menu(4), &clipboard)?
            .ok_or("address Copy command was not routed")?;
        assert!(address_copy.page_edit.is_none());
        Ok(())
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to a packaged renderer"]
    fn packaged_about_renders_the_same_build_as_the_version_line() -> Result<(), Box<dyn Error>> {
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = Engine::open(Path::new(&library))?;
        let mut session = engine.session()?;
        let mut browser = navigation::Browser::open(&mut session, document::BLANK_URL, Some(1))?;
        let clipboard = Clipboard(RefCell::new(String::new()));
        let mut input = |kind, code| {
            browser.address_input(
                &mut session,
                document::BLANK_URL,
                document::BLANK_URL,
                &Event {
                    kind,
                    a: code,
                    ..Event::default()
                },
                &clipboard,
            )
        };
        for character in "about:foafnaut".chars() {
            assert!(input(9, character as i32)?.is_some());
        }
        let (event, key) = if cfg!(target_os = "macos") {
            (5, 36)
        } else {
            (16, 13)
        };
        let destination = input(event, key)?
            .and_then(|outcome| outcome.destination)
            .ok_or("About address did not reach its normal route")?;
        assert_eq!(destination.page.as_deref(), Some("about"));
        let version = session.call("", &build_request("engineBuild"), [1, 1])?;
        let Navigation::Page(mut loaded) =
            pollster::block_on(load_page(&engine, destination, None, None, None))?
        else {
            return Err("About returned a download".into());
        };
        for field in ["version", "commit"] {
            let value = version[field]
                .as_str()
                .ok_or("missing engine build field")?;
            assert!(
                !value.is_empty() && loaded.document.html.contains(value),
                "{field}"
            );
        }
        assert!(loaded.document.html.contains("BubbleWrap"));
        let frame = frame_at(&mut loaded.session, &loaded.document, &json!([]), SIZE)?;
        assert!(!frame["data"].as_array().unwrap().is_empty());
        Ok(())
    }

    #[test]
    fn wheel_run_combines_a_trackpad_burst_before_discrete_input() {
        let sample = |kind, a| Event {
            kind,
            a,
            ..Event::default()
        };
        let mut queued = (1..120)
            .flat_map(|_| [sample(12, 1), sample(11, -5)])
            .chain([sample(12, 0), sample(4, 34), sample(11, -7)]);
        let (motion, deferred) = wheel_run(-5, || queued.next());
        assert_eq!(motion, -600);
        assert_eq!(deferred.unwrap().kind, 4);
        assert_eq!(queued.next().unwrap().a, -7);
    }

    #[test]
    fn wheel_run_defers_reversal_or_overflow_without_losing_input() {
        let sample = |a| Event {
            kind: 11,
            a,
            ..Event::default()
        };
        for (first, delayed) in [(20, -4), (i32::MAX, 1), (i32::MIN, -1)] {
            let mut queued = [sample(delayed)].into_iter();
            let (motion, deferred) = wheel_run(first, || queued.next());
            assert_eq!(motion, first);
            assert_eq!(deferred.unwrap().a, delayed);
        }
    }

    fn suspended_start(session: u64, id: u64) -> Value {
        json!({
            "session":session,"nextSession":session,
            "netSync":{"id":id,"url":"https://example.test/module.js",
                "method":"","headers":[],"resolve":true}
        })
    }

    fn completed_start(session: u64) -> Value {
        json!({
            "session":session,"clock":0,"nextWake":null,"changed":false,
            "commands":[],"logs":[],"errors":[]
        })
    }

    #[test]
    fn startup_declines_script_resolution_and_transport_before_validating_the_turn() {
        let mut transport = suspended_start(7, 2);
        transport["netSync"]["method"] = json!("GET");
        transport["netSync"]["resolve"] = json!(false);
        let completed = completed_start(7);
        let mut replies = [transport, completed.clone()].into_iter();
        let mut requests = Vec::new();
        let turn = finish_script_start(suspended_start(7, 1), |request| {
            requests.push(request);
            Ok(replies.next().unwrap())
        })
        .unwrap();
        assert_eq!(turn, completed);
        assert_eq!(
            requests,
            [1, 2].map(|id| json!({
                "op":"scriptSession","action":"syncAnswer","session":7,
                "answer":{"id":id,"status":0}
            }))
        );
    }

    #[test]
    fn startup_rejects_malformed_mixed_and_unbounded_continuations() {
        let mut malformed = suspended_start(7, 1);
        malformed["netSync"]["headers"] = json!([["broken"]]);
        assert!(finish_script_start(malformed, |_| unreachable!()).is_err());
        let mut ambiguous = suspended_start(7, 1);
        ambiguous["clock"] = json!(0);
        assert!(finish_script_start(ambiguous, |_| unreachable!()).is_err());
        assert!(validate_turn(&suspended_start(7, 1)).is_err());
        assert!(finish_script_start(suspended_start(7, 1), |_| Ok(completed_start(8))).is_err());
        let mut declines = 0;
        let result = finish_script_start(suspended_start(7, 1), |_| {
            declines += 1;
            Ok(suspended_start(7, 1))
        });
        assert!(
            result
                .unwrap_err()
                .to_string()
                .contains("continuation limit")
        );
        assert_eq!(declines, MAX_DECLINED_START_REQUESTS);
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the packaged libweb-render"]
    fn packaged_engine_finishes_a_start_with_an_unavailable_module() -> Result<(), Box<dyn Error>> {
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = Engine::open(Path::new(&library))?;
        let mut page = engine.session()?;
        let document = Document::embedded(
            "<p>Readable page</p><script>console.log('classic fixture')</script><script type=module src='/unavailable.js'></script>",
            "https://example.test/",
        );
        let paused = document.request(
            &mut page,
            &json!({"op":"scriptSession","action":"start","engine":"bubblepop","url":document.url}),
            SIZE,
        )?;
        assert_eq!(paused["netSync"]["resolve"], true);
        let mut declined = 0;
        let turn = finish_script_start(paused, |answer| {
            assert_eq!(answer["answer"]["status"], 0);
            declined += 1;
            page.call("", &answer, SIZE)
        })?;
        assert!(declined > 0);
        assert!(turn.get("netSync").is_none());
        assert!(
            turn["logs"]
                .as_array()
                .unwrap()
                .contains(&json!("classic fixture"))
        );
        let scene = frame_at(&mut page, &document, &turn["commands"], SIZE)?;
        assert!(!scene["data"].as_array().unwrap().is_empty());
        Ok(())
    }

    #[test]
    fn page_errors_are_diagnostics_but_bad_turns_are_rejected() {
        let turn = json!({
            "session":1,"clock":0,"nextWake":20,"changed":false,
            "logs":[],"errors":["Error: ordinary page exception"]
        });
        assert!(validate_turn(&turn).is_ok());
        assert!(check_turn(&turn).is_err());
        let mut healthy = turn.clone();
        healthy["errors"] = json!([]);
        assert!(check_turn(&healthy).is_ok());
        for (field, wrong) in [
            ("session", json!(null)),
            ("error", json!("engine failed")),
            ("clock", json!("soon")),
            ("nextWake", json!(-1)),
            ("errors", json!([7])),
            ("logs", json!(null)),
            ("changed", json!(true)),
            ("commands", json!({})),
        ] {
            let mut malformed = turn.clone();
            malformed[field] = wrong;
            assert!(validate_turn(&malformed).is_err(), "{field}");
        }
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the matching libweb-render"]
    fn packaged_engine_console_draws_diagnostics_and_restores_page() -> Result<(), Box<dyn Error>> {
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = Engine::open(Path::new(&library))?;
        let mut tab = Tab::new(
            &engine,
            engine.session()?,
            Document::embedded(
                "<title>Console fixture</title><p>Page content</p><script>console.warn('<tag>'); throw new Error('fixture error')</script>",
                URL,
            ),
            None,
            true,
            Viewport::unscaled(SIZE),
        )?;
        let context = console::Context {
            url: &tab.document.url,
            title: &tab.title,
        };
        let browser = tab.browser.as_mut().unwrap();
        let clipboard = Clipboard(RefCell::new(String::new()));
        let before = frame_at(&mut tab.page, &tab.document, &tab.commands, SIZE)?;
        let menu = Event {
            kind: 10,
            a: 40,
            ..Event::default()
        };
        let action = browser
            .address_input(&mut tab.page, URL, URL, &menu, &clipboard)?
            .and_then(|outcome| outcome.console)
            .ok_or("console menu ignored")?;
        tab.console.show(&engine, &mut tab.page, context, action)?;
        let view = tab.console.view.as_mut().ok_or("console did not open")?;
        assert!(view.document.html.contains("Console fixture"));
        assert!(view.document.html.contains("&lt;tag&gt;"));
        assert!(view.document.html.contains("fixture error"));
        assert!(view.document.html.contains("page warn"));
        let scene = frame_at(&mut view.page, &view.document, &json!([]), SIZE)?;
        assert_ne!(scene["data"], before["data"]);

        let mut other = console::Console::default();
        other.show(&engine, &mut tab.page, context, "open")?;
        assert!(
            other
                .view
                .as_ref()
                .unwrap()
                .document
                .html
                .contains("Nothing was logged")
        );
        let html = "<link rel=stylesheet href=missing.css><p>Visible fallback</p>";
        let mut options = json!({
            "url": URL, "liberal": true, "diagnostics": true, "checks": false,
            "shell": browser.shell(), "nativeScroll": true,
        });
        let reference = tab.page.call(html, &options, SIZE)?;
        let links = &reference["webRender"]["links"];
        let link = links
            .as_array()
            .unwrap()
            .iter()
            .find(|link| link[1] == "foafnaut:console")
            .ok_or("partial page has no console link")?;
        let (x, y) = (
            link[2].as_f64().unwrap() as i32 + 2,
            link[3].as_f64().unwrap() as i32 + 2,
        );
        options["nativeLinkFrame"] = json!(browser.link_frame());
        let partial = tab.page.call(html, &options, SIZE)?;
        browser.shown(
            partial["nativeLinkFrame"]
                .as_u64()
                .ok_or("missing link frame")?,
            SIZE,
        );
        assert!(
            browser
                .input(
                    &mut tab.page,
                    URL,
                    URL,
                    &Event {
                        kind: 2,
                        a: x,
                        b: y,
                        ..Event::default()
                    }
                )?
                .is_none()
        );
        assert!(matches!(
            browser.input(
                &mut tab.page,
                URL,
                URL,
                &Event {
                    kind: 4,
                    a: x,
                    b: y,
                    flags: 1 << 8,
                    ..Event::default()
                }
            )?,
            Some(navigation::LinkAction::Console)
        ));
        assert!(
            tab.console
                .record(&engine, &mut tab.page, context, &partial)?
        );
        assert!(
            tab.console
                .view
                .as_ref()
                .unwrap()
                .document
                .html
                .contains("System error")
        );
        tab.console.show(&engine, &mut tab.page, context, action)?;
        assert!(tab.console.view.is_none());
        let restored = frame_at(&mut tab.page, &tab.document, &tab.commands, SIZE)?;
        assert_eq!(before["data"], restored["data"]);
        assert_eq!(browser.history.url.as_deref(), Some(URL));
        assert!(tab.scripting.is_some());
        Ok(())
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the matching libweb-render"]
    fn packaged_engine_page_errors_preserve_render_timers_and_pointer() -> Result<(), Box<dyn Error>>
    {
        const THROWING_PAGE: &str = r#"<!doctype html>
<style>body{margin:0} button{width:160px;height:60px}</style>
<button id=go>Press</button><p id=status>First frame</p>
<script>
const status = document.getElementById('status');
const button = document.getElementById('go');
setTimeout(() => {
  status.textContent = 'Timer fired';
  throw new Error('timer fixture');
}, 20);
button.addEventListener('pointerdown', () => { throw new Error('pointer fixture'); });
button.addEventListener('pointerup', () => { status.textContent = 'Pointer released'; });
throw new Error('startup fixture');
</script>"#;
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = Engine::open(Path::new(&library))?;
        let mut page = engine.session()?;
        let document = Document::embedded(THROWING_PAGE, URL);
        let initial = start_document(&mut page, &document, 1, false, Viewport::unscaled(SIZE))?
            .expect("fixture is scripted");
        let has_diagnostic = |turn: &Value, field: &str, message: &str| {
            turn[field]
                .as_array()
                .unwrap()
                .iter()
                .any(|entry| entry.as_str().unwrap().contains(message))
        };
        assert!(
            has_diagnostic(&initial, "errors", "startup fixture"),
            "{initial}"
        );
        assert!(check_turn(&initial).is_err());
        let (waking, commands) = page_scripting(Some(initial), &document.url)?;
        let (session, mut wake) = waking.expect("page session retained");
        let first = frame_at(&mut page, &document, &commands, SIZE)?;
        assert!(!first["data"].as_array().unwrap().is_empty());
        let deadline = Instant::now() + Duration::from_secs(2);
        let timer = loop {
            if let Some(turn) = wake.advance(&mut page, &session, SIZE)? {
                break turn;
            }
            assert!(Instant::now() < deadline, "timer never became due");
            std::thread::sleep(wake.wait());
        };
        assert!(has_diagnostic(&timer, "logs", "timer fixture"), "{timer}");
        report_page_errors(&document.url, &timer);
        let after_timer = frame_at(&mut page, &document, &timer["commands"], SIZE)?;
        assert_ne!(first["data"], after_timer["data"]);
        let hit = page.call(
            THROWING_PAGE,
            &json!({
                "op":"nodeAt","url":URL,"commands":timer["commands"],"x":20,"y":20
            }),
            SIZE,
        )?;
        let node = hit["node"].as_u64().ok_or("pointer fixture has no hit")?;
        let mut pointer = |kind, buttons| -> Result<Value, Box<dyn Error>> {
            let turn = page.call(
                "",
                &json!({
                    "op":"scriptSession","action":"pointer","session":session,"kind":kind,
                    "node":node,"button":0,"buttons":buttons,"pointerType":"mouse","x":20,"y":20
                }),
                SIZE,
            )?;
            validate_turn(&turn)?;
            wake.observe(&turn)?;
            report_page_errors(&document.url, &turn);
            Ok(turn)
        };
        let down = pointer("down", 1)?;
        assert!(
            ["errors", "logs"]
                .iter()
                .any(|field| has_diagnostic(&down, field, "pointer fixture")),
            "{down}"
        );
        let up = pointer("up", 0)?;
        check_turn(&up)?;
        let released = frame_at(&mut page, &document, &up["commands"], SIZE)?;
        assert_ne!(after_timer["data"], released["data"]);
        Ok(())
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the matching libweb-render"]
    fn packaged_engine_dispatches_scriptless_get_forms() -> Result<(), Box<dyn Error>> {
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = Engine::open(Path::new(&library))?;
        let mut page = engine.session()?;
        let viewport = Viewport::unscaled(SIZE);
        let document = Document::embedded(
            "<!doctype html><style>body{margin:0}input{width:160px;height:28px}button{width:160px;height:28px}</style><form method=get action='https://example.test/result'><input name=q><button>Go</button></form>",
            URL,
        );
        let description = document.describe(&mut page, SIZE)?;
        assert!(description.has_form);
        assert_eq!(description.scripts, 0);
        let empty = Document::embedded(
            "<form></form><form><input disabled><input type=hidden></form>",
            URL,
        );
        assert!(!empty.describe(&mut page, SIZE)?.has_form);
        let first = start_document(&mut page, &document, 0, true, viewport)?
            .ok_or("scriptless form has no input session")?;
        assert!(first["nextWake"].is_null());
        let session = &first["session"];
        let browser = navigation::Browser::open(&mut page, URL, Some(1))?;
        let mut hit = document.request(
            &mut page,
            &json!({"op":"nodeAt","url":URL,
            "x":30,"y":13,"commands":first["commands"]}),
            SIZE,
        )?;
        assert!(hit["node"].is_u64());
        hit["op"] = json!("scriptSession");
        hit["action"] = json!("pointer");
        hit["session"] = session.clone();
        hit["pointerType"] = json!("mouse");
        hit["button"] = json!(0);
        for (kind, buttons) in [("down", 1), ("up", 0)] {
            hit["kind"] = json!(kind);
            hit["buttons"] = json!(buttons);
            check_turn(&page.call("", &hit, SIZE)?)?;
        }
        let typed = page.call(
            "",
            &json!({"op":"scriptSession","action":"key","session":session,
            "text":"a & b"}),
            SIZE,
        )?;
        check_turn(&typed)?;
        let enter = page.call(
            "",
            &json!({"op":"scriptSession","action":"key","session":session,
            "mac":36}),
            SIZE,
        )?;
        let form = enter["navigate"].clone();
        assert_eq!(form["url"], "https://example.test/result?q=a+%26+b");
        let Some(navigation::LinkAction::Navigate(destination)) =
            browser.form_input(&mut page, URL, URL, form, true)?
        else {
            return Err("form did not enter native navigation".into());
        };
        assert_eq!(destination.url, "https://example.test/result?q=a+%26+b");
        assert_eq!(destination.initiator, URL);

        let setting = page.call(
            "",
            &json!({"op":"desktopSettingsPage","profile":true,
            "storageRootForm":true}),
            SIZE,
        )?;
        let source = setting["source"]
            .as_str()
            .ok_or("missing Settings document")?;
        assert!(source.contains("LWS storage root"));
        assert!(source.contains("Built-in Guest"));
        let ask = |page: &mut Session<'_>, document, active| {
            page.call("", &json!({
            "op":"shellRoute","document":document,"base":"foafnaut:settings","activated":active,
            "storageRootForm":true,"active":0,"tabs":1,
            "form":{"url":"foafnaut:settings?pod=https%3A%2F%2Fpod.example%2Fguest%2F","method":"get"}
        }), SIZE)
        };
        assert!(ask(&mut page, URL, true)?["preference"].is_null());
        assert!(ask(&mut page, "foafnaut:settings", false)?["preference"].is_null());
        let effect = ask(&mut page, "foafnaut:settings", true)?;
        assert_eq!(
            effect["preference"],
            json!({"action":"storageRoot","argument":"https://pod.example/guest/",
            "refreshSettings":true})
        );
        Ok(())
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the matching libweb-render"]
    fn packaged_engine_persists_trusted_chrome_theme() -> Result<(), Box<dyn Error>> {
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = Engine::open(Path::new(&library))?;
        let mut page = engine.session()?;
        let accepted = page.call(
            "",
            &json!({"op":"shellRoute","nativeProfile":true,
                       "address":":theme dark","document":URL}),
            [1, 1],
        )?;
        assert_eq!(accepted["preference"]["argument"], "dark");
        assert_eq!(accepted["preference"]["refreshSettings"], false);
        let settings_link = |page: &mut Session<'_>, document| {
            page.call(
                "",
                &json!({"op":"shellRoute","nativeProfile":true,"href":"FoAfNaUt:theme/classic",
                       "base":"foafnaut:settings","document":document}),
                [1, 1],
            )
        };
        assert!(settings_link(&mut page, URL)?["preference"].is_null());
        let link = settings_link(&mut page, "foafnaut:settings")?;
        assert_eq!(link["preference"]["argument"], "classic");
        assert_eq!(link["preference"]["refreshSettings"], true);
        let mut request = accepted["preference"].clone();
        request["op"] = json!("stateProfile");
        let persisted = page.call("", &request, [1, 1])?;
        assert_eq!(persisted["shell"]["theme"], "dark");
        let resumed = page.call(
            "",
            &json!({"op":"stateProfile","action":"themeRead",
            "snapshot":persisted["snapshot"]}),
            [1, 1],
        )?;
        assert_eq!(resumed["shell"]["theme"], "dark");
        let html = settings::source(&mut page, true, &resumed["shell"]["theme"])?;
        assert!(html.contains("<strong aria-current=\"true\">Dark</strong>"));
        assert!(html.contains("href=\"foafnaut:theme/classic\""));
        let mut browser = navigation::Browser::open(&mut page, URL, Some(1))?;
        let document = Document::embedded(FIXTURE, URL);
        let viewport = Viewport::unscaled(SIZE);
        let before = frame_with_shell(
            &mut page,
            &document,
            &json!([]),
            viewport,
            browser.shell(),
            None,
            FrameDetails::default(),
        )?;
        browser.theme = resumed["shell"]["theme"].clone();
        let after = frame_with_shell(
            &mut page,
            &document,
            &json!([]),
            viewport,
            browser.shell(),
            None,
            FrameDetails::default(),
        )?;
        assert_ne!(before["data"], after["data"]);
        assert_eq!(before["height"], after["height"]);
        assert_eq!(browser.history.url.as_deref(), Some(URL));
        Ok(())
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the matching libweb-render"]
    fn packaged_engine_opens_settings_and_reloads_it_from_history() -> Result<(), Box<dyn Error>> {
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = Engine::open(Path::new(&library))?;
        let mut session = engine.session()?;
        let mut browser = navigation::Browser::open(&mut session, URL, Some(1))?;
        browser.shown(0, [900, 360]);
        let clipboard = Clipboard(RefCell::new(String::new()));
        let pressed = browser
            .address_input(
                &mut session,
                URL,
                URL,
                &Event {
                    kind: 2,
                    a: 880,
                    b: 40,
                    ..Event::default()
                },
                &clipboard,
            )?
            .expect("Settings press");
        assert!(pressed.destination.is_none());
        let destination = browser
            .address_input(
                &mut session,
                URL,
                URL,
                &Event {
                    kind: 4,
                    a: 880,
                    b: 40,
                    ..Event::default()
                },
                &clipboard,
            )?
            .and_then(|outcome| outcome.destination)
            .expect("Settings release");
        assert_eq!(destination.url, "foafnaut:settings");
        assert_eq!(destination.page.as_deref(), Some("settings"));

        let menu_command = |code| Event {
            kind: 10,
            a: code,
            ..Event::default()
        };
        for focus in ["page", "address"] {
            if focus == "address" {
                let outcome = browser
                    .address_input(&mut session, URL, URL, &menu_command(9), &clipboard)?
                    .expect("Open Location menu command");
                assert!(outcome.address_focused);
            }
            assert_eq!(browser.command(&mut session, 5)?["target"], focus);
            let shortcut = browser
                .address_input(&mut session, URL, URL, &menu_command(12), &clipboard)?
                .expect("Settings menu command");
            assert!(shortcut.consumed);
            let shortcut = shortcut.destination.expect("Settings menu destination");
            assert_eq!(shortcut.url, destination.url);
            assert_eq!(shortcut.page, destination.page);
        }

        let typed = session.call(
            "",
            &json!({"op":"shellRoute","address":":settings","origin":"","base":URL}),
            [1, 1],
        )?;
        assert_eq!(typed["route"], "page");
        assert_eq!(typed["url"], destination.url);

        let Navigation::Page(mut loaded) =
            pollster::block_on(load_page(&engine, destination, None, None, None))?
        else {
            return Err("Settings returned a file download".into());
        };
        assert!(loaded.document.html.contains("value=\"1a\" checked"));
        assert!(loaded.document.html.contains("value=\"3a\" disabled"));
        assert!(loaded.document.html.contains("value=\"3b\" disabled"));
        assert!(loaded.document.html.contains("follyfollyfolly"));
        assert!(loaded.document.html.contains("Process isolation note"));
        assert!(loaded.document.html.contains("Tor is off in this build."));
        let frame = frame_at(
            &mut loaded.session,
            &loaded.document,
            &json!([]),
            [900, 360],
        )?;
        assert!(!frame["data"].as_array().unwrap().is_empty());

        browser.committed(
            &mut loaded.session,
            &loaded.document.url,
            loaded.destination,
        )?;
        assert_eq!(browser.command(&mut loaded.session, 8)?["page"], "settings");
        assert_eq!(browser.command(&mut loaded.session, 6)?["url"], URL);
        for kind in [2, 4] {
            let outcome = browser
                .address_input(
                    &mut loaded.session,
                    "foafnaut:settings",
                    "foafnaut:settings",
                    &Event {
                        kind,
                        a: 104,
                        b: 40,
                        ..Event::default()
                    },
                    &clipboard,
                )?
                .expect("Home toolbar control");
            if kind == 4 {
                assert_eq!(outcome.destination.expect("Home destination").url, URL);
            }
        }
        let home = loaded.session.call(
            "",
            &json!({"op":"shellRoute","address":":home","home":URL,"base":"foafnaut:settings"}),
            [1, 1],
        )?;
        assert_eq!(home["url"], URL);
        assert_eq!(home["route"], "navigate");
        Ok(())
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the packaged libweb-render"]
    fn packaged_engine_keeps_css_pixels_at_native_backing_scales() -> Result<(), Box<dyn Error>> {
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = Engine::open(Path::new(&library))?;
        check_viewport(&engine)
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the packaged libweb-render"]
    fn packaged_engine_wheel_moves_the_scene_and_its_hit_regions() -> Result<(), Box<dyn Error>> {
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = Engine::open(Path::new(&library))?;
        let mut page = engine.session()?;
        let document = Document::embedded(
            "<style>body{margin:0}div{height:600px}a{display:block;height:60px}</style>\
             <div></div><a href='https://example.net/'>bottom link</a>",
            URL,
        );
        let mut browser = navigation::Browser::open(&mut page, URL, Some(1))?;
        let viewport = Viewport::unscaled(SIZE);
        let commands = json!([]);
        let before = frame_with_shell(
            &mut page,
            &document,
            &commands,
            viewport,
            browser.shell(),
            None,
            FrameDetails {
                link_frame: Some(browser.link_frame()),
                ..FrameDetails::default()
            },
        )?;
        assert!(before["scrollPosition"].is_null());
        let before_frame = before["nativeLinkFrame"]
            .as_u64()
            .ok_or("missing initial link frame")?;
        browser.shown(before_frame, SIZE);

        let after = frame_with_shell(
            &mut page,
            &document,
            &commands,
            viewport,
            browser.shell(),
            Some(-4000),
            FrameDetails {
                link_frame: Some(browser.link_frame()),
                ..FrameDetails::default()
            },
        )?;
        let position = after["scrollPosition"]
            .as_u64()
            .ok_or("wheel position missing")?;
        assert!(position > u64::from(SIZE[1]));
        assert_ne!(before["data"], after["data"]);
        let reference = |page: &mut Session<'_>, motion| {
            frame_with_shell(
                page,
                &document,
                &commands,
                viewport,
                browser.shell(),
                motion,
                FrameDetails::default(),
            )
        };
        let before_reference = reference(&mut page, None)?;
        let after_reference = reference(&mut page, Some(-4000))?;
        let before_links = &before_reference["webRender"]["links"];
        let after_links = &after_reference["webRender"]["links"];
        assert_eq!(before["webRender"]["links"], json!([]));
        assert_eq!(after["webRender"]["links"], json!([]));
        let link = &after_links[0];
        let x = link[2].as_f64().ok_or("link x missing")?;
        let y = link[3].as_f64().ok_or("link y missing")?;
        let old_y = before_links[0][3]
            .as_f64()
            .ok_or("original link y missing")?;
        assert!((old_y - y - position as f64).abs() < 0.1);
        let (x, y) = ((x + 1.0).ceil() as i32, (y + 1.0).ceil() as i32);
        let after_frame = after["nativeLinkFrame"]
            .as_u64()
            .ok_or("missing scrolled link frame")?;
        assert!(page.native_link_hit(before_frame, x, y)?["href"].is_null());
        assert_eq!(
            page.native_link_hit(after_frame, x, y)?["href"],
            "https://example.net/"
        );

        browser.rendered_scroll(Some(position));
        assert_eq!(browser.displayed_shell().unwrap()["scroll"], 0);
        browser.shown(after_frame, SIZE);
        assert_eq!(browser.displayed_shell().unwrap()["scroll"], position);
        let top = frame_with_shell(
            &mut page,
            &document,
            &commands,
            viewport,
            browser.shell(),
            Some(4000),
            FrameDetails {
                link_frame: Some(browser.link_frame()),
                ..FrameDetails::default()
            },
        )?;
        assert_eq!(top["scrollPosition"], 0);
        assert!(
            top["data"] != before["data"],
            "the wheel frame should show the indicator at the top"
        );
        browser.rendered_scroll(top["scrollPosition"].as_u64());
        browser.shown(
            top["nativeLinkFrame"]
                .as_u64()
                .ok_or("missing top link frame")?,
            SIZE,
        );
        let resting = frame_with_shell(
            &mut page,
            &document,
            &commands,
            viewport,
            browser.shell(),
            None,
            FrameDetails {
                link_frame: Some(browser.link_frame()),
                ..FrameDetails::default()
            },
        )?;
        assert!(resting["scrollPosition"].is_null());
        assert!(
            resting["data"] == before["data"],
            "the untouched top frame should match the original"
        );
        Ok(())
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the packaged libweb-render"]
    fn packaged_engine_keeps_pending_navigation_out_of_history() -> Result<(), Box<dyn Error>> {
        use navigation::NavigationEnd;

        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = Engine::open(Path::new(&library))?;
        let mut page = engine.session()?;
        let first = "https://example.org/";
        let next = "https://example.net/";
        let document = Document::embedded(FIXTURE, first);
        let mut browser = navigation::Browser::open(&mut page, first, Some(1))?;
        let clipboard = Clipboard(RefCell::new(String::new()));
        let input = |browser: &mut navigation::Browser, page: &mut Session<'_>, kind, a, b| {
            browser.address_input(
                page,
                first,
                first,
                &Event {
                    kind,
                    a,
                    b,
                    ..Event::default()
                },
                &clipboard,
            )
        };
        browser.shown(0, SIZE);
        let draw = |browser: &navigation::Browser, page: &mut Session<'_>| {
            frame_with_shell(
                page,
                &document,
                &json!([]),
                Viewport::unscaled(SIZE),
                browser.shell(),
                None,
                FrameDetails::default(),
            )
        };
        let original = draw(&browser, &mut page)?;
        let reload = browser.begin_navigation(&mut page, first, first)?;
        let reloading_same_address = draw(&browser, &mut page)?;
        assert_ne!(reloading_same_address["data"], original["data"]);
        assert_eq!(reloading_same_address["height"], original["height"]);
        assert!(browser.finish_navigation(&mut page, reload, first, NavigationEnd::Stopped)?);

        for kind in [2, 4] {
            input(&mut browser, &mut page, kind, 190, 18)?;
        }
        for scalar in "example.net".chars() {
            input(&mut browser, &mut page, 9, scalar as i32, 0)?;
        }
        let (kind, key) = if cfg!(target_os = "macos") {
            (5, 36)
        } else {
            (16, 13)
        };
        let destination = input(&mut browser, &mut page, kind, key, 0)?
            .and_then(|outcome| outcome.destination)
            .expect("Return accepted the typed domain");
        assert_eq!(destination.url, next);
        let first_load = browser.begin_navigation(&mut page, first, &destination.url)?;
        let pending = browser.shell().unwrap();
        assert_eq!(pending["address"], next);
        assert_eq!(pending["loading"], true);
        assert_eq!(pending["canBack"], false);
        browser.focus_find(first);
        assert_eq!(browser.shell().unwrap()["address"], next);
        let loading = draw(&browser, &mut page)?;
        assert_ne!(loading["data"], original["data"]);
        assert_eq!(loading["height"], original["height"]);

        let replacement = browser.begin_navigation(&mut page, first, "https://example.com/")?;
        assert!(!browser.finish_navigation(
            &mut page,
            first_load,
            first,
            NavigationEnd::Loaded(next)
        )?);
        assert_eq!(browser.shell().unwrap()["address"], "https://example.com/");
        for kind in [2, 4] {
            let outcome = input(&mut browser, &mut page, kind, 40, 18)?.expect("Stop control");
            if kind == 4 {
                assert!(outcome.stop);
                assert!(outcome.destination.is_none());
            }
        }
        assert!(browser.finish_navigation(
            &mut page,
            replacement,
            first,
            NavigationEnd::Stopped
        )?);
        assert_eq!(browser.shell().unwrap()["address"], first);
        assert_eq!(browser.shell().unwrap()["loading"], false);

        let failure = browser.begin_navigation(&mut page, first, next)?;
        assert!(browser.finish_navigation(&mut page, failure, first, NavigationEnd::Failed)?);
        let failed = browser.shell().unwrap();
        assert_eq!(failed["address"], next);
        assert_eq!(failed["loadFailed"], true);
        assert_eq!(failed["canBack"], false);

        let success = browser.begin_navigation(&mut page, first, next)?;
        assert!(browser.finish_navigation(
            &mut page,
            success,
            first,
            NavigationEnd::Loaded(next)
        )?);
        browser.committed(&mut page, next, destination)?;
        let committed = browser.shell().unwrap();
        assert_eq!(committed["address"], next);
        assert_eq!(committed["loading"], false);
        assert_eq!(committed["canBack"], true);
        Ok(())
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the packaged libweb-render"]
    fn packaged_engine_find_wraps_and_reveals_a_match_in_the_frame() -> Result<(), Box<dyn Error>> {
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = Engine::open(Path::new(&library))?;
        let mut page = engine.session()?;
        let document = Document::embedded(
            "<p>qu<b>ick</b> QUICK</p><div style='height:600px'></div><p>quick</p>",
            URL,
        );
        let mut browser = navigation::Browser::open(&mut page, URL, Some(1))?;
        let viewport = Viewport::unscaled(SIZE);
        let commands = json!([]);
        let mut find = WindowFind::default();
        let outcome = browser
            .address_input(
                &mut page,
                URL,
                URL,
                &Event {
                    kind: 10,
                    a: 32,
                    ..Event::default()
                },
                &Clipboard(RefCell::new(String::new())),
            )?
            .expect("native Find command");
        let action = outcome.find.expect("Lean Find action");
        find.apply(&mut page, json!({"action":action}))?;
        find.apply(&mut page, json!({"action":"input","text":"quick"}))?;
        find.refresh(&mut page, &document, &commands, viewport, &mut browser)?;
        assert_eq!(find.wire["state"]["current"], 0);
        assert_eq!(find.wire["state"]["count"], 3);
        assert_eq!(browser.shell().unwrap()["findCurrent"], 1);
        let (handled, redraw) =
            find.apply(&mut page, json!({"action":"input","key":36,"modifiers":1}))?;
        assert!(handled && redraw);
        find.refresh(&mut page, &document, &commands, viewport, &mut browser)?;
        assert_eq!(find.wire["state"]["current"], 2);
        assert!(browser.shell().unwrap()["scroll"].as_u64().unwrap() > u64::from(SIZE[1]));
        let result = frame_with_shell(
            &mut page,
            &document,
            &commands,
            viewport,
            browser.shell(),
            None,
            FrameDetails {
                find: find.render(),
                ..FrameDetails::default()
            },
        )?;
        find.apply(&mut page, json!({"action":"input","key":36,"modifiers":0}))?;
        find.refresh(&mut page, &document, &commands, viewport, &mut browser)?;
        assert_eq!(find.wire["state"]["current"], 0);
        assert_eq!(browser.shell().unwrap()["scroll"], 0);
        find.apply(&mut page, json!({"action":"input","key":53}))?;
        find.refresh(&mut page, &document, &commands, viewport, &mut browser)?;
        assert!(!find.open());
        assert!(find.render().is_none());
        assert!(browser.shell().unwrap()["findOpen"].is_null());
        let cleared = frame_with_shell(
            &mut page,
            &document,
            &commands,
            viewport,
            browser.shell(),
            None,
            FrameDetails {
                find: find.render(),
                ..FrameDetails::default()
            },
        )?;
        assert_ne!(result["data"], cleared["data"]);
        Ok(())
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the packaged libweb-render"]
    fn packaged_engine_draws_and_routes_address_chrome() -> Result<(), Box<dyn Error>> {
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = Engine::open(Path::new(&library))?;
        let mut page = engine.session()?;
        let first = "https://example.org/";
        let second = "https://example.net/";
        let document = Document::embedded(FIXTURE, first);
        let mut browser = navigation::Browser::open(&mut page, first, Some(1))?;
        let commands = json!([]);
        let flat = frame_at(&mut page, &document, &commands, SIZE)?;
        let framed = frame_with_shell(
            &mut page,
            &document,
            &commands,
            Viewport::unscaled(SIZE),
            browser.shell(),
            None,
            FrameDetails {
                link_frame: Some(browser.link_frame()),
                ..FrameDetails::default()
            },
        )?;
        assert_eq!(browser.page_size(&mut page, SIZE)?, [480, 201]);
        assert_ne!(flat["data"], framed["data"]);
        assert_eq!(framed["height"], SIZE[1]);
        browser.shown(
            framed["nativeLinkFrame"]
                .as_u64()
                .ok_or("missing link frame")?,
            SIZE,
        );

        let clipboard = Clipboard(RefCell::new(String::new()));
        let input = |browser: &mut navigation::Browser, page: &mut Session<'_>, kind, a, b| {
            browser.address_input(
                page,
                first,
                first,
                &Event {
                    kind,
                    a,
                    b,
                    ..Event::default()
                },
                &clipboard,
            )
        };
        for kind in [2, 4] {
            assert!(
                input(&mut browser, &mut page, kind, 190, 18)?
                    .expect("address press")
                    .consumed
            );
        }
        assert_eq!(browser.shell().unwrap()["focused"], true);
        assert_eq!(browser.shell().unwrap()["anchor"], 0);
        for scalar in second.chars() {
            assert!(
                input(&mut browser, &mut page, 9, scalar as i32, 0)?
                    .expect("address edit")
                    .consumed
            );
        }
        assert_eq!(browser.shell().unwrap()["address"], second);
        let (kind, key) = if cfg!(target_os = "macos") {
            (5, 36)
        } else {
            (16, 13)
        };
        let destination = input(&mut browser, &mut page, kind, key, 0)?
            .and_then(|outcome| outcome.destination)
            .expect("Return submitted an HTTPS address");
        assert_eq!(destination.url, second);
        assert!(destination.initiator.is_empty());
        browser.committed(&mut page, second, destination)?;
        assert_eq!(browser.shell().unwrap()["canBack"], true);
        input(&mut browser, &mut page, 2, 18, 18)?;
        let back = input(&mut browser, &mut page, 4, 18, 18)?
            .and_then(|outcome| outcome.destination)
            .expect("the Back control picked a history entry");
        assert_eq!(back.url, first);
        assert!(back.initiator.is_empty());
        browser.committed(&mut page, first, back)?;
        assert_eq!(browser.shell().unwrap()["canBack"], false);
        assert_eq!(browser.shell().unwrap()["canForward"], true);
        Ok(())
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the matching libweb-render"]
    fn packaged_engine_reports_live_title_for_its_own_tab() -> Result<(), Box<dyn Error>> {
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = Engine::open(Path::new(&library))?;
        let viewport = Viewport::unscaled([900, 360]);
        let scripted = Document::embedded(
            "<!doctype html><title>Original</title><p id=message>Page text</p><script>
               document.title = '  Started   ✓  ';
               setTimeout(() => document.title = 'After timer', 100);
               setTimeout(() => document.querySelector('#message').textContent = 'Changed', 200);
               setTimeout(() => document.title = '', 300);
             </script>",
            URL,
        );
        let mut tabs = vec![
            Tab::new(
                &engine,
                engine.session()?,
                Document::embedded("<title>Foreground</title>", URL),
                None,
                true,
                viewport,
            )?,
            Tab::new(&engine, engine.session()?, scripted, None, true, viewport)?,
        ];
        assert_eq!(tabs[1].title, "Started ✓");
        for expected in [Some("After timer"), None, Some("")] {
            let tab = &mut tabs[1];
            let (session, wake) = tab.scripting.as_mut().expect("scripted tab");
            let due = wake.due.expect("next title fixture timer");
            let turn = tab.page.call(
                "",
                &json!({"op":"scriptSession","action":"advance","session":session,
                    "ms":due.saturating_sub(wake.clock)}),
                viewport.size,
            )?;
            check_turn(&turn)?;
            wake.observe(&turn)?;
            assert_eq!(turn["changed"], true);
            assert_eq!(turn["tabTitle"].as_str(), expected);
            assert_eq!(
                update_script_title(&mut tab.title, &turn),
                expected.is_some()
            );
            assert_eq!(tabs[0].title, "Foreground");
            sync_tab_strip(&mut tabs, 0);
            let shell = tabs[0].browser.as_ref().unwrap().shell().unwrap();
            assert_eq!(shell["active"], 0);
            assert_eq!(shell["tabs"][0]["title"], "Foreground");
            assert_eq!(shell["tabs"][1]["title"], tabs[1].title);
        }
        assert_eq!(tabs[1].title, "");

        let mut session = engine.session()?;
        let unobserved = session.call(
            "<title>Static</title><script>document.title = 'Changed';</script>",
            &json!({"op":"scriptSession","action":"start","url":URL,"engine":"bubblepop"}),
            viewport.size,
        )?;
        check_turn(&unobserved)?;
        assert_eq!(unobserved["changed"], true);
        assert!(unobserved.get("tabTitle").is_none());
        Ok(())
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the matching libweb-render"]
    fn packaged_engine_opens_selects_and_closes_real_tabs() -> Result<(), Box<dyn Error>> {
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = Engine::open(Path::new(&library))?;
        let viewport = Viewport::unscaled([900, 360]);
        let first = Tab::new(
            &engine,
            engine.session()?,
            Document::embedded(
                "<title>  First tab  </title><body style=margin:0><a href='https://example.net/'>Open link</a>",
                "https://example.org/",
            ),
            None,
            true,
            viewport,
        )?;
        let mut tabs = vec![first];
        let clipboard = Clipboard(RefCell::new(String::new()));
        let publish = |tabs: &mut [Tab<'_>], active| -> Result<(), Box<dyn Error>> {
            sync_tab_strip(tabs, active);
            let tab: &mut Tab<'_> = &mut tabs[active];
            let browser = tab.browser.as_mut().expect("chrome-enabled tab");
            let frame = frame_with_shell(
                &mut tab.page,
                &tab.document,
                &tab.commands,
                viewport,
                browser.shell(),
                None,
                FrameDetails {
                    link_frame: Some(browser.link_frame()),
                    ..FrameDetails::default()
                },
            )?;
            browser.shown(
                frame["nativeLinkFrame"]
                    .as_u64()
                    .ok_or("missing link frame")?,
                viewport.size,
            );
            Ok(())
        };
        let send =
            |tab: &mut Tab<'_>, event| -> Result<Option<navigation::TabIntent>, Box<dyn Error>> {
                let browser = tab.browser.as_mut().expect("chrome-enabled tab");
                let outcome = browser.address_input(
                    &mut tab.page,
                    &tab.document.url,
                    &tab.document.url,
                    &event,
                    &clipboard,
                )?;
                Ok(outcome.and_then(|outcome| outcome.tab))
            };
        let pointer = |kind, a, b| Event {
            kind,
            a,
            b,
            flags: 1 << 8,
            ..Event::default()
        };
        let command = |a| Event {
            kind: 10,
            a,
            ..Event::default()
        };
        assert_eq!(tabs[0].title, "First tab");
        publish(&mut tabs, 0)?;
        // Click the existing plus control at the end of a single, wide tab.
        assert!(send(&mut tabs[0], pointer(2, 192, 12))?.is_none());
        let open = send(&mut tabs[0], pointer(4, 192, 12))?.expect("new-tab click");
        let active =
            apply_tab_intent(&engine, &mut tabs, open, viewport, None)?.expect("window still open");
        assert_eq!(active, 1);
        assert_eq!(tabs[1].document.url, document::BLANK_URL);
        let shell = tabs[1].browser.as_ref().unwrap().shell().unwrap();
        assert_eq!(shell["focused"], true);
        assert_eq!(shell["canBack"], false);
        publish(&mut tabs, 1)?;
        let shell = tabs[1].browser.as_ref().unwrap().shell().unwrap();
        assert_eq!(shell["tabs"], json!([{"title":"First tab"},{"title":""}]));
        assert_eq!(shell["active"], 1);
        // Select the already loaded tab. Its own document, title and history remain live.
        assert!(send(&mut tabs[1], pointer(2, 24, 12))?.is_none());
        let select = send(&mut tabs[1], pointer(4, 24, 12))?.expect("select by click");
        let active = apply_tab_intent(&engine, &mut tabs, select, viewport, None)?
            .expect("window still open");
        assert_eq!(active, 0);
        assert_eq!(tabs[0].document.url, "https://example.org/");
        publish(&mut tabs, active)?;
        // A middle-button link produces the Lean background insert with an independent load.
        let link_event = |kind| Event {
            flags: (1 << 8) | (2 << 16),
            ..pointer(kind, 20, 78)
        };
        let Tab { browser, page, .. } = &mut tabs[0];
        let browser = browser.as_mut().unwrap();
        assert!(
            browser
                .input(
                    page,
                    "https://example.org/",
                    "https://example.org/",
                    &link_event(2)
                )?
                .is_none()
        );
        let Some(navigation::LinkAction::Tab(background)) = browser.input(
            page,
            "https://example.org/",
            "https://example.org/",
            &link_event(4),
        )?
        else {
            return Err("missing Lean background-tab action".into());
        };
        assert_eq!(
            background.destination.as_ref().unwrap().url,
            "https://example.net/"
        );
        let active = apply_tab_intent(&engine, &mut tabs, background, viewport, None)?
            .expect("window still open");
        assert_eq!(active, 0);
        assert!(tabs[2].pending.is_some());
        assert!(tabs[0].pending.is_none());
        publish(&mut tabs, active)?;
        // Clicking the active tab's close control selects its right-hand neighbour.
        assert!(send(&mut tabs[0], pointer(2, 170, 12))?.is_none());
        let close = send(&mut tabs[0], pointer(4, 170, 12))?.expect("close tab click");
        let active = apply_tab_intent(&engine, &mut tabs, close, viewport, None)?
            .expect("window still open");
        assert_eq!(active, 0);
        assert_eq!(tabs[0].document.url, document::BLANK_URL);
        assert!(tabs[1].pending.is_some());
        publish(&mut tabs, active)?;
        let close = send(&mut tabs[0], command(11))?.expect("close second tab command");
        apply_tab_intent(&engine, &mut tabs, close, viewport, None)?.expect("window still open");
        publish(&mut tabs, 0)?;
        let open = send(&mut tabs[0], command(10))?.expect("new tab command");
        let active =
            apply_tab_intent(&engine, &mut tabs, open, viewport, None)?.expect("window still open");
        assert_eq!(active, 1);
        publish(&mut tabs, active)?;
        let cycle = if cfg!(target_os = "macos") {
            Event {
                kind: 5,
                a: 48,
                b: 8,
                ..Event::default()
            }
        } else {
            Event {
                kind: 16,
                a: 9,
                b: 8,
                ..Event::default()
            }
        };
        let select = send(&mut tabs[active], cycle)?.expect("Control-Tab command");
        let active = apply_tab_intent(&engine, &mut tabs, select, viewport, None)?
            .expect("window still open");
        assert_eq!(active, 0);
        publish(&mut tabs, active)?;
        let close = send(&mut tabs[0], command(11))?.expect("close tab command");
        apply_tab_intent(&engine, &mut tabs, close, viewport, None)?.expect("window still open");
        publish(&mut tabs, 0)?;
        let close = send(&mut tabs[0], command(11))?.expect("last-tab close command");
        assert!(apply_tab_intent(&engine, &mut tabs, close, viewport, None)?.is_none());
        Ok(())
    }
}
