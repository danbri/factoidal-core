mod console;
mod context_menu;
mod document;
mod download;
mod engine;
mod favicon;
#[cfg(test)]
use bubblepop_native_core::frame_packet;
use bubblepop_native_core::render::{FrameOwner, LayerRequest, RequestKind};
use bubblepop_native_core::runtime::{
    LoadedDocumentStart, RuntimeViewport, SessionStartPlan, StartupInspection, default_input_start,
    document_runtime_start, loaded_document_start, session_start_request,
    validate_complete_turn as validate_turn,
};
use bubblepop_native_renderer::frame::{FrameResult, Payload};
use bubblepop_native_renderer::layers::FrameRefusal;
#[cfg(test)]
mod frame_load_tests;
#[cfg(test)]
mod frame_tests;
mod gpu;
mod http1;
#[cfg(test)]
mod input_session_tests;
#[cfg(test)]
mod layers;
mod navigation;
mod network;
mod profile;
#[cfg(test)]
mod pod_tests;
#[cfg(test)]
mod page_gpu_engine_tests;
mod pod_carrier;
mod pod_token;
mod save_page;
mod script_network;
mod selection;
mod settings;
mod socket_http1;
mod tls;
mod trackpad;
mod window;

use std::collections::VecDeque;
use std::error::Error;
use std::future::Future;
use std::path::Path;
use std::pin::Pin;
use std::task::{Context, Poll, Waker};
use std::time::{Duration, Instant};

use document::{Document, LocalFile};
use download::Navigation;
use engine::{DeviceLimits, Engine, FontRequest, Session};
use gpu::Gpu;
#[cfg(test)]
use gpu::Scene;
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
    text_scale: Option<u64>,
}

impl Viewport {
    fn unscaled(size: [u32; 2]) -> Self {
        Self {
            size,
            backing_scale: 1,
            text_scale: None,
        }
    }

    fn apply_scale(self, request: &mut Value) {
        RuntimeViewport::from(self).apply_scale(request);
    }

    fn apply_script_viewport(self, request: &mut Value) {
        RuntimeViewport::from(self).apply_viewport(request);
    }

    fn apply_script_layout(self, document: &Document, request: &mut Value) {
        RuntimeViewport::from(self).apply_layout(document.inputs(), request);
    }
}

impl From<Viewport> for RuntimeViewport {
    fn from(viewport: Viewport) -> Self {
        // The engine's device ratio and default text zoom use percent units.
        let zoom_unit = (viewport.backing_scale != 1).then(|| viewport.backing_scale * 100);
        Self {
            size: viewport.size,
            zoom_unit,
            text_scale_percent: viewport.text_scale.or(zoom_unit.map(u64::from)),
        }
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
        &mut Document::embedded(html, URL),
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
    document: &mut Document,
    scripts: u64,
    has_form: bool,
    viewport: Viewport,
) -> Result<Option<Value>, Box<dyn Error>> {
    let preferences = page.runtime_preferences();
    let LoadedDocumentStart { startup, session } = loaded_document_start(
        page,
        document.inputs(),
        preferences,
        document.startup_plan(),
        StartupInspection { scripts, has_form },
        viewport.into(),
    )?;
    document.set_startup(startup);
    // The chosen render map can introduce the engine's notice and its glyphs.
    // Prepare fonts against that layout before the first session/frame.
    page.font_plan = None;
    session
        .map(|plan| start_document_session(page, document, &plan, viewport))
        .transpose()
}

fn start_default_input_session(
    page: &mut Session<'_>,
    document: &Document,
    event: &window::Event,
    presented_link: bool,
    viewport: Viewport,
) -> Result<Option<Value>, Box<dyn Error>> {
    default_input_start(
        page,
        document.inputs(),
        &json!(event),
        presented_link,
        viewport.into(),
    )?
    .map(|plan| start_document_session(page, document, &plan, viewport))
    .transpose()
}

/// Ask only after the ordinary plan declined to create a session. The document
/// carries its loaded linked/imported CSS and the current page viewport.
fn start_document_runtime_session(
    page: &mut Session<'_>,
    document: &Document,
    viewport: Viewport,
) -> Result<Option<Value>, Box<dyn Error>> {
    document_runtime_start(page, document.inputs(), viewport.into())?
        .map(|plan| start_document_session(page, document, &plan, viewport))
        .transpose()
}

fn start_document_session(
    page: &mut Session<'_>,
    document: &Document,
    plan: &SessionStartPlan,
    viewport: Viewport,
) -> Result<Value, Box<dyn Error>> {
    prepare_fonts(page, document, &json!([]), viewport, None)?;
    let mut start = session_start_request(
        document.inputs(),
        plan,
        &page.runtime_preferences(),
        viewport.into(),
    )?;
    start["resources"] = json!(document.scripts);
    start["tabTitleHint"] = json!(true);
    // This host replays page WebGPU and WebGL commands (issue 1311; `Gpu::replay_page_gpu`).
    start["gpuReplay"] = json!(bubblepop_native_core::runtime::GPU_REPLAY_COMMANDS);
    if document.remote {
        start["network"] = json!(true);
        start["nativeWorkerScripts"] = json!(true);
        // Lean lists frame navigations for the host to fetch (`Wake::frame_request`), as
        // in the WPT runner (https://github.com/danbri/factoidal-core/issues/1537).
        start["navigations"] = json!(true);
        document.script_response_headers(&mut start);
    }
    let turn = document.request(page, &start, viewport.size)?;
    finish_document_turn(page, turn, viewport.size, document.remote)
}

fn finish_document_turn(
    page: &mut Session<'_>,
    turn: Value,
    viewport: [u32; 2],
    network: bool,
) -> Result<Value, Box<dyn Error>> {
    if turn.get("netSync").is_none() {
        validate_turn(&turn)?;
        return Ok(turn);
    }
    let codec = if network { page.http1().ok() } else { None };
    let deadline = Instant::now() + script_network::TIMEOUT;
    finish_script_turn(
        turn,
        |answer| page.call("", &answer, viewport),
        |wire| script_network::sync_answer(codec.as_ref(), wire, deadline),
    )
}

fn script_window_key(
    page: &mut Session<'_>,
    session: &Value,
    event: &window::Event,
    size: [u32; 2],
    allow_network: bool,
) -> Result<Value, Box<dyn Error>> {
    let request = json!({"op":"scriptSession","action":"nativeKey","session":session,
        "kind":event.kind,"a":event.a,"b":event.b,"flags":event.flags});
    let turn = page.call("", &request, size)?;
    finish_document_turn(page, turn, size, allow_network)
}

/// A row of the edit menu, or an edit command, for the page's focused text control (issue
/// 1578; `ChromeOutcome::page_text_edit`): "paste" types `text` (the clipboard's text) into the
/// control, "selectAll" sends Select All (A with Command; Lean's `isSelectAllKey`).
fn page_text_edit_turn(
    page: &mut Session<'_>,
    session: &Value,
    edit: &str,
    text: String,
    size: [u32; 2],
    allow_network: bool,
) -> Result<Value, Box<dyn Error>> {
    let request = match edit {
        "paste" => json!({"op":"scriptSession","action":"key","session":session,"text":text}),
        _ => json!({"op":"scriptSession","action":"key","session":session,"key":"a","modifiers":2}),
    };
    let turn = page.call("", &request, size)?;
    finish_document_turn(page, turn, size, allow_network)
}

#[cfg(test)]
fn finish_script_start(
    turn: Value,
    reply: impl FnMut(Value) -> Result<Value, Box<dyn Error>>,
) -> Result<Value, Box<dyn Error>> {
    finish_script_turn(turn, reply, script_network::failure)
}

use bubblepop_native_core::script_network::finish_script_turn;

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
struct Wake<'engine> {
    presentation: bubblepop_native_core::presentation::ScriptPresentation,
    allow_network: bool,
    network: script_network::Pending<'engine>,
    /// The document URL when the session was started with `navigations:true`.
    frame_initiator: Option<String>,
    frames: bubblepop_native_core::frames::FrameLoads,
    frame: Option<network::FrameTransfer<'engine>>,
}

impl<'engine> Wake<'engine> {
    fn new(turn: &Value) -> Result<Self, Box<dyn Error>> {
        Self::for_document(turn, false)
    }

    fn for_document(turn: &Value, allow_network: bool) -> Result<Self, Box<dyn Error>> {
        let mut wake = Self {
            presentation: bubblepop_native_core::presentation::ScriptPresentation::new(turn)?,
            allow_network,
            network: script_network::Pending::default(),
            frame_initiator: None,
            frames: Default::default(),
            frame: None,
        };
        wake.observe(turn)?;
        Ok(wake)
    }

    /// A remote document's session loads its frame navigations; `url` is the document's.
    fn load_frames(mut self, turn: &Value, url: &str) -> Result<Self, Box<dyn Error>> {
        self.frame_initiator = Some(url.to_owned());
        if self.frames.observe(turn)? {
            self.frame = None;
        }
        Ok(self)
    }

    fn pending(&self) -> bool {
        self.network.pending() || (self.frame_initiator.is_some() && self.frames.pending())
    }

    /// The `frame` turn request when the active frame fetch is complete; starts the next.
    fn frame_request(
        &mut self,
        page: &mut Session<'engine>,
        session: &Value,
    ) -> Result<Option<Value>, Box<dyn Error>> {
        let Some(initiator) = &self.frame_initiator else {
            return Ok(None);
        };
        if self.frame.is_none() {
            let Some(navigation) = self.frames.next() else {
                return Ok(None);
            };
            match network::FrameTransfer::start(page, 0, navigation.request(initiator)) {
                Ok(transfer) => self.frame = Some(transfer),
                Err(_) => return Ok(self.frames.finish(session, None)),
            }
        }
        let Some(transfer) = self.frame.as_mut() else {
            return Ok(None);
        };
        match transfer.advance(page, 0, &mut Context::from_waker(Waker::noop())) {
            Poll::Pending => Ok(None),
            Poll::Ready(fetched) => {
                self.frame = None;
                Ok(self.frames.finish(session, fetched.as_ref()))
            }
        }
    }

    fn observe(&mut self, turn: &Value) -> Result<(), Box<dyn Error>> {
        self.presentation.observe(turn)?;
        if self.allow_network {
            self.network.observe(turn);
        }
        if self.frame_initiator.is_some() && self.frames.observe(turn)? {
            // the frame was removed or navigated again: its fetch is dropped
            self.frame = None;
        }
        Ok(())
    }

    fn elapsed(&self) -> u64 {
        self.presentation.now()
    }

    fn wait(&self) -> Duration {
        let wait = self
            .presentation
            .next_wake
            .map_or(250, |due| due.saturating_sub(self.elapsed()).min(250));
        Duration::from_millis(if self.pending() {
            wait.min(10)
        } else {
            wait
        })
    }

    fn advance(
        &mut self,
        page: &mut Session<'engine>,
        session: &Value,
        size: [u32; 2],
    ) -> Result<Option<Value>, Box<dyn Error>> {
        self.turn(page, session, size, false)
    }

    fn presentation(
        &mut self,
        page: &mut Session<'engine>,
        session: &Value,
        size: [u32; 2],
    ) -> Result<Option<Value>, Box<dyn Error>> {
        self.turn(page, session, size, true)
    }

    fn turn(
        &mut self,
        page: &mut Session<'engine>,
        session: &Value,
        size: [u32; 2],
        presenting: bool,
    ) -> Result<Option<Value>, Box<dyn Error>> {
        let elapsed = self.elapsed();
        let ms = elapsed.saturating_sub(self.presentation.clock);
        let presentation_turn = presenting
            && (!self.presentation.initialized()
                || self
                    .presentation
                    .next_wake
                    .is_some_and(|due| elapsed >= due));
        let request = if presentation_turn {
            self.presentation.request(session, elapsed)
        } else if self
            .presentation
            .next_wake
            .is_some_and(|due| elapsed >= due)
        {
            json!({"op":"scriptSession","action":"advance","session":session,"ms":ms})
        } else {
            let replies = self.network.next(page);
            if !replies.is_empty() {
                json!({"op":"scriptSession","action":"net","session":session,"results":replies,"elapsedMs":ms})
            } else if let Some(request) = self.frame_request(page, session)? {
                request
            } else {
                return Ok(None);
            }
        };
        let turn = page.call("", &request, size)?;
        let turn = finish_document_turn(page, turn, size, self.allow_network)?;
        self.observe(&turn)?;
        if presentation_turn {
            self.presentation.presented();
        }
        Ok(Some(turn))
    }
}

fn check_click_default(engine: &Engine) -> Result<(), Box<dyn Error>> {
    const URL: &str = "https://example.org/click.html";
    const HTML: &str = r#"<!doctype html>
<style>body{margin:0}a{display:block;width:80px;height:60px}</style>
<a href="/next">Next</a><script>
let clicks = 0;
const link = document.querySelector("a");
link.addEventListener("click", event => {
    clicks++;
    if (event.metaKey && event.shiftKey && !event.ctrlKey) event.preventDefault();
    if (clicks === 2) link.setAttribute("href", "/updated");
    if (clicks === 3) link.removeAttribute("href");
});
</script>"#;
    let mut page = engine.session()?;
    let start = start_document(
        &mut page,
        &mut Document::embedded(HTML, URL),
        1,
        false,
        Viewport::unscaled(SIZE),
    )?
    .ok_or("click fixture did not start")?;
    check_turn(&start)?;
    let target = page.call(
        HTML,
        &json!({"op":"nodeAt","url":URL,"commands":start["commands"],"x":20,"y":20}),
        SIZE,
    )?;
    let node = target["node"]
        .as_u64()
        .ok_or("engine found no link target")?;
    let frame = page.call(
        HTML,
        &json!({"url":URL,"checks":false,"nativeLinkFrame":0,"commands":start["commands"]}),
        SIZE,
    )?;
    let frame = frame["nativeLinkFrame"]
        .as_u64()
        .ok_or("missing link frame")?;
    let source = page.native_link_hit(frame, 20, 20)?;
    let source_node = source["sourceNode"]
        .as_u64()
        .ok_or("missing presented link")?;
    let mut browser = navigation::Browser::open(&mut page, URL, None)?;
    browser.shown(frame, SIZE);

    for (kind, flags, expected, href) in [
        ("up", 0, Value::Null, None),
        ("down", 3, Value::Null, None),
        ("up", 3, json!(false), None),
        ("down", 0, Value::Null, None),
        ("up", 0, json!(true), Some("/updated")),
        ("down", 0, Value::Null, None),
        ("up", 0, json!(true), None),
        ("move", 0, Value::Null, None),
    ] {
        let mut request = target.clone();
        request["op"] = json!("scriptSession");
        request["action"] = json!("pointer");
        request["session"] = start["session"].clone();
        request["kind"] = json!(kind);
        request["node"] = json!(node);
        request["button"] = json!(0);
        request["buttons"] = json!(u32::from(kind == "down"));
        request["presentedLink"] = json!(source_node);
        request["modifiers"] = json!(flags);
        let turn = page.call("", &request, SIZE)?;
        check_turn(&turn)?;
        if turn["clickDefault"] != expected || turn["clickHref"].as_str() != href {
            return Err(format!("unexpected click default for pointer {kind}: {turn}").into());
        }
        if let Some(href) = href {
            for kind in [2, 4] {
                let click = browser.input(
                    &mut page,
                    URL,
                    URL,
                    &window::Event {
                        kind,
                        a: 20,
                        b: 20,
                        flags: 1 << 8,
                        ..window::Event::default()
                    },
                    true,
                    None,
                )?;
                if kind == 4 {
                    let Some(navigation::LinkAction::PageClick(click)) = click else {
                        return Err("normal pointer release did not wait for Lean".into());
                    };
                    let Some(navigation::LinkAction::Navigate(destination)) =
                        browser.follow_page_click(&mut page, URL, URL, click, href)?
                    else {
                        return Err("changed href did not route".into());
                    };
                    if destination.url != "https://example.org/updated" {
                        return Err(format!("unexpected changed href: {}", destination.url).into());
                    }
                }
            }
        }
    }
    Ok(())
}

fn check_timer(engine: &Engine) -> Result<(), Box<dyn Error>> {
    let mut page = engine.session()?;
    let start = start_fixture(
        &mut page,
        "<!doctype html><script>setTimeout(() => console.log('timer fired'), 20);</script>",
        SIZE,
    )?;
    let mut wake = Wake::new(&start)?;
    if wake.presentation.next_wake.is_none() || start["logs"] != json!([]) {
        return Err("engine did not schedule the fixture timer".into());
    }
    let deadline = Instant::now() + Duration::from_secs(2);
    loop {
        std::thread::sleep(wake.wait());
        if let Some(turn) = wake.advance(&mut page, &start["session"], SIZE)? {
            check_turn(&turn)?;
            if turn["logs"] == json!(["timer fired"]) && wake.presentation.next_wake.is_none() {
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
    const SINK_USAGE: &str = "set FOAFNAUT_AUDIO_SINK=null, coreaudio on macOS, or alsa on Linux";
    let sink = match std::env::var("FOAFNAUT_AUDIO_SINK").as_deref() {
        Ok("null") => "null",
        Ok("coreaudio") if cfg!(target_os = "macos") => "coreaudio",
        Ok("alsa") if cfg!(target_os = "linux") => "alsa",
        _ => return Err(SINK_USAGE.into()),
    };
    let engine = Engine::open(library)?;
    let mut page = engine.session()?;
    let start = start_fixture(&mut page, AUDIO_PAGE, SIZE)?;
    let mut wake = Wake::new(&start)?;
    if wake.presentation.next_wake.is_some() {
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
    // The installed faces of the device; the engine chooses among them
    // (https://github.com/danbri/factoidal/issues/1233).
    let system = bubblepop_native_core::system_fonts::installed();
    if let Some(system) = system {
        system.add_to(&mut request);
    }
    let mut answer = document.request(page, &request, viewport.size)?;
    let fonts: Vec<FontRequest> = serde_json::from_value(answer["fonts"].take())?;
    let system_fonts: Vec<bubblepop_native_core::fonts::SystemFontRequest> =
        match answer["systemFonts"].take() {
            Value::Null => Vec::new(),
            items => serde_json::from_value(items)?,
        };
    let count = fonts.len();
    // A system face that does not load is reported and the page draws on with the rest.
    let load_system_at = |page: &mut Session<'_>, position: usize| {
        let Some(system) = system else { return };
        for face in system_fonts.iter().filter(|face| face.after.min(count) == position) {
            if let Err(error) = page.load_system_font(system, face) {
                eprintln!("{}", json!({"systemFonts":"loadFailed","id":face.id,
                    "family":face.family,"error":error.to_string()}));
            }
        }
    };
    for (position, font) in fonts.into_iter().enumerate() {
        load_system_at(page, position);
        page.load_font(font)?;
    }
    load_system_at(page, count);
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
    scroll_command: Option<u64>,
    splash: Option<(u64, bool)>,
    follow_animation: bool,
    animation_time: Option<u64>,
    animation_clicks: Option<&'a [Value]>,
    presented_animation: Option<&'a bubblepop_native_core::presentation::AnimationFrame>,
    /// The text caret of the page's focused text control is in its shown phase (issue 1578;
    /// request field `caret`, `WebDocument.caretMark`).
    caret: bool,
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
    let link_frame = details.link_frame;
    let request = frame_request(
        page,
        document,
        commands,
        viewport,
        shell,
        wheel_motion,
        details,
    )?;
    let answer = document.request(page, &request, viewport.size)?;
    if answer["data"].as_array().is_none_or(Vec::is_empty) {
        return Err("native engine returned no scene data".into());
    }
    check_frame_links(&answer, link_frame)?;
    Ok(answer)
}

#[cfg(test)]
fn binary_frame_with_shell(
    page: &mut Session<'_>,
    document: &Document,
    commands: &Value,
    viewport: Viewport,
    shell: Option<Value>,
    wheel_motion: Option<i32>,
    details: FrameDetails<'_>,
) -> Result<(Value, Scene), Box<dyn Error>> {
    let link_frame = details.link_frame;
    let request = browser_frame_request(
        page,
        document,
        commands,
        viewport,
        shell,
        wheel_motion,
        details,
    )?;
    let (answer, scene) = document.frame(page, &request, viewport.size)?;
    if scene.data.is_empty() {
        return Err("native engine returned no scene data".into());
    }
    check_frame_links(&answer, link_frame)?;
    Ok((answer, scene))
}

fn browser_frame_request(
    page: &mut Session<'_>,
    document: &Document,
    commands: &Value,
    viewport: Viewport,
    shell: Option<Value>,
    wheel_motion: Option<i32>,
    details: FrameDetails<'_>,
) -> Result<Value, Box<dyn Error>> {
    let mut request = frame_request(
        page,
        document,
        commands,
        viewport,
        shell,
        wheel_motion,
        details,
    )?;
    request["layoutSections"] = json!(true);
    Ok(request)
}

fn check_frame_links(answer: &Value, requested: Option<u64>) -> Result<(), Box<dyn Error>> {
    if requested.is_some()
        && answer["nativeLinkFrame"]
            .as_u64()
            .is_none_or(|frame| frame == 0)
    {
        return Err("native engine returned no link frame token".into());
    }
    Ok(())
}

/// Build one complete request, then draw its engine-chosen payload. A refused
/// composite gets one plain retry with the same sampled clock, shell and wheel;
/// only that final attempt's answer can update browser state.
#[allow(clippy::too_many_arguments)]
fn present_browser_frame(
    engine: &Engine,
    gpu: &mut Gpu<'_>,
    page: &mut Session<'_>,
    document: &Document,
    commands: &Value,
    viewport: Viewport,
    shell: Option<Value>,
    wheel_motion: Option<i32>,
    details: FrameDetails<'_>,
    generation: u64,
) -> Result<(FrameResult, Instant), Box<dyn Error>> {
    gpu.bind_frame_owner(FrameOwner::new(page.identity(), generation));
    // The page GPU commands of the turns since the last frame, before the frame that draws them.
    for (page_session, commands) in page.take_page_gpu() {
        let reads = gpu.replay_page_gpu(&page.identity(), page_session, &commands);
        if !reads.is_empty() {
            // readbacks to Lean (`gpuRead`) are not wired in this host yet
            eprintln!("{}", json!({"pageGpuReadsDropped": reads.len(), "page": page_session}));
        }
    }
    let facts = gpu.layer_request(true, None);
    page.set_layer_request(facts.clone());
    let link_frame = details.link_frame;
    let original = browser_frame_request(
        page,
        document,
        commands,
        viewport,
        shell,
        wheel_motion,
        details,
    )?;
    let refused = gpu.take_composite_refused();
    let result =
        with_browser_frame_retry(original, &facts, refused.as_deref(), |request, plain| {
            draw_browser_request(
                engine,
                gpu,
                page,
                document,
                request,
                viewport.size,
                link_frame,
                plain,
            )
        });
    page.set_layer_request(gpu.layer_request(true, None));
    result
}

/// The actual production retry boundary, also exercised with real engine
/// packets and an injected refusal without claiming a GPU presentation.
fn with_browser_frame_retry<T>(
    mut original: Value,
    facts: &LayerRequest,
    refused: Option<&[u32]>,
    mut draw: impl FnMut(&Value, bool) -> Result<T, Box<dyn Error>>,
) -> Result<T, Box<dyn Error>> {
    let mut request = original.clone();
    facts.augment(&mut request, RequestKind::Render, refused)?;
    match draw(&request, false) {
        Err(error) if error.downcast_ref::<FrameRefusal>().is_some() => {
            facts.augment(&mut original, RequestKind::Plain, None)?;
            eprintln!("Foafnaut composite frame refused, retrying plain: {error}");
            draw(&original, true)
        }
        result => result,
    }
}

#[allow(clippy::too_many_arguments)]
fn draw_browser_request(
    engine: &Engine,
    gpu: &mut Gpu<'_>,
    page: &mut Session<'_>,
    document: &Document,
    request: &Value,
    size: [u32; 2],
    link_frame: Option<u64>,
    plain: bool,
) -> Result<(FrameResult, Instant), Box<dyn Error>> {
    let frame = match document.render_frame(page, request, size) {
        Ok(frame) => frame,
        Err(error) => {
            if error.downcast_ref::<FrameRefusal>().is_some() {
                gpu.refuse_composite_decode();
            }
            return Err(error);
        }
    };
    if plain && matches!(&frame.payload, Payload::Composite(_)) {
        return Err("plain retry returned a composite frame".into());
    }
    check_frame_links(&frame.header, link_frame)?;
    let prepared = Instant::now();
    Ok((gpu.present_frame(engine, frame)?, prepared))
}

fn frame_request(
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
    if let Some(animation) = details.presented_animation {
        animation.fields(&mut request);
    }
    if details.follow_animation {
        request["nativeAnimation"] = json!(true);
        if let Some(ms) = details.animation_time {
            request["animationTime"] = json!(ms);
        }
        if let Some(clicks) = details.animation_clicks.filter(|clicks| !clicks.is_empty()) {
            request["animationClicks"] = json!(clicks);
        }
    }
    if let Some((ms, reduced)) = details.splash {
        request["splash"] = json!({"ms": ms, "reduce": reduced});
    }
    if details.diagnostics {
        request["diagnostics"] = json!(true);
    }
    viewport.apply_scale(&mut request);
    if let Some(shell) = shell {
        request["shell"] = shell;
        request["nativeScroll"] = json!(true);
        if let Some(command) = details.scroll_command {
            request["nativeScrollCommand"] = json!(command);
        }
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
    if details.caret {
        request["caret"] = json!(true);
    }
    if let Some(frame) = details.link_frame {
        request["nativeLinkFrame"] = json!(frame);
    }
    Ok(request)
}

fn presented_node_at(
    page: &mut Session<'_>,
    document: &Document,
    commands: &Value,
    viewport: Viewport,
    shell: Option<Value>,
    point: [i32; 2],
    animation: &bubblepop_native_core::presentation::AnimationFrame,
) -> Result<Value, Box<dyn Error>> {
    let mut request = json!({"op":"nodeAt", "url":document.url, "commands":commands,
        "x":point[0].max(0), "y":point[1].max(0)});
    animation.fields(&mut request);
    viewport.apply_scale(&mut request);
    if let Some(shell) = shell {
        request["shell"] = shell;
    }
    document.request(page, &request, viewport.size)
}

#[derive(Default)]
struct AccessibilityView {
    session: Option<bubblepop_native_core::SessionId>,
    chrome: Option<Value>,
    serial: u64,
}

impl AccessibilityView {
    fn request(
        &mut self,
        page: &mut Session<'_>,
        document: &Document,
        commands: &Value,
        viewport: Viewport,
        shell: Option<Value>,
    ) -> Result<Value, Box<dyn Error>> {
        let identity = page.identity();
        let mut chrome = shell.clone();
        if let Some(chrome) = chrome.as_mut().and_then(Value::as_object_mut) {
            chrome.remove("scroll");
        }
        let same_session = self.session.as_ref() == Some(&identity);
        let since = if same_session && chrome == self.chrome {
            self.serial
        } else {
            0
        };
        let mut request = json!({"op":"accessibilityTree","url":document.url,
            "commands":commands,"shell":shell,"mac":true,"since":since});
        viewport.apply_scale(&mut request);
        let mut answer = document.request(page, &request, viewport.size)?;
        self.serial = answer["serial"]
            .as_u64()
            .ok_or("missing accessibility layout serial")?;
        if !same_session {
            answer["retire"] = json!(true);
        }
        self.session = Some(identity);
        self.chrome = chrome;
        Ok(answer)
    }

    fn show(window: &Window, answer: &Value) -> Result<(), Box<dyn Error>> {
        if answer["unchanged"] == true {
            let top = answer["top"]
                .as_f64()
                .ok_or("missing accessibility chrome height")?;
            let scroll = answer["scroll"]
                .as_f64()
                .ok_or("missing accessibility scroll offset")?;
            window.accessibility_view(top, scroll);
        } else {
            window.accessibility_tree(answer)?;
            if let Some(announcements) = answer["announce"].as_array() {
                for message in announcements {
                    if let Some(text) = message["text"].as_str() {
                        window.accessibility_announce(text, message["live"] == "assertive");
                    }
                }
            }
        }
        Ok(())
    }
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
        text_scale: None,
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
    check_click_default(&engine)?;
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

fn bundled_page(session: &mut Session<'_>, op: &str) -> Result<Document, Box<dyn Error>> {
    let reply = session.call("", &json!({"op":op}), [1, 1])?;
    let url = reply["url"].as_str().ok_or("missing built-in page URL")?;
    let source = reply["source"]
        .as_str()
        .ok_or("missing built-in page source")?;
    Ok(Document::internal(source.to_owned(), url.to_owned()))
}

/// The new tab page, with the feeds of `profile` when there is one (`WebFeeds`; owner,
/// 2026-12-08: "Maybe rss feeds widget in new tabs page?").
fn new_tab_document(
    session: &mut Session<'_>,
    profile: Option<&ProfileStore>,
) -> Result<Document, Box<dyn Error>> {
    match profile {
        Some(store) => {
            let (url, source) = store.new_tab_page(session)?;
            Ok(Document::internal(source, url))
        }
        None => bundled_page(session, "nativeNewTabPage"),
    }
}

/// The page that a desktop app at a URL `foafnaut://app/NAME` loads: the bundled Foafnaut ident
/// page of the phone apps (`first`), the link "Foafnaut ident" of the new tab page.
fn app_page(url: &str) -> Result<Document, Box<dyn Error>> {
    if url == "foafnaut://app/first" {
        let source = include_str!("../../../../../tools/ios/pages/foafnaut-ident-sound-noconv.html");
        return Ok(Document::internal(source.to_owned(), url.to_owned()));
    }
    Err(format!("the desktop browser bundles no page at {url}").into())
}

fn start_page(session: &mut Session<'_>) -> Result<Document, Box<dyn Error>> {
    bundled_page(session, "nativeStartPage")
}

fn wasm_page(session: &mut Session<'_>, url: &str) -> Result<Document, Box<dyn Error>> {
    use base64::{Engine as _, engine::general_purpose::STANDARD};
    let plan = session.call("", &json!({"op":"nativeWasmPlan","url":url}), [1, 1])?;
    let mut request = json!({"op":"wasmPage","native":true});
    if let Some(module) = plan["module"].as_str() {
        // The engine selects a fixed asset. No part of the URL becomes a file path.
        let bytes: &[u8] = match module {
            "hello-wasm.wasm" => include_bytes!("../../pages/hello-wasm.wasm"),
            "hello-wasi.wasm" => include_bytes!("../../pages/hello-wasi.wasm"),
            _ => return Err("engine selected an unknown bundled WebAssembly asset".into()),
        };
        request["wasmBase64"] = json!(STANDARD.encode(bytes));
        request["url"] = json!(module);
        if let Some(entry) = plan.get("export") {
            request["export"] = entry.clone();
        }
    }
    let reply = session.call("", &request, [1, 1])?;
    let source = reply["source"]
        .as_str()
        .ok_or("missing WebAssembly demo source")?;
    Ok(Document::internal(source.to_owned(), url.to_owned()))
}

async fn load_page<'a>(
    engine: &'a Engine,
    destination: navigation::Destination,
    profile: Option<ProfileStore>,
    edit_context: Option<(String, String)>,
    preferences: Option<settings::Preferences>,
    window: Option<(Viewport, u64)>,
    can_save: bool,
) -> Result<Navigation<LoadedPage<'a>>, Box<dyn Error>> {
    let mut session = engine.session()?;
    let document = match destination.page.as_deref() {
        Some("start") => start_page(&mut session)?,
        // A built-in page that needs no host data (`builtinPage`): `foafnaut://warp`.
        Some(name @ "warp") => {
            let reply = session.call("", &json!({"op":"builtinPage","name":name}), [1, 1])?;
            let url = reply["url"].as_str().ok_or("missing built-in page URL")?;
            let source = reply["source"].as_str().ok_or("missing built-in page source")?;
            Document::internal(source.to_owned(), url.to_owned())
        }
        Some("newtab") => new_tab_document(&mut session, profile.as_ref())?,
        Some("app") => app_page(&destination.url)?,
        Some("wasm") => wasm_page(&mut session, &destination.url)?,
        Some("sparql") => {
            let reply = session.call(
                "",
                &json!({"op":"nativeSparqlPage", "url":destination.url}),
                [1, 1],
            )?;
            let source = reply["source"]
                .as_str()
                .ok_or("missing SPARQL planner source")?;
            Document::internal(source.to_owned(), destination.url.clone())
        }
        Some("outside") => {
            let reply = session.call(
                "",
                &json!({"op":"desktopOutsidePage", "url":destination.url}),
                [1, 1],
            )?;
            Document::outside_page(
                reply["source"]
                    .as_str()
                    .ok_or("missing external confirmation source")?
                    .to_owned(),
                destination.url.clone(),
            )
        }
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
            let preferences = preferences
                .unwrap_or_else(|| settings::read_window(&mut session, profile.as_ref()).0);
            Document::internal(
                settings::source(&mut session, profile.is_some(), profile.as_ref(), &preferences)?,
                destination.url.clone(),
            )
        }
        Some("search") => {
            let mut request = json!({"op":"searchPage","url":destination.url});
            if let Some(navigation::PreparedPage::Search(tabs)) =
                destination.prepared_page.as_deref()
            {
                request["tabs"] = tabs.clone();
            }
            if let Some(preferences) = preferences {
                request["search"] = json!(preferences.search);
            }
            let reply = match profile {
                Some(store) => store.search(&mut session, request)?,
                None => session.call("", &request, [1, 1])?,
            };
            Document::internal(
                reply["source"]
                    .as_str()
                    .ok_or("missing browser search source")?
                    .to_owned(),
                destination.url.clone(),
            )
        }
        Some("source") => {
            let Some(navigation::PreparedPage::Source(source)) =
                destination.prepared_page.as_deref()
            else {
                return Err("no saved source for this tab".into());
            };
            Document::internal(source.clone(), destination.url.clone())
        }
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
        None if let Some(local_file) = &destination.local_file => {
            if local_file.url() != destination.url {
                return Err("selected path does not match its history URL".into());
            }
            local_file.read(engine, can_save)?
        }
        None if destination.url == document::BLANK_URL => {
            Document::embedded("", document::BLANK_URL)
        }
        None => {
            match Document::navigate(
                engine,
                &mut session,
                network::NavigationRequest {
                    url: &destination.url,
                    initiator: &destination.initiator,
                    post: destination.post.as_deref(),
                },
                true,
                true,
                window,
                can_save,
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

type ScriptWake<'a> = Option<(Value, Wake<'a>)>;

struct PendingPage<'a> {
    serial: u64,
    load: PageLoad<'a>,
    restore_scroll: Option<u64>,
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
    if destination.local_file.is_none() {
        destination.local_file = browser.history_file(&destination);
    }
    if destination.prepared_page.is_none() {
        destination.prepared_page = browser
            .source_history(&destination)
            .map(|source| Box::new(navigation::PreparedPage::Source(source)));
    }
    let serial = browser.begin_navigation(page, committed, &destination.url)?;
    let edit_context = destination
        .profile_edit
        .as_ref()
        .map(|_| (committed.to_owned(), title.to_owned()));
    let profile = destination.page.as_ref().and(profile).cloned();
    let preferences = match destination.page.as_deref() {
        Some("settings" | "search") => Some(settings::Preferences::for_shell(
            browser.theme.clone(),
            browser.search_provider.clone(),
        )),
        _ => None,
    };
    Ok(PendingPage {
        serial,
        restore_scroll: None,
        load: Box::pin(load_page(
            engine,
            destination,
            profile,
            edit_context,
            preferences,
            Some((viewport, serial)),
            cfg!(target_os = "macos") && browser.chrome.is_some(),
        )),
    })
}

// The engine evaluates timelines. The host retains the presentation clock and
// the most recently sampled timestamp for this document.
struct PageAnimation {
    first_presentation: Instant,
    sample: u64,
    running: bool,
    press: Option<(i32, i32, u32)>,
    clicks: Vec<Value>,
}

impl PageAnimation {
    fn now(&self) -> u64 {
        u64::try_from(self.first_presentation.elapsed().as_millis()).unwrap_or(u64::MAX)
    }

    fn sample(&mut self) -> u64 {
        if self.running {
            self.sample = self.now();
        }
        self.sample
    }

    fn pointer(
        &mut self,
        page: &mut Session<'_>,
        event: &window::Event,
        width: u32,
        browser: Option<&navigation::Browser>,
    ) -> Result<bool, Box<dyn Error>> {
        if event.kind == 14 {
            self.press = None;
        }
        if (event.flags >> 16) & 3 != 0 {
            return Ok(false);
        }
        let count = (event.flags >> 8) & 255;
        if event.kind == 2 {
            self.press = Some((event.a, event.b, count));
            return Ok(false);
        }
        if event.kind != 4 {
            return Ok(false);
        }
        let Some((x, y, pressed_count)) = self.press.take() else {
            return Ok(false);
        };
        let mut request = json!({"op":"pointerUp", "selection":[x,y,event.a,event.b],
            "clicks":count.max(pressed_count), "animationTime":self.now(), "width":width});
        if let Some(shell) = browser.and_then(navigation::Browser::displayed_shell) {
            request["shell"] = shell;
        }
        let mut answer = page.call("", &request, [1, 1])?;
        if answer["animationClick"].is_array() {
            self.clicks.push(answer["animationClick"].take());
            if self.clicks.len() > 16 {
                self.clicks.remove(0);
            }
            self.running = true;
            return Ok(true);
        }
        Ok(false)
    }

    fn presented(animation: &mut Option<Self>, receipt: Option<bool>) {
        if let Some(running) = receipt {
            let clock = animation.get_or_insert_with(|| Self {
                first_presentation: Instant::now(),
                sample: 0,
                running,
                press: None,
                clicks: Vec::new(),
            });
            clock.running = running;
        } else {
            *animation = None;
        }
    }
}

struct Tab<'a> {
    animation: Option<PageAnimation>,
    shown_animation: bubblepop_native_core::presentation::AnimationFrame,
    late_images: Option<document::LateImages<'a>>,
    generation: u64,
    page: Session<'a>,
    browser: Option<navigation::Browser>,
    document: Document,
    title: String,
    icon: Option<favicon::Favicon<'a>>,
    scripting: ScriptWake<'a>,
    keys_held: bool,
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

/// The page's script session started again for the document's current source: Settings
/// rebuilt after a change (`settings::apply`), or a frame that Lean refused. The old session's
/// `commands` name nodes of the old source; replaying them on the new one is refused (issue 1578,
/// "script command: target must be an input or a textarea").
fn settings_changed(before: &str, after: &str) -> bool {
    before != after
}

fn restart_scripts<'a>(
    page: &mut Session<'_>,
    document: &Document,
    browser: Option<&navigation::Browser>,
    viewport: Viewport,
) -> Result<(ScriptWake<'a>, Value), Box<dyn Error>> {
    let size = browser.map_or(Ok(viewport.size), |browser| browser.page_size(page, viewport.size))?;
    let turn = start_document_runtime_session(page, document, Viewport { size, ..viewport })?;
    page_scripting(turn, &document.url, document.remote)
}

fn page_scripting<'a>(
    initial: Option<Value>,
    url: &str,
    network: bool,
) -> Result<(ScriptWake<'a>, Value), Box<dyn Error>> {
    if let Some(turn) = &initial {
        report_page_errors(url, turn);
    }
    let wake = initial
        .as_ref()
        .map(|turn| {
            let wake = Wake::for_document(turn, network)?;
            let wake = if network { wake.load_frames(turn, url)? } else { wake };
            Ok::<_, Box<dyn Error>>((turn["session"].clone(), wake))
        })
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
        mut document: Document,
        known_scripts: Option<u64>,
        chrome: bool,
        viewport: Viewport,
    ) -> Result<Self, Box<dyn Error>> {
        let mut browser = (chrome || document.remote)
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
                icon_url: None,
            },
            None => document.describe(&mut page, viewport.size)?,
        };
        let page_size = browser.as_ref().map_or(Ok(viewport.size), |browser| {
            browser.page_size(&mut page, viewport.size)
        })?;
        let initial = start_document(
            &mut page,
            &mut document,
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
        if let Some(browser) = &mut browser {
            browser.script_marker = document.script_marker().to_owned();
        }
        let mut console = console::Console::default();
        if chrome {
            console.record(
                engine,
                &mut page,
                console::Context {
                    url: &document.url,
                    title: &details.tab_title,
                },
                &document.startup_diagnostics(),
            )?;
        }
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
        let (scripting, commands) = page_scripting(initial, &document.url, document.remote)?;
        let icon = favicon::Favicon::selected(details.icon_url, chrome && document.remote);
        Ok(Self {
            animation: None,
            shown_animation: Default::default(),
            late_images: None,
            generation: 0,
            page,
            browser,
            document,
            title: details.tab_title,
            icon,
            scripting,
            keys_held: false,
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
            if viewport.backing_scale != self.viewport.backing_scale
                || viewport.text_scale != self.viewport.text_scale
            {
                viewport.apply_script_layout(&self.document, &mut request);
            }
            let resize = self.page.call("", &request, page_size)?;
            let resize =
                finish_document_turn(&mut self.page, resize, page_size, self.document.remote)?;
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
        } else {
            // A media query can introduce the first CSS animation after a real
            // viewport change. Lean decides again using the loaded resources.
            let page_size = self.browser.as_ref().map_or(Ok(viewport.size), |browser| {
                browser.page_size(&mut self.page, viewport.size)
            })?;
            if let Some(turn) = start_document_runtime_session(
                &mut self.page,
                &self.document,
                Viewport {
                    size: page_size,
                    ..viewport
                },
            )? {
                title_changed = update_script_title(&mut self.title, &turn);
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
                        &turn,
                    )?;
                }
                (self.scripting, self.commands) =
                    page_scripting(Some(turn), &self.document.url, self.document.remote)?;
            }
        }
        self.viewport = viewport;
        Ok(title_changed)
    }

    /// An image may complete after a lazy input session has retained its layout.
    /// Install the current owning document's resources before its next input read.
    /// This is a resource update, so it does not dispatch a window resize event.
    fn refresh_document_layout(&mut self, engine: &'a Engine) -> Result<bool, Box<dyn Error>> {
        let Some((session, wake)) = &mut self.scripting else {
            return Ok(false);
        };
        let page_size = self
            .browser
            .as_ref()
            .map_or(Ok(self.viewport.size), |browser| {
                browser.page_size(&mut self.page, self.viewport.size)
            })?;
        let viewport = Viewport {
            size: page_size,
            ..self.viewport
        };
        // Supply no extra host elapsed time for this resource update. Due work
        // may still run; observe its returned clock below. Regular presentation
        // continues to map elapsed time from the monotonic host clock.
        let mut request = wake.presentation.request(session, wake.presentation.clock);
        viewport.apply_script_layout(&self.document, &mut request);
        let turn = self.page.call("", &request, page_size)?;
        let turn = finish_document_turn(&mut self.page, turn, page_size, self.document.remote)?;
        wake.observe(&turn)?;
        wake.presentation.presented();
        let title_changed = update_script_title(&mut self.title, &turn);
        report_page_errors(&self.document.url, &turn);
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
                &turn,
            )?;
        }
        if let Some(updated) = turn.get("commands") {
            self.commands = updated.clone();
        }
        Ok(title_changed)
    }

    fn release_keys(&mut self, engine: &'a Engine) -> Result<(), Box<dyn Error>> {
        if self.keys_held
            && let Some((session, wake)) = &mut self.scripting
        {
            let event = window::Event {
                kind: 14,
                ..window::Event::default()
            };
            let turn = script_window_key(
                &mut self.page,
                session,
                &event,
                self.viewport.size,
                self.document.remote,
            )?;
            self.keys_held = turn["nativeKeysHeld"].as_bool().unwrap_or(false);
            wake.observe(&turn)?;
            report_page_errors(&self.document.url, &turn);
            update_script_title(&mut self.title, &turn);
            if let Some(updated) = turn.get("commands") {
                self.commands = updated.clone();
            }
            self.console.record(
                engine,
                &mut self.page,
                console::Context {
                    url: &self.document.url,
                    title: &self.title,
                },
                &turn,
            )?;
        }
        Ok(())
    }

    fn switch_away(&mut self) {
        if let Some(clock) = self.animation.as_mut() {
            clock.press = None;
        }
        if let Some(browser) = &mut self.browser {
            browser.switch_away();
        }
    }
}

struct ClosedTab {
    browser: navigation::Browser,
    title: String,
    scroll: u64,
}

fn apply_tab_intent<'a>(
    engine: &'a Engine,
    tabs: &mut Vec<Tab<'a>>,
    tab: navigation::TabIntent,
    viewport: Viewport,
    profile: Option<&ProfileStore>,
    preferences: &settings::Preferences,
    closed: &mut Vec<ClosedTab>,
) -> Result<Option<usize>, Box<dyn Error>> {
    use navigation::TabChange;
    let next = match tab.change {
        TabChange::CloseWindow => return Ok(None),
        TabChange::Open { active, .. } | TabChange::Reopen { active, .. } => {
            let mut session = engine.session()?;
            let (document, known_scripts) =
                if matches!(tab.change, TabChange::Open { bundled: true, .. }) {
                    (new_tab_document(&mut session, profile)?, None)
                } else {
                    (Document::embedded("", document::BLANK_URL), Some(0))
                };
            let mut open = Tab::new(engine, session, document, known_scripts, true, viewport)?;
            let (browser, destination, scroll) = if let TabChange::Reopen { index, .. } = tab.change
            {
                let archived = closed
                    .get_mut(index)
                    .ok_or("invalid closed tab from the engine")?;
                let destination =
                    navigation::history_destination(archived.browser.command(&mut open.page, 8)?)?;
                (
                    Some(&mut archived.browser),
                    destination,
                    Some(archived.scroll),
                )
            } else {
                (open.browser.as_mut(), tab.destination, None)
            };
            if let Some(browser) = browser {
                if let Some(initial) = tabs.first().and_then(|tab| tab.browser.as_ref()) {
                    browser.home.clone_from(&initial.home);
                }
                browser.theme.clone_from(&preferences.theme);
                browser.search_provider.clone_from(&preferences.search);
                browser.toolbar.clone_from(&preferences.toolbar);
                if let Some(destination) = destination {
                    let mut pending = begin_navigation(
                        engine,
                        &mut open.page,
                        browser,
                        (&open.document.url, &open.title),
                        profile,
                        destination,
                        viewport,
                    )?;
                    pending.restore_scroll = scroll;
                    open.pending = Some(pending);
                }
            }
            if let TabChange::Reopen { index, .. } = tab.change {
                let mut archived = closed.remove(index);
                // History belongs to the archived browser, but its old script
                // session was closed. Until reload commits, describe the fresh
                // blank document that actually owns this new session.
                archived.browser.script_marker = open.document.script_marker().to_owned();
                open.browser = Some(archived.browser);
                open.title = archived.title;
            }
            tabs.push(open);
            active
        }
        TabChange::Select { active } => active,
        TabChange::Close {
            index,
            active,
            retain,
        } => {
            if index >= tabs.len() {
                return Err("invalid tab removal from the engine".into());
            }
            let tab = tabs.remove(index);
            if retain > 0
                && let Some(mut browser) = tab.browser
            {
                if closed.len() >= retain {
                    closed.drain(..=closed.len() - retain);
                }
                let scroll = browser.prepare_archive(&tab.document.url);
                closed.push(ClosedTab {
                    browser,
                    title: tab.title,
                    scroll,
                });
            }
            active
        }
    };
    if next >= tabs.len() {
        return Err("invalid active tab from the engine".into());
    }
    Ok(Some(next))
}

fn search_context<'a>(
    mut destination: navigation::Destination,
    tabs: impl Iterator<Item = (&'a str, &'a str)>,
) -> navigation::Destination {
    if destination.page.as_deref() == Some("search") {
        destination.prepared_page = Some(Box::new(navigation::PreparedPage::Search(Value::Array(
            tabs.map(|(url, title)| json!({"url":url,"title":title}))
                .collect(),
        ))));
    }
    destination
}

fn sync_tab_strip(tabs: &mut [Tab<'_>], active: usize) {
    let strip = Value::Array(
        tabs.iter()
            .map(|tab| {
                let mut item = json!({"title":tab.title});
                if let Some(icon) = tab.icon.as_ref().and_then(favicon::Favicon::prepared) {
                    item["icon"] = icon.clone();
                }
                item
            })
            .collect(),
    );
    if let Some(browser) = &mut tabs[active].browser {
        browser.set_tabs(strip, active);
    }
}

fn wheel_run(
    mut motion: i32,
    mut next: impl FnMut() -> Option<window::Event>,
    trackpad: &mut trackpad::Trackpad,
) -> (i32, Option<window::Event>) {
    while let Some(event) = next() {
        // AppKit interleaves phases with vertical samples. Retain ordering
        // for horizontal decisions and keep batching vertical-only motion.
        if event.kind == 12 && !trackpad.defer_phase(&event) {
            continue;
        }
        if event.kind == 11 && event.a == 0 {
            continue;
        }
        if event.kind == 11
            && motion.signum() == event.a.signum()
            && let Some(sum) = motion.checked_add(event.a)
        {
            trackpad.vertical(event.a);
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

/// The runner of pod syncs of the desktop (issue
/// https://github.com/danbri/factoidal-core/issues/1500): each sync opens the engine library again
/// on its own thread, with a session that only that thread uses, and carries the wires with the
/// network code of page loads (`pod_carrier.rs`, the same carrier as iOS and Android).
fn pod_runner(library: std::path::PathBuf) -> bubblepop_native_core::pod::PodRunner {
    std::sync::Arc::new(move |copy: String, job: String, token: String| {
        (|| -> Result<Value, Box<dyn Error>> {
            let engine = Engine::open(&library)?;
            let mut session = engine.session()?;
            let codec = session.http1()?;
            pod_carrier::carry(&mut session, &codec, pod_carrier::worker()?, &copy, &job, &token)
        })()
        .map_err(|error| error.to_string())
    })
}

/// The runner of the feeds of the new tab page: as `pod_runner`, a session of its own on its own
/// thread, with the carrier of page loads (`pod_carrier::carry_feeds`).
fn feed_runner(library: std::path::PathBuf) -> bubblepop_native_core::feeds::FeedRunner {
    std::sync::Arc::new(move |feeds: Vec<String>| {
        (|| -> Result<Value, Box<dyn Error>> {
            let engine = Engine::open(&library)?;
            let mut session = engine.session()?;
            let codec = session.http1()?;
            pod_carrier::carry_feeds(&mut session, &codec, pod_carrier::worker()?, &feeds)
        })()
        .map_err(|error| error.to_string())
    })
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
    let instance = wgpu::Instance::new(wgpu::InstanceDescriptor::new_without_display_handle());
    let surface = window.surface(&instance)?;
    let mut gpu = Gpu::from_surface(instance, surface)?;
    window.show();
    let mut size = SIZE;
    let mut backing_scale = window.backing_scale();
    let mut pending_input = Vec::new();
    // Both bridges queue the initial physical backing size on window creation.
    while let Some(event) = window.next() {
        if event.kind == 1 && event.a > 0 && event.b > 0 {
            size = [u32::try_from(event.a)?, u32::try_from(event.b)?];
        }
        // Retain every event, including a close or press queued during startup.
        pending_input.push(event);
    }
    #[cfg(target_os = "macos")]
    page.supply_system_locale(|| window.preferred_language());
    let profile = chrome.then(ProfileStore::discover).flatten();
    if let Some(store) = &profile
        && let Err(error) = page.attach_cookie_profile(store)
    {
        eprintln!("Foafnaut is keeping cookies in memory: {error}");
    }
    let (mut preferences, mut saved_zoom) = settings::read_window(&mut page, profile.as_ref());
    let mut text_scale = saved_zoom
        .map(|zoom| zoom.on_screen(&mut page, backing_scale))
        .transpose()?;
    let viewport = Viewport {
        size,
        backing_scale,
        text_scale,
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
    let start = &mut tabs[active];
    if chrome {
        start.console.record(
            engine,
            &mut start.page,
            console::Context {
                url: &start.document.url,
                title: &start.title,
            },
            &preferences.take_diagnostics(),
        )?;
    }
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
    let mut cursor_position = None;
    let mut frame = 0u64;
    let mut queued_releases = Vec::new();
    let mut queued_wheel = None;
    let mut context = Context::from_waker(Waker::noop());
    let mut wheel_motion = None;
    let mut scroll_command = None;
    let mut trackpad = trackpad::Trackpad::default();
    let mut deferred_input = None;
    let mut ready_input = VecDeque::new();
    let mut early_input = bubblepop_native_core::input::FirstFrameInput::default();
    let mut presented_once = false;
    // The last frame was refused by Lean and the page's scripts were started again (issue 1578).
    let mut frame_refused = false;
    let mut find = WindowFind::default();
    // The text caret's blink (issue 1578): Lean decides the phases (`caretBlink`).
    let mut caret = bubblepop_native_core::caret::Caret::default();
    let mut startup_splash = chrome.then(|| (window.reduced_motion(), None::<Instant>));
    let mut closed_tabs = Vec::new();
    let mut accessibility = window
        .accessibility_wanted()
        .then(AccessibilityView::default);
    // The pod sync of bookmarks and history (issue 1500): at most every 500 ms, as on iOS and
    // Android; Lean says when a sync is due.
    let pod_runner = pod_runner(engine.path().to_owned());
    let feed_runner = feed_runner(engine.path().to_owned());
    let mut pod_polled: Option<Instant> = None;
    // The feeds of the new tab page changed while the page held the person's input: draw it
    // again when Lean says the page may be replaced (`replaceCheck`, issue 1524).
    let mut feeds_redraw = false;

    loop {
        let viewport = Viewport {
            size,
            backing_scale,
            text_scale,
        };
        if dirty && let Some(browser) = &mut tabs[active].browser {
            browser.theme.clone_from(&preferences.theme);
            browser.search_provider.clone_from(&preferences.search);
            browser.toolbar.clone_from(&preferences.toolbar);
            browser.text_scale = text_scale;
            browser.closed_tabs = closed_tabs.len();
        }
        if tabs[active].resize(engine, viewport)? {
            window.set_title(&tabs[active].title);
            dirty = true;
        }
        let mut background_network = false;
        // Keep at most one queued transfer on the independent image lane.
        // A selected tab gets priority after the current wire finishes.
        let mut image_in_flight = None;
        let mut image_waiting = None;
        let mut image_batches = 0;
        for (index, tab) in tabs.iter_mut().enumerate() {
            if let Some(images) = &tab.late_images {
                image_batches += 1;
                if images.in_flight() {
                    image_in_flight = Some(index);
                } else {
                    image_waiting.get_or_insert(index);
                }
            }
            if let Some(icon) = &mut tab.icon {
                dirty |= icon.advance(&mut tab.page, backing_scale, &mut context);
                background_network |= icon.loading();
            }
            if index != active
                && let Some((_, wake)) = &mut tab.scripting
            {
                wake.network.progress();
                background_network |= wake.network.in_flight();
            }
        }
        let image_tab = image_in_flight
            .or_else(|| tabs[active].late_images.as_ref().map(|_| active))
            .or(image_waiting);
        if let Some(image_tab) = image_tab {
            let tab = &mut tabs[image_tab];
            if let Some(images) = &mut tab.late_images {
                let (more, changed) = images.advance(
                    &mut tab.page,
                    tab.generation,
                    &mut tab.document,
                    &mut context,
                );
                if !more {
                    tab.late_images = None;
                }
                if changed && tab.refresh_document_layout(engine)? {
                    dirty = true;
                    if image_tab == active {
                        window.set_title(&tab.title);
                    }
                }
                dirty |= image_tab == active && changed;
                background_network |= more || image_batches > 1;
            }
        }
        if chrome && dirty {
            sync_tab_strip(&mut tabs, active);
        }
        let (earlier, rest) = tabs.split_at_mut(active);
        let (current, later) = rest.split_first_mut().ok_or("missing active tab")?;
        let prepare_search = |destination, url: &str, title: &str| {
            fn row<'a>(tab: &'a Tab<'_>) -> (&'a str, &'a str) {
                (tab.document.url.as_ref(), tab.title.as_str())
            }
            search_context(
                destination,
                earlier
                    .iter()
                    .map(row)
                    .chain(std::iter::once((url, title)))
                    .chain(later.iter().map(row)),
            )
        };
        let Tab {
            animation,
            shown_animation,
            late_images,
            generation,
            page,
            browser,
            document,
            title,
            icon,
            scripting,
            keys_held,
            commands,
            pending,
            console,
            ..
        } = current;
        if let Some((session, wake)) = scripting.as_mut()
            && let Some(turn) = wake.presentation(page, session, size)?
        {
            report_page_errors(&document.url, &turn);
            // a turn that drew with WebGPU or WebGL (issue 1311): the next frame replays it
            dirty |= bubblepop_native_core::runtime::turn_page_gpu(&turn).is_some();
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
        if let Some((_, wake)) = scripting.as_mut() {
            dirty |= wake.presentation.take_changed();
        }
        // The caret shows while a text control of the page has the focus and the address bar
        // has not; Lean says when it blinks (issue 1578).
        let text_entry = console.view.is_none()
            && !browser.as_ref().is_some_and(navigation::Browser::address_focused)
            && scripting.as_ref().is_some_and(|(_, wake)| wake.presentation.text_entry);
        dirty |= caret.update(
            page,
            <navigation::DesktopHost as bubblepop_native_core::navigation::Host>::PLATFORM,
            text_entry,
        )?;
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
            let shell = browser
                .as_ref()
                .and_then(navigation::Browser::shell)
                .map(|mut shell| {
                    if trackpad.hint != 0 {
                        shell["swipe"] = json!(trackpad.hint);
                    }
                    shell
                });
            let motion = wheel_motion.take();
            let scroll_command = scroll_command.take();
            let splash = startup_splash.map(|(reduced, started)| {
                let elapsed = started.map_or(0, |at| at.elapsed().as_millis());
                (u64::try_from(elapsed).unwrap_or(u64::MAX), reduced)
            });
            let mut sampled_animation = scripting
                .as_ref()
                .map_or_else(Default::default, |(_, wake)| {
                    wake.presentation.frame(wake.presentation.now())
                });
            sampled_animation.animation_time = animation.as_mut().map(PageAnimation::sample);
            sampled_animation.animation_clicks = animation
                .as_ref()
                .map_or_else(Vec::new, |clock| clock.clicks.clone());
            let (
                FrameResult {
                    header: frame_answer,
                    outcome,
                },
                prepared,
            ) = if let Some(view) = &mut console.view {
                let shell = shell.map(|mut shell| {
                    shell["scroll"] = json!(view.scroll);
                    shell
                });
                present_browser_frame(
                    engine,
                    &mut gpu,
                    &mut view.page,
                    &view.document,
                    &json!([]),
                    viewport,
                    shell,
                    motion,
                    FrameDetails {
                        scroll_command,
                        splash,
                        ..FrameDetails::default()
                    },
                    0,
                )?
            } else {
                let presented = present_browser_frame(
                    engine,
                    &mut gpu,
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
                        scroll_command,
                        splash,
                        follow_animation: true,
                        animation_time: None,
                        animation_clicks: None,
                        presented_animation: Some(&sampled_animation),
                        caret: caret.shown,
                    },
                    *generation,
                );
                match presented {
                    Ok(answer) => {
                        frame_refused = false;
                        answer
                    }
                    // A frame that Lean refuses (a script command for a node that the page no
                    // longer has) is a page diagnostic, not an exit of the browser (issue
                    // 1578): the page's scripts start again once; a second refusal in a row is
                    // an error.
                    Err(error)
                        if !frame_refused && error.to_string().starts_with("Lean refused GPU frame") =>
                    {
                        frame_refused = true;
                        eprintln!(
                            "{}",
                            json!({"type":"foafnaut-native-page-errors","url":document.url,
                                "errors":[error.to_string()],"action":"scripts restarted"})
                        );
                        (*scripting, *commands) =
                            restart_scripts(page, document, browser.as_ref(), viewport)?;
                        continue;
                    }
                    Err(error) => return Err(error),
                }
            };
            let scroll = frame_answer["scrollPosition"].as_u64();
            if (motion.is_some() || scroll_command.is_some()) && scroll.is_none() {
                return Err("the native scroll frame has no scroll position".into());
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
            let animation_receipt = frame_answer["nativeAnimation"].as_bool();
            let splash_drawn = splash.is_some() && frame_answer["nativeSplash"] == true;
            let prepared_at = frame_start
                .filter(|_| queued_wheel.is_some())
                .map(|_| prepared);
            let presented = outcome.satisfied();
            let submitted = outcome.submitted();
            presented_once |= submitted;
            if presented && console.view.is_none() {
                *shown_animation = sampled_animation;
                PageAnimation::presented(animation, animation_receipt);
            }
            if presented && let Some((_, started)) = startup_splash.as_mut() {
                if splash_drawn {
                    started.get_or_insert_with(Instant::now);
                } else {
                    startup_splash = None;
                }
            }
            if presented && let Some(browser) = browser.as_mut() {
                browser.shown(link_frame, size);
                if let Some(point) = cursor_position {
                    window.set_cursor(browser.pointer_at(page, point)?);
                }
                if console.view.is_none()
                    && let Some(icon) = icon
                {
                    icon.shown(engine, &document.url);
                    background_network |= icon.loading();
                }
            }
            if presented && console.view.is_none() && late_images.is_none() {
                *late_images = document.presented_images(page, *generation);
                background_network |= late_images.is_some();
            }
            if presented && let Some(accessibility_view) = &mut accessibility {
                let shell = browser
                    .as_ref()
                    .and_then(navigation::Browser::displayed_shell);
                let answer = if let Some(view) = &mut console.view {
                    let shell = shell.map(|mut shell| {
                        shell["scroll"] = json!(view.scroll);
                        shell
                    });
                    accessibility_view.request(
                        &mut view.page,
                        &view.document,
                        &json!([]),
                        viewport,
                        shell,
                    )
                } else {
                    accessibility_view.request(page, document, commands, viewport, shell)
                };
                if let Err(error) =
                    answer.and_then(|answer| AccessibilityView::show(&window, &answer))
                {
                    eprintln!("Foafnaut accessibility: {error}");
                    let _ = window.accessibility_tree(&json!({"nodes":[],"retire":true}));
                    accessibility = None;
                }
            }
            if submitted && let Some(frame_start) = frame_start {
                let total_ms = frame_start.elapsed().as_secs_f64() * 1000.0;
                let presented_at = window.event_time().ok_or("missing window event clock")?;
                frame += 1;
                println!(
                    "{}",
                    json!({
                        "type":"foafnaut-native-frame","frame":frame,
                        "width":size[0],"height":size[1],"totalMs":total_ms,"presented":true,
                        "url":document.url,"images":document.image_count()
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
            if presented && !submitted {
                // The exact image already satisfies this input. Do not attach
                // these timestamps to an unrelated later physical submission.
                queued_wheel = None;
                queued_releases.clear();
            }
            dirty = !presented;
            retry_present = !presented;
        }
        if let Some(store) = &profile
            && pod_polled.is_none_or(|at| at.elapsed() >= Duration::from_millis(500))
        {
            pod_polled = Some(Instant::now());
            let now_ms = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map_or(0, |time| u64::try_from(time.as_millis()).unwrap_or(u64::MAX));
            if let Err(error) = store.pod_tick(page, now_ms, &pod_runner) {
                eprintln!("{}", json!({"foafnautPod":{"error":error.to_string()}}));
            }
            // The feeds of the new tab page: when a fetch ended and the tab shows that page, it
            // gets the new items (no script runs on it; a redraw shows them).
            match store.feed_tick(page, now_ms, &feed_runner) {
                Ok(true) => feeds_redraw = true,
                Ok(false) => {}
                Err(error) => eprintln!("{}", json!({"foafnautFeeds":{"error":error.to_string()}})),
            }
            if document.url != "foafnaut://newtab" {
                feeds_redraw = false;
            }
            // A page that holds the person's input (a focused field, a typed value) is not
            // replaced: the redraw waits until Lean says it may (`WebScripts.replaceAnswer`).
            let replace = match scripting.as_ref() {
                Some((session, _)) if feeds_redraw => page
                    .call(
                        "",
                        &json!({"op":"scriptSession","action":"replaceCheck","session":session}),
                        [1, 1],
                    )
                    .map_or(false, |answer| answer["replace"] == true),
                _ => true,
            };
            if feeds_redraw && replace {
                feeds_redraw = false;
                match store.new_tab_page(page) {
                    Ok((_, source)) => {
                        document.html = source.into();
                        // The old session's commands name nodes of the old page (issue 1578).
                        (*scripting, *commands) =
                            restart_scripts(page, document, browser.as_ref(), viewport)?;
                        dirty = true;
                    }
                    Err(error) => eprintln!("{}", json!({"foafnautFeeds":{"error":error.to_string()}})),
                }
            }
        }
        let wait = scripting
            .as_ref()
            .map_or(Duration::from_millis(250), |(_, wake)| wake.wait());
        let wait = if retry_present {
            wait.clamp(Duration::from_millis(16), Duration::from_millis(50))
        } else {
            wait
        };
        let wait = caret.wait(wait);
        let animation_due = console.view.is_none()
            && animation.as_ref().is_some_and(|clock| clock.running)
            && window.can_present();
        let wait = if pending.is_some() || startup_splash.is_some() || animation_due {
            wait.min(Duration::from_millis(16))
        } else {
            wait
        };
        let wait = if background_network {
            wait.min(Duration::from_millis(10))
        } else {
            wait
        };
        if deferred_input.is_none()
            && ready_input.is_empty()
            && pending_input.is_empty()
            && !(presented_once && early_input.waiting())
        {
            window.wait_and_pump(wait);
        }
        dirty |= startup_splash.is_some() || animation_due;
        // Exhaust already admitted input before draining another native batch.
        // Once presentation succeeds, drain held input immediately, even if the
        // OS supplies nothing new. Lean alone decides admission and refusal.
        if deferred_input.is_none() && ready_input.is_empty() {
            if pending_input.is_empty() && !(presented_once && early_input.waiting()) {
                pending_input.extend(std::iter::from_fn(|| window.next()));
            }
            let admitted = early_input.admit(
                presented_once,
                std::mem::take(&mut pending_input),
                |request| page.call("", request, [1, 1]),
            )?;
            ready_input = admitted.ready;
            if !admitted.diagnostics.is_empty() {
                if chrome {
                    dirty |= console.record(
                        engine,
                        page,
                        console::Context {
                            url: &document.url,
                            title,
                        },
                        &json!({"diagnostics":admitted.diagnostics}),
                    )?;
                } else {
                    for diagnostic in admitted.diagnostics {
                        if let Some(message) = diagnostic["message"].as_str() {
                            eprintln!("Foafnaut input: {message}");
                        }
                    }
                }
            }
        }
        let mut tab_intent = None;
        let mut submission = None;
        let mut allowed_link = None;
        while tab_intent.is_none()
            && let Some(mut event) = deferred_input.take().or_else(|| ready_input.pop_front())
        {
            if event.kind == 15 {
                if accessibility.is_none() && window.accessibility_available() {
                    accessibility = Some(AccessibilityView::default());
                    dirty = true;
                    break;
                }
                continue;
            }
            // The caret: hidden while the window is not the key window; shown again, with its
            // blink from the start, at each press or key (issue 1578).
            if event.kind == 14 {
                caret.set_window_key(false);
            } else if matches!(event.kind, 2 | 5 | 9 | 16) {
                caret.set_window_key(true);
                caret.restart();
            }
            let window_lost_focus = event.kind == 14 && *keys_held;
            if event.kind == 14 {
                cursor_position = None;
                window.set_cursor(0);
            }
            if event.kind == 3
                && let Some(browser) = browser.as_ref()
            {
                let point = [event.a, event.b];
                if cursor_position != Some(point) {
                    window.set_cursor(browser.pointer_at(page, point)?);
                    cursor_position = Some(point);
                }
            }
            if event.kind == 6 {
                return Ok(());
            }
            // The platform may expose the window after its first presentation.
            if event.kind == 8 && event.a != 0 {
                gpu.invalidate_surface();
                dirty = true;
                continue;
            }
            if event.kind == 1 && event.a > 0 && event.b > 0 {
                let next = [u32::try_from(event.a)?, u32::try_from(event.b)?];
                let next_scale = window.backing_scale();
                if next != size || next_scale != backing_scale {
                    gpu.invalidate_surface();
                    size = next;
                    if backing_scale != next_scale {
                        trackpad = trackpad::Trackpad::default();
                        text_scale = saved_zoom
                            .map(|zoom| zoom.on_screen(page, next_scale))
                            .transpose()?;
                    }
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
                    trackpad.vertical(event.a);
                    let (motion, boundary) =
                        wheel_run(event.a, || ready_input.pop_front(), &mut trackpad);
                    wheel_motion = Some(motion);
                    deferred_input = boundary;
                    dirty = true;
                    // Draw the new link positions before processing the deferred event.
                    break;
                }
                continue;
            }
            if event.kind == 12 {
                if chrome && let Some(browser) = browser.as_mut() {
                    let hint = trackpad.hint;
                    if let Some(destination) =
                        trackpad.route(page, browser, &event, backing_scale)?
                    {
                        *pending = Some(begin_navigation(
                            engine,
                            page,
                            browser,
                            (&document.url, title),
                            profile.as_ref(),
                            prepare_search(destination, &document.url, title),
                            viewport,
                        )?);
                        dirty = true;
                    }
                    if hint != trackpad.hint {
                        dirty = true;
                    }
                    if dirty {
                        break;
                    }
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
                && let Some(browser) = browser.as_mut()
            {
                browser.page_text_entry = scripting
                    .as_ref()
                    .is_some_and(|(_, wake)| wake.presentation.text_entry);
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
                            Some(context_menu::Action::PageTextEdit { text: edit }) => {
                                // Select All or Paste for the page's focused text control
                                // (issue 1578; the same rows as the phones' menu).
                                if let Some((session, wake)) = scripting.as_mut() {
                                    let text = if edit == "paste" {
                                        navigation::Clipboard::read(&window)
                                    } else {
                                        String::new()
                                    };
                                    let turn = page_text_edit_turn(
                                        page, session, &edit, text, size, document.remote,
                                    )?;
                                    wake.observe(&turn)?;
                                    report_page_errors(&document.url, &turn);
                                    if let Some(updated) = turn.get("commands") {
                                        *commands = updated.clone();
                                    }
                                    dirty = true;
                                }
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
            let mut click_action = None;
            let mut key_scroll = None;
            if let Some(browser) = browser.as_mut() {
                browser.page_text_entry = scripting
                    .as_ref()
                    .is_some_and(|(_, wake)| wake.presentation.text_entry);
                if let Some(outcome) = browser.address_input(
                    page,
                    &document.url,
                    &document.base_url,
                    &event,
                    &window,
                )? {
                    dirty |= outcome.redraw;
                    if let Some(next) = outcome.text_scale {
                        if text_scale.unwrap_or(u64::from(backing_scale) * 100) != next {
                            text_scale = Some(next);
                            let zoom = settings::TextZoom {
                                percent: next,
                                unit: u64::from(backing_scale) * 100,
                            };
                            saved_zoom = Some(zoom);
                            zoom.save(page, profile.as_ref());
                            dirty = true;
                            break;
                        }
                        continue;
                    }
                    if let Some(command) = outcome.scroll_command {
                        if find.focused() {
                            continue;
                        }
                        if scripting.is_none() || console.view.is_some() {
                            scroll_command = Some(command);
                            dirty = true;
                            break;
                        }
                        key_scroll = Some(command);
                    }
                    if outcome.save_page {
                        if !measure
                            && let Err(error) = save_page::save(page, document, |name| {
                                window.choose_save_file(name)
                            })
                        {
                            eprintln!("Foafnaut could not save the page: {error}");
                        }
                        continue;
                    }
                    if outcome.open_file {
                        if let Some(path) = window.choose_file() {
                            match LocalFile::select(&path)
                                .and_then(|file| browser.selected_file(page, &document.url, file))
                            {
                                Ok(destination) => {
                                    *pending = Some(begin_navigation(
                                        engine,
                                        page,
                                        browser,
                                        (&document.url, title),
                                        profile.as_ref(),
                                        prepare_search(destination, &document.url, title),
                                        viewport,
                                    )?);
                                    dirty = true;
                                    break;
                                }
                                Err(error) => {
                                    eprintln!("Foafnaut could not open the selected file: {error}")
                                }
                            }
                        }
                        continue;
                    }
                    if outcome.view_source {
                        tab_intent = source_intent(page, browser, document);
                        continue;
                    }
                    if let Some(backward) = outcome.focus_page {
                        // Tab left the address bar: the page focuses its first or last
                        // focusable area (issue 1578; `PageEvents.sequentialFocusFrom`).
                        if let Some((session, wake)) = scripting.as_mut() {
                            let turn = page.call(
                                "",
                                &json!({"op":"scriptSession","action":"sequentialFocus",
                                    "session":session,"backward":backward}),
                                size,
                            )?;
                            let turn = finish_document_turn(page, turn, size, document.remote)?;
                            wake.observe(&turn)?;
                            report_page_errors(&document.url, &turn);
                            if let Some(updated) = turn.get("commands") {
                                *commands = updated.clone();
                            }
                        }
                        dirty = true;
                        break;
                    }
                    if let Some(edit) = outcome.page_text_edit {
                        if let Some((session, wake)) = scripting.as_mut() {
                            let text = if edit == "paste" {
                                navigation::Clipboard::read(&window)
                            } else {
                                String::new()
                            };
                            let turn = page_text_edit_turn(
                                page,
                                session,
                                edit,
                                text,
                                size,
                                document.remote,
                            )?;
                            wake.observe(&turn)?;
                            report_page_errors(&document.url, &turn);
                            if let Some(updated) = turn.get("commands") {
                                *commands = updated.clone();
                            }
                            dirty = true;
                            break;
                        }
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
                        let before_settings = document.html.clone();
                        let diagnostics = settings::apply(
                            page,
                            profile.as_ref(),
                            &mut preferences,
                            &mut document.html,
                            effect,
                        );
                        if settings_changed(&before_settings, &document.html) {
                            (*scripting, *commands) =
                                restart_scripts(page, document, Some(&*browser), viewport)?;
                        }
                        console.record(
                            engine,
                            page,
                            console::Context {
                                url: &document.url,
                                title,
                            },
                            &diagnostics,
                        )?;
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
                            prepare_search(destination, &document.url, title),
                            viewport,
                        )?);
                        dirty = true;
                    }
                    if outcome.consumed && key_scroll.is_none() {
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
                    match browser.input(
                        page,
                        &document.url,
                        &document.base_url,
                        &event,
                        scripting.is_some(),
                        document.outside_confirmation().map(|(url, ready)| {
                            (url, ready && chrome && !measure && pending.is_none())
                        }),
                    )? {
                        Some(navigation::LinkAction::PageClick(click)) => {
                            click_action = Some(click)
                        }
                        Some(navigation::LinkAction::OpenExternal(url)) => {
                            if !document
                                .dispatch_outside(&url, |target| window.open_external(target))
                            {
                                eprintln!("Foafnaut could not open the requested external program");
                            }
                        }
                        Some(navigation::LinkAction::Preference(effect)) if chrome => {
                            let before_settings = document.html.clone();
                            let diagnostics = settings::apply(
                                page,
                                profile.as_ref(),
                                &mut preferences,
                                &mut document.html,
                                effect,
                            );
                            if settings_changed(&before_settings, &document.html) {
                                (*scripting, *commands) =
                                    restart_scripts(page, document, Some(&*browser), viewport)?;
                            }
                            console.record(
                                engine,
                                page,
                                console::Context {
                                    url: &document.url,
                                    title,
                                },
                                &diagnostics,
                            )?;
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
                                prepare_search(link, &document.url, title),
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
            if let Some(clock) = animation.as_mut() {
                dirty |= clock.pointer(page, &event, size[0], browser.as_ref())?;
            }
            if scripting.is_none() && matches!(event.kind, 2 | 5 | 9 | 16) {
                let presented_link = if event.kind == 2 {
                    if let Some(browser) = browser.as_ref() {
                        page.native_link_hit(browser.link_frame(), event.a, event.b)?["href"]
                            .is_string()
                    } else {
                        false
                    }
                } else {
                    false
                };
                let page_size = browser.as_ref().map_or(Ok(viewport.size), |browser| {
                    browser.page_size(page, viewport.size)
                })?;
                if let Some(turn) = start_default_input_session(
                    page,
                    document,
                    &event,
                    presented_link,
                    Viewport {
                        size: page_size,
                        ..viewport
                    },
                )? {
                    if update_script_title(title, &turn) {
                        window.set_title(title);
                    }
                    if chrome {
                        console.record(
                            engine,
                            page,
                            console::Context {
                                url: &document.url,
                                title,
                            },
                            &turn,
                        )?;
                    }
                    (*scripting, *commands) =
                        page_scripting(Some(turn), &document.url, document.remote)?;
                    dirty = true;
                }
                // Continue with this same event: the first press or Tab must
                // reach the new session before later queued input is read.
            }
            let Some((session, wake)) = scripting.as_mut() else {
                continue;
            };
            // Send the raw bridge events. Lean associates committed text and
            // releases with the original physical key in this script session.
            if window_lost_focus || matches!(event.kind, 5 | 9 | 16 | 17 | 18) {
                let mut turn = script_window_key(page, session, &event, size, document.remote)?;
                if let Some(held) = turn["nativeKeysHeld"].as_bool() {
                    *keys_held = held;
                }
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
                // A Tab that the page left to the host went past its last (or first)
                // focusable area: the address bar takes the focus (issue 1578).
                if turn["keyDefault"] == true
                    && navigation::field_key(&event).is_some_and(|(key, _)| key == 48)
                    && let Some(browser) = browser.as_mut()
                    && browser.focus_address(page, &document.url)?
                {
                    dirty = true;
                    break;
                }
                if let Some(command) = key_scroll
                    && turn["keyDefault"] != false
                {
                    scroll_command = Some(command);
                    dirty = true;
                    break;
                }
                if event.kind != 14 {
                    continue;
                }
            }
            if key_scroll.is_some() {
                scroll_command = key_scroll;
                dirty = true;
                break;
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
                presented_node_at(
                    page,
                    document,
                    commands,
                    viewport,
                    browser
                        .as_ref()
                        .and_then(navigation::Browser::displayed_shell),
                    [event.a, event.b],
                    shown_animation,
                )?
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
            request["modifiers"] = json!(event.flags & 15);
            if let Some(click) = click_action.as_ref() {
                request["presentedLink"] = json!(click.source_node);
            }
            if down {
                last_pointer = Some(hit);
            }
            let turn = page.call("", &request, size)?;
            let mut turn = finish_document_turn(page, turn, size, document.remote)?;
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
            if let Some(click) = click_action
                && let Some(href) = turn["clickHref"].as_str()
                && let Some(browser) = browser.as_ref()
            {
                allowed_link = browser.follow_page_click(
                    page,
                    &document.url,
                    &document.base_url,
                    click,
                    href,
                )?;
            }
            if let Some(nav) = turn
                .as_object_mut()
                .and_then(|object| object.remove("navigate"))
            {
                submission = Some((nav, matches!(kind, "down" | "up")));
                break;
            }
            if allowed_link.is_some() {
                break;
            }
        }
        if (submission.is_some() || allowed_link.is_some())
            && let Some(browser) = browser.as_mut()
        {
            let action = match submission {
                Some((nav, activated)) => browser
                    .form_input(page, &document.url, &document.base_url, nav, activated)?
                    .or(allowed_link),
                None => allowed_link,
            };
            match action {
                Some(navigation::LinkAction::Navigate(destination)) => {
                    *pending = Some(begin_navigation(
                        engine,
                        page,
                        browser,
                        (&document.url, title),
                        profile.as_ref(),
                        prepare_search(destination, &document.url, title),
                        viewport,
                    )?);
                    dirty = true;
                }
                Some(navigation::LinkAction::Tab(intent)) => tab_intent = Some(intent),
                Some(navigation::LinkAction::Preference(effect)) if chrome => {
                    let before_settings = document.html.clone();
                    let diagnostics = settings::apply(
                        page,
                        profile.as_ref(),
                        &mut preferences,
                        &mut document.html,
                        effect,
                    );
                    if settings_changed(&before_settings, &document.html) {
                        (*scripting, *commands) =
                            restart_scripts(page, document, Some(&*browser), viewport)?;
                    }
                    console.record(
                        engine,
                        page,
                        console::Context {
                            url: &document.url,
                            title,
                        },
                        &diagnostics,
                    )?;
                    dirty = true;
                }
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
                }
                _ => {}
            }
        }
        if viewport
            == (Viewport {
                size,
                backing_scale,
                text_scale,
            })
            && let Some(load) = pending.as_mut()
            && let Poll::Ready(result) = load.load.as_mut().poll(&mut context)
            && let Some(browser) = browser.as_mut()
        {
            let serial = load.serial;
            let restore_scroll = load.restore_scroll;
            *pending = None;
            let result = match result {
                Ok(Navigation::Page(next)) => Ok(next),
                Ok(Navigation::Download(download)) => {
                    let mut name = download.name.clone();
                    let url = download.url.clone();
                    let (end, failure) = match download.save() {
                        Ok(path) => {
                            if let Some(leaf) = path.file_name().and_then(|leaf| leaf.to_str()) {
                                leaf.clone_into(&mut name);
                            }
                            (navigation::NavigationEnd::Stopped, None)
                        }
                        Err(error) => {
                            eprintln!("Foafnaut download failed: {error}");
                            (navigation::NavigationEnd::Failed, Some(error.to_string()))
                        }
                    };
                    if browser.finish_navigation(page, serial, &document.url, end)? {
                        dirty = true;
                        if chrome {
                            console.record_download(
                                engine,
                                page,
                                console::Context {
                                    url: &document.url,
                                    title,
                                },
                                &name,
                                &url,
                                failure.as_deref(),
                            )?;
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
                    text_scale,
                };
                let scripting = start_document(
                    &mut next.session,
                    &mut next.document,
                    details.scripts,
                    details.has_form,
                    viewport,
                )?;
                if let Some(turn) = &scripting {
                    update_script_title(&mut details.tab_title, turn);
                }
                let mut next_console = console::Console::default();
                if chrome {
                    next_console.record(
                        engine,
                        &mut next.session,
                        console::Context {
                            url: &next.document.url,
                            title: &details.tab_title,
                        },
                        &next.document.startup_diagnostics(),
                    )?;
                }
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
                let initial = page_scripting(scripting, &next.document.url, next.document.remote)?;
                Ok((
                    next,
                    initial,
                    details.tab_title,
                    next_console,
                    details.icon_url,
                ))
            });
            match result {
                Ok((mut next, initial_scripting, tab_title, next_console, next_icon)) => {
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
                    browser.script_marker = next.document.script_marker().to_owned();
                    browser.rendered_scroll(restore_scroll);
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
                    *icon = favicon::Favicon::selected(next_icon, chrome && next.document.remote);
                    *late_images = None;
                    *document = next.document;
                    *animation = None;
                    *shown_animation = Default::default();
                    *page = next.session;
                    *generation = serial;
                    *title = tab_title;
                    window.set_title(title);
                    *console = next_console;
                    (*scripting, *commands) = initial_scripting;
                    *keys_held = false;
                    wheel_motion = None;
                    scroll_command = None;
                    trackpad = trackpad::Trackpad::default();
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
        if let Some(mut tab) = tab_intent {
            if let Some(destination) = tab.destination.take() {
                tab.destination = Some(prepare_search(destination, &document.url, title));
            }
            use navigation::TabChange;
            let changed = match &tab.change {
                TabChange::Open {
                    active: selected, ..
                }
                | TabChange::Reopen {
                    active: selected, ..
                }
                | TabChange::Select { active: selected } => *selected != active,
                TabChange::Close { index, .. } => *index == active,
                TabChange::CloseWindow => false,
            };
            if changed {
                tabs[active].release_keys(engine)?;
            }
            tabs[active].switch_away();
            let Some(next) = apply_tab_intent(
                engine,
                &mut tabs,
                tab,
                viewport,
                profile.as_ref(),
                &preferences,
                &mut closed_tabs,
            )?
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
            scroll_command = None;
            trackpad = trackpad::Trackpad::default();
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
    show_document(
        &engine,
        page,
        window,
        // The browser starts on the new tab page (owner, 2026-12-08: "Also we need a start page").
        |page, _| new_tab_document(page, ProfileStore::discover().as_ref()),
        None,
        true,
    )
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
            |page, viewport| {
                let resolved;
                let url = if chrome {
                    resolved = navigation::startup_web_address(page, url)?;
                    resolved.as_str()
                } else {
                    url
                };
                load_initial_url(&engine, page, url, chrome, Some(viewport))
            },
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
        engine,
        page,
        network::NavigationRequest::get(url, ""),
        false,
        chrome,
        viewport.map(|viewport| (viewport, 0)),
        cfg!(target_os = "macos") && chrome && viewport.is_some(),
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
    mut document: Document,
    window: Option<&Path>,
    chrome: bool,
) -> Result<(), Box<dyn Error>> {
    if let Some(window) = window {
        return show_document(engine, page, window, |_, _| Ok(document), None, chrome);
    }
    let description = document.describe(&mut page, SIZE)?;
    let mut first = start_document(
        &mut page,
        &mut document,
        description.scripts,
        description.has_form,
        Viewport::unscaled(SIZE),
    )?;
    if let Some(initial) = first.as_mut() {
        let mut wake = Wake::for_document(initial, document.remote)?;
        if document.remote {
            wake = wake.load_frames(initial, &document.url)?;
        }
        let session = initial["session"].clone();
        let deadline = Instant::now() + script_network::TIMEOUT;
        let mut turns = 0;
        while wake.pending() && Instant::now() < deadline && turns < 256 {
            if let Some(mut turn) = wake.advance(&mut page, &session, SIZE)? {
                turns += 1;
                if let Some(commands) = turn.get_mut("commands") {
                    initial["commands"] = commands.take();
                }
                for key in ["logs", "errors"] {
                    if let Some(values) = turn[key].as_array_mut() {
                        initial[key].as_array_mut().unwrap().append(values);
                    }
                }
            } else {
                std::thread::sleep(Duration::from_millis(2));
            }
        }
    }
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

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to a renderer with native external confirmation"]
    fn packaged_engine_external_program_requires_a_committed_confirmation()
    -> Result<(), Box<dyn Error>> {
        const CONFIRMATION_VIEWPORT: [u32; 2] = [480, 480];
        const PAGE: &str = "https://example.test/";
        const MAIL: &str = "mailto:author@example.test?subject=one%20two";
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = Engine::open(Path::new(&library))?;
        let mut page = engine.session()?;
        let mut browser = navigation::Browser::open(&mut page, PAGE, Some(1))?;
        let source = format!("<p><a href='{MAIL}'>Mail this author</a></p>");
        let click = |page: &mut Session<'_>,
                     browser: &mut navigation::Browser,
                     document: &Document,
                     flags: u32,
                     scripted_after_press: bool|
         -> Result<_, Box<dyn Error>> {
            let mut options = json!({"url":document.url,"shell":browser.shell(),"checks":false,"nativeScroll":true});
            let reference = page.call(&document.html, &options, CONFIRMATION_VIEWPORT)?;
            let link = reference["webRender"]["links"]
                .as_array()
                .and_then(|links| links.iter().find(|link| link[1] == MAIL))
                .ok_or("no mail link in frame")?;
            let centre = |offset: usize| {
                let start = link[offset].as_f64()?;
                let extent = link[offset + 2].as_f64()?;
                Some((start + extent / 2.0) as i32)
            };
            let a = centre(2).ok_or("missing link x or width")?;
            let b = centre(3).ok_or("missing link y or height")?;
            options["nativeLinkFrame"] = json!(browser.link_frame());
            let frame = page.call(&document.html, &options, CONFIRMATION_VIEWPORT)?;
            browser.shown(
                frame["nativeLinkFrame"]
                    .as_u64()
                    .ok_or("missing frame token")?,
                CONFIRMATION_VIEWPORT,
            );
            let target = page.native_link_hit(browser.link_frame(), a, b)?;
            assert_eq!(
                target["href"], MAIL,
                "fixture must click the presented link"
            );
            let event = |kind| Event {
                kind,
                a,
                b,
                flags: (1 << 8) | flags,
                ..Event::default()
            };
            let mut input = |kind| {
                browser.input(
                    page,
                    &document.url,
                    &document.base_url,
                    &event(kind),
                    kind == 4 && scripted_after_press,
                    document.outside_confirmation(),
                )
            };
            assert!(input(2)?.is_none());
            input(4)
        };
        let lookalike = Document::internal(source, PAGE.to_owned());
        let Some(navigation::LinkAction::Navigate(destination)) =
            click(&mut page, &mut browser, &lookalike, 0, false)?
        else {
            return Err("first click did not route to a confirmation".into());
        };
        assert_eq!(destination.page.as_deref(), Some("outside"));
        assert_eq!(destination.url, MAIL);
        let Navigation::Page(loaded) = pollster::block_on(load_page(
            &engine,
            destination,
            None,
            None,
            None,
            None,
            false,
        ))?
        else {
            return Err("confirmation did not load as a page".into());
        };
        let (mut confirmation, mut page) = (loaded.document, loaded.session);
        browser.committed(&mut page, &confirmation.url, loaded.destination)?;
        assert!(confirmation.html.contains("Open in your mail app"));
        assert!(!matches!(
            click(&mut page, &mut browser, &confirmation, 2 << 16, false)?,
            Some(navigation::LinkAction::OpenExternal(_))
        ));
        assert!(matches!(
            click(&mut page, &mut browser, &confirmation, 0, false)?,
            Some(navigation::LinkAction::OpenExternal(ref url)) if url == MAIL
        ));
        // A newly started input session must not change the ownership of a
        // native confirmation press or bypass its one-use OS-effect grant.
        let Some(navigation::LinkAction::OpenExternal(url)) =
            click(&mut page, &mut browser, &confirmation, 0, true)?
        else {
            return Err("confirmation click did not yield an OS effect".into());
        };
        let mut opened = Vec::new();
        assert!(confirmation.dispatch_outside(&url, |target| {
            opened.push(target.to_owned());
            true
        }));
        assert_eq!(opened, [MAIL]);
        assert!(click(&mut page, &mut browser, &confirmation, 0, true)?.is_none());
        let back = navigation::history_destination(browser.command(&mut page, 6)?)?
            .ok_or("Back lost the initiating page")?;
        assert_eq!(back.url, PAGE);
        assert!(back.page.is_none());
        let reload = navigation::history_destination(browser.command(&mut page, 8)?)?
            .ok_or("Reload lost the confirmation")?;
        assert_eq!(reload.page.as_deref(), Some("outside"));
        let Navigation::Page(reloaded) =
            pollster::block_on(load_page(&engine, reload, None, None, None, None, false))?
        else {
            return Err("Reload did not reconstruct the confirmation".into());
        };
        assert_eq!(reloaded.document.outside_confirmation(), Some((MAIL, true)));
        assert_eq!(opened, [MAIL]);
        Ok(())
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the packaged renderer"]
    fn packaged_favicons_are_lean_selected_prepared_and_tab_owned() -> Result<(), Box<dyn Error>> {
        use base64::Engine as _;
        use base64::engine::general_purpose::STANDARD;

        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = Engine::open(Path::new(&library))?;
        let viewport = Viewport::unscaled([960, 480]);
        let mut context = Context::from_waker(Waker::noop());

        let mut make_tab = |name: &str, colour: &str, chrome: bool| {
            let svg = format!(
                r#"<svg xmlns="http://www.w3.org/2000/svg" width="16" height="16"><rect width="16" height="16" fill="{colour}"/></svg>"#
            );
            let url = format!("data:image/svg+xml;base64,{}", STANDARD.encode(svg));
            let source = format!(
                "<title>{name}</title><link rel='icon' type='image/x-icon' href='/refused.ico'>\
                 <link rel='icon' type='image/svg+xml' sizes='any' href='{url}'><p>Document</p>"
            );
            let mut document = Document::internal(source, format!("https://example.org/{name}"));
            document.remote = true;
            let mut tab = Tab::new(&engine, engine.session()?, document, None, chrome, viewport)?;
            if chrome {
                let Some(favicon::Favicon::Selected(selected)) = &tab.icon else {
                    return Err("expected the icon chosen by Lean".into());
                };
                assert_eq!(selected, &url);
                let icon = tab.icon.as_mut().unwrap();
                assert!(!icon.advance(&mut tab.page, 1, &mut context));
                assert!(!icon.loading());
                icon.shown(&engine, &tab.document.url);
                assert!(icon.advance(&mut tab.page, 1, &mut context));
                let prepared = icon.prepared().expect("prepared favicon");
                assert_eq!(prepared["kind"], "svg");
                assert!(prepared["source"].as_str().unwrap().contains(colour));
            } else {
                assert!(tab.icon.is_none());
            }
            Ok::<_, Box<dyn Error>>(tab)
        };
        let mut tabs = vec![
            make_tab("First", "#c02040", true)?,
            make_tab("Second", "#2060c0", true)?,
        ];
        make_tab("Preview", "#abcdef", false)?;

        let mut plain = Document::internal(
            "<title>No icon</title>".into(),
            "https://example.org/plain".into(),
        );
        plain.remote = true;
        assert!(
            Tab::new(&engine, engine.session()?, plain, None, true, viewport)?
                .icon
                .is_none()
        );

        let oversized = format!(
            "data:image/svg+xml;base64,{}",
            STANDARD.encode(vec![b'x'; 65_537])
        );
        assert!(
            pollster::block_on(network::icon(
                &mut engine.session()?,
                &oversized,
                "https://example.org/",
                Instant::now() + Duration::from_secs(1),
            ))
            .is_err()
        );

        for active in [0, 1] {
            sync_tab_strip(&mut tabs, active);
            let shell = tabs[active].browser.as_ref().unwrap().shell().unwrap();
            assert_eq!(shell["active"], active);
            assert_eq!(shell["tabs"][0]["title"], "First");
            assert_eq!(shell["tabs"][1]["title"], "Second");
            assert!(
                shell["tabs"][0]["icon"]["source"]
                    .as_str()
                    .unwrap()
                    .contains("#c02040")
            );
            assert!(
                shell["tabs"][1]["icon"]["source"]
                    .as_str()
                    .unwrap()
                    .contains("#2060c0")
            );

            let tab = &mut tabs[active];
            let frame = |tab: &mut Tab<'_>, shell| {
                frame_with_shell(
                    &mut tab.page,
                    &tab.document,
                    &tab.commands,
                    viewport,
                    Some(shell),
                    None,
                    FrameDetails::default(),
                )
            };
            let painted = frame(tab, shell.clone())?;
            for index in [0, 1] {
                let mut without = shell.clone();
                without["tabs"][index]
                    .as_object_mut()
                    .unwrap()
                    .remove("icon");
                assert_ne!(painted["data"], frame(tab, without)?["data"]);
            }
        }
        tabs[0] = Tab::new(
            &engine,
            engine.session()?,
            Document::embedded("", document::BLANK_URL),
            None,
            true,
            viewport,
        )?;
        sync_tab_strip(&mut tabs, 0);
        let shell = tabs[0].browser.as_ref().unwrap().shell().unwrap();
        assert!(shell["tabs"][0]["icon"].is_null());
        assert_eq!(shell["tabs"][1]["icon"]["kind"], "svg");
        Ok(())
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the packaged libweb-render"]
    fn packaged_engine_reopens_a_tab_with_its_own_navigation_state() -> Result<(), Box<dyn Error>> {
        use navigation::{TabChange, TabIntent};

        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = Engine::open(Path::new(&library))?;
        let viewport = Viewport::unscaled([900, 360]);
        let settings = "foafnaut://settings";
        let blank = document::BLANK_URL;
        let new_tab = |url| {
            Tab::new(
                &engine,
                engine.session()?,
                Document::embedded("", url),
                Some(0),
                true,
                viewport,
            )
        };
        let mut tabs = vec![new_tab(blank)?, new_tab(URL)?];
        let closed_tab = &mut tabs[1];
        let browser = closed_tab.browser.as_mut().ok_or("missing tab browser")?;
        let destination = navigation::Destination {
            url: settings.to_owned(),
            page: Some("settings".to_owned()),
            profile_edit: None,
            history: None,
            initiator: URL.to_owned(),
            post: None,
            local_file: None,
            prepared_page: None,
        };
        browser.committed(&mut closed_tab.page, settings, destination)?;
        browser.rendered_scroll(Some(186));
        browser.shown(1, viewport.size);
        closed_tab.document = Document::embedded("", settings);
        closed_tab.title = String::from("Previous Settings");

        // Use the matched Rust effect shapes so this also checks the transport
        // against signed libraries that predate the new tab-command decoder.
        let close = TabIntent {
            change: TabChange::Close {
                index: 1,
                active: 0,
                retain: 25,
            },
            destination: None,
        };
        let reopen = TabIntent {
            change: TabChange::Reopen {
                index: 0,
                active: 1,
            },
            destination: None,
        };
        let preferences = settings::Preferences::default();
        let mut closed = Vec::new();
        assert_eq!(
            apply_tab_intent(
                &engine,
                &mut tabs,
                close,
                viewport,
                None,
                &preferences,
                &mut closed
            )?,
            Some(0)
        );
        assert_eq!(closed.len(), 1);
        assert_eq!(
            apply_tab_intent(
                &engine,
                &mut tabs,
                reopen,
                viewport,
                None,
                &preferences,
                &mut closed
            )?,
            Some(1)
        );
        assert!(closed.is_empty());
        assert_eq!(tabs[0].document.url, blank);
        let tab = &mut tabs[1];
        assert_eq!(tab.title, "Previous Settings");
        let pending = tab
            .pending
            .take()
            .ok_or("the reopened tab did not reload")?;
        assert_eq!(pending.restore_scroll, Some(186));
        let Navigation::Page(mut loaded) = pollster::block_on(pending.load)? else {
            return Err("reopening Settings produced a download".into());
        };
        assert_eq!(loaded.document.url, settings);
        assert!(loaded.destination.history.is_some());
        let browser = tab.browser.as_mut().ok_or("missing restored browser")?;
        browser.committed(
            &mut loaded.session,
            &loaded.document.url,
            loaded.destination,
        )?;
        browser.rendered_scroll(pending.restore_scroll);
        assert_eq!(browser.shell().ok_or("no restored shell")?["scroll"], 186);
        assert_eq!(browser.command(&mut loaded.session, 6)?["url"], URL);
        Ok(())
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the packaged libweb-render"]
    fn packaged_engine_clicks_through_a_large_native_link_frame() -> Result<(), Box<dyn Error>> {
        use std::fmt::Write as _;

        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = Engine::open(Path::new(&library))?;
        let mut page = engine.session()?;
        let mut source = String::from(
            "<!doctype html><style>body{margin:0}a{display:block;width:100px;height:16px;line-height:16px}</style>",
        );
        let tail = "x".repeat(260);
        for index in 0..3600 {
            write!(
                source,
                "<a href=\"https://example.test/{index:04}/{tail}\">Item</a>"
            )?;
        }
        let document = Document::internal(source, URL.to_owned());
        let viewport = Viewport::unscaled([400, 250]);
        let commands = json!([]);
        let mut browser = navigation::Browser::open(&mut page, URL, Some(1))?;
        let shell = browser.shell();
        let legacy = frame_with_shell(
            &mut page,
            &document,
            &commands,
            viewport,
            shell.clone(),
            None,
            FrameDetails::default(),
        )?;
        assert!(serde_json::to_vec(&legacy["webRender"]["links"])?.len() > 1 << 20);
        let retained = frame_with_shell(
            &mut page,
            &document,
            &commands,
            viewport,
            shell,
            None,
            FrameDetails {
                link_frame: Some(0),
                ..FrameDetails::default()
            },
        )?;
        assert_eq!(retained["webRender"]["links"], json!([]));
        browser.shown(
            retained["nativeLinkFrame"]
                .as_u64()
                .ok_or("missing link frame token")?,
            viewport.size,
        );
        let size = browser.page_size(&mut page, viewport.size)?;
        let y = i32::try_from(viewport.size[1] - size[1] + 5)?;
        let press = |kind, x| Event {
            kind,
            a: x,
            b: y,
            flags: 1 << 8,
            ..Event::default()
        };
        for x in [350, 5] {
            assert!(
                browser
                    .input(&mut page, URL, URL, &press(2, x), false, None)?
                    .is_none()
            );
            let action = browser.input(&mut page, URL, URL, &press(4, x), false, None)?;
            match action {
                None if x == 350 => {}
                Some(navigation::LinkAction::Navigate(destination)) if x == 5 => {
                    assert_eq!(destination.url, format!("https://example.test/0000/{tail}"));
                }
                _ => return Err("unexpected click result from the retained link frame".into()),
            }
        }
        Ok(())
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the packaged libweb-render"]
    fn packaged_engine_publishes_accessibility_for_the_presented_document()
    -> Result<(), Box<dyn Error>> {
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = Engine::open(Path::new(&library))?;
        let mut first = engine.session()?;
        let viewport = Viewport::unscaled([900, 360]);
        let commands = json!([]);
        let document = Document::embedded(
            "<title>First accessibility page</title><button>First action</button><p style='height:1500px'>Content</p>",
            URL,
        );
        let mut browser = navigation::Browser::open(&mut first, URL, Some(1))?;
        let shell = browser.shell();
        frame_with_shell(
            &mut first,
            &document,
            &commands,
            viewport,
            shell.clone(),
            None,
            FrameDetails::default(),
        )?;
        let mut accessibility = AccessibilityView::default();
        let answer = accessibility.request(&mut first, &document, &commands, viewport, shell)?;
        let nodes = answer["nodes"]
            .as_array()
            .ok_or("missing accessibility nodes")?;
        assert!(
            nodes
                .iter()
                .any(|node| node["ax"]["label"] == "First action" && node["ax"]["press"] == true)
        );
        assert!(nodes.iter().any(|node| node["fixed"] == true));
        assert_eq!(answer["retire"], true);

        browser.rendered_scroll(Some(120));
        browser.shown(1, viewport.size);
        let scrolled = accessibility.request(
            &mut first,
            &document,
            &commands,
            viewport,
            browser.displayed_shell(),
        )?;
        assert_eq!(scrolled["unchanged"], true);
        assert_eq!(scrolled["scroll"], 120);

        // A closed/recreated session can issue the same numeric layout serial.
        // Retire the old platform objects even for identical source and chrome;
        // the shared core separately checks deterministic native-handle reuse.
        let old_identity = first.identity();
        let old_serial = scrolled["serial"].clone();
        drop(first);
        let mut reopened = engine.session()?;
        assert_ne!(reopened.identity(), old_identity);
        let shell = browser.displayed_shell();
        frame_with_shell(
            &mut reopened,
            &document,
            &commands,
            viewport,
            shell.clone(),
            None,
            FrameDetails::default(),
        )?;
        let refreshed =
            accessibility.request(&mut reopened, &document, &commands, viewport, shell.clone())?;
        assert_eq!(refreshed["serial"], old_serial);
        assert_eq!(refreshed["retire"], true);
        assert_ne!(refreshed["unchanged"], true);
        assert!(
            refreshed["nodes"]
                .as_array()
                .ok_or("replacement session omitted its full accessibility tree")?
                .iter()
                .any(|node| node["ax"]["label"] == "First action")
        );
        let unchanged =
            accessibility.request(&mut reopened, &document, &commands, viewport, shell)?;
        assert_eq!(unchanged["unchanged"], true);
        assert_ne!(unchanged["retire"], true);
        drop(reopened);

        let mut second = engine.session()?;
        let document = Document::embedded(
            "<button>Second action</button>",
            "https://example.test/next",
        );
        let answer = accessibility.request(&mut second, &document, &commands, viewport, None)?;
        assert_eq!(answer["retire"], true);
        let answer = answer.to_string();
        assert!(answer.contains("Second action"));
        assert!(!answer.contains("First action"));
        Ok(())
    }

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
            url: "foafnaut://source".to_owned(),
            page: Some("source".to_owned()),
            profile_edit: None,
            history: None,
            initiator: String::new(),
            post: None,
            local_file: None,
            prepared_page: Some(Box::new(navigation::PreparedPage::Source(source))),
        };
        let Navigation::Page(mut loaded) = pollster::block_on(load_page(
            &engine,
            destination,
            None,
            None,
            None,
            None,
            false,
        ))?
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
        let active = apply_tab_intent(
            &engine,
            &mut tabs,
            intent,
            viewport,
            None,
            &settings::Preferences::default(),
            &mut Vec::new(),
        )?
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
        assert_eq!(loaded.document.url, "foafnaut://source");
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
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the packaged libweb-render"]
    fn packaged_engine_opens_only_the_selected_local_file_and_replays_history()
    -> Result<(), Box<dyn Error>> {
        use std::fs;
        use std::path::PathBuf;
        use std::time::{SystemTime, UNIX_EPOCH};

        struct Fixture(PathBuf);
        impl Drop for Fixture {
            fn drop(&mut self) {
                let _ = fs::remove_dir_all(&self.0);
            }
        }

        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = Engine::open(Path::new(&library))?;
        let mut page = engine.session()?;
        let remote = "https://example.test/start";
        let mut browser = navigation::Browser::open(&mut page, remote, Some(1))?;
        let clipboard = Clipboard(RefCell::default());
        let outcome = browser
            .address_input(
                &mut page,
                remote,
                remote,
                &Event {
                    kind: 10,
                    a: 44,
                    ..Event::default()
                },
                &clipboard,
            )?
            .ok_or("Open File command missing")?;
        assert!(outcome.open_file && !outcome.redraw && outcome.destination.is_none());
        let save = browser
            .address_input(
                &mut page,
                remote,
                remote,
                &Event {
                    kind: 10,
                    a: 45,
                    ..Event::default()
                },
                &clipboard,
            )?
            .ok_or("Save Page As command missing")?;
        assert!(save.save_page && !save.redraw && save.destination.is_none());
        assert_eq!(browser.history.url.as_deref(), Some(remote));
        assert!(!browser.history.can_back);

        let nonce = SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos();
        let directory =
            std::env::temp_dir().join(format!("foafnaut-file-{}-{nonce}", std::process::id()));
        fs::create_dir(&directory)?;
        let fixture = Fixture(directory);
        let path = fixture.0.join("Chosen #100%.html");
        fs::write(
            &path,
            "<title>Local file</title><link rel='stylesheet' href='theme.css'><p>Selected file contents</p>",
        )?;
        fs::write(fixture.0.join("theme.css"), "p { color: blue; }")?;
        let file = LocalFile::select(&path)?;
        let url = file.url().to_owned();
        assert!(url.ends_with("/Chosen%20%23100%25.html"));
        let dest = browser.selected_file(&mut page, remote, file)?;
        let viewport = Viewport::unscaled(SIZE);
        let start = begin_navigation(
            &engine,
            &mut page,
            &mut browser,
            (remote, ""),
            None,
            dest,
            viewport,
        )?;
        let Navigation::Page(opened) = pollster::block_on(start.load)? else {
            return Err("local document opened as a download".into());
        };
        assert_eq!(opened.document.url, url);
        assert_eq!(opened.document.base_url, url);
        assert!(opened.document.html.contains("Selected file contents"));
        let inspected = opened.document.request(
            &mut page,
            &json!({"op":"inspect","url":url}),
            viewport.size,
        )?;
        assert!(
            inspected["stylesheets"][0]["url"]
                .as_str()
                .is_some_and(|value| value.ends_with("/theme.css"))
        );
        assert_eq!(browser.history.url.as_deref(), Some(remote));
        browser.committed(&mut page, &url, opened.destination)?;
        assert_eq!(browser.history.url.as_deref(), Some(url.as_str()));

        // A remote document cannot turn a file URL into a local capability,
        // even if it supplies a file base or names the already chosen resource.
        let refused = page.call(
            "",
            &json!({
                "op":"shellRoute","files":false,"document":remote,"base":url,"href":url
            }),
            SIZE,
        )?;
        assert_eq!(refused["route"], "refuse");
        assert!(
            browser
                .form_input(
                    &mut page,
                    remote,
                    &url,
                    json!({"url":url,"method":"get"}),
                    true
                )?
                .is_none()
        );
        let remote_asset = pollster::block_on(network::subresource(
            &mut page,
            "style",
            &url,
            remote,
            4096,
            Instant::now() + Duration::from_millis(250),
            false,
        ));
        assert!(remote_asset.is_err());

        let next = "https://example.test/after";
        browser.committed(
            &mut page,
            next,
            navigation::Destination {
                url: next.to_owned(),
                page: None,
                profile_edit: None,
                history: None,
                initiator: String::new(),
                post: None,
                local_file: None,
                prepared_page: None,
            },
        )?;
        fs::write(
            &path,
            "<title>Local file</title><p>Updated selected file</p>",
        )?;
        let back = browser
            .address_input(
                &mut page,
                next,
                next,
                &Event {
                    kind: 10,
                    a: 6,
                    ..Event::default()
                },
                &clipboard,
            )?
            .and_then(|outcome| outcome.destination)
            .ok_or("history has no local file")?;
        let start = begin_navigation(
            &engine,
            &mut page,
            &mut browser,
            (next, ""),
            None,
            back,
            viewport,
        )?;
        let Navigation::Page(reopened) = pollster::block_on(start.load)? else {
            return Err("local history was not reopened as a page".into());
        };
        assert!(reopened.document.html.contains("Updated selected file"));
        assert_eq!(browser.history.url.as_deref(), Some(next));
        browser.committed(&mut page, &url, reopened.destination)?;
        assert_eq!(browser.history.url.as_deref(), Some(url.as_str()));
        assert!(browser.history.can_forward);

        let literal = Document::open(&engine, &path)?;
        assert_eq!(literal.url, url);
        assert!(literal.html.contains("Updated selected file"));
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
        assert_eq!(browser.pointer_at(&mut page, [140, 22])?, 2);
        assert_eq!(browser.pointer_at(&mut page, [5, y + 10])?, 1);
        assert_eq!(browser.pointer_at(&mut page, [400, y + 120])?, 0);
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
            navigation::TabChange::Open {
                active: 1,
                bundled: false
            }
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
            assert!(
                browser
                    .input(&mut page, URL, URL, &pointer, false, None)?
                    .is_none()
            );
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
            assert!(
                browser
                    .input(&mut page, URL, URL, &pointer, false, None)?
                    .is_none()
            );
        }
        copy_page_selection(
            &mut page, &browser, &document, &commands, viewport, &clipboard,
        )?;
        assert_eq!(*clipboard.0.borrow(), "Alpha");

        // An ordinary click still activates the link and clears the range.
        let pointer = event(2, 9, 1);
        browser.selection_input(&mut page, &pointer)?;
        assert!(
            browser
                .input(&mut page, URL, URL, &pointer, false, None)?
                .is_none()
        );
        let pointer = event(4, 9, 1);
        browser.selection_input(&mut page, &pointer)?;
        assert!(
            matches!(browser.input(&mut page, URL, URL, &pointer, false, None)?,
            Some(navigation::LinkAction::Navigate(destination)) if destination.url == "https://example.net/")
        );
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
        let Navigation::Page(mut loaded) = pollster::block_on(load_page(
            &engine,
            destination,
            None,
            None,
            None,
            None,
            false,
        ))?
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
        let (motion, deferred) =
            wheel_run(-5, || queued.next(), &mut trackpad::Trackpad::default());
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
            let (motion, deferred) =
                wheel_run(first, || queued.next(), &mut trackpad::Trackpad::default());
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
            [
                json!({"op":"scriptSession","action":"syncAnswer","session":7,
                       "answer":{"id":1,"addresses":[]}}),
                json!({"op":"scriptSession","action":"syncAnswer","session":7,
                       "answer":{"id":2,"status":0}}),
            ]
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
        assert_eq!(declines, bubblepop_native_core::script_network::MAX_SYNC_EFFECTS);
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
            assert_eq!(answer["answer"]["addresses"], json!([]));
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
    fn packaged_engine_console_words_download_results() -> Result<(), Box<dyn Error>> {
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = Engine::open(Path::new(&library))?;
        let mut page = engine.session()?;
        let mut console = console::Console::default();
        let context = console::Context {
            url: URL,
            title: "Download fixture",
        };
        let download = "https://example.org/file";
        console.record_download(&engine, &mut page, context, "file.bin", download, None)?;
        assert!(console.view.is_none());
        console.show(&engine, &mut page, context, "open")?;
        console.record_download(
            &engine,
            &mut page,
            context,
            "b<ad.bin",
            download,
            Some("directory & device"),
        )?;
        let source = &console
            .view
            .as_ref()
            .ok_or("console did not open")?
            .document
            .html;
        assert!(source.contains("System info"));
        assert!(source.contains("Saved file.bin"));
        assert!(source.contains("System error"));
        assert!(source.contains("Could not save b&lt;ad.bin: directory &amp; device"));
        Ok(())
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
            .find(|link| link[1] == "foafnaut://console")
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
                    },
                    false,
                    None,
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
                },
                false,
                None,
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
        let click = |kind| Event {
            kind,
            a: 398,
            b: 12,
            ..Event::default()
        };
        let press = browser
            .address_input(&mut tab.page, URL, URL, &click(2), &clipboard)?
            .ok_or("Console toolbar press ignored")?;
        assert!(press.console.is_none());
        let release = browser
            .address_input(&mut tab.page, URL, URL, &click(4), &clipboard)?
            .ok_or("Console toolbar click ignored")?;
        assert!(release.destination.is_none());
        tab.console.show(
            &engine,
            &mut tab.page,
            context,
            release.console.ok_or("Console toolbar route missing")?,
        )?;
        assert!(tab.console.view.is_none());
        let restored = frame_at(&mut tab.page, &tab.document, &tab.commands, SIZE)?;
        assert_eq!(before["data"], restored["data"]);
        assert_eq!(browser.history.url.as_deref(), Some(URL));
        assert!(tab.scripting.is_some());
        Ok(())
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the matching libweb-render"]
    fn packaged_engine_delivers_window_key_phases() -> Result<(), Box<dyn Error>> {
        // The same listener used by the baseline Particle Rex held-key test.
        const KEYS: &str = r#"<!doctype html><script>
for(const k of ['keydown','keyup'])
  addEventListener(k,e=>console.log(k+' '+e.code+' '+e.repeat+' '+e.shiftKey));
</script>"#;
        let engine = Engine::open(Path::new(&std::env::var("FOAFNAUT_TEST_ENGINE")?))?;
        let mut page = engine.session()?;
        let mut document = Document::embedded(KEYS, URL);
        let initial = start_document(&mut page, &mut document, 1, false, Viewport::unscaled(SIZE))?
            .ok_or("missing script fixture session")?;
        let session = &initial["session"];
        let (down, up, w) = if cfg!(target_os = "macos") {
            (5, 17, 13)
        } else {
            (16, 18, 119)
        };
        let mut send = |kind, a, b, flags| -> Result<Vec<String>, Box<dyn Error>> {
            let event = Event {
                kind,
                a,
                b,
                flags,
                ..Event::default()
            };
            let turn = script_window_key(&mut page, session, &event, SIZE, false)?;
            Ok(serde_json::from_value(turn["logs"].clone())?)
        };
        assert!(send(down, w, 1, 2)?.is_empty());
        assert_eq!(
            send(9, i32::from(b'W'), w, 2)?,
            ["keydown ShiftLeft false true", "keydown KeyW false true"]
        );
        assert!(send(down, w, 1, 3)?.is_empty());
        assert_eq!(send(9, i32::from(b'W'), w, 3)?, ["keydown KeyW true true"]);
        assert_eq!(
            send(up, w, 0, 2)?,
            ["keyup KeyW false true", "keyup ShiftLeft false false"]
        );
        assert!(send(down, w, 0, 2)?.is_empty());
        assert_eq!(
            send(9, i32::from(b'w'), w, 2)?,
            ["keydown KeyW false false"]
        );
        assert_eq!(send(14, 0, 0, 0)?, ["keyup KeyW false false"]);
        assert!(send(up, w, 0, 2)?.is_empty());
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
        let mut document = Document::embedded(THROWING_PAGE, URL);
        let initial = start_document(&mut page, &mut document, 1, false, Viewport::unscaled(SIZE))?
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
        let (waking, commands) = page_scripting(Some(initial), &document.url, document.remote)?;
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
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the renderer with native form POST routing"]
    fn packaged_engine_admits_only_network_form_posts() -> Result<(), Box<dyn Error>> {
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = Engine::open(Path::new(&library))?;
        let mut page = engine.session()?;
        let browser = navigation::Browser::open(&mut page, URL, Some(1))?;
        let form = |url| {
            json!({"url":url,"method":"post","body":"q=a+%26+b",
            "contentType":"application/x-www-form-urlencoded"})
        };
        let Some(navigation::LinkAction::Navigate(destination)) = browser.form_input(
            &mut page,
            URL,
            URL,
            form("https://example.test/result"),
            true,
        )?
        else {
            return Err("Lean refused an ordinary form POST".into());
        };
        assert_eq!(destination.url, "https://example.test/result");
        assert!(destination.post.is_some());
        for target in ["foafnaut://settings", "file:///tmp/not-selected.html"] {
            assert!(
                browser
                    .form_input(&mut page, URL, URL, form(target), true)?
                    .is_none()
            );
        }
        let mut unactivated = form("https://example.test/result");
        unactivated["target"] = json!("_blank");
        assert!(
            browser
                .form_input(&mut page, URL, URL, unactivated, false)?
                .is_none()
        );
        Ok(())
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the matching libweb-render"]
    fn packaged_engine_dispatches_scriptless_get_forms() -> Result<(), Box<dyn Error>> {
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = Engine::open(Path::new(&library))?;
        let mut page = engine.session()?;
        let viewport = Viewport::unscaled(SIZE);
        let mut document = Document::embedded(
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
        let first = start_document(&mut page, &mut document, 0, true, viewport)?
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
        assert!(source.contains("Bookmarks pod address"));
        assert!(source.contains("Bookmarks: stored on this device"));
        let ask = |page: &mut Session<'_>, document, active| {
            page.call("", &json!({
            "op":"shellRoute","document":document,"base":"foafnaut://settings","activated":active,
            "storageRootForm":true,"active":0,"tabs":1,
            "form":{"url":"foafnaut://settings?pod=https%3A%2F%2Fpod.example%2Fguest%2F","method":"get"}
        }), SIZE)
        };
        assert!(ask(&mut page, URL, true)?["preference"].is_null());
        assert!(ask(&mut page, "foafnaut://settings", false)?["preference"].is_null());
        let effect = ask(&mut page, "foafnaut://settings", true)?;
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
                       "base":"foafnaut://settings","document":document}),
                [1, 1],
            )
        };
        assert!(settings_link(&mut page, URL)?["preference"].is_null());
        let link = settings_link(&mut page, "foafnaut://settings")?;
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
        let html = settings::source(
            &mut page,
            true,
            None,
            &settings::Preferences::for_shell(resumed["shell"]["theme"].clone(), String::new()),
        )?;
        assert!(html.contains("<h2 class=\"size\">Appearance: Dark</h2>"));
        assert!(html.contains("href=\"foafnaut://theme/classic\""));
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
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the renderer with desktop search"]
    fn packaged_engine_opens_typed_search_and_keeps_it_in_history() -> Result<(), Box<dyn Error>> {
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = Engine::open(Path::new(&library))?;
        let mut page = engine.session()?;
        let url = document::BLANK_URL;
        let mut browser = navigation::Browser::open(&mut page, url, Some(1))?;
        let clipboard = Clipboard(RefCell::new(String::new()));
        let focus = Event {
            kind: 10,
            a: 9,
            ..Event::default()
        };
        browser.address_input(&mut page, url, url, &focus, &clipboard)?;
        for c in "steel archive".chars() {
            let typed = Event {
                kind: 9,
                a: c as i32,
                ..Event::default()
            };
            browser.address_input(&mut page, url, url, &typed, &clipboard)?;
        }
        let submit = if cfg!(target_os = "macos") {
            Event {
                kind: 5,
                a: 36,
                ..Event::default()
            }
        } else {
            Event {
                kind: 16,
                a: 13,
                ..Event::default()
            }
        };
        let destination = browser
            .address_input(&mut page, url, url, &submit, &clipboard)?
            .and_then(|action| action.destination)
            .ok_or("search words did not route")?;
        assert_eq!(destination.url, "foafnaut://search/steel+archive");
        assert_eq!(destination.page.as_deref(), Some("search"));
        let destination = search_context(
            destination,
            [
                ("https://example.test/steel", "Steel archive tab"),
                ("https://example.test/other", "Unrelated tab"),
            ]
            .into_iter(),
        );

        let Navigation::Page(mut loaded) = pollster::block_on(load_page(
            &engine,
            destination,
            None,
            None,
            None,
            None,
            false,
        ))?
        else {
            return Err("search returned a download".into());
        };
        assert!(loaded.document.html.contains("You typed: steel archive"));
        assert!(loaded.document.html.contains("Steel archive tab"));
        assert!(!loaded.document.html.contains("Unrelated tab"));
        browser.committed(
            &mut loaded.session,
            &loaded.document.url,
            loaded.destination,
        )?;
        assert_eq!(browser.command(&mut loaded.session, 8)?["page"], "search");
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
        assert_eq!(destination.url, "foafnaut://settings");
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

        let Navigation::Page(mut loaded) = pollster::block_on(load_page(
            &engine,
            destination,
            None,
            None,
            None,
            None,
            false,
        ))?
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
                    "foafnaut://settings",
                    "foafnaut://settings",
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
            &json!({"op":"shellRoute","address":":home","home":URL,"base":"foafnaut://settings"}),
            [1, 1],
        )?;
        assert_eq!(home["url"], URL);
        assert_eq!(home["route"], "navigate");
        Ok(())
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the packaged libweb-render"]
    fn packaged_browser_launch_uses_the_address_bar_router() -> Result<(), Box<dyn Error>> {
        let engine = Engine::open(Path::new(&std::env::var("FOAFNAUT_TEST_ENGINE")?))?;
        let mut page = engine.session()?;
        assert_eq!(
            navigation::startup_web_address(&mut page, "example.org")?,
            "https://example.org/"
        );
        assert_eq!(
            navigation::startup_web_address(&mut page, "https://example.org/page?q=one")?,
            "https://example.org/page?q=one"
        );
        assert!(navigation::startup_web_address(&mut page, "file:///etc/passwd").is_err());
        Ok(())
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the packaged libweb-render"]
    fn packaged_engine_schedules_only_live_native_animations() -> Result<(), Box<dyn Error>> {
        let engine = Engine::open(Path::new(&std::env::var("FOAFNAUT_TEST_ENGINE")?))?;
        let mut page = engine.session()?;
        let static_page = Document::embedded("<p>Still</p>", URL);
        let animated = Document::embedded(
            r##"<!doctype html><svg width="90" height="90"><g id="zoom"><rect width="12" height="12"/>
              </g><animateTransform href="#zoom" attributeName="transform" type="scale"
                values="1;3" dur="2s" fill="freeze"/></svg>"##,
            URL,
        );
        let mut draw = |document, animation_time| {
            frame_with_shell(
                &mut page,
                document,
                &json!([]),
                Viewport::unscaled(SIZE),
                None,
                None,
                FrameDetails {
                    follow_animation: true,
                    animation_time: Some(animation_time),
                    ..FrameDetails::default()
                },
            )
        };
        assert!(draw(&static_page, 0)?.get("nativeAnimation").is_none());
        let first = draw(&animated, 0)?;
        let middle = draw(&animated, 1000)?;
        let done = draw(&animated, 2000)?;
        assert_eq!(first["nativeAnimation"], true);
        assert_eq!(middle["nativeAnimation"], true);
        assert_eq!(done["nativeAnimation"], false);
        assert_ne!(first["data"], middle["data"]);
        let click = page.call(
            "",
            &json!({"op":"pointerUp","selection":[20,30,20,30],"animationTime":10}),
            [1, 1],
        )?;
        assert_eq!(click["animationClick"][0], json!(10));
        assert_eq!(click["animationClick"][1].as_f64(), Some(20.0));
        assert_eq!(click["animationClick"][2].as_f64(), Some(30.0));
        let drag = page.call(
            "",
            &json!({"op":"pointerUp","selection":[20,30,110,180],"animationTime":10}),
            [1, 1],
        )?;
        assert!(drag["animationClick"].is_null());

        let source = animated
            .html
            .replace("<svg", "<style>body{margin:0}</style><svg")
            .replace("dur=\"2s\"", "begin=\"zoom.click\" dur=\"2s\"");
        let clicked = Document::internal(source, URL.to_owned());
        let mut unlocked = |clicks| {
            frame_with_shell(
                &mut page,
                &clicked,
                &json!([]),
                Viewport::unscaled(SIZE),
                None,
                None,
                FrameDetails {
                    follow_animation: true,
                    animation_time: Some(1010),
                    animation_clicks: clicks,
                    ..FrameDetails::default()
                },
            )
        };
        let idle = unlocked(None)?;
        let click_inside = [json!([10, 5, 5])];
        let running = unlocked(Some(&click_inside))?;
        assert_eq!(idle["nativeAnimation"], false);
        assert_eq!(running["nativeAnimation"], true);
        assert_ne!(idle["data"], running["data"]);
        Ok(())
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the packaged libweb-render"]
    fn packaged_engine_ends_the_startup_splash_at_the_lean_deadline() -> Result<(), Box<dyn Error>>
    {
        let engine = Engine::open(Path::new(&std::env::var("FOAFNAUT_TEST_ENGINE")?))?;
        let mut page = engine.session()?;
        let document = Document::internal("<h1>Foafnaut</h1>".into(), "foafnaut://start".into());
        let browser = navigation::Browser::open(&mut page, &document.url, Some(1))?;
        let mut render = |splash| {
            frame_with_shell(
                &mut page,
                &document,
                &json!([]),
                Viewport::unscaled([900, 360]),
                browser.shell(),
                None,
                FrameDetails {
                    splash,
                    ..FrameDetails::default()
                },
            )
        };
        let ordinary = render(None)?;
        assert!(ordinary.get("nativeSplash").is_none());
        for (ms, reduced, shown) in [
            (0, false, true),
            (200, false, true),
            (200, true, false),
            (600, false, false),
        ] {
            let frame = render(Some((ms, reduced)))?;
            assert_eq!(frame["nativeSplash"].as_bool(), Some(shown));
            assert_eq!(frame["data"] != ordinary["data"], shown);
        }
        Ok(())
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the packaged libweb-render"]
    fn packaged_start_page_and_home_use_the_bundled_document() -> Result<(), Box<dyn Error>> {
        let engine = Engine::open(Path::new(&std::env::var("FOAFNAUT_TEST_ENGINE")?))?;
        let mut page = engine.session()?;
        let start = start_page(&mut page)?;
        assert_eq!(start.url, "foafnaut://start");
        assert!(!start.remote);
        assert!(start.html.contains("<h1>Foafnaut</h1>"));
        assert!(start.html.contains("href=\"foafnaut://settings\""));
        assert!(start.html.contains("/pages/index.html\""));
        assert!(start.html.contains("/pages/stress.html\""));
        assert!(
            !frame_at(&mut page, &start, &json!([]), [900, 360])?["data"]
                .as_array()
                .unwrap()
                .is_empty()
        );

        let browser = navigation::Browser::open(&mut page, &start.url, Some(1))?;
        let destination = navigation::history_destination(browser.command(&mut page, 8)?)?
            .ok_or("Reload lost the bundled start page")?;
        assert_eq!(destination.page.as_deref(), Some("start"));
        let Navigation::Page(reloaded) = pollster::block_on(load_page(
            &engine,
            destination,
            None,
            None,
            None,
            None,
            false,
        ))?
        else {
            return Err("Reload returned a download".into());
        };
        assert_eq!(reloaded.document.html, start.html);

        let home = page.call(
            "",
            &json!({"op":"shellRoute","address":":home","home":start.url,"base":"foafnaut://settings"}),
            [1, 1],
        )?;
        assert_eq!(home["route"], "page");
        assert_eq!(home["name"], "start");
        assert_eq!(home["url"], "foafnaut://start");
        Ok(())
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the packaged libweb-render"]
    fn packaged_engine_routes_built_in_demo_pages() -> Result<(), Box<dyn Error>> {
        let engine = Engine::open(Path::new(&std::env::var("FOAFNAUT_TEST_ENGINE")?))?;
        let mut page = engine.session()?;
        let new_tab = bundled_page(&mut page, "nativeNewTabPage")?;
        let mut browser = navigation::Browser::open(&mut page, &new_tab.url, Some(1))?;
        let form = json!({"url":"foafnaut://sparql?q=ASK+%7B%7D","method":"get"});
        let Some(navigation::LinkAction::Navigate(destination)) =
            browser.form_input(&mut page, &new_tab.url, &new_tab.url, form, true)?
        else {
            return Err("new tab's SPARQL form did not produce a built-in destination".into());
        };
        assert_eq!(destination.page.as_deref(), Some("sparql"));
        let url = destination.url.clone();
        let Navigation::Page(mut loaded) = pollster::block_on(load_page(
            &engine,
            destination,
            None,
            None,
            None,
            None,
            false,
        ))?
        else {
            return Err("the built-in planner produced a download".into());
        };
        assert_eq!(loaded.document.url, url);
        assert!(!loaded.document.remote);
        assert!(
            loaded
                .document
                .html
                .contains("<title>SPARQL planner</title>")
        );
        assert!(loaded.document.html.contains("ASK {}"));
        browser.committed(&mut loaded.session, &url, loaded.destination)?;
        let reload = navigation::history_destination(browser.command(&mut loaded.session, 8)?)?
            .ok_or("the planner URL was lost on reload")?;
        assert_eq!(reload.page.as_deref(), Some("sparql"));
        assert_eq!(reload.url, url);
        let back = navigation::history_destination(browser.command(&mut loaded.session, 6)?)?
            .ok_or("new tab was lost from history")?;
        assert_eq!(back.page.as_deref(), Some("newtab"));

        let plan = |page: &mut Session<'_>, url| {
            page.call("", &json!({"op":"nativeWasmPlan","url":url}), [1, 1])
        };
        let addr = "foafnaut://wasm/hello-wasm.wasm#main";
        assert_eq!(
            plan(&mut page, addr)?,
            json!({"module":"hello-wasm.wasm","export":"main"}),
        );
        assert!(plan(&mut page, "foafnaut://wasm/../hello-wasm.wasm").is_err());
        assert!(plan(&mut page, "https://example.test/foafnaut:wasm").is_err());
        let demo = wasm_page(&mut page, addr)?;
        assert_eq!(demo.url, addr);
        assert!(!demo.remote);
        assert!(demo.html.contains("<h2>Module hello-wasm.wasm</h2>"));
        Ok(())
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the packaged libweb-render"]
    fn packaged_engine_keeps_css_pixels_at_native_backing_scales() -> Result<(), Box<dyn Error>> {
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = Engine::open(Path::new(&library))?;
        check_viewport(&engine)
    }

    fn viewport_key_event(mac: i32, linux: i32, modifiers: i32) -> Event {
        if cfg!(target_os = "macos") {
            Event {
                kind: 5,
                a: mac,
                b: modifiers,
                ..Event::default()
            }
        } else {
            Event {
                kind: 16,
                a: linux,
                b: modifiers,
                ..Event::default()
            }
        }
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the packaged libweb-render"]
    fn packaged_engine_zoom_routes_shortcuts_at_fixed_backing_scale() -> Result<(), Box<dyn Error>>
    {
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = Engine::open(Path::new(&library))?;
        let mut page = engine.session()?;
        let document = Document::embedded("<p style='font-size:20px'>Text zoom</p>", URL);
        let mut browser = navigation::Browser::open(&mut page, URL, Some(2))?;
        let clipboard = Clipboard(RefCell::default());
        let viewport = Viewport {
            size: SIZE,
            backing_scale: 2,
            text_scale: None,
        };
        let baseline = frame_with_shell(
            &mut page,
            &document,
            &json!([]),
            viewport,
            browser.shell(),
            None,
            FrameDetails::default(),
        )?;
        for (code, key, expected) in [(1, 61, 220), (2, 45, 200), (1, 61, 220), (3, 48, 200)] {
            let event = if cfg!(target_os = "macos") {
                Event {
                    kind: 10,
                    a: code,
                    ..Event::default()
                }
            } else {
                viewport_key_event(0, key, 8)
            };
            let outcome = browser
                .address_input(&mut page, URL, URL, &event, &clipboard)?
                .ok_or("zoom shortcut was not routed")?;
            assert_eq!(outcome.text_scale, Some(expected));
            browser.text_scale = outcome.text_scale;
            let shown = frame_with_shell(
                &mut page,
                &document,
                &json!([]),
                Viewport {
                    text_scale: outcome.text_scale,
                    ..viewport
                },
                browser.shell(),
                None,
                FrameDetails::default(),
            )?;
            assert_eq!(shown["width"], baseline["width"]);
            assert_eq!(shown["height"], baseline["height"]);
            assert_eq!(shown["data"] == baseline["data"], expected == 200);
        }
        assert_eq!(browser.history.url.as_deref(), Some(URL));
        Ok(())
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to a libweb-render with nativeScrollCommand"]
    fn packaged_engine_keyboard_scroll_uses_the_current_layout() -> Result<(), Box<dyn Error>> {
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = Engine::open(Path::new(&library))?;
        let mut page = engine.session()?;
        let document = Document::embedded(
            "<style>body{margin:0}div{height:600px}</style><div></div><a href='/below'>Bottom</a>",
            URL,
        );
        let mut browser = navigation::Browser::open(&mut page, URL, Some(1))?;
        let clipboard = Clipboard(RefCell::default());
        let viewport = Viewport::unscaled(SIZE);
        let full = frame_with_shell(
            &mut page,
            &document,
            &json!([]),
            viewport,
            browser.shell(),
            Some(-4000),
            FrameDetails::default(),
        )?["scrollPosition"]
            .as_u64()
            .ok_or("missing wheel scroll limit")?;
        assert!(full > u64::from(SIZE[1]));
        let mut offset = 0;
        for (mac, linux, modifiers, expected) in [
            (121, 1_073_741_902, 0, None),
            (49, 32, 1, Some(0)),
            (119, 1_073_741_901, 0, Some(full)),
            (115, 1_073_741_898, 0, Some(0)),
            (125, 1_073_741_905, 0, Some(80)),
            (126, 1_073_741_906, 0, Some(0)),
        ] {
            let event = viewport_key_event(mac, linux, modifiers);
            let effect = browser
                .address_input(&mut page, URL, URL, &event, &clipboard)?
                .and_then(|outcome| outcome.scroll_command)
                .ok_or("missing scroll command")?;
            let frame = frame_with_shell(
                &mut page,
                &document,
                &json!([]),
                viewport,
                browser.shell(),
                None,
                FrameDetails {
                    scroll_command: Some(effect),
                    ..FrameDetails::default()
                },
            )?;
            let next = frame["scrollPosition"]
                .as_u64()
                .ok_or("missing keyboard scroll position")?;
            if let Some(expected) = expected {
                assert_eq!(next, expected);
            } else {
                assert!(next > offset && next < full);
            }
            offset = next;
            browser.rendered_scroll(Some(next));
        }
        let focus = Event {
            kind: 10,
            a: 9,
            ..Event::default()
        };
        browser.address_input(&mut page, URL, URL, &focus, &clipboard)?;
        assert!(browser.address_focused());
        let home = viewport_key_event(115, 1_073_741_898, 0);
        let outcome = browser.address_input(&mut page, URL, URL, &home, &clipboard)?;
        assert!(outcome.is_none_or(|outcome| outcome.scroll_command.is_none()));
        Ok(())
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
        assert_eq!(browser.pointer_at(&mut page, [x, y])?, 0);
        assert_eq!(
            page.native_link_hit(after_frame, x, y)?["href"],
            "https://example.net/"
        );

        browser.rendered_scroll(Some(position));
        assert_eq!(browser.displayed_shell().unwrap()["scroll"], 0);
        browser.shown(after_frame, SIZE);
        assert_eq!(browser.displayed_shell().unwrap()["scroll"], position);
        assert_eq!(browser.pointer_at(&mut page, [x, y])?, 1);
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
            let due = wake
                .presentation
                .next_wake
                .expect("next title fixture timer");
            let turn = tab.page.call(
                "",
                &json!({"op":"scriptSession","action":"advance","session":session,
                    "ms":due.saturating_sub(wake.presentation.clock)}),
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
    fn packaged_engine_keeps_history_and_scrolled_links_per_tab() -> Result<(), Box<dyn Error>> {
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = Engine::open(Path::new(&library))?;
        let viewport = Viewport::unscaled([900, 360]);
        let make_tab =
            |start: &'static str, next: &'static str, html| -> Result<Tab<'_>, Box<dyn Error>> {
                let mut tab = Tab::new(
                    &engine,
                    engine.session()?,
                    Document::embedded("", start),
                    Some(0),
                    true,
                    viewport,
                )?;
                let browser = tab.browser.as_mut().expect("browser tab");
                browser.committed(
                    &mut tab.page,
                    next,
                    navigation::Destination {
                        url: next.to_owned(),
                        page: None,
                        profile_edit: None,
                        history: None,
                        initiator: start.to_owned(),
                        post: None,
                        local_file: None,
                        prepared_page: None,
                    },
                )?;
                tab.document = Document::embedded(html, next);
                Ok(tab)
            };
        let mut tabs = vec![
            make_tab(
                "https://example.org/a",
                "https://example.org/a2",
                "<style>body{margin:0}div{height:600px}a{display:block;height:60px}</style>\
                 <div></div><a href='https://example.org/a3'>A link</a><div></div>",
            )?,
            make_tab(
                "https://example.org/b",
                "https://example.org/b2",
                "<style>body{margin:0}div{height:600px}a{display:block;height:60px}</style>\
                 <div></div><a href='https://example.org/b3'>B link</a><div></div>",
            )?,
        ];
        let publish = |tab: &mut Tab<'_>, motion, offset, href| -> Result<(), Box<dyn Error>> {
            let browser = tab.browser.as_mut().expect("browser tab");
            let shell = browser.shell().expect("tab controls");
            let chrome = tab.page.call(
                "",
                &json!({"op":"shellInfo","shell":shell,"width":viewport.size[0]}),
                viewport.size,
            )?["full"]
                .as_i64()
                .ok_or("missing chrome height")?;
            let frame = frame_with_shell(
                &mut tab.page,
                &tab.document,
                &tab.commands,
                viewport,
                Some(shell),
                motion,
                FrameDetails {
                    link_frame: Some(browser.link_frame()),
                    ..FrameDetails::default()
                },
            )?;
            assert_eq!(frame["scrollPosition"], offset);
            browser.rendered_scroll(frame["scrollPosition"].as_u64());
            let token = frame["nativeLinkFrame"]
                .as_u64()
                .ok_or("missing link frame")?;
            browser.shown(token, viewport.size);
            let y = i32::try_from(chrome + 610 - offset)?;
            assert_eq!(tab.page.native_link_hit(token, 15, y)?["href"], href);
            assert!(tab.page.native_link_hit(token, 15, y - 70)?.is_null());
            Ok(())
        };
        sync_tab_strip(&mut tabs, 0);
        publish(&mut tabs[0], Some(-410), 410, "https://example.org/a3")?;

        let clipboard = Clipboard(RefCell::new(String::new()));
        for (active, index, motion, offset, href, previous) in [
            (
                0,
                1,
                Some(-475),
                475,
                "https://example.org/b3",
                "https://example.org/b",
            ),
            (
                1,
                0,
                None,
                410,
                "https://example.org/a3",
                "https://example.org/a",
            ),
            (
                0,
                1,
                None,
                475,
                "https://example.org/b3",
                "https://example.org/b",
            ),
        ] {
            let tab = &mut tabs[active];
            let browser = tab.browser.as_mut().expect("browser tab");
            let mut intent = None;
            for kind in [2, 4] {
                let event = Event {
                    kind,
                    a: if index == 0 { 20 } else { 220 },
                    b: 12,
                    flags: 1 << 8,
                    ..Event::default()
                };
                intent = browser
                    .address_input(
                        &mut tab.page,
                        &tab.document.url,
                        &tab.document.base_url,
                        &event,
                        &clipboard,
                    )?
                    .and_then(|outcome| outcome.tab);
            }
            let actual = apply_tab_intent(
                &engine,
                &mut tabs,
                intent.expect("tab click"),
                viewport,
                None,
                &settings::Preferences::default(),
                &mut Vec::new(),
            )?;
            assert_eq!(actual, Some(index));
            sync_tab_strip(&mut tabs, index);
            let tab = &mut tabs[index];
            publish(tab, motion, offset, href)?;
            let browser = tab.browser.as_mut().expect("browser tab");
            assert!(!browser.history.can_forward);
            assert_eq!(browser.command(&mut tab.page, 6)?["url"], previous);
        }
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
        let active = apply_tab_intent(
            &engine,
            &mut tabs,
            open,
            viewport,
            None,
            &settings::Preferences::default(),
            &mut Vec::new(),
        )?
        .expect("window still open");
        assert_eq!(active, 1);
        assert_eq!(tabs[1].document.url, "foafnaut://newtab");
        assert!(tabs[1].document.html.contains("href=\"foafnaut://settings\""));
        assert!(tabs[1].document.html.contains("action=\"foafnaut://sparql\""));
        let shell = tabs[1].browser.as_ref().unwrap().shell().unwrap();
        assert_eq!(shell["focused"], true);
        assert_eq!(shell["canBack"], false);
        publish(&mut tabs, 1)?;
        let shell = tabs[1].browser.as_ref().unwrap().shell().unwrap();
        assert_eq!(
            shell["tabs"],
            json!([{"title":"First tab"},{"title":"New tab"}])
        );
        assert_eq!(shell["active"], 1);
        // Select the already loaded tab. Its own document, title and history remain live.
        assert!(send(&mut tabs[1], pointer(2, 24, 12))?.is_none());
        let select = send(&mut tabs[1], pointer(4, 24, 12))?.expect("select by click");
        let active = apply_tab_intent(
            &engine,
            &mut tabs,
            select,
            viewport,
            None,
            &settings::Preferences::default(),
            &mut Vec::new(),
        )?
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
                    &link_event(2),
                    false,
                    None,
                )?
                .is_none()
        );
        let Some(navigation::LinkAction::Tab(background)) = browser.input(
            page,
            "https://example.org/",
            "https://example.org/",
            &link_event(4),
            false,
            None,
        )?
        else {
            return Err("missing Lean background-tab action".into());
        };
        assert_eq!(
            background.destination.as_ref().unwrap().url,
            "https://example.net/"
        );
        let active = apply_tab_intent(
            &engine,
            &mut tabs,
            background,
            viewport,
            None,
            &settings::Preferences::default(),
            &mut Vec::new(),
        )?
        .expect("window still open");
        assert_eq!(active, 0);
        assert!(tabs[2].pending.is_some());
        assert!(tabs[0].pending.is_none());
        publish(&mut tabs, active)?;
        // Clicking the active tab's close control selects its right-hand neighbour.
        assert!(send(&mut tabs[0], pointer(2, 170, 12))?.is_none());
        let close = send(&mut tabs[0], pointer(4, 170, 12))?.expect("close tab click");
        let active = apply_tab_intent(
            &engine,
            &mut tabs,
            close,
            viewport,
            None,
            &settings::Preferences::default(),
            &mut Vec::new(),
        )?
        .expect("window still open");
        assert_eq!(active, 0);
        assert_eq!(tabs[0].document.url, "foafnaut://newtab");
        assert!(tabs[1].pending.is_some());
        publish(&mut tabs, active)?;
        let close = send(&mut tabs[0], command(11))?.expect("close second tab command");
        apply_tab_intent(
            &engine,
            &mut tabs,
            close,
            viewport,
            None,
            &settings::Preferences::default(),
            &mut Vec::new(),
        )?
        .expect("window still open");
        publish(&mut tabs, 0)?;
        let open = send(&mut tabs[0], command(10))?.expect("new tab command");
        let active = apply_tab_intent(
            &engine,
            &mut tabs,
            open,
            viewport,
            None,
            &settings::Preferences::default(),
            &mut Vec::new(),
        )?
        .expect("window still open");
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
        let active = apply_tab_intent(
            &engine,
            &mut tabs,
            select,
            viewport,
            None,
            &settings::Preferences::default(),
            &mut Vec::new(),
        )?
        .expect("window still open");
        assert_eq!(active, 0);
        publish(&mut tabs, active)?;
        let close = send(&mut tabs[0], command(11))?.expect("close tab command");
        apply_tab_intent(
            &engine,
            &mut tabs,
            close,
            viewport,
            None,
            &settings::Preferences::default(),
            &mut Vec::new(),
        )?
        .expect("window still open");
        publish(&mut tabs, 0)?;
        let close = send(&mut tabs[0], command(11))?.expect("last-tab close command");
        assert!(
            apply_tab_intent(
                &engine,
                &mut tabs,
                close,
                viewport,
                None,
                &settings::Preferences::default(),
                &mut Vec::new(),
            )?
            .is_none()
        );
        Ok(())
    }
}
