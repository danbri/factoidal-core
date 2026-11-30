mod document;
mod engine;
mod gpu;
mod http1;
mod navigation;
mod network;
#[cfg(test)]
mod socket_http1;
#[cfg(test)]
mod tls;
mod window;

use std::error::Error;
use std::future::Future;
use std::path::Path;
use std::pin::Pin;
use std::task::{Context, Poll, Waker};
use std::time::{Duration, Instant};

use document::Document;
use engine::{DeviceLimits, Engine, FontRequest, Session};
use gpu::{Gpu, Scene};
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
    start_document(
        page,
        &Document::embedded(html, URL),
        1,
        Viewport::unscaled(size),
    )?
    .ok_or_else(|| "the engine declined to run the fixture scripts".into())
}

fn start_document(
    page: &mut Session<'_>,
    document: &Document,
    scripts: u64,
    viewport: Viewport,
) -> Result<Option<Value>, Box<dyn Error>> {
    let plan = page.call(
        "",
        &json!({"op":"scriptPlan","setting":"","scripts":scripts,"host":"native"}),
        viewport.size,
    )?;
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
        "engine":plan["engine"]
    });
    viewport.apply_script_viewport(&mut start);
    viewport.apply_script_layout(document, &mut start);
    let turn = document.request(page, &start, viewport.size)?;
    check_turn(&turn)?;
    Ok(Some(turn))
}

fn check_turn(turn: &Value) -> Result<(), Box<dyn Error>> {
    if turn["session"].as_u64().is_none() || turn["errors"] != json!([]) {
        return Err(format!("script turn failed: {turn}").into());
    }
    Ok(())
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
        check_turn(&turn)?;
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
    frame_with_shell(page, document, commands, Viewport::unscaled(size), None)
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

fn frame_with_shell(
    page: &mut Session<'_>,
    document: &Document,
    commands: &Value,
    viewport: Viewport,
    shell: Option<Value>,
) -> Result<Value, Box<dyn Error>> {
    prepare_fonts(page, document, commands, viewport, shell.as_ref())?;
    let mut request = json!({"url":document.url,"commands":commands,"checks":false});
    viewport.apply_scale(&mut request);
    if let Some(shell) = shell {
        request["shell"] = shell;
    }
    let answer = document.request(page, &request, viewport.size)?;
    if answer["data"].as_array().is_none_or(Vec::is_empty) {
        return Err("native engine returned no scene data".into());
    }
    Ok(answer)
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
        Document::embedded(html, URL),
        Some(1),
        false,
    )
}

type PageLoad<'a> = Pin<Box<dyn Future<Output = Result<LoadedPage<'a>, Box<dyn Error>>> + 'a>>;

struct LoadedPage<'a> {
    document: Document,
    session: Session<'a>,
    destination: navigation::Destination,
}

async fn load_page<'a>(
    engine: &'a Engine,
    destination: navigation::Destination,
) -> Result<LoadedPage<'a>, Box<dyn Error>> {
    let mut session = engine.session()?;
    let document = if destination.url == document::BLANK_URL {
        Document::embedded("", document::BLANK_URL)
    } else {
        Document::navigate(
            engine,
            &mut session,
            &destination.url,
            &destination.initiator,
            true,
        )
        .await?
    };
    Ok(LoadedPage {
        document,
        session,
        destination,
    })
}

fn show_document<'a>(
    engine: &'a Engine,
    mut page: Session<'a>,
    window_library: &Path,
    mut document: Document,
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
    let mut browser = (chrome || document.remote)
        .then(|| {
            navigation::Browser::open(&mut page, &document.url, chrome.then_some(backing_scale))
        })
        .transpose()?;
    if let Some(browser) = &browser {
        window.set_history(browser.history.can_back, browser.history.can_forward);
    }
    let page_size = browser
        .as_ref()
        .map_or(Ok(size), |browser| browser.page_size(&mut page, size))?;
    let scripts = match known_scripts {
        Some(count) => count,
        None => document.script_count(&mut page, size)?,
    };
    let start = start_document(
        &mut page,
        &document,
        scripts,
        Viewport {
            size: page_size,
            backing_scale,
        },
    )?;
    let mut scripting = start
        .as_ref()
        .map(|turn| Wake::new(turn).map(|wake| (turn["session"].clone(), wake)))
        .transpose()?;
    let mut commands = start
        .as_ref()
        .map_or_else(|| Value::Array(Vec::new()), |turn| turn["commands"].clone());
    let mut dirty = true;
    let mut down = false;
    let mut last_pointer = None;
    let mut frame = 0u64;
    let mut queued_releases = Vec::new();
    let mut pending: Option<PageLoad<'a>> = None;
    let mut context = Context::from_waker(Waker::noop());

    loop {
        let mut retry_present = false;
        if dirty {
            let frame_start = measure.then(Instant::now);
            let shell = browser.as_ref().and_then(navigation::Browser::shell);
            let viewport = Viewport {
                size,
                backing_scale,
            };
            let mut frame_answer =
                frame_with_shell(&mut page, &document, &commands, viewport, shell)?;
            let links = if browser.is_some() {
                frame_answer["webRender"]["links"].take()
            } else {
                Value::Null
            };
            let scene: Scene = serde_json::from_value(frame_answer)?;
            let presented = gpu.present(engine, scene)?;
            if presented && let Some(browser) = &mut browser {
                browser.shown(links, size);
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
        window.wait_and_pump(wait);
        let mut destination = None;
        while let Some(mut event) = window.next() {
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
                let scale_changed = next_scale != backing_scale;
                if next != size || scale_changed {
                    size = next;
                    backing_scale = next_scale;
                    if let Some(chrome) =
                        browser.as_mut().and_then(|browser| browser.chrome.as_mut())
                    {
                        chrome.set_scale(backing_scale);
                    }
                    if let Some((session, wake)) = &mut scripting {
                        let page_size = browser
                            .as_ref()
                            .map_or(Ok(size), |browser| browser.page_size(&mut page, size))?;
                        let mut request = json!({
                            "op":"scriptSession","action":"resize","session":session,
                        });
                        let viewport = Viewport {
                            size: page_size,
                            backing_scale,
                        };
                        viewport.apply_script_viewport(&mut request);
                        if scale_changed {
                            viewport.apply_script_layout(&document, &mut request);
                        }
                        let resize = page.call("", &request, page_size)?;
                        check_turn(&resize)?;
                        wake.observe(&resize)?;
                        if let Some(updated) = resize.get("commands") {
                            commands = updated.clone();
                        }
                    }
                    dirty = true;
                }
                continue;
            }
            if let Some(browser) = &mut browser {
                if let Some(outcome) = browser.address_input(
                    &mut page,
                    &document.url,
                    &document.base_url,
                    &event,
                    &window,
                )? {
                    dirty |= outcome.redraw;
                    if outcome.destination.is_some() {
                        destination = outcome.destination;
                    }
                    if outcome.consumed {
                        if event.kind != 4 || !down {
                            continue;
                        }
                        // A page drag released over chrome ends without a page click.
                        event.kind = 14;
                    }
                }
                if pending.is_none() && destination.is_none() && !matches!(event.kind, 3 | 9) {
                    destination =
                        browser.input(&mut page, &document.url, &document.base_url, &event)?;
                }
            }
            let Some((session, wake)) = &mut scripting else {
                continue;
            };
            // Both platform bridges send committed Unicode scalars as event 9.
            // The engine decides focus, default editing and event dispatch.
            if event.kind == 9 {
                if let Ok(scalar) = u32::try_from(event.a)
                    && let Some(text) = char::from_u32(scalar)
                {
                    let turn = page.call(
                        "",
                        &json!({
                            "op":"scriptSession","action":"key","session":session,
                            "text":text.to_string()
                        }),
                        size,
                    )?;
                    check_turn(&turn)?;
                    wake.observe(&turn)?;
                    if let Some(updated) = turn.get("commands") {
                        commands = updated.clone();
                        dirty = true;
                    }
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
                if let Some(shell) = browser.as_ref().and_then(navigation::Browser::shell) {
                    request["shell"] = shell;
                }
                document.request(&mut page, &request, size)?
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
            let turn = page.call("", &request, size)?;
            check_turn(&turn)?;
            wake.observe(&turn)?;
            if let Some(updated) = turn.get("commands") {
                commands = updated.clone();
                dirty = true;
                if measure && kind == "up" {
                    queued_releases.push(event.time);
                }
            }
        }
        if let Some(destination) = destination {
            if let Some(chrome) = browser.as_mut().and_then(|browser| browser.chrome.as_mut()) {
                chrome.navigation_started();
            }
            pending = Some(Box::pin(load_page(engine, destination)));
        }
        if let Some(load) = &mut pending
            && let Poll::Ready(result) = load.as_mut().poll(&mut context)
            && let Some(browser) = &mut browser
        {
            pending = None;
            let result = result.and_then(|mut next| {
                // The window may have been resized while the transfer was pending.
                let scripts = next.document.script_count(&mut next.session, size)?;
                let page_size = browser.page_size(&mut next.session, size)?;
                let viewport = Viewport {
                    size: page_size,
                    backing_scale,
                };
                let scripting =
                    start_document(&mut next.session, &next.document, scripts, viewport)?;
                Ok((next, scripting))
            });
            match result {
                Ok((mut next, initial_turn)) => {
                    browser.committed(&mut next.session, &next.document.url, next.destination)?;
                    window.set_history(browser.history.can_back, browser.history.can_forward);
                    document = next.document;
                    page = next.session;
                    scripting = initial_turn
                        .as_ref()
                        .map(|turn| Wake::new(turn).map(|wake| (turn["session"].clone(), wake)))
                        .transpose()?;
                    commands = initial_turn
                        .map_or_else(|| Value::Array(Vec::new()), |turn| turn["commands"].clone());
                    dirty = true;
                    down = false;
                    last_pointer = None;
                    queued_releases.clear();
                }
                Err(error) => eprintln!("Foafnaut navigation failed: {error}"),
            }
        }
        if let Some((session, wake)) = &mut scripting
            && let Some(turn) = wake.advance(&mut page, session, size)?
            && let Some(updated) = turn.get("commands")
        {
            commands = updated.clone();
            dirty = true;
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
    show_document(&engine, page, window, document, None, true)
}

fn open_url(
    library: &Path,
    url: &str,
    window: Option<&Path>,
    chrome: bool,
) -> Result<(), Box<dyn Error>> {
    let engine = Engine::open(library)?;
    let mut page = engine.session()?;
    let document = pollster::block_on(Document::navigate(&engine, &mut page, url, "", false))?;
    show_or_check(&engine, page, document, window, chrome)
}

fn show_or_check<'a>(
    engine: &'a Engine,
    mut page: Session<'a>,
    document: Document,
    window: Option<&Path>,
    chrome: bool,
) -> Result<(), Box<dyn Error>> {
    if let Some(window) = window {
        return show_document(engine, page, window, document, None, chrome);
    }
    let scripts = document.script_count(&mut page, SIZE)?;
    let first = start_document(&mut page, &document, scripts, Viewport::unscaled(SIZE))?;
    let empty_commands = Value::Array(Vec::new());
    let commands = first
        .as_ref()
        .map_or(&empty_commands, |turn| &turn["commands"]);
    let scene = frame_at(&mut page, &document, commands, SIZE)?;
    println!(
        "{}",
        json!({
            "url": document.url,
            "scriptRan": first.is_some(),
            "logs": first.as_ref().map(|turn| &turn["logs"]),
            "stylesheets": document.stylesheet_count(),
            "externalScripts": document.scripts.len(),
            "images": document.image_count(),
            "sceneFloats": scene["data"].as_array().map(Vec::len)
        })
    );
    Ok(())
}

fn main() -> Result<(), Box<dyn Error>> {
    const USAGE: &str = "Usage: foafnaut-native-desktop LIBWEB_RENDER [--check-render-plan | --check-audio | --check-file HTML_FILE | --check-url URL | --window LIBNATIVE_WINDOW [--audio | --file HTML_FILE | --url URL | --browser [URL]]]";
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

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the packaged libweb-render"]
    fn packaged_engine_keeps_css_pixels_at_native_backing_scales() -> Result<(), Box<dyn Error>> {
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = Engine::open(Path::new(&library))?;
        check_viewport(&engine)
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
        )?;
        assert_eq!(browser.page_size(&mut page, SIZE)?, [480, 201]);
        assert_ne!(flat["data"], framed["data"]);
        assert_eq!(framed["height"], SIZE[1]);
        browser.shown(framed["webRender"]["links"].clone(), SIZE);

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
}
