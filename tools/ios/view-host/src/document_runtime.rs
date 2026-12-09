//! The startup and input transport of one immutable UIKit document.

use std::time::Instant;

use bubblepop_native_core::script_network::{TIMEOUT, finish_script_turn, net_turn};

use bubblepop_native_core::document::DocumentInputs;
use bubblepop_native_core::input::FirstFrameInput;
use bubblepop_native_core::query::EngineQuery;
use bubblepop_native_core::runtime::{
    DocumentStartup, RuntimePreferences, RuntimeViewport, SessionStartPlan, StartupInspection,
    default_input_start, document_runtime_start, loaded_document_start, session_start_request,
    validate_complete_turn,
};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::Result;

#[derive(Debug, Deserialize, PartialEq, Serialize)]
pub(super) struct TouchInput {
    kind: u32,
    flags: u32,
    phase: String,
    x: f64,
    y: f64,
    // UIKit supplies the original uptime timestamp as a round-trip decimal string.
    timestamp: String,
    scripted: bool,
    actions: Vec<Value>,
    /// The page scroll of the frame on the screen, CSS pixels down (`with_scroll`); none when
    /// the page is at its top or the host does not scroll it.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    scroll: Option<u64>,
}

impl TouchInput {
    /// The page viewport starts `points` CSS pixels below the view when the engine draws the
    /// browser chrome above it (`shellInfo` `full`, divided by the zoom). The action steps with
    /// origin `viewport` are moved up by that height; `x` and `y` stay view positions, as the
    /// presented link frame uses them.
    /// The page that the person sees is scrolled `points` CSS pixels down (the browser shell's
    /// scroll of the frame on the screen, divided by the zoom). The engine's script session
    /// does not scroll its page: it adds this to the viewport point of each step to find the
    /// element (`scroll` of the `actions` request, `PageEvents.hitAt`). Without it a tap on a
    /// scrolled page hit the element at that point of the page's top (moto g06, 2026-12-08: a
    /// tap on the Settings pod field gave no focus; issue 1518).
    pub fn with_scroll(mut self, points: f64) -> Self {
        self.scroll = (points.is_finite() && points >= 0.5).then(|| points.round() as u64);
        self
    }

    pub fn below_chrome(mut self, points: f64) -> Self {
        if !(points.is_finite() && points > 0.0) {
            return self;
        }
        for source in &mut self.actions {
            let Some(steps) = source["actions"].as_array_mut() else {
                continue;
            };
            for step in steps {
                if step["origin"] == "viewport"
                    && let Some(y) = step["y"].as_f64()
                {
                    step["y"] = json!((y - points).round() as i64);
                }
            }
        }
        self
    }
}

#[derive(Clone, Copy)]
pub(super) struct LinkFrame {
    pub token: u64,
    /// Device pixels per UIKit point of this particular frame.
    pub scale: f64,
}

#[derive(Default)]
pub(super) struct PresentedLinks(Option<LinkFrame>);

impl PresentedLinks {
    pub fn token(&self) -> u64 {
        self.0.map_or(0, |frame| frame.token)
    }

    pub fn shown(&self) -> bool {
        self.0.is_some()
    }

    /// Device pixels per UIKit point of the presented frame.
    pub fn scale(&self) -> Option<f64> {
        self.0.map(|frame| frame.scale)
    }

    pub fn observe(&mut self, candidate: LinkFrame, submitted: bool, satisfied: bool) {
        if submitted || (satisfied && self.shown()) {
            self.0 = Some(candidate);
        }
    }

    fn hit(&self, page: &mut impl EngineQuery, event: &TouchInput) -> Result<bool> {
        let Some(frame) = self.0.filter(|_| event.kind == 2) else {
            return Ok(false);
        };
        let hit = page.call(
            "",
            &json!({
                "op":"nativeLinkHit", "frame":frame.token,
                "x":event.x * frame.scale, "y":event.y * frame.scale,
            }),
            [1, 1],
        )?;
        if hit.is_null() {
            return Ok(false);
        }
        if hit["href"].is_string() && hit["sourceNode"].as_u64().is_some() {
            return Ok(true);
        }
        Err("malformed native link hit".into())
    }
}

#[derive(Default)]
pub(super) struct DocumentRuntime {
    url: String,
    preferences: RuntimePreferences,
    instructions_per_ms: u32,
    startup: Option<DocumentStartup>,
    last_viewport: Option<RuntimeViewport>,
    script_session: Option<u64>,
    first_input: FirstFrameInput<TouchInput>,
    /// The subresources of a document loaded from the network (`subresources.rs`); None for the
    /// bundled document and the engine's built-in pages.
    resources: Option<crate::subresources::Resources>,
    /// Script network of a network document (`script_network.rs`); None for the bundled
    /// document and the engine's built-in pages, whose start requests have no `network`.
    network: Option<crate::script_network::ScriptNetwork>,
    /// The saved Boring mode of the browser (`BrowserView`), None outside browser mode. A
    /// session start passes it, with `platform: "ios"`, as facts in its `layout`; the engine
    /// decides from them whether the page's viewport `meta` sets the layout width
    /// (`WebScripts.viewportMetaOn`), for its scripts as for its frames.
    boring_mode: Option<bool>,
}

/// The layout facts of this host: the platform and the saved Boring mode. The engine decides
/// what they change (`WebScripts.viewportMetaOn`); the host only reports them.
pub(super) fn layout_facts(request: &mut Value, boring_mode: bool) {
    request["platform"] = json!(<crate::browser_host::IosHost as bubblepop_native_core::navigation::Host>::PLATFORM);
    request["boringMode"] = json!(boring_mode);
}

#[derive(Serialize)]
pub(super) struct TouchTurn {
    event: TouchInput,
    #[serde(skip_serializing_if = "Option::is_none")]
    start: Option<TouchStart>,
    #[serde(skip_serializing_if = "Option::is_none")]
    turn: Option<Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    error: Option<String>,
    ms: f64,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct TouchStart {
    turn: Value,
    /// Elapsed time from entry to admission, before actions or later queued touches.
    after_ms: u64,
}

impl DocumentRuntime {
    pub fn url(&self) -> &str {
        &self.url
    }

    /// The address of the next document, before `load` (the font request before its scripts
    /// start reads it: `bpk_view_document_start`).
    pub fn set_url(&mut self, url: &str) {
        self.url = if url.is_empty() { "about:blank" } else { url }.to_owned();
    }

    /// The page script engine chosen in Settings ("" for the engine's default); it applies to
    /// the next document start (`scriptPlan` `setting`).
    pub fn set_scripts(&mut self, scripts: &str) {
        scripts.clone_into(&mut self.preferences.scripts);
    }

    /// The browser's saved Boring mode; it applies to the next document start.
    pub fn set_boring_mode(&mut self, boring_mode: Option<bool>) {
        self.boring_mode = boring_mode;
    }

    pub fn session(&self) -> Option<u64> {
        self.script_session
    }

    /// A runtime for a network document with its loaded subresources: its requests carry the
    /// desktop's fields for network documents (`resources`, `liberal`, `heldImages`, ...).
    pub fn with_resources(resources: crate::subresources::Resources) -> Self {
        Self { resources: Some(resources), ..Self::default() }
    }

    /// Offers script network to the page (`network`, `nativeWorkerScripts` in the start
    /// request, as the desktop's `start_document_session` for a remote document).
    pub fn with_network(mut self, network: crate::script_network::ScriptNetwork) -> Self {
        self.network = Some(network);
        self
    }

    /// True while a script request waits, runs or has a reply for the engine.
    pub fn network_pending(&self) -> bool {
        self.network.as_ref().is_some_and(crate::script_network::ScriptNetwork::pending)
    }

    /// Answers the synchronous effects of a turn (`netSync`) through the transport, as the
    /// desktop's `finish_document_turn`, and takes its `netRequests` and `netCancels`. A turn
    /// of a document without script network is given back as it is.
    pub fn finish_turn(&mut self, page: &mut impl EngineQuery, turn: Value, size: [u32; 2])
    -> Result<Value> {
        let Some(network) = self.network.as_mut() else {
            return Ok(turn);
        };
        let turn = if turn.get("netSync").is_some() {
            let deadline = Instant::now() + TIMEOUT;
            let network = &*network;
            finish_script_turn(
                turn,
                |request| page.call("", &request, size),
                |wire| network.answer_now(wire, deadline),
            )?
        } else {
            turn
        };
        network.observe(&turn);
        Ok(turn)
    }

    /// A `net` turn with the replies that came since the last one (the desktop's
    /// `ScriptWake::turn`), or None when there is none. `advance` is the page time since the
    /// session's clock, as in a presentation turn.
    pub fn network_turn(&mut self, page: &mut impl EngineQuery, advance: u64, size: [u32; 2])
    -> Result<Option<Value>> {
        let (Some(session), Some(network)) = (self.script_session, self.network.as_mut()) else {
            return Ok(None);
        };
        let replies = network.collect();
        if replies.is_empty() {
            return Ok(None);
        }
        let turn = page.call("", &net_turn(&json!(session), replies, advance), size)?;
        let turn = self.finish_turn(page, turn, size)?;
        validate_turn(&turn, Some(session), false)?;
        Ok(Some(turn))
    }

    /// One key of the soft or hardware keyboard for the page's focused text control (issue
    /// https://github.com/danbri/factoidal-core/issues/1473): `key` has `text` (committed text) or
    /// `mac` (the desktop key code of `browser_host::field_key`) with `modifiers`. The engine
    /// edits the control, fires its events, and submits its form for Enter
    /// (`WebScripts` action `key`). None when the document has no script session.
    pub fn key(&mut self, page: &mut impl EngineQuery, key: &Value, size: [u32; 2]) -> Result<Option<Value>> {
        let Some(session) = self.script_session else {
            return Ok(None);
        };
        let mut request = json!({"op":"scriptSession", "action":"key", "session":session});
        for field in ["text", "mac", "modifiers"] {
            if let Some(value) = key.get(field) {
                request[field] = value.clone();
            }
        }
        let turn = page.call("", &request, size)?;
        let turn = self.finish_turn(page, turn, size)?;
        validate_turn(&turn, Some(session), false)?;
        Ok(Some(turn))
    }

    pub fn inputs<'a>(&'a self, source: &'a str) -> DocumentInputs<'a> {
        if let Some(resources) = &self.resources {
            return DocumentInputs {
                runtime_render: self.startup.as_ref().map(|startup| &startup.plan.render),
                ..resources.inputs(source, &self.url)
            };
        }
        DocumentInputs {
            source,
            url: &self.url,
            runtime_render: self.startup.as_ref().map(|startup| &startup.plan.render),
            ..DocumentInputs::default()
        }
    }

    pub fn frame_request(&self, mut request: Value, links: &PresentedLinks) -> Result<Value> {
        if !request.is_object() {
            return Err("iOS frame request is not an object".into());
        }
        request["url"] = json!(self.url());
        request["nativeLinkFrame"] = json!(links.token());
        // Only the options are needed here. The binary frame call borrows the
        // original UIKit source directly, without another UTF-8 scan or copy.
        Ok(self.inputs("").prepare_owned_request(request))
    }

    pub fn load(
        &mut self,
        page: &mut impl EngineQuery,
        source: &str,
        url: &str,
        permit_audio: bool,
        instructions_per_ms: u32,
        viewport: RuntimeViewport,
    ) -> Result<Option<Value>> {
        self.url = if url.is_empty() { "about:blank" } else { url }.to_owned();
        if let Some(network) = self.network.as_mut() {
            network.clear();
        }
        self.preferences.permit_audio = permit_audio;
        self.instructions_per_ms = instructions_per_ms;
        self.last_viewport = Some(viewport);
        let inputs = self.inputs(source);
        let inspection = inputs.request(
            page,
            &json!({"op":"inspect", "url":inputs.url, "zoomUnit":viewport.zoom_unit}),
            viewport.size,
        )?;
        let loaded = loaded_document_start(
            page,
            inputs,
            self.preferences.clone(),
            None,
            StartupInspection::from_reply(&inspection)?,
            viewport,
        )?;
        self.startup = Some(loaded.startup);
        loaded
            .session
            .map(|plan| self.start(page, source, &plan, viewport))
            .transpose()
    }

    pub fn needs_resize(&self, viewport: RuntimeViewport) -> bool {
        self.startup.is_some()
            && self.script_session.is_none()
            && self.last_viewport != Some(viewport)
    }

    pub fn resize<'a>(
        &mut self,
        page: &mut impl EngineQuery,
        source: impl FnOnce() -> Result<&'a str>,
        viewport: RuntimeViewport,
        permit_audio: bool,
    ) -> Result<Option<Value>> {
        if !self.needs_resize(viewport) {
            return Ok(None);
        }
        let source = source()?;
        self.last_viewport = Some(viewport);
        self.preferences.permit_audio = permit_audio;
        document_runtime_start(page, self.inputs(source), viewport)?
            .map(|plan| self.start(page, source, &plan, viewport))
            .transpose()
    }

    fn start(
        &mut self,
        page: &mut impl EngineQuery,
        source: &str,
        plan: &SessionStartPlan,
        viewport: RuntimeViewport,
    ) -> Result<Value> {
        let inputs = self.inputs(source);
        let mut request = session_start_request(inputs, plan, &self.preferences, viewport)?;
        request["instructionsPerMs"] = json!(self.instructions_per_ms);
        // This host replays page WebGPU and WebGL commands (issue 1311; `FrameLoop::take_turn`).
        request["gpuReplay"] = json!(bubblepop_native_core::runtime::GPU_REPLAY_COMMANDS);
        if let Some(boring) = self.boring_mode {
            if !request["layout"].is_object() {
                request["layout"] = json!({});
            }
            layout_facts(&mut request["layout"], boring);
        }
        if let Some(resources) = &self.resources {
            // The classic scripts of a network document, as the desktop start request has them.
            request["resources"] = json!(resources.scripts);
        }
        if self.network.is_some() {
            request["network"] = json!(true);
            request["nativeWorkerScripts"] = json!(true);
            if let Some(resources) = &self.resources {
                resources.script_response_headers(&mut request);
            }
        }
        if self.preferences.permit_audio {
            eprintln!(
                "{{\"bubblepopAudio\":\"permit\",\"warning\":\"pages start real-time audio with no user activation\"}}"
            );
        }
        let start = inputs.request(page, &request, viewport.size)?;
        let start = self.finish_turn(page, start, viewport.size)?;
        validate_turn(&start, None, true)?;
        self.script_session = start["session"].as_u64();
        Ok(start)
    }

    pub fn admit<'a>(
        &mut self,
        page: &mut impl EngineQuery,
        source: impl Fn() -> Result<&'a str>,
        touch: Option<TouchInput>,
        links: &PresentedLinks,
        viewport: RuntimeViewport,
        permit_audio: bool,
    ) -> Result<Vec<TouchTurn>> {
        self.preferences.permit_audio = permit_audio;
        let submitted_at = Instant::now();
        let admitted =
            self.first_input
                .admit(links.shown(), touch.into_iter().collect(), |request| {
                    page.call("", request, viewport.size)
                })?;
        for diagnostic in admitted.diagnostics {
            eprintln!("BubblePopView input: {diagnostic}");
        }
        let mut turns = Vec::with_capacity(admitted.ready.len());
        for event in admitted.ready {
            let begin = Instant::now();
            let mut start = None;
            let turn = self.dispatch(page, &source, &event, links, viewport, |turn| {
                start = Some(TouchStart {
                    turn,
                    after_ms: u64::try_from(submitted_at.elapsed().as_millis()).unwrap_or(u64::MAX),
                });
            });
            let (turn, error) = match turn {
                Ok(turn) => (turn, None),
                Err(error) => (None, Some(error.to_string())),
            };
            turns.push(TouchTurn {
                event,
                start,
                turn,
                error,
                ms: begin.elapsed().as_secs_f64() * 1000.0,
            });
        }
        Ok(turns)
    }

    fn dispatch<'a>(
        &mut self,
        page: &mut impl EngineQuery,
        source: impl FnOnce() -> Result<&'a str>,
        event: &TouchInput,
        links: &PresentedLinks,
        viewport: RuntimeViewport,
        started: impl FnOnce(Value),
    ) -> Result<Option<Value>> {
        if self.script_session.is_none() {
            if self.startup.is_none() {
                // The loaded-document protocol must succeed before lazy input can start a realm.
                return Ok(None);
            }
            let source = source()?;
            let presented_link = links.hit(page, event)?;
            let plan = default_input_start(
                page,
                self.inputs(source),
                &serde_json::to_value(event)?,
                presented_link,
                viewport,
            )?;
            if let Some(plan) = plan {
                started(self.start(page, source, &plan, viewport)?);
            }
        }
        let Some(session) = self.script_session else {
            return Ok(None);
        };
        let turn = page.call("", &actions_request(session, viewport.zoom_unit, event), viewport.size)?;
        let turn = self.finish_turn(page, turn, viewport.size)?;
        validate_turn(&turn, Some(session), false)?;
        Ok(Some(turn))
    }
}

/// The `actions` request of one touch, with the page scroll of the frame on the screen.
fn actions_request(session: u64, zoom_unit: Option<u32>, event: &TouchInput) -> Value {
    let mut request = json!({
        "op":"scriptSession", "action":"actions", "session":session,
        "zoomUnit":zoom_unit, "actions":event.actions, "timestamp":event.timestamp,
    });
    if let Some(y) = event.scroll {
        request["scroll"] = json!({"x":0,"y":y});
    }
    request
}

pub(super) fn validate_turn(turn: &Value, session: Option<u64>, full: bool) -> Result<()> {
    validate_complete_turn(turn)?;
    if session.is_some() && turn["session"].as_u64() != session {
        return Err("script turn has the wrong session".into());
    }
    if full && !turn["commands"].is_array() {
        return Err("full script turn has no commands".into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::VecDeque;

    const SOURCE: &str = "<a href='/link'>Link</a><p>Static document</p>";
    const URL: &str = "https://example.test/page.html";
    const VIEWPORT: RuntimeViewport = RuntimeViewport {
        size: [900, 600],
        zoom_unit: Some(300),
        text_scale_percent: None,
    };

    #[derive(Default)]
    struct Page {
        answers: VecDeque<Value>,
        calls: Vec<(String, Value, [u32; 2])>,
    }

    impl EngineQuery for Page {
        fn call(&mut self, source: &str, request: &Value, size: [u32; 2]) -> Result<Value> {
            self.calls.push((source.to_owned(), request.clone(), size));
            self.answers
                .pop_front()
                .ok_or_else(|| format!("unexpected request: {request}").into())
        }
    }

    fn script_plan(run: bool) -> Value {
        json!({"engine":"bubblepop", "name":"BubblePopJS", "run":run,
            "marker":"engine marker", "notice":"engine notice", "diagnostics":[],
            "render":{"scripting":run, "scriptNotice":"engine notice"}})
    }

    fn input_plan(start: bool) -> Value {
        json!({"startSession":start,"engine":"bubblepop","inputOnly":true,"runPageScripts":false})
    }

    fn turn(clock: u64) -> Value {
        json!({"session":4, "clock":clock, "nextWake":null,"changed":false,
            "commands":[], "logs":[], "errors":[], "animated":[], "audio":[]})
    }

    fn touch(kind: u32, phase: &str, timestamp: &str, steps: Value) -> Value {
        json!({"kind":kind, "flags":0, "phase":phase, "x":10.25, "y":20.5,
            "timestamp":timestamp, "scripted":false,
            "actions":[{"type":"pointer","id":"touch1","parameters":{"pointerType":"touch"},
                "actions":steps}]})
    }

    fn down() -> Value {
        touch(
            2,
            "down",
            "53330.798297123452",
            json!([
                {"type":"pointerMove","origin":"viewport","x":10,"y":21},
                {"type":"pointerDown","button":0},
            ]),
        )
    }

    fn ready(ready: Value, waiting: Value) -> Value {
        json!({"ready":ready,"waiting":waiting,"refused":0,"diagnostics":[]})
    }

    fn load_static(page: &mut Page) -> Result<DocumentRuntime> {
        page.answers.extend([
            json!({"startupScripts":0}),
            script_plan(false),
            input_plan(false),
        ]);
        let mut runtime = DocumentRuntime::default();
        assert!(
            runtime
                .load(page, SOURCE, URL, false, 7000, VIEWPORT)?
                .is_none()
        );
        Ok(runtime)
    }

    #[test]
    fn static_startup_defers_the_realm_and_carries_lean_render_fields() -> Result<()> {
        let mut page = Page::default();
        let runtime = load_static(&mut page)?;
        assert_eq!(runtime.session(), None);
        assert_eq!(page.calls.len(), 3);
        assert_eq!(
            page.calls[0],
            (
                SOURCE.to_owned(),
                json!({"op":"inspect","url":URL,"zoomUnit":300}),
                VIEWPORT.size
            )
        );
        assert_eq!(
            page.calls[1].1,
            json!({"op":"scriptPlan","setting":"","scripts":0,"host":"native"})
        );
        assert_eq!(page.calls[2].0, SOURCE);
        assert_eq!(page.calls[2].1["op"], "documentRuntimePlan");
        assert_eq!(page.calls[2].1["scriptNotice"], "engine notice");
        assert_eq!(
            runtime.frame_request(json!({"animationTime":77}), &PresentedLinks::default())?,
            json!({"url":URL,"nativeLinkFrame":0,"animationTime":77,"scripting":false,
                "scriptNotice":"engine notice"})
        );
        Ok(())
    }

    #[test]
    fn missing_startup_inspection_cannot_be_bypassed_by_lazy_input() -> Result<()> {
        let mut page = Page::default();
        let mut runtime = DocumentRuntime::default();
        page.answers
            .push_back(json!({"scripts":[], "hasForm":false}));
        assert!(
            runtime
                .load(&mut page, SOURCE, URL, false, 7000, VIEWPORT)
                .is_err()
        );
        let mut links = PresentedLinks::default();
        links.observe(
            LinkFrame {
                token: 1,
                scale: 3.0,
            },
            true,
            true,
        );
        let turns = runtime.admit(
            &mut page,
            || Ok(SOURCE),
            Some(serde_json::from_value(down())?),
            &links,
            VIEWPORT,
            false,
        )?;
        assert!(turns[0].start.is_none() && turns[0].turn.is_none());
        let resized = RuntimeViewport {
            size: [960, 480],
            ..VIEWPORT
        };
        assert!(!runtime.needs_resize(resized));
        assert!(
            runtime
                .resize(&mut page, || panic!("no accepted startup"), resized, false)?
                .is_none()
        );
        assert_eq!(page.calls.len(), 1);
        assert_eq!(runtime.session(), None);
        Ok(())
    }

    #[test]
    fn a_changed_scaled_viewport_rechecks_css_and_keeps_the_startup_receipt() -> Result<()> {
        const SOURCE: &str = concat!(
            "<style>@keyframes motion{to{transform:translateX(80px)}}",
            "@media(min-width:400px){#box{animation:motion 1s linear forwards}}</style><div id=box></div>",
        );
        let initial = RuntimeViewport {
            size: [320, 240],
            zoom_unit: Some(100),
            text_scale_percent: None,
        };
        let same_css_width = RuntimeViewport {
            size: [640, 480],
            zoom_unit: Some(200),
            ..initial
        };
        let wider = RuntimeViewport {
            size: [960, 480],
            ..same_css_width
        };
        let mut refusal = script_plan(false);
        refusal["marker"] = json!("JS REFUSED");
        let mut page = Page::default();
        page.answers
            .extend([json!({"startupScripts":0}), refusal, input_plan(false)]);
        let mut runtime = DocumentRuntime::default();
        assert!(
            runtime
                .load(&mut page, SOURCE, URL, true, 7000, initial)?
                .is_none()
        );
        assert!(!runtime.needs_resize(initial));
        assert!(
            runtime
                .resize(&mut page, || panic!("same initial viewport"), initial, true)?
                .is_none()
        );
        assert_eq!(page.calls.len(), 3);

        assert!(runtime.needs_resize(same_css_width));
        page.answers.push_back(input_plan(false));
        assert!(
            runtime
                .resize(&mut page, || Ok(SOURCE), same_css_width, false)?
                .is_none()
        );
        assert_eq!(runtime.session(), None);
        assert!(!runtime.needs_resize(same_css_width));
        assert!(
            runtime
                .resize(
                    &mut page,
                    || panic!("same viewport drawable retry"),
                    same_css_width,
                    false
                )?
                .is_none()
        );
        assert_eq!(page.calls.len(), 4);

        assert!(runtime.needs_resize(wider));
        page.answers.extend([input_plan(true), turn(7)]);
        assert_eq!(
            runtime.resize(&mut page, || Ok(SOURCE), wider, false)?,
            Some(turn(7))
        );
        assert_eq!(runtime.session(), Some(4));
        assert_eq!(page.calls.len(), 6);
        for (index, viewport) in [(3, same_css_width), (4, wider)] {
            assert_eq!(
                page.calls[index],
                (
                    SOURCE.to_owned(),
                    json!({
                        "op":"documentRuntimePlan", "url":URL, "zoomUnit":200,
                        "scripting":false, "scriptNotice":"engine notice",
                    }),
                    viewport.size
                )
            );
        }
        let (source, start, size) = &page.calls[5];
        assert_eq!(source, SOURCE);
        assert_eq!(*size, wider.size);
        assert_eq!(start["action"], "start");
        assert_eq!(start["width"], 960);
        assert_eq!(start["zoomUnit"], 200);
        assert_eq!(start["inputOnly"], true);
        assert!(start.get("dangerouslyPermitAudio").is_none());
        let startup = runtime.startup.as_ref().unwrap();
        assert_eq!(startup.plan.marker, "JS REFUSED");
        assert_eq!(startup.plan.render["scriptNotice"], "engine notice");
        assert!(startup.preferences.permit_audio);
        assert!(!runtime.preferences.permit_audio);
        assert!(
            runtime
                .resize(
                    &mut page,
                    || panic!("the session already exists"),
                    initial,
                    false
                )?
                .is_none()
        );
        assert_eq!(page.calls.len(), 6);
        Ok(())
    }

    #[test]
    fn lazy_start_uses_the_current_app_audio_permission_in_both_directions() -> Result<()> {
        for (initial, current) in [(true, false), (false, true)] {
            let mut page = Page::default();
            page.answers.extend([
                json!({"startupScripts":0}),
                script_plan(false),
                input_plan(false),
            ]);
            let mut runtime = DocumentRuntime::default();
            assert!(
                runtime
                    .load(&mut page, SOURCE, URL, initial, 7000, VIEWPORT)?
                    .is_none()
            );
            let mut links = PresentedLinks::default();
            links.observe(
                LinkFrame {
                    token: 1,
                    scale: 3.0,
                },
                true,
                true,
            );
            let mut press = down();
            press["dangerouslyPermitAudio"] = json!(!current);
            page.answers
                .extend([Value::Null, input_plan(true), turn(7), turn(8)]);
            let turns = runtime.admit(
                &mut page,
                || Ok(SOURCE),
                Some(serde_json::from_value(press)?),
                &links,
                VIEWPORT,
                current,
            )?;
            assert_eq!(
                turns[0].start.as_ref().map(|start| &start.turn),
                Some(&turn(7))
            );
            assert_eq!(turns[0].turn, Some(turn(8)));
            assert!(
                page.calls[4].1["event"]
                    .get("dangerouslyPermitAudio")
                    .is_none()
            );
            assert_eq!(
                page.calls[5].1.get("dangerouslyPermitAudio"),
                current.then_some(&Value::Bool(true))
            );
            let startup = runtime.startup.unwrap();
            assert_eq!(startup.preferences.permit_audio, initial);
            assert_eq!(startup.plan.marker, "engine marker");
        }
        Ok(())
    }

    #[test]
    fn eager_sessions_adopt_the_selected_plan_and_copy_the_explicit_audio_grant() -> Result<()> {
        for (permit, author) in [(true, true), (false, false)] {
            let source = if author {
                "<script>document.title = 'Example';</script>"
            } else {
                "<style>@keyframes f{to{opacity:.5}} p{animation:f 1s}</style><p>CSS</p>"
            };
            let mut runtime = DocumentRuntime::default();
            let mut page = Page::default();
            page.answers.extend([
                json!({"startupScripts":u64::from(author)}),
                script_plan(author),
            ]);
            if author {
                page.answers
                    .extend([json!({"engines":["bubblepop"]}), script_plan(true)]);
            } else {
                page.answers.push_back(input_plan(true));
            }
            page.answers.push_back(turn(7));
            assert_eq!(
                runtime.load(&mut page, source, URL, permit, 7000, VIEWPORT)?,
                Some(turn(7))
            );
            assert_eq!(runtime.session(), Some(4));
            let (html, start, viewport) = page.calls.last().unwrap();
            assert_eq!(html, source);
            assert_eq!(*viewport, VIEWPORT.size);
            assert_eq!(start["engine"], "bubblepop");
            assert_eq!(start["action"], "start");
            assert_eq!(start["url"], URL);
            assert_eq!(start["width"], 900);
            assert_eq!(start["height"], 600);
            assert_eq!(start["zoomUnit"], 300);
            assert_eq!(start["instructionsPerMs"], 7000);
            // Outside browser mode no layout facts are sent.
            assert!(start["layout"].get("boringMode").is_none());
            assert_eq!(
                start.get("inputOnly"),
                (!author).then_some(&Value::Bool(true))
            );
            assert_eq!(
                start.get("dangerouslyPermitAudio"),
                permit.then_some(&Value::Bool(true))
            );
            assert_eq!(start["layout"]["scriptNotice"], "engine notice");
        }
        Ok(())
    }

    #[test]
    fn drawable_retries_hold_the_exact_press_and_cancel_until_the_first_picture() -> Result<()> {
        let mut page = Page::default();
        let mut runtime = load_static(&mut page)?;
        let mut links = PresentedLinks::default();
        let press = down();
        let cancel = touch(
            14,
            "cancel",
            "53331.081097123456",
            json!([{"type":"pointerCancel"}]),
        );
        let press_envelope = json!({"event":press});
        let cancel_envelope = json!({"event":cancel});
        let held = json!([press_envelope, cancel_envelope]);
        page.answers.extend([
            ready(json!([]), json!([press_envelope])),
            ready(json!([]), held.clone()),
        ]);
        assert!(
            runtime
                .admit(
                    &mut page,
                    || Ok(SOURCE),
                    Some(serde_json::from_value(press.clone())?),
                    &links,
                    VIEWPORT,
                    false,
                )?
                .is_empty()
        );
        links.observe(
            LinkFrame {
                token: 2,
                scale: 2.0,
            },
            false,
            false,
        );
        assert!(
            runtime
                .admit(
                    &mut page,
                    || Ok(SOURCE),
                    Some(serde_json::from_value(cancel.clone())?),
                    &links,
                    VIEWPORT,
                    false,
                )?
                .is_empty()
        );
        assert_eq!(page.calls[3].1["batch"], json!([press_envelope]));
        assert_eq!(page.calls[4].1["batch"], json!([cancel_envelope]));
        assert_eq!(page.calls[4].1["waiting"], json!([press_envelope]));
        links.observe(
            LinkFrame {
                token: 3,
                scale: 3.0,
            },
            false,
            true,
        );
        assert!(
            runtime
                .admit(&mut page, || Ok(SOURCE), None, &links, VIEWPORT, false)?
                .is_empty()
        );
        assert_eq!(page.calls.len(), 5);
        assert_eq!(links.token(), 0);

        links.observe(
            LinkFrame {
                token: 4,
                scale: 3.0,
            },
            true,
            true,
        );
        page.answers.extend([
            ready(held.clone(), json!([])),
            Value::Null,
            input_plan(true),
            turn(7),
            turn(8),
            turn(9),
        ]);
        let turns = runtime.admit(&mut page, || Ok(SOURCE), None, &links, VIEWPORT, false)?;
        assert_eq!(turns.len(), 2);
        assert_eq!(
            page.calls[5].1,
            json!({"op":"gesture","action":"beforeFirstFrame",
            "presented":true,"waiting":held,"batch":[]})
        );
        assert_eq!(
            page.calls[6].1,
            json!({"op":"nativeLinkHit","frame":4,"x":30.75,"y":61.5})
        );
        assert_eq!(page.calls[7].1["event"], press);
        assert_eq!(page.calls[8].1["inputOnly"], true);
        assert_eq!(page.calls[9].1["actions"], press["actions"]);
        assert_eq!(page.calls[9].1["timestamp"], press["timestamp"]);
        assert_eq!(page.calls[10].1["actions"], cancel["actions"]);
        assert_eq!(page.calls[10].1["timestamp"], cancel["timestamp"]);
        assert_eq!(
            turns[0].start.as_ref().map(|start| &start.turn),
            Some(&turn(7))
        );
        assert_eq!(turns[0].turn, Some(turn(8)));
        assert!(turns[1].start.is_none());
        assert_eq!(turns[1].turn, Some(turn(9)));
        assert!(!runtime.first_input.waiting());
        let frame = runtime.frame_request(json!({}), &links)?;
        assert_eq!(frame["scriptNotice"], "engine notice");
        assert_eq!(runtime.startup.unwrap().plan.marker, "engine marker");
        Ok(())
    }

    #[test]
    fn a_press_after_drawable_failure_uses_the_previous_picture_and_scale() -> Result<()> {
        let mut page = Page::default();
        let mut runtime = load_static(&mut page)?;
        let mut links = PresentedLinks::default();
        links.observe(
            LinkFrame {
                token: 1,
                scale: 2.0,
            },
            true,
            true,
        );
        links.observe(
            LinkFrame {
                token: 2,
                scale: 3.0,
            },
            false,
            false,
        );
        let press = down();
        page.answers
            .extend([json!({"href":"/link","sourceNode":5}), input_plan(false)]);
        let turns = runtime.admit(
            &mut page,
            || Ok(SOURCE),
            Some(serde_json::from_value(press.clone())?),
            &links,
            VIEWPORT,
            false,
        )?;
        assert_eq!(
            page.calls[3].1,
            json!({"op":"nativeLinkHit","frame":1,"x":20.5,"y":41.0})
        );
        assert_eq!(page.calls[4].1["presentedLink"], true);
        assert_eq!(page.calls[4].1["event"], press);
        assert_eq!(page.calls.len(), 5);
        assert!(turns[0].start.is_none() && turns[0].turn.is_none() && turns[0].error.is_none());
        assert_eq!(runtime.session(), None);
        Ok(())
    }

    #[test]
    fn a_malformed_link_receipt_cannot_admit_a_session() -> Result<()> {
        let mut page = Page::default();
        let mut runtime = load_static(&mut page)?;
        let mut links = PresentedLinks::default();
        links.observe(
            LinkFrame {
                token: 1,
                scale: 3.0,
            },
            true,
            true,
        );
        page.answers.push_back(json!({"href":"/link"}));
        let turns = runtime.admit(
            &mut page,
            || Ok(SOURCE),
            Some(serde_json::from_value(down())?),
            &links,
            VIEWPORT,
            false,
        )?;
        assert!(turns[0].error.is_some());
        assert_eq!(page.calls.len(), 4);
        assert_eq!(runtime.session(), None);
        Ok(())
    }

    #[test]
    fn malformed_replies_never_supply_a_partial_start_or_touch_turn() -> Result<()> {
        let mut page = Page::default();
        let mut runtime = load_static(&mut page)?;
        let mut links = PresentedLinks::default();
        links.observe(
            LinkFrame {
                token: 1,
                scale: 3.0,
            },
            true,
            true,
        );
        let mut malformed = turn(37);
        malformed["audio"] = json!("bad audio");
        page.answers
            .extend([Value::Null, input_plan(true), malformed.clone()]);
        let attempt = runtime.admit(
            &mut page,
            || Ok(SOURCE),
            Some(serde_json::from_value(down())?),
            &links,
            VIEWPORT,
            false,
        )?;
        assert!(
            attempt[0].start.is_none() && attempt[0].turn.is_none() && attempt[0].error.is_some()
        );
        assert_eq!(runtime.session(), None);

        page.answers
            .extend([Value::Null, input_plan(true), turn(7), malformed]);
        let attempt = runtime.admit(
            &mut page,
            || Ok(SOURCE),
            Some(serde_json::from_value(down())?),
            &links,
            VIEWPORT,
            false,
        )?;
        assert_eq!(
            attempt[0].start.as_ref().map(|start| &start.turn),
            Some(&turn(7))
        );
        assert!(attempt[0].turn.is_none() && attempt[0].error.is_some());
        assert_eq!(runtime.session(), Some(4));

        let move_touch = touch(
            3,
            "move",
            "53331.2",
            json!([{
                "type":"pointerMove", "origin":"viewport", "x":10, "y":21,
            }]),
        );
        page.answers.push_back(turn(8));
        let subsequent = runtime.admit(
            &mut page,
            || panic!("steady touch borrows no HTML"),
            Some(serde_json::from_value(move_touch)?),
            &links,
            VIEWPORT,
            false,
        )?;
        assert_eq!(subsequent[0].turn, Some(turn(8)));

        for (key, bad) in [
            ("clock", json!(-1)),
            ("nextWake", json!(false)),
            ("commands", json!(null)),
            ("animated", json!({})),
            ("audio", json!(2)),
            ("session", json!(5)),
        ] {
            let mut malformed = turn(9);
            malformed[key] = bad;
            assert!(validate_turn(&malformed, Some(4), true).is_err(), "{key}");
        }
        Ok(())
    }

    #[test]
    fn a_touch_on_a_scrolled_page_carries_the_scroll_to_the_engine() -> Result<()> {
        // The moto g06 of 2026-12-08: the page shown 1,180 CSS px down (a shell scroll of 2,254
        // device pixels at zoom unit 191).
        let event = serde_json::from_value::<TouchInput>(down())?.below_chrome(4.4).with_scroll(2254.0 * 100.0 / 191.0);
        let request = actions_request(7, Some(191), &event);
        assert_eq!(request["scroll"], json!({"x":0,"y":1180}));
        assert_eq!(request["actions"][0]["actions"][0]["y"], 17, "the steps stay viewport points");
        let top = serde_json::from_value::<TouchInput>(down())?.with_scroll(0.0);
        assert!(actions_request(7, Some(191), &top).get("scroll").is_none());
        assert!(serde_json::to_value(&top)?.get("scroll").is_none());
        Ok(())
    }

    #[test]
    fn a_touch_below_the_chrome_moves_only_its_viewport_steps() -> Result<()> {
        let input: TouchInput = serde_json::from_value(down())?;
        let moved = serde_json::from_value::<TouchInput>(down())?.below_chrome(4.4);
        assert_eq!((moved.x, moved.y), (input.x, input.y));
        let steps = &moved.actions[0]["actions"];
        assert_eq!(steps[0]["y"], 17);
        assert_eq!(steps[0]["x"], 10);
        assert_eq!(steps[1], json!({"type":"pointerDown","button":0}));
        let same = serde_json::from_value::<TouchInput>(down())?.below_chrome(0.0);
        assert_eq!(same, input);
        Ok(())
    }

    /// A fake byte transport (`script_network::Answer`): records each wire, answers 200 "ok".
    fn fake_network(
        seen: std::sync::Arc<std::sync::Mutex<Vec<Value>>>,
    ) -> crate::script_network::ScriptNetwork {
        crate::script_network::ScriptNetwork::new(std::sync::Arc::new(move |wire: &Value, _| {
            seen.lock().unwrap().push(wire.clone());
            json!({"id":wire["id"],"status":200,"headers":[],"bodyBase64":"b2s="})
        }))
    }

    fn network_start(page: &mut Page, runtime: &mut DocumentRuntime, start: Value) -> Result<Value> {
        let source = "<script>fetch('/data.json')</script>";
        page.answers.extend([
            json!({"startupScripts":1}),
            script_plan(true),
            json!({"engines":["bubblepop"]}),
            script_plan(true),
            start,
        ]);
        Ok(runtime
            .load(page, source, URL, false, 7000, VIEWPORT)?
            .ok_or("the network document gave no start turn")?)
    }

    fn fetch_turn(clock: u64) -> Value {
        let mut turn = turn(clock);
        turn["netRequests"] = json!([{"id":9,"method":"GET","url":"https://example.test/data.json",
            "headers":[["accept","*/*"]],"address":"192.0.2.7:443","partition":"https://example.test"}]);
        turn
    }

    fn net_replies(page: &mut Page, runtime: &mut DocumentRuntime) -> Result<Option<Value>> {
        let end = Instant::now() + std::time::Duration::from_secs(5);
        loop {
            page.answers.push_back(turn(30));
            let next = runtime.network_turn(page, 25, VIEWPORT.size)?;
            if next.is_some() || Instant::now() > end {
                return Ok(next);
            }
            page.answers.pop_back();
            std::thread::sleep(std::time::Duration::from_millis(2));
        }
    }

    #[test]
    fn a_network_document_offers_script_network_and_replies_come_back_in_a_net_turn() -> Result<()> {
        let seen = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        let mut resources = crate::subresources::Resources::default();
        resources.response_headers =
            vec![("content-security-policy".into(), "default-src 'self'".into())];
        let mut runtime =
            DocumentRuntime::with_resources(resources).with_network(fake_network(seen.clone()));
        let mut page = Page::default();
        let start = network_start(&mut page, &mut runtime, fetch_turn(7))?;
        assert_eq!(start["netRequests"][0]["id"], 9);
        let request = &page.calls.last().unwrap().1;
        assert_eq!(request["network"], true);
        assert_eq!(request["nativeWorkerScripts"], true);
        assert_eq!(request["csp"], "default-src 'self'");
        assert!(runtime.network_pending());

        let net = net_replies(&mut page, &mut runtime)?.ok_or("no net turn")?;
        assert_eq!(net, turn(30));
        assert_eq!(
            page.calls.last().unwrap().1,
            json!({"op":"scriptSession","action":"net","session":4,"elapsedMs":25,
                "results":[{"id":9,"status":200,"headers":[],"bodyBase64":"b2s="}]})
        );
        assert_eq!(seen.lock().unwrap()[0]["url"], "https://example.test/data.json");
        assert!(!runtime.network_pending());
        Ok(())
    }

    /// Expected failure: the iOS and Android hosts do not yet load the frame navigations that
    /// Lean gives with `navigations:true` (the desktop does: `native-core` `frames.rs`), so a
    /// frame with a URL stays `about:blank` here
    /// (https://github.com/danbri/factoidal-core/issues/1537). When the start request asks for
    /// them, this test fails: remove `should_panic` and close the iOS part of the issue.
    #[test]
    #[should_panic(expected = "issue 1537")]
    fn a_network_document_asks_lean_for_frame_navigations() {
        let seen = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        let mut runtime = DocumentRuntime::with_resources(Default::default())
            .with_network(fake_network(seen));
        let mut page = Page::default();
        network_start(&mut page, &mut runtime, fetch_turn(7)).expect("start");
        let request = &page.calls.last().unwrap().1;
        assert_eq!(request["navigations"], true, "issue 1537");
    }

    #[test]
    fn a_synchronous_effect_is_answered_before_the_turn_is_taken() -> Result<()> {
        let seen = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        let mut runtime = DocumentRuntime::with_resources(Default::default())
            .with_network(fake_network(seen.clone()));
        let mut page = Page::default();
        let suspended = json!({"session":4,"netSync":{"id":2,"method":"GET",
            "url":"https://example.test/sync","headers":[]}});
        page.answers.push_back(turn(8));
        let start = runtime.finish_turn(&mut page, suspended, [1, 1])?;
        assert_eq!(start, turn(8));
        assert_eq!(page.calls[0].1["action"], "syncAnswer");
        assert_eq!(page.calls[0].1["answer"]["status"], 200);
        assert_eq!(seen.lock().unwrap()[0]["url"], "https://example.test/sync");
        Ok(())
    }

    #[test]
    fn a_document_without_network_neither_offers_nor_answers_script_network() -> Result<()> {
        let mut runtime = DocumentRuntime::with_resources(Default::default());
        let mut page = Page::default();
        network_start(&mut page, &mut runtime, fetch_turn(7))?;
        assert!(page.calls.last().unwrap().1.get("network").is_none());
        assert!(!runtime.network_pending());
        assert_eq!(runtime.network_turn(&mut page, 1, VIEWPORT.size)?, None);
        Ok(())
    }

    #[test]
    fn a_new_document_cancels_pending_script_requests() -> Result<()> {
        let (release, wait) = std::sync::mpsc::channel::<()>();
        let wait = std::sync::Mutex::new(wait);
        let calls = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
        let counted = calls.clone();
        let network = crate::script_network::ScriptNetwork::new(std::sync::Arc::new(
            move |wire: &Value, _| {
                counted.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                let _ = wait.lock().unwrap().recv_timeout(std::time::Duration::from_secs(5));
                json!({"id":wire["id"],"status":200})
            },
        ));
        let mut runtime = DocumentRuntime::with_resources(Default::default()).with_network(network);
        let mut page = Page::default();
        let mut start = fetch_turn(7);
        start["netRequests"] = json!((0..6).map(|id| json!({"id":id,"method":"GET",
            "url":"https://example.test/x","headers":[]})).collect::<Vec<_>>());
        network_start(&mut page, &mut runtime, start)?;
        // The first display-link tick starts the transfers that the limit allows.
        assert_eq!(runtime.network_turn(&mut page, 1, VIEWPORT.size)?, None);
        assert!(runtime.network_pending());
        // A navigation in the same view loads another document: every request is forgotten.
        let mut next = Page::default();
        network_start(&mut next, &mut runtime, turn(1))?;
        assert!(!runtime.network_pending());
        for _ in 0..6 {
            let _ = release.send(());
        }
        std::thread::sleep(std::time::Duration::from_millis(50));
        assert_eq!(runtime.network_turn(&mut next, 1, VIEWPORT.size)?, None);
        assert_eq!(
            calls.load(std::sync::atomic::Ordering::SeqCst),
            crate::script_network::MAX_LIVE_TRANSFERS
        );
        Ok(())
    }

    #[test]
    fn a_start_in_browser_mode_carries_the_boring_mode_facts_in_its_layout() -> Result<()> {
        for boring in [true, false] {
            let source = "<script>document.title = 'Example';</script>";
            let mut runtime = DocumentRuntime::default();
            runtime.set_boring_mode(Some(boring));
            let mut page = Page::default();
            page.answers.extend([
                json!({"startupScripts":1}),
                script_plan(true),
                json!({"engines":["bubblepop"]}),
                script_plan(true),
                turn(7),
            ]);
            runtime.load(&mut page, source, URL, false, 7000, VIEWPORT)?;
            let (_, start, _) = page.calls.last().unwrap();
            assert_eq!(start["action"], "start");
            assert_eq!(start["layout"]["platform"], "ios");
            assert_eq!(start["layout"]["boringMode"], boring);
            // The host decides nothing from them: the viewport it sends is the view's.
            assert_eq!(start["width"], 900);
            assert!(start["layout"].get("viewportMeta").is_none());
        }
        Ok(())
    }
}
