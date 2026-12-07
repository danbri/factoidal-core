//! The startup and input transport of one immutable UIKit document.

use std::time::Instant;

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
}

impl TouchInput {
    /// The page viewport starts `points` CSS pixels below the view when the engine draws the
    /// browser chrome above it (`shellInfo` `full`, divided by the zoom). The action steps with
    /// origin `viewport` are moved up by that height; `x` and `y` stay view positions, as the
    /// presented link frame uses them.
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

    /// The page script engine chosen in Settings ("" for the engine's default); it applies to
    /// the next document start (`scriptPlan` `setting`).
    pub fn set_scripts(&mut self, scripts: &str) {
        scripts.clone_into(&mut self.preferences.scripts);
    }

    pub fn session(&self) -> Option<u64> {
        self.script_session
    }

    /// A runtime for a network document with its loaded subresources: its requests carry the
    /// desktop's fields for network documents (`resources`, `liberal`, `heldImages`, ...).
    pub fn with_resources(resources: crate::subresources::Resources) -> Self {
        Self { resources: Some(resources), ..Self::default() }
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
        if let Some(resources) = &self.resources {
            // The classic scripts of a network document, as the desktop start request has them.
            request["resources"] = json!(resources.scripts);
        }
        if self.preferences.permit_audio {
            eprintln!(
                "{{\"bubblepopAudio\":\"permit\",\"warning\":\"pages start real-time audio with no user activation\"}}"
            );
        }
        let start = inputs.request(page, &request, viewport.size)?;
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
        let turn = page.call(
            "",
            &json!({
                "op":"scriptSession", "action":"actions", "session":session,
                "zoomUnit":viewport.zoom_unit, "actions":event.actions, "timestamp":event.timestamp,
            }),
            viewport.size,
        )?;
        validate_turn(&turn, Some(session), false)?;
        Ok(Some(turn))
    }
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
}
