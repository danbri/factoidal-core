//! Runtime preferences and startup-plan transport shared by native hosts.
//!
//! Lean owns setting aliases, defaults, permission changes, availability
//! decisions and UI text. The host keeps its canonical reply and copies the
//! selected values to a new session. No window, profile or module I/O lives here.

use serde::Deserialize;
use serde_json::{Map, Value, json};

use crate::{Result, document::DocumentInputs, query::EngineQuery};

/// Canonical fields from the engine's Settings reply. The empty script setting
/// asks the engine for its default; this transport does not choose that engine.
#[derive(Clone, Debug, Default, Deserialize, Eq, PartialEq)]
#[serde(rename_all = "camelCase")]
pub struct RuntimePreferences {
    pub scripts: String,
    pub permit_audio: bool,
    /// The saved sound setting (`sound` of the Settings reply; issue
    /// https://github.com/danbri/factoidal-core/issues/1528). Optional: an engine
    /// before that issue has none. The engine decides what it does.
    #[serde(default)]
    pub sound: Option<bool>,
}

impl RuntimePreferences {
    /// Missing or wrongly typed fields are a protocol error, not permission.
    /// Other Settings/profile fields are left to their existing consumers.
    pub fn from_settings(answer: &Value) -> Result<Self> {
        Ok(Self::deserialize(answer)?)
    }

    /// Ask the engine to interpret the saved choice for this inspected page.
    pub fn script_plan_request(&self, scripts: u64, has_form: bool) -> Value {
        let mut request = json!({
            "op":"scriptPlan", "setting":self.scripts,
            "scripts":scripts, "host":"native"
        });
        if has_form {
            request["formInput"] = json!(true);
        }
        request
    }

    /// Apply only to a new session's start request. Removing a prior value when
    /// permission is off prevents a reused request from retaining an old grant.
    pub fn apply_start(&self, request: &mut Value) -> Result<()> {
        let fields = request
            .as_object_mut()
            .ok_or("runtime start request must be an object")?;
        if self.permit_audio {
            fields.insert("dangerouslyPermitAudio".to_owned(), Value::Bool(true));
        } else {
            fields.remove("dangerouslyPermitAudio");
        }
        match self.sound {
            Some(sound) => {
                fields.insert("sound".to_owned(), json!(if sound { "on" } else { "off" }));
            }
            None => {
                fields.remove("sound");
            }
        }
        Ok(())
    }
}

/// The engine's complete author-runtime decision and presentation transport.
/// Hosts execute `run` and copy `render`/diagnostics; they do not derive a
/// scripting disposition, a chrome label or a refusal notice from engine names.
#[derive(Clone, Debug, Deserialize)]
pub struct ScriptPlan {
    pub engine: String,
    pub name: String,
    pub run: bool,
    pub marker: String,
    pub notice: String,
    pub render: Map<String, Value>,
    pub diagnostics: Vec<Value>,
}

impl ScriptPlan {
    pub fn from_reply(answer: &Value) -> Result<Self> {
        Ok(Self::deserialize(answer)?)
    }
}

/// Chosen once for the owning document's startup, then retained when global
/// preferences change. A later strict input-only session does not replace the
/// page's author-script decision or its displayed marker.
#[derive(Clone, Debug)]
pub struct DocumentStartup {
    pub preferences: RuntimePreferences,
    pub plan: ScriptPlan,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StartupInspection {
    pub scripts: u64,
    pub has_form: bool,
}

impl StartupInspection {
    pub fn from_reply(reply: &Value) -> Result<Self> {
        Ok(Self {
            scripts: reply["startupScripts"]
                .as_u64()
                .ok_or("the engine returned no startup script count")?,
            has_form: reply["hasForm"] == true,
        })
    }
}

/// Current session dimensions and explicit scale overrides, in engine units.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RuntimeViewport {
    pub size: [u32; 2],
    pub zoom_unit: Option<u32>,
    pub text_scale_percent: Option<u64>,
}

impl RuntimeViewport {
    pub fn apply_scale(self, request: &mut Value) {
        if let Some(zoom) = self.zoom_unit {
            request["zoomUnit"] = json!(zoom);
        }
        if let Some(text_scale) = self.text_scale_percent {
            request["textScalePercent"] = json!(text_scale);
        }
    }

    pub fn apply_viewport(self, request: &mut Value) {
        request["width"] = json!(self.size[0]);
        request["height"] = json!(self.size[1]);
        self.apply_scale(request);
    }

    pub fn apply_layout(self, inputs: DocumentInputs<'_>, request: &mut Value) {
        let mut layout = inputs.layout_options().unwrap_or_else(|| json!({}));
        self.apply_scale(&mut layout);
        // An empty object clears a previously retained layout.
        request["layout"] = layout;
    }
}

#[derive(Debug, Eq, PartialEq)]
pub struct SessionStartPlan {
    pub engine: String,
    pub input_only: bool,
}

#[derive(Debug)]
pub struct LoadedDocumentStart {
    pub startup: DocumentStartup,
    pub session: Option<SessionStartPlan>,
}

/// A resource-loading plan can be reused only under the script setting that
/// produced it. Audio is a new-start option and is not a scriptPlan input.
/// The host must consume any deferred-image effects once before saving this.
#[derive(Clone, Debug)]
pub struct CachedScriptPlan {
    setting: String,
    plan: ScriptPlan,
}

impl CachedScriptPlan {
    pub fn new(preferences: &RuntimePreferences, plan: ScriptPlan) -> Self {
        Self {
            setting: preferences.scripts.clone(),
            plan,
        }
    }

    pub fn for_preferences(&self, preferences: &RuntimePreferences) -> Option<&ScriptPlan> {
        (self.setting == preferences.scripts).then_some(&self.plan)
    }
}

/// Resolve the ordinary plan under the latest script setting. Only a plan that
/// requests an author-capable start pays for a current, session-bound runtime
/// availability query. The engine interprets that raw receipt and supplies any
/// refusal; the host never substitutes another runtime.
pub fn plan_for_start<Q: EngineQuery + ?Sized>(
    page: &mut Q,
    preferences: &RuntimePreferences,
    cached: Option<&CachedScriptPlan>,
    scripts: u64,
    has_form: bool,
    size: [u32; 2],
) -> Result<ScriptPlan> {
    let mut request = preferences.script_plan_request(scripts, has_form);
    let plan = match cached.and_then(|cached| cached.for_preferences(preferences)) {
        Some(plan) => plan.clone(),
        None => ScriptPlan::from_reply(&page.call("", &request, size)?)?,
    };
    if !plan.run {
        return Ok(plan);
    }
    request["availability"] =
        page.call("", &json!({"op":"scriptSession", "action":"info"}), size)?;
    ScriptPlan::from_reply(&page.call("", &request, size)?)
}

/// Resolve author startup and, if declined, ask about a CSS-only session using
/// the final loaded inputs and the new render receipt.
pub fn loaded_document_start<Q: EngineQuery + ?Sized>(
    page: &mut Q,
    inputs: DocumentInputs<'_>,
    preferences: RuntimePreferences,
    cached: Option<&CachedScriptPlan>,
    inspection: StartupInspection,
    viewport: RuntimeViewport,
) -> Result<LoadedDocumentStart> {
    let plan = plan_for_start(
        page,
        &preferences,
        cached,
        inspection.scripts,
        inspection.has_form,
        viewport.size,
    )?;
    let session = if plan.run {
        Some(SessionStartPlan {
            engine: plan.engine.clone(),
            input_only: false,
        })
    } else {
        document_runtime_start(
            page,
            DocumentInputs {
                runtime_render: Some(&plan.render),
                ..inputs
            },
            viewport,
        )?
    };
    Ok(LoadedDocumentStart {
        startup: DocumentStartup { preferences, plan },
        session,
    })
}

/// Ask whether the final CSS at the current viewport requires a session.
pub fn document_runtime_start<Q: EngineQuery + ?Sized>(
    page: &mut Q,
    inputs: DocumentInputs<'_>,
    viewport: RuntimeViewport,
) -> Result<Option<SessionStartPlan>> {
    let mut request = json!({"op":"documentRuntimePlan", "url":inputs.url});
    viewport.apply_scale(&mut request);
    input_only_start_plan(&inputs.request(page, &request, viewport.size)?)
}

/// Ask whether this input on the presented page requires a session.
pub fn default_input_start<Q: EngineQuery + ?Sized>(
    page: &mut Q,
    inputs: DocumentInputs<'_>,
    event: &Value,
    presented_link: bool,
    viewport: RuntimeViewport,
) -> Result<Option<SessionStartPlan>> {
    let request = json!({"op":"defaultInputSessionPlan", "url":inputs.url,
        "event":event, "presentedLink":presented_link});
    input_only_start_plan(&inputs.request(page, &request, viewport.size)?)
}

fn input_only_start_plan(plan: &Value) -> Result<Option<SessionStartPlan>> {
    if !plan["startSession"]
        .as_bool()
        .ok_or("the engine returned no default session decision")?
    {
        return Ok(None);
    }
    let (Some(engine @ "bubblepop"), Some(true), Some(false)) = (
        plan["engine"].as_str(),
        plan["inputOnly"].as_bool(),
        plan["runPageScripts"].as_bool(),
    ) else {
        return Err(format!("unexpected default-input plan: {plan}").into());
    };
    Ok(Some(SessionStartPlan {
        engine: engine.to_owned(),
        input_only: true,
    }))
}

/// Build the common start fields using the current permission and the
/// document's retained layout receipt. Hosts add their own start capabilities.
pub fn session_start_request(
    inputs: DocumentInputs<'_>,
    plan: &SessionStartPlan,
    preferences: &RuntimePreferences,
    viewport: RuntimeViewport,
) -> Result<Value> {
    let mut request = json!({
        "op":"scriptSession", "action":"start", "url":inputs.url, "engine":plan.engine
    });
    if plan.input_only {
        request["inputOnly"] = json!(true);
    }
    viewport.apply_viewport(&mut request);
    viewport.apply_layout(inputs, &mut request);
    preferences.apply_start(&mut request)?;
    Ok(request)
}

/// The `gpuReplay` value of a start request from a host that replays page WebGPU and WebGL
/// commands on its device and takes Canvas 2D in its composite frames (issue
/// https://github.com/danbri/factoidal-core/issues/1311): the Rust desktop host and the iOS and
/// Android view host. The Deno host sends `true` (Canvas 2D in turns as well).
pub const GPU_REPLAY_COMMANDS: &str = "commands";

/// The page GPU commands of a script turn, for the host's replay: the page session (`gpuPage`)
/// and the commands (`gpu`, `PageGpu.Wire.HostCmd.json`). None when the turn has none.
pub fn turn_page_gpu(turn: &Value) -> Option<(u64, Vec<Value>)> {
    let commands = turn.get("gpu")?.as_array().filter(|c| !c.is_empty())?;
    Some((turn.get("gpuPage")?.as_u64()?, commands.clone()))
}

/// Check a completed turn before a host replaces its session or presentation
/// state. Suspended turns carry a separate continuation contract.
pub fn validate_complete_turn(turn: &Value) -> Result<()> {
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
        // WebScripts.turnAnswerOf sends animated overrides and audio contexts as arrays.
        || turn.get("animated").is_some_and(|value| !value.is_array())
        || turn.get("audio").is_some_and(|value| !value.is_array())
    {
        return Err("malformed engine script turn".into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::VecDeque;

    #[derive(Default)]
    struct Query {
        answers: VecDeque<Value>,
        calls: Vec<Call>,
    }

    struct Call {
        source: String,
        request: Value,
        size: [u32; 2],
    }

    impl EngineQuery for Query {
        fn call(&mut self, html: &str, request: &Value, size: [u32; 2]) -> Result<Value> {
            self.calls.push(Call {
                source: html.to_owned(),
                request: request.clone(),
                size,
            });
            self.answers
                .pop_front()
                .ok_or_else(|| "unexpected query".into())
        }
    }

    const VIEWPORT: RuntimeViewport = RuntimeViewport {
        size: [400, 300],
        zoom_unit: None,
        text_scale_percent: None,
    };

    fn input_only_reply(start: bool) -> Value {
        json!({"startSession":start,"engine":"bubblepop","inputOnly":true,"runPageScripts":false})
    }

    fn static_plan() -> Value {
        json!({
            "engine":"none", "name":"None", "run":false,
            "marker":"JS OFF", "notice":"", "diagnostics":[],
            "render":{"scripting":false,"scriptDisposition":"skipped","scriptNotice":""}
        })
    }

    #[test]
    fn inspection_requires_the_engine_count_and_only_true_enables_form_input() -> Result<()> {
        let mut reply = json!({"scripts":[{"kind":"classic"}],"modules":1,"handlers":true});
        assert!(StartupInspection::from_reply(&reply).is_err());
        for wrong in [json!(-1), json!(null), json!("7")] {
            reply["startupScripts"] = wrong;
            assert!(StartupInspection::from_reply(&reply).is_err());
        }
        reply["startupScripts"] = json!(7);
        for form in [json!(null), json!(false), json!("true"), json!(true)] {
            reply["hasForm"] = form.clone();
            assert_eq!(
                StartupInspection::from_reply(&reply)?,
                StartupInspection {
                    scripts: 7,
                    has_form: form == true
                },
            );
        }
        Ok(())
    }

    #[test]
    fn settings_reply_requires_explicit_well_typed_runtime_fields() -> Result<()> {
        let reply = json!({
            "scripts":"none", "permitAudio":false,
            "snapshot":"opaque profile", "diagnostics":[]
        });
        let preferences = RuntimePreferences::from_settings(&reply)?;
        assert_eq!(preferences.scripts, "none");
        assert!(!preferences.permit_audio);
        assert_eq!(preferences.sound, None);
        let muted = RuntimePreferences::from_settings(&json!({"scripts":"", "permitAudio":false, "sound":false}))?;
        assert_eq!(muted.sound, Some(false));
        for malformed in [
            json!({"scripts":"none"}),
            json!({"permitAudio":true}),
            json!({"scripts":"none", "permitAudio":"true"}),
            json!({"scripts":false, "permitAudio":true}),
        ] {
            assert!(RuntimePreferences::from_settings(&malformed).is_err());
        }
        Ok(())
    }

    #[test]
    fn changed_script_choice_invalidates_the_cached_plan_but_audio_does_not() -> Result<()> {
        let mut current = RuntimePreferences {
            scripts: "none".to_owned(),
            permit_audio: false,
            sound: None,
        };
        let original = static_plan();
        let cached = CachedScriptPlan::new(&current, ScriptPlan::from_reply(&original)?);
        current.permit_audio = true;
        let same = cached
            .for_preferences(&current)
            .expect("audio is not a plan input");
        assert_eq!(same.engine, "none");
        assert_eq!(same.render, original["render"].as_object().unwrap().clone());
        current.scripts = "bubblepop".to_owned();
        assert!(cached.for_preferences(&current).is_none());
        current.scripts = "none".to_owned();
        assert_eq!(cached.for_preferences(&current).unwrap().marker, "JS OFF");
        Ok(())
    }

    #[test]
    fn a_new_start_uses_its_snapshot_and_clears_an_old_audio_grant() -> Result<()> {
        let mut current = RuntimePreferences {
            scripts: "bubblepop".to_owned(),
            permit_audio: true,
            sound: None,
        };
        let chosen = current.clone();
        let mut start = json!({"op":"scriptSession", "action":"start"});
        chosen.apply_start(&mut start)?;
        assert_eq!(start["dangerouslyPermitAudio"], true);
        current.permit_audio = false;
        assert!(chosen.permit_audio);
        current.apply_start(&mut start)?;
        assert!(start.get("dangerouslyPermitAudio").is_none());
        assert!(current.apply_start(&mut Value::Null).is_err());
        // The saved sound setting goes to each new session start (issue 1528).
        assert!(start.get("sound").is_none());
        current.sound = Some(false);
        current.apply_start(&mut start)?;
        assert_eq!(start["sound"], "off");
        current.sound = None;
        current.apply_start(&mut start)?;
        assert!(start.get("sound").is_none());
        Ok(())
    }

    #[test]
    fn a_cached_declined_plan_needs_no_runtime_availability_query() -> Result<()> {
        let preferences = RuntimePreferences::default();
        let plan = ScriptPlan::from_reply(&json!({
            "engine":"bubblepop", "name":"BubblePopJS", "run":false,
            "marker":"", "notice":"", "diagnostics":[], "render":{"scripting":true}
        }))?;
        let cached = CachedScriptPlan::new(&preferences, plan);
        let mut page = Query::default();
        let plan = plan_for_start(&mut page, &preferences, Some(&cached), 0, false, [1, 1])?;
        assert!(!plan.run);
        assert!(page.calls.is_empty());
        Ok(())
    }

    #[test]
    fn a_changed_choice_requeries_and_transports_fresh_availability_without_fallback() -> Result<()>
    {
        let old = RuntimePreferences::default();
        let cached = CachedScriptPlan::new(
            &old,
            ScriptPlan::from_reply(&json!({
                "engine":"bubblepop", "name":"BubblePopJS", "run":true,
                "marker":"JS BUBBLEPOP", "notice":"", "diagnostics":[], "render":{"scripting":true}
            }))?,
        );
        let current = RuntimePreferences {
            scripts: "quickjs".to_owned(),
            permit_audio: false,
            sound: None,
        };
        let ordinary = json!({
            "engine":"quickjs", "name":"QuickJS-NG", "run":true,
            "marker":"JS QUICKJS-NG", "notice":"", "diagnostics":[], "render":{"scripting":true}
        });
        let availability =
            json!({"engines":["quickjs","bubblepop"],"module":false,"aotLoaded":false});
        let refused = json!({
            "engine":"quickjs", "name":"QuickJS-NG", "run":false,
            "marker":"engine marker", "notice":"engine notice",
            "diagnostics":[{"message":"engine notice","feature":"page scripts"}],
            "render":{"scripting":false,"scriptDisposition":"skipped","scriptNotice":"engine notice"}
        });
        let mut page = Query {
            answers: VecDeque::from([
                ordinary.clone(),
                availability.clone(),
                refused.clone(),
                input_only_reply(false),
            ]),
            ..Query::default()
        };
        let inputs = DocumentInputs {
            source: "<script>author()</script><input>",
            ..DocumentInputs::default()
        };
        let inspection = StartupInspection {
            scripts: 1,
            has_form: true,
        };
        let start = loaded_document_start(
            &mut page,
            inputs,
            current.clone(),
            Some(&cached),
            inspection,
            VIEWPORT,
        )?;
        assert!(start.session.is_none());
        let plan = start.startup.plan;
        assert_eq!(page.calls.len(), 4);
        assert_eq!(page.calls[0].request["setting"], "quickjs");
        assert_eq!(page.calls[0].request["formInput"], true);
        assert!(page.calls[0].request.get("availability").is_none());
        assert_eq!(
            page.calls[1].request,
            json!({"op":"scriptSession","action":"info"})
        );
        assert_eq!(page.calls[2].request["setting"], "quickjs");
        assert_eq!(page.calls[2].request["availability"], availability);
        assert_eq!(page.calls[3].request["op"], "documentRuntimePlan");
        assert_eq!(plan.engine, "quickjs");
        assert!(!plan.run);
        assert_eq!(plan.marker, "engine marker");
        assert_eq!(plan.notice, "engine notice");
        assert_eq!(
            plan.diagnostics,
            *refused["diagnostics"].as_array().unwrap()
        );
        assert_eq!(plan.render, *refused["render"].as_object().unwrap());

        let mut available_page = Query {
            answers: VecDeque::from([ordinary.clone(), json!({"module":true}), ordinary]),
            ..Query::default()
        };
        let start = loaded_document_start(
            &mut available_page,
            inputs,
            current,
            Some(&cached),
            inspection,
            VIEWPORT,
        )?;
        assert_eq!(available_page.calls.len(), 3);
        assert_eq!(
            start.session,
            Some(SessionStartPlan {
                engine: "quickjs".to_owned(),
                input_only: false
            }),
        );
        Ok(())
    }

    #[test]
    fn declined_author_plan_uses_final_css_and_keeps_its_marker_for_an_input_only_session()
    -> Result<()> {
        let mut page = Query {
            answers: VecDeque::from([static_plan(), input_only_reply(true)]),
            ..Query::default()
        };
        let styles = [
            json!({"nodeId":3,"url":"https://example.test/page.css","source":"@import 'motion.css';"}),
        ];
        let imports =
            [json!({"url":"https://example.test/motion.css","source":"p{animation:a 1s}"})];
        let previous = Map::from_iter([("scripting".to_owned(), json!(true))]);
        let inputs = DocumentInputs {
            source: "<link rel=stylesheet href=page.css><p>Motion",
            url: "https://example.test/",
            remote: true,
            stylesheets: &styles,
            imported_stylesheets: &imports,
            runtime_render: Some(&previous),
            image_viewport: Some([800, 600, 1]),
            ..DocumentInputs::default()
        };
        let viewport = RuntimeViewport {
            size: [960, 640],
            zoom_unit: Some(200),
            text_scale_percent: Some(125),
        };
        let start = loaded_document_start(
            &mut page,
            inputs,
            RuntimePreferences::default(),
            None,
            StartupInspection {
                scripts: 0,
                has_form: false,
            },
            viewport,
        )?;
        assert_eq!(page.calls.len(), 2);
        let css = &page.calls[1];
        assert_eq!(css.source, inputs.source);
        assert_eq!(css.size, viewport.size);
        assert_eq!(
            css.request,
            json!({
                "op":"documentRuntimePlan", "url":inputs.url, "zoomUnit":200, "textScalePercent":125,
                "liberal":true, "resources":styles, "imported":imports, "imageViewport":[800,600,1],
                "scripting":false, "scriptDisposition":"skipped", "scriptNotice":""
            }),
        );
        assert_eq!(
            start.session,
            Some(SessionStartPlan {
                engine: "bubblepop".to_owned(),
                input_only: true
            })
        );
        assert_eq!(start.startup.plan.engine, "none");
        assert_eq!(start.startup.plan.marker, "JS OFF");
        assert_eq!(start.startup.plan.render["scripting"], false);
        assert_eq!(previous["scripting"], true);
        Ok(())
    }

    #[test]
    fn static_document_stays_sessionless_until_input_and_starts_with_current_audio_permission()
    -> Result<()> {
        let inputs = DocumentInputs {
            source: "<p>Static",
            url: "file:///static.html",
            ..DocumentInputs::default()
        };
        let mut page = Query {
            answers: VecDeque::from([
                static_plan(),
                input_only_reply(false),
                input_only_reply(true),
            ]),
            ..Query::default()
        };
        let mut current = RuntimePreferences {
            scripts: "none".to_owned(),
            permit_audio: false,
            sound: None,
        };
        let LoadedDocumentStart { startup, session } = loaded_document_start(
            &mut page,
            inputs,
            current.clone(),
            None,
            StartupInspection {
                scripts: 0,
                has_form: false,
            },
            VIEWPORT,
        )?;
        assert!(session.is_none());
        let inputs = DocumentInputs {
            runtime_render: Some(&startup.plan.render),
            ..inputs
        };
        current.permit_audio = true;
        let event = json!({"kind":2,"flags":0,"timestamp":401.125,"actions":[{"id":"touch1"}]});
        let plan = default_input_start(&mut page, inputs, &event, false, VIEWPORT)?
            .expect("engine admitted the original event");
        assert_eq!(page.calls.len(), 3);
        assert_eq!(page.calls[2].source, inputs.source);
        assert_eq!(page.calls[2].size, VIEWPORT.size);
        assert_eq!(
            page.calls[2].request,
            json!({"op":"defaultInputSessionPlan","url":inputs.url,"event":event,"presentedLink":false}),
        );
        let request = session_start_request(inputs, &plan, &current, VIEWPORT)?;
        assert_eq!(
            request,
            json!({
                "op":"scriptSession", "action":"start", "url":inputs.url,
                "engine":"bubblepop", "inputOnly":true, "width":400, "height":300,
                "dangerouslyPermitAudio":true, "layout":startup.plan.render
            }),
        );
        assert!(!startup.preferences.permit_audio);
        assert_eq!(startup.plan.marker, "JS OFF");
        current.permit_audio = false;
        assert!(
            session_start_request(inputs, &plan, &current, VIEWPORT)?
                .get("dangerouslyPermitAudio")
                .is_none()
        );
        Ok(())
    }

    #[test]
    fn input_admission_requires_the_engine_input_only_contract() -> Result<()> {
        let event = json!({"kind":2,"flags":0});
        let inputs = DocumentInputs::default();
        for (field, invalid) in [
            ("startSession", json!(1)),
            ("engine", json!("quickjs")),
            ("inputOnly", json!(false)),
            ("runPageScripts", json!(true)),
        ] {
            let mut reply = input_only_reply(true);
            reply[field] = invalid;
            let mut page = Query {
                answers: VecDeque::from([reply]),
                ..Query::default()
            };
            assert!(
                default_input_start(&mut page, inputs, &event, true, VIEWPORT).is_err(),
                "{field}"
            );
            assert_eq!(page.calls[0].request["presentedLink"], true);
        }
        Ok(())
    }

    #[test]
    fn session_start_layout_clears_retained_scale_and_preserves_omission() -> Result<()> {
        let inputs = DocumentInputs::default();
        let plan = SessionStartPlan {
            engine: "bubblepop".to_owned(),
            input_only: false,
        };
        let preferences = RuntimePreferences::default();
        let scaled = RuntimeViewport {
            zoom_unit: Some(200),
            text_scale_percent: Some(150),
            ..VIEWPORT
        };
        let mut scaled_request = session_start_request(inputs, &plan, &preferences, scaled)?;
        assert_eq!(scaled_request["zoomUnit"], 200);
        assert_eq!(scaled_request["textScalePercent"], 150);
        assert_eq!(
            scaled_request["layout"],
            json!({"zoomUnit":200,"textScalePercent":150})
        );
        VIEWPORT.apply_layout(inputs, &mut scaled_request);
        assert_eq!(scaled_request["layout"], json!({}));

        let unscaled = session_start_request(inputs, &plan, &preferences, VIEWPORT)?;
        assert_eq!(unscaled["layout"], json!({}));
        for field in [
            "inputOnly",
            "zoomUnit",
            "textScalePercent",
            "dangerouslyPermitAudio",
        ] {
            assert!(unscaled.get(field).is_none(), "{field}");
        }
        let explicit_text = RuntimeViewport {
            text_scale_percent: Some(100),
            ..VIEWPORT
        };
        let explicit = session_start_request(inputs, &plan, &preferences, explicit_text)?;
        assert!(explicit.get("zoomUnit").is_none());
        assert_eq!(explicit["textScalePercent"], 100);
        assert_eq!(explicit["layout"], json!({"textScalePercent":100}));
        Ok(())
    }

    #[test]
    fn complete_turn_checks_required_fields_and_optional_array_types() -> Result<()> {
        let turn = json!({
            "session":1, "clock":20, "nextWake":null, "changed":false,
            "logs":["ready"], "errors":["ordinary script exception"],
            "animated":[[3,"opacity","0.5",false]],
            "audio":[{"ctx":1,"state":"running","framesRendered":128,"framesPlayed":128,"underruns":0}]
        });
        validate_complete_turn(&turn)?;
        for (field, invalid) in [
            ("session", json!(false)),
            ("clock", json!(-1)),
            ("nextWake", json!("soon")),
            ("changed", json!(true)),
            ("logs", json!([1])),
            ("errors", json!(null)),
            ("commands", json!({})),
            ("animated", json!({})),
            ("audio", json!(null)),
            ("netSync", json!(null)),
            ("error", json!(null)),
        ] {
            let mut invalid_turn = turn.clone();
            invalid_turn[field] = invalid;
            assert!(validate_complete_turn(&invalid_turn).is_err(), "{field}");
        }
        let mut changed = turn;
        changed["changed"] = json!(true);
        changed["commands"] = json!([]);
        validate_complete_turn(&changed)?;
        changed.as_object_mut().unwrap().remove("nextWake");
        assert!(validate_complete_turn(&changed).is_err());
        Ok(())
    }
}
