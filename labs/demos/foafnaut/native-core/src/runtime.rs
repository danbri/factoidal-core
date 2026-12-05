//! Runtime preferences and startup-plan transport shared by native hosts.
//!
//! Lean owns setting aliases, defaults, permission changes, availability
//! decisions and UI text. The host keeps its canonical reply and copies the
//! selected values to a new session. No window, profile or module I/O lives here.

use serde::Deserialize;
use serde_json::{Map, Value, json};

use crate::{Result, query::EngineQuery};

/// Canonical fields from the engine's Settings reply. The empty script setting
/// asks the engine for its default; this transport does not choose that engine.
#[derive(Clone, Debug, Default, Deserialize, Eq, PartialEq)]
#[serde(rename_all = "camelCase")]
pub struct RuntimePreferences {
    pub scripts: String,
    pub permit_audio: bool,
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
pub fn plan_for_start(
    page: &mut impl EngineQuery,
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

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::VecDeque;

    #[derive(Default)]
    struct Query {
        answers: VecDeque<Value>,
        calls: Vec<Value>,
    }

    impl EngineQuery for Query {
        fn call(&mut self, _html: &str, request: &Value, _size: [u32; 2]) -> Result<Value> {
            self.calls.push(request.clone());
            self.answers
                .pop_front()
                .ok_or_else(|| "unexpected query".into())
        }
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
        };
        let original = json!({
            "engine":"none", "name":"None", "run":false,
            "marker":"JS OFF", "notice":"", "diagnostics":[],
            "render":{"scripting":false,"scriptDisposition":"skipped","scriptNotice":""}
        });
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
            answers: VecDeque::from([ordinary, availability.clone(), refused.clone()]),
            calls: Vec::new(),
        };
        let plan = plan_for_start(&mut page, &current, Some(&cached), 1, true, [400, 300])?;
        assert_eq!(page.calls.len(), 3);
        assert_eq!(page.calls[0]["setting"], "quickjs");
        assert_eq!(page.calls[0]["formInput"], true);
        assert!(page.calls[0].get("availability").is_none());
        assert_eq!(page.calls[1], json!({"op":"scriptSession","action":"info"}));
        assert_eq!(page.calls[2]["setting"], "quickjs");
        assert_eq!(page.calls[2]["availability"], availability);
        assert_eq!(plan.engine, "quickjs");
        assert!(!plan.run);
        assert_eq!(plan.notice, "engine notice");
        assert_eq!(
            plan.diagnostics,
            *refused["diagnostics"].as_array().unwrap()
        );
        assert_eq!(plan.render, *refused["render"].as_object().unwrap());
        Ok(())
    }
}
