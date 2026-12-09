use crate::{engine::Session, profile::ProfileStore};
use bubblepop_native_core::runtime::RuntimePreferences;
use serde_json::{Value, json};
use std::borrow::Cow;

// The pod backend enables both the generated field and its trusted submit route. The desktop
// keeps bookmarks and history in the remote pod of Settings, as iOS and Android do (issue
// https://github.com/danbri/factoidal-core/issues/1500; `profile.rs`, `pod_carrier.rs`).
pub const STORAGE_ROOT_FORM: bool = true;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

#[derive(Default)]
pub struct Preferences {
    pub theme: Value,
    pub search: String,
    /// The saved sound setting (issue https://github.com/danbri/factoidal-core/issues/1528), as
    /// the last settings answer gave it; None before one.
    pub sound: Option<bool>,
    /// The chrome settings (`desktopSettingsRead` `toolbar`, issue 1609) that each tab's
    /// `shell` carries; Null before an answer.
    pub toolbar: Value,
    // Memory-only windows use the same Lean profile transaction as saved
    // windows. This snapshot never reaches the filesystem.
    memory_snapshot: String,
    pending_diagnostics: Vec<Value>,
}

impl Preferences {
    pub fn for_shell(theme: Value, search: String) -> Self {
        Self {
            theme,
            search,
            ..Self::default()
        }
    }

    /// Restore happens before the first tab exists. The window records these
    /// engine-authored diagnostics in its first Console after constructing it.
    pub fn take_diagnostics(&mut self) -> Value {
        json!({"diagnostics":std::mem::take(&mut self.pending_diagnostics)})
    }
}

#[derive(Clone, Copy)]
pub struct TextZoom {
    pub percent: u64,
    pub unit: u64,
}

impl TextZoom {
    pub fn on_screen(self, page: &mut Session<'_>, scale: u32) -> Result<u64> {
        let unit = u64::from(scale) * 100;
        if self.unit == unit {
            return Ok(self.percent);
        }
        let answer = page.call(
            "",
            &json!({"op":"restoreTextZoom","textScalePercent":self.percent,
                "textZoomUnit":self.unit,"zoomUnit":unit}),
            [1, 1],
        )?;
        answer["textScalePercent"]
            .as_u64()
            .ok_or_else(|| "missing Lean text zoom".into())
    }

    pub fn save(self, page: &mut Session<'_>, profile: Option<&ProfileStore>) {
        if let Some(profile) = profile
            && let Err(error) = profile.transact(
                page,
                json!({"action":"textZoom","textZoom":self.percent,"textZoomUnit":self.unit}),
            )
        {
            eprintln!("Foafnaut could not save the text zoom: {error}");
        }
    }
}

pub fn read_window(
    page: &mut Session<'_>,
    profile: Option<&ProfileStore>,
) -> (Preferences, Option<TextZoom>) {
    let answer = match profile {
        Some(profile) => profile.transact(page, json!({"action":"desktopSettingsRead"})),
        None => page.call(
            "",
            &json!({"op":"stateProfile","action":"desktopSettingsRead","snapshot":""}),
            [1, 1],
        ),
    };
    let restored = answer.and_then(|mut answer| {
        let zoom = answer["textZoom"]
            .as_u64()
            .zip(answer["textZoomUnit"].as_u64())
            .map(|(percent, unit)| TextZoom { percent, unit });
        let mut preferences = Preferences::default();
        preferences.pending_diagnostics = absorb(page, &mut preferences, &mut answer)?;
        Ok((preferences, zoom))
    });
    match restored {
        Ok(restored) => restored,
        Err(error) => {
            eprintln!("Foafnaut could not read browser settings: {error}");
            (Preferences::default(), None)
        }
    }
}

/// The Settings page. `store`: the saved profile, for the pod section (address, token, the last
/// fact about the pod); a window with no saved profile has none.
pub fn source(
    page: &mut Session<'_>,
    profile: bool,
    store: Option<&ProfileStore>,
    preferences: &Preferences,
) -> Result<String> {
    let runtime = page.runtime_preferences();
    let mut request = json!({"op":"desktopSettingsPage","nativeRustls":true,"profile":profile,
        "theme":preferences.theme,"search":preferences.search,
        "scripts":runtime.scripts,"permitAudio":runtime.permit_audio,
        "encoding":page.document_encoding().as_str(),"locale":page.system_locale().as_str(),
        "storageRootForm":STORAGE_ROOT_FORM && store.is_some(),
        "platform":crate::pod_token::PLATFORM});
    if let Some(sound) = preferences.sound {
        request["sound"] = json!(sound);
    }
    // The toolbar size (issue 1609); the window's scale is the Settings page's scale.
    if let Some(size) = preferences.toolbar["toolbarSize"].as_u64() {
        request["toolbarSize"] = json!(size);
    }
    if let Some(store) = store {
        let Value::Object(pod) = store.pod_settings(page)? else {
            return Err("missing pod settings".into());
        };
        request.as_object_mut().ok_or("invalid Settings request")?.extend(pod);
    }
    let mut answer = page.call("", &request, [1, 1])?;
    match answer["source"].take() {
        Value::String(source) => Ok(source),
        _ => Err("missing Settings source".into()),
    }
}

pub fn apply(
    page: &mut Session<'_>,
    profile: Option<&ProfileStore>,
    preferences: &mut Preferences,
    html: &mut Cow<'static, str>,
    mut effect: Value,
) -> Value {
    let refresh = effect["refreshSettings"] == true;
    let result = (|| -> Result<Value> {
        if effect["action"] == "podToken" {
            // A secret: the keychain or the private file keeps it, never the profile snapshot
            // (`WebRoute.podTokenForm`, `pod_token.rs`). Never logged.
            let store = profile.ok_or("a window with no saved profile keeps no pod token")?;
            let token = effect["argument"].as_str().unwrap_or("");
            store.save_pod_token(page, token)?;
            eprintln!("{}", json!({"foafnautPod":{"token":if token.is_empty() {"removed"} else {"set"}}}));
            // A new token: a read of the pod now, with no failure wait (`PodCopy.syncNow`, issue 1500).
            if let Err(error) = store.transact(page, json!({"action":"podSyncNow"})) {
                eprintln!("{}", json!({"foafnautPod":{"syncNow":"refused","error":error.to_string()}}));
            }
            if refresh {
                *html = source(page, true, Some(store), preferences)?.into();
            }
            return Ok(json!({"diagnostics":[]}));
        }
        let mut answer = if let Some(profile) = profile {
            profile.transact(page, effect)?
        } else {
            effect["op"] = json!("stateProfile");
            effect["snapshot"] = json!(preferences.memory_snapshot);
            page.call("", &effect, [1, 1])?
        };
        let memory_snapshot = if profile.is_none() {
            Some(
                answer["snapshot"]
                    .as_str()
                    .ok_or("missing in-memory Settings snapshot")?
                    .to_owned(),
            )
        } else {
            None
        };
        let diagnostics = absorb(page, preferences, &mut answer)?;
        if let Some(snapshot) = memory_snapshot {
            preferences.memory_snapshot = snapshot;
        }
        if refresh {
            match source(page, profile.is_some(), profile, preferences) {
                Ok(source) => *html = source.into(),
                Err(error) => eprintln!("Foafnaut could not refresh Settings: {error}"),
            }
        }
        Ok(json!({"diagnostics":diagnostics}))
    })();
    match result {
        Ok(diagnostics) => diagnostics,
        Err(error) => {
            eprintln!("Foafnaut could not change browser settings: {error}");
            json!({})
        }
    }
}

/// Decode the engine's preference response before changing host state. Rust
/// transports canonical choices; it does not normalize engines or reduce a
/// sound toggle. In particular a malformed permission field is never accepted.
fn absorb(
    page: &mut Session<'_>,
    preferences: &mut Preferences,
    answer: &mut Value,
) -> Result<Vec<Value>> {
    let runtime = RuntimePreferences::from_settings(answer)?;
    let diagnostics = match answer.get("diagnostics") {
        Some(Value::Array(items)) => items.clone(),
        _ => return Err("missing or invalid Settings diagnostics".into()),
    };
    let theme = answer["shell"]["theme"].take();
    if theme.is_string() {
        preferences.theme = theme;
    }
    if let Value::String(search) = answer["search"].take() {
        preferences.search = search;
    }
    if answer["toolbar"].is_object() {
        preferences.toolbar = answer["toolbar"].take();
    }
    if let Value::String(encoding) = answer["encoding"].take() {
        page.set_document_encoding(encoding);
    }
    if let Some(sound) = answer["sound"].as_bool() {
        // The engine decides what the value does (`WebAudioRun.soundNow`); the host passes it.
        preferences.sound = Some(sound);
        let request = json!({"op":"sound","sound":if sound {"on"} else {"off"}});
        match page.call("", &request, [1, 1]) {
            Ok(applied) => eprintln!("{}", json!({"foafnautAudio":"setting","saved":request["sound"],
                "applies":applied["sound"],"label":applied["label"],"from":applied["from"]})),
            Err(error) => eprintln!("Foafnaut could not give the sound setting to the engine: {error}"),
        }
    }
    page.set_runtime_preferences(runtime);
    Ok(diagnostics)
}
