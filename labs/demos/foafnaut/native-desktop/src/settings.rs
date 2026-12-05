use crate::{engine::Session, profile::ProfileStore};
use bubblepop_native_core::runtime::RuntimePreferences;
use serde_json::{Value, json};
use std::borrow::Cow;

// The pod backend enables both the generated field and its trusted submit route.
pub const STORAGE_ROOT_FORM: bool = false;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

#[derive(Default)]
pub struct Preferences {
    pub theme: Value,
    pub search: String,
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

pub fn source(page: &mut Session<'_>, profile: bool, preferences: &Preferences) -> Result<String> {
    let runtime = page.runtime_preferences();
    let request = json!({"op":"desktopSettingsPage","nativeRustls":true,"profile":profile,
        "theme":preferences.theme,"search":preferences.search,
        "scripts":runtime.scripts,"permitAudio":runtime.permit_audio,
        "encoding":page.document_encoding().as_str(),"locale":page.system_locale().as_str(),
        "storageRootForm":STORAGE_ROOT_FORM});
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
            match source(page, profile.is_some(), preferences) {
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
    page: &Session<'_>,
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
    if let Value::String(encoding) = answer["encoding"].take() {
        page.set_document_encoding(encoding);
    }
    page.set_runtime_preferences(runtime);
    Ok(diagnostics)
}
