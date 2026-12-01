use crate::{Viewport, engine::Session, profile::ProfileStore};
use serde_json::{Value, json};
use std::borrow::Cow;

// The pod backend enables both the generated field and its trusted submit route.
pub const STORAGE_ROOT_FORM: bool = false;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

#[derive(Default)]
pub struct Preferences {
    pub theme: Value,
    pub search: String,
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
    let Some(profile) = profile else {
        return (Preferences::default(), None);
    };
    match profile.transact(page, json!({"action":"desktopSettingsRead"})) {
        Ok(mut answer) => {
            let zoom = answer["textZoom"]
                .as_u64()
                .zip(answer["textZoomUnit"].as_u64())
                .map(|(percent, unit)| TextZoom { percent, unit });
            if let Value::String(encoding) = answer["encoding"].take() {
                page.set_document_encoding(encoding);
            }
            if let Value::String(mode) = answer["scripts"].take() {
                page.set_script_mode(mode);
            }
            let preferences = Preferences {
                theme: answer["shell"]["theme"].take(),
                search: answer["search"].as_str().unwrap_or_default().to_owned(),
            };
            (preferences, zoom)
        }
        Err(error) => {
            eprintln!("Foafnaut could not read browser settings: {error}");
            (Preferences::default(), None)
        }
    }
}

pub fn source(page: &mut Session<'_>, profile: bool, preferences: &Preferences) -> Result<String> {
    let request = json!({"op":"desktopSettingsPage","nativeRustls":true,"profile":profile,
        "theme":preferences.theme,"search":preferences.search,
        "encoding":page.document_encoding().as_str(),"locale":page.system_locale().as_str(),
        "scriptMode":page.script_mode().as_str(),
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
    effect: Value,
) {
    let refresh = effect["refreshSettings"] == true;
    let result = (|| -> Result<()> {
        if let Some(profile) = profile {
            let mut answer = profile.transact(page, effect)?;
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
            if let Value::String(mode) = answer["scripts"].take() {
                page.set_script_mode(mode);
            }
        } else {
            let Some(argument) = effect["argument"].as_str() else {
                return Ok(());
            };
            match effect["action"].as_str() {
                Some("search") => preferences.search = argument.to_owned(),
                Some("encoding") => page.set_document_encoding(argument.to_owned()),
                Some("scriptMode") => page.set_script_mode(argument.to_owned()),
                _ => return Ok(()),
            }
        }
        if refresh {
            *html = source(page, profile.is_some(), preferences)?.into();
        }
        Ok(())
    })();
    if let Err(error) = result {
        eprintln!("Foafnaut could not change browser settings: {error}");
    }
}

pub fn apply_window(
    page: &mut Session<'_>,
    profile: Option<&ProfileStore>,
    preferences: &mut Preferences,
    html: &mut Cow<'static, str>,
    effect: Value,
    viewport: Viewport,
) -> Result<Option<TextZoom>> {
    if effect["action"] != "textZoom" {
        apply(page, profile, preferences, html, effect);
        return Ok(None);
    }
    let mut request = json!({"op":"textZoom","zoom":effect["argument"]});
    viewport.apply_scale(&mut request);
    let answer = page.call("", &request, [1, 1])?;
    let Some(percent) = answer["textScalePercent"].as_u64() else {
        return Err("missing Lean Settings text size".into());
    };
    let unit = u64::from(viewport.backing_scale) * 100;
    if percent == viewport.text_scale.unwrap_or(unit) {
        return Ok(None);
    }
    let zoom = TextZoom { percent, unit };
    zoom.save(page, profile);
    Ok(Some(zoom))
}
