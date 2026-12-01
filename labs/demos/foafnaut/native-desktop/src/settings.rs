use crate::{engine::Session, profile::ProfileStore};
use serde_json::{Value, json};
use std::borrow::Cow;

// The pod backend enables both the generated field and its trusted submit route.
pub const STORAGE_ROOT_FORM: bool = false;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

pub fn read_theme(page: &mut Session<'_>, profile: Option<&ProfileStore>) -> Value {
    let Some(profile) = profile else {
        return Value::Null;
    };
    match profile.transact(page, json!({"action":"themeRead"})) {
        Ok(mut answer) => answer["shell"]["theme"].take(),
        Err(error) => {
            eprintln!("Foafnaut could not read the chrome theme: {error}");
            Value::Null
        }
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
) -> (Value, Option<TextZoom>) {
    let Some(profile) = profile else {
        return (Value::Null, None);
    };
    match profile.transact(page, json!({"action":"desktopSettingsRead"})) {
        Ok(mut answer) => {
            let zoom = answer["textZoom"]
                .as_u64()
                .zip(answer["textZoomUnit"].as_u64())
                .map(|(percent, unit)| TextZoom { percent, unit });
            (answer["shell"]["theme"].take(), zoom)
        }
        Err(error) => {
            eprintln!("Foafnaut could not read browser settings: {error}");
            (Value::Null, None)
        }
    }
}

pub fn source(page: &mut Session<'_>, profile: bool, theme: &Value) -> Result<String> {
    let mut answer = page.call(
        "",
        &json!({"op":"desktopSettingsPage","nativeRustls":true,"profile":profile,"theme":theme,
            "storageRootForm":STORAGE_ROOT_FORM}),
        [1, 1],
    )?;
    match answer["source"].take() {
        Value::String(source) => Ok(source),
        _ => Err("missing Settings source".into()),
    }
}

pub fn apply(
    page: &mut Session<'_>,
    profile: Option<&ProfileStore>,
    window_theme: &mut Value,
    html: &mut Cow<'static, str>,
    effect: Value,
) {
    let Some(profile) = profile else {
        return;
    };
    let refresh = effect["refreshSettings"] == true;
    let result = (|| -> Result<()> {
        let mut answer = profile.transact(page, effect)?;
        let theme = answer["shell"]["theme"].take();
        if !theme.is_string() {
            return Err("missing Lean chrome theme".into());
        }
        *window_theme = theme;
        if refresh {
            *html = source(page, true, window_theme)?.into();
        }
        Ok(())
    })();
    if let Err(error) = result {
        eprintln!("Foafnaut could not change the chrome theme: {error}");
    }
}
