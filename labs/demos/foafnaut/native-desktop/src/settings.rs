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
        if effect["action"] == "storageRoot" {
            profile.pod_selection(page, Some(effect))?;
        } else {
            let mut answer = profile.transact(page, effect)?;
            let theme = answer["shell"]["theme"].take();
            if !theme.is_string() {
                return Err("missing Lean chrome theme".into());
            }
            *window_theme = theme;
        }
        if refresh {
            *html = source(page, true, window_theme)?.into();
        }
        Ok(())
    })();
    if let Err(error) = result {
        eprintln!("Foafnaut could not apply Settings: {error}");
    }
}
