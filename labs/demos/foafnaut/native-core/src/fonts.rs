//! The bundled font plan of a native host (`bundledFonts`).
//!
//! The engine decides which bundled fonts a document and its chrome need (`bundledFonts`
//! answers `fonts`, a list of `{path, family, sha256, mode}`) and reads each font with its
//! font policy. This module asks that question when its inputs change and gives each answer
//! item to the host's loader. It has no file access and no engine library: the loader reads the
//! file, checks its SHA-256 (the engine takes `sha256` as the font's name, it does not hash the
//! bytes) and calls `web_session_font_call_bin`. The desktop host does the same steps in
//! `native-desktop/src/main.rs` `prepare_fonts` and `engine.rs` `load_font`.

use std::path::{Component, Path};

use serde::Deserialize;
use serde_json::{Value, json};

use crate::{Result, document::DocumentInputs, query::EngineQuery};

/// One item of the `fonts` answer of `bundledFonts`.
#[derive(Clone, Debug, Deserialize, PartialEq, Eq)]
pub struct FontRequest {
    /// Relative to the font directory: exactly two normal components (`set/file.ttf`).
    pub path: String,
    pub family: String,
    /// Lower-case hex SHA-256 of the file.
    pub sha256: String,
    /// The `fallback` argument of `web_session_font_call_bin`: 0 or 1 a page font, 3 the serif
    /// face, 4 the monospace face.
    pub mode: u32,
}

impl FontRequest {
    /// The field of the engine's load answer that names the loaded family.
    pub fn answer_field(&self) -> Result<&'static str> {
        match self.mode {
            0 | 1 => Ok("family"),
            3 => Ok("serif"),
            4 => Ok("mono"),
            mode => Err(format!("unexpected bundled font load mode {mode}").into()),
        }
    }

    /// The checked relative path: two normal components, no root, no `..`.
    pub fn relative_path(&self) -> Result<&Path> {
        let path = Path::new(&self.path);
        if path.components().count() != 2
            || !path.components().all(|part| matches!(part, Component::Normal(_)))
        {
            return Err(format!("invalid bundled font path {:?}", self.path).into());
        }
        Ok(path)
    }

    /// Checks the engine's answer to the load of this font, as the desktop host does.
    pub fn check_answer(&self, answer: &Value) -> Result<()> {
        let field = self.answer_field()?;
        if answer[field].as_str() != Some(self.family.as_str())
            || answer["glyphs"].as_u64().unwrap_or(0) == 0
        {
            return Err(format!("the engine did not load {:?}: {answer}", self.family).into());
        }
        Ok(())
    }
}

/// What one `bundledFonts` question loaded.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FontOutcome {
    /// Fonts that the engine loaded.
    pub loaded: usize,
    /// Fonts that did not load.
    pub failures: Vec<FontFailure>,
}

/// A font of the plan that did not load. The host reports it and draws on.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FontFailure {
    pub path: String,
    pub family: String,
    pub error: String,
}

/// The inputs that the desktop host keys its font plan on: shell present or not, the viewport
/// (size and scale fields) and the commands.
#[derive(Clone, Debug, PartialEq)]
struct FontKey {
    shell: bool,
    size: [u32; 2],
    zoom_unit: Value,
    text_scale_percent: Value,
    commands: Value,
}

/// Most keys kept. Held fonts stay in the engine session, so a key prepared once stays
/// prepared until `forget` (a new document or session); a host whose scale changes between
/// two values during an animation then asks once for each value.
const MAX_KEYS: usize = 8;

/// The font plan of one engine session and document.
#[derive(Debug, Default)]
pub struct FontPlan {
    prepared: Vec<FontKey>,
}

impl FontPlan {
    /// A new document or a new engine session: the next `prepare` asks again.
    pub fn forget(&mut self) {
        self.prepared.clear();
    }

    /// Before a frame with the request `frame` (the frame fields that the host sends: `commands`,
    /// `zoomUnit`, `textScalePercent`, and `shell` when the engine draws the chrome) at `size`:
    /// asks `bundledFonts` when these inputs are new, and gives each font of the answer to
    /// `load`, which answers the engine's load answer. `inputs` gives the document's inputs;
    /// it runs only when the question is asked. Answers `None` when the inputs were prepared
    /// before (no engine call). The inputs count as prepared even when the question fails, so
    /// a failure is not asked again on each frame.
    pub fn prepare<'a, Q: EngineQuery + ?Sized>(
        &mut self,
        page: &mut Q,
        inputs: impl FnOnce() -> Result<DocumentInputs<'a>>,
        frame: &Value,
        size: [u32; 2],
        mut load: impl FnMut(&mut Q, &FontRequest) -> Result<Value>,
    ) -> Result<Option<FontOutcome>> {
        let key = FontKey {
            shell: frame.get("shell").is_some_and(|shell| !shell.is_null()),
            size,
            zoom_unit: frame.get("zoomUnit").cloned().unwrap_or(Value::Null),
            text_scale_percent: frame.get("textScalePercent").cloned().unwrap_or(Value::Null),
            commands: frame
                .get("commands")
                .filter(|commands| !commands.is_null())
                .cloned()
                .unwrap_or_else(|| json!([])),
        };
        if self.prepared.contains(&key) {
            return Ok(None);
        }
        let inputs = inputs()?;
        let mut request = json!({"op":"bundledFonts","url":inputs.url,"commands":key.commands});
        for field in ["zoomUnit", "textScalePercent", "shell"] {
            if let Some(value) = frame.get(field).filter(|value| !value.is_null()) {
                request[field] = value.clone();
            }
        }
        if self.prepared.len() == MAX_KEYS {
            self.prepared.remove(0);
        }
        self.prepared.push(key);
        let mut outcome = FontOutcome::default();
        let mut answer = inputs.request(page, &request, size)?;
        if let Some(error) = answer["error"].as_str() {
            return Err(format!("bundledFonts: {error}").into());
        }
        let fonts: Vec<FontRequest> = serde_json::from_value(answer["fonts"].take())?;
        for font in fonts {
            let loaded = font
                .answer_field()
                .and_then(|_| font.relative_path().map(|_| ()))
                .and_then(|()| load(page, &font))
                .and_then(|answer| font.check_answer(&answer));
            match loaded {
                Ok(()) => outcome.loaded += 1,
                Err(error) => outcome.failures.push(FontFailure {
                    path: font.path,
                    family: font.family,
                    error: error.to_string(),
                }),
            }
        }
        Ok(Some(outcome))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Fake {
        asked: Vec<Value>,
        fonts: Value,
    }

    impl EngineQuery for Fake {
        fn call(&mut self, _: &str, request: &Value, _: [u32; 2]) -> Result<Value> {
            self.asked.push(request.clone());
            Ok(json!({"fonts":self.fonts}))
        }
    }

    fn font(path: &str, mode: u32) -> Value {
        json!({"path":path,"family":"F","sha256":"00","mode":mode})
    }

    #[test]
    fn asks_once_per_inputs_and_checks_items() {
        let mut page = Fake {
            asked: Vec::new(),
            fonts: json!([font("a/b.ttf", 1), font("../b.ttf", 1), font("/a/b.ttf", 1),
                font("a/b/c.ttf", 1), font("a/c.ttf", 2), font("a/d.ttf", 4)]),
        };
        let inputs = DocumentInputs { url: "app:first", ..DocumentInputs::default() };
        let frame = json!({"zoomUnit":300,"commands":[1],"shell":{"address":"x"}});
        let mut plan = FontPlan::default();
        let mut loaded = Vec::new();
        let outcome = plan
            .prepare(&mut page, || Ok(inputs), &frame, [10, 20], |_, font| {
                loaded.push(font.path.clone());
                Ok(json!({"family":"F","mono":"F","glyphs":3}))
            })
            .unwrap()
            .unwrap();
        assert_eq!(loaded, ["a/b.ttf", "a/d.ttf"]);
        assert_eq!(outcome.loaded, 2);
        assert_eq!(outcome.failures.len(), 4);
        assert_eq!(page.asked, [json!({"op":"bundledFonts","url":"app:first","commands":[1],
            "zoomUnit":300,"shell":{"address":"x"}})]);
        // Same inputs (a different shell text): no question.
        let typed = json!({"zoomUnit":300,"commands":[1],"shell":{"address":"y"}});
        let again = plan.prepare(&mut page, || unreachable!(), &typed, [10, 20], |_, _| unreachable!());
        assert!(again.unwrap().is_none());
        // A new scale, then the old one again: one more question only.
        let scaled = json!({"zoomUnit":200,"commands":[1],"shell":{"address":"y"}});
        page.fonts = json!([]);
        assert!(plan.prepare(&mut page, || Ok(inputs), &scaled, [10, 20], |_, _| unreachable!()).unwrap().is_some());
        assert!(plan.prepare(&mut page, || unreachable!(), &frame, [10, 20], |_, _| unreachable!()).unwrap().is_none());
        assert_eq!(page.asked.len(), 2);
        plan.forget();
        assert!(plan.prepare(&mut page, || Ok(inputs), &frame, [10, 20], |_, _| unreachable!()).unwrap().is_some());
        assert_eq!(page.asked.len(), 3);
    }

    #[test]
    fn a_load_answer_without_the_family_fails() {
        let mut page = Fake { asked: Vec::new(), fonts: json!([font("a/b.ttf", 3)]) };
        let mut plan = FontPlan::default();
        let outcome = plan
            .prepare(&mut page, || Ok(DocumentInputs::default()), &json!({}), [1, 1], |_, _| {
                Ok(json!({"error":"refused"}))
            })
            .unwrap()
            .unwrap();
        assert_eq!(outcome.loaded, 0);
        let failures = outcome.failures;
        assert_eq!(failures.len(), 1);
        assert!(failures[0].error.contains("did not load"));
        assert_eq!(page.asked[0]["commands"], json!([]));
        assert!(page.asked[0].get("shell").is_none());
    }
}
