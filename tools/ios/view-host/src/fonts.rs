//! The bundled font files of the iOS host (issue https://github.com/danbri/factoidal-core/issues/1473).
//!
//! The app copies the pinned OFL set (`third_party/fonts`) into its bundle as `fonts`
//! (`tools/ios/signing/prepare-inputs.sh`) and gives that directory to the host
//! (`bpk_view_set_font_dir`). The engine chooses the fonts (`bundledFonts`, shared plan
//! `native-core` `fonts::FontPlan`). This module reads a chosen file and checks its SHA-256
//! before the engine gets it: the engine takes the hash as the font's name and does not
//! compute it. The desktop host does the same check (`native-desktop/src/engine.rs`
//! `load_font`).

use std::path::PathBuf;

use bubblepop_native_core::fonts::FontRequest;
use sha2::{Digest, Sha256};

use crate::Result;

pub(crate) struct FontFiles {
    directory: PathBuf,
}

impl FontFiles {
    pub fn new(directory: impl Into<PathBuf>) -> Self {
        Self { directory: directory.into() }
    }

    /// The bytes of `font`, after the path check and the SHA-256 check. A file whose SHA-256
    /// is not the one the engine named is refused.
    pub fn read_checked(&self, font: &FontRequest) -> Result<Vec<u8>> {
        let path = self.directory.join(font.relative_path()?);
        let bytes = std::fs::read(&path)
            .map_err(|error| format!("bundled font {}: {error}", path.display()))?;
        if format!("{:x}", Sha256::digest(&bytes)) != font.sha256 {
            return Err(format!("bundled font checksum mismatch: {}", path.display()).into());
        }
        Ok(bytes)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use bubblepop_native_core::document::DocumentInputs;
    use bubblepop_native_core::fonts::FontPlan;
    use bubblepop_native_core::query::EngineQuery;
    use serde_json::{Value, json};

    /// An engine that answers `bundledFonts` with `fonts` and records the requests.
    struct Fake {
        asked: Vec<Value>,
        fonts: Value,
        loaded: Vec<(String, usize, String, u32)>,
    }

    impl EngineQuery for Fake {
        fn call(&mut self, _: &str, request: &Value, _: [u32; 2]) -> Result<Value> {
            self.asked.push(request.clone());
            Ok(json!({"fonts":self.fonts}))
        }
    }

    fn hex(bytes: &[u8]) -> String {
        format!("{:x}", Sha256::digest(bytes))
    }

    #[test]
    fn fonts_load_from_the_directory_with_the_checksum_check() {
        let directory = std::env::temp_dir().join(format!("bpk-fonts-{}", std::process::id()));
        std::fs::create_dir_all(directory.join("set")).unwrap();
        std::fs::write(directory.join("set/good.ttf"), b"good font").unwrap();
        std::fs::write(directory.join("set/bad.ttf"), b"changed font").unwrap();
        let files = FontFiles::new(&directory);
        let mut page = Fake {
            asked: Vec::new(),
            loaded: Vec::new(),
            fonts: json!([
                {"path":"set/good.ttf","family":"Good","sha256":hex(b"good font"),"mode":1},
                {"path":"set/bad.ttf","family":"Bad","sha256":hex(b"bad font"),"mode":4},
                {"path":"set/none.ttf","family":"None","sha256":hex(b""),"mode":1},
            ]),
        };
        let inputs = DocumentInputs { url: "app:page", ..DocumentInputs::default() };
        // The frame fields of BrowserView::frame_fields: zoomUnit and textScalePercent.
        let frame = json!({"zoomUnit":300,"textScalePercent":300,"commands":[],"shell":{"address":"🙂"}});
        let mut plan = FontPlan::default();
        let mut load = |page: &mut Fake, font: &FontRequest| -> Result<Value> {
            let bytes = files.read_checked(font)?;
            page.loaded.push((font.family.clone(), bytes.len(), font.sha256.clone(), font.mode));
            Ok(json!({"family":font.family,"glyphs":1}))
        };
        let outcome = plan.prepare(&mut page, || Ok(inputs), &frame, [390, 844], &mut load)
            .unwrap().unwrap();
        assert_eq!(outcome.loaded, 1);
        let failures = outcome.failures;
        // bundledFonts is asked with the shell, as the desktop host asks.
        assert_eq!(page.asked.len(), 1);
        assert_eq!(page.asked[0]["op"], "bundledFonts");
        assert_eq!(page.asked[0]["shell"], json!({"address":"🙂"}));
        assert_eq!(page.asked[0]["zoomUnit"], 300);
        // The text zoom goes to bundledFonts too, as on the desktop host.
        assert_eq!(page.asked[0]["textScalePercent"], 300);
        // The good file loads; the changed file is refused before the engine; the missing file fails.
        assert_eq!(page.loaded, [("Good".to_owned(), 9, hex(b"good font"), 1)]);
        assert_eq!(failures.len(), 2);
        assert!(failures[0].error.contains("checksum mismatch"), "{failures:?}");
        assert_eq!(failures[0].family, "Bad");
        assert_eq!(failures[1].family, "None");
        // The plan is kept: the same inputs ask nothing.
        let again = plan.prepare(&mut page, || Ok(inputs), &frame, [390, 844], &mut load).unwrap();
        assert!(again.is_none());
        assert_eq!(page.asked.len(), 1);
        std::fs::remove_dir_all(&directory).unwrap();
    }

    /// An engine that answers `bundledFonts` with one bundled font and one installed face, as
    /// `WebSystemFonts` does for Japanese text with a CoreText inventory.
    struct FakeSystem {
        asked: Vec<Value>,
        loaded: Vec<(String, String, u32, usize)>,
    }

    impl EngineQuery for FakeSystem {
        fn call(&mut self, _: &str, request: &Value, _: [u32; 2]) -> Result<Value> {
            self.asked.push(request.clone());
            Ok(json!({"fonts":[{"path":"set/good.ttf","family":"Good","sha256":hex(b"good font"),"mode":0}],
                "systemFonts":[{"id":"Hiragino-W3","family":"Hiragino Sans","name":"system:file:0:Hiragino-W3",
                    "mode":1,"after":1}]}))
        }
    }

    #[test]
    fn system_faces_come_from_the_inventory_after_the_bundled_sans() {
        use bubblepop_native_core::system_fonts::{FaceSource, SystemFace, SystemInventory};
        let directory = std::env::temp_dir().join(format!("bpk-sysfonts-{}", std::process::id()));
        std::fs::create_dir_all(directory.join("set")).unwrap();
        std::fs::write(directory.join("set/good.ttf"), b"good font").unwrap();
        std::fs::write(directory.join("hiragino.ttc"), b"installed face").unwrap();
        let files = FontFiles::new(&directory);
        // A fake inventory: one file face (CoreText faces give tables; the plan is the same).
        let inventory = SystemInventory {
            platform: "ios".into(),
            weight_scale: "coretext".into(),
            faces: vec![SystemFace { id: "Hiragino-W3".into(), family: "Hiragino Sans".into(),
                style: "W3".into(), weight: 0,
                source: FaceSource::File { path: directory.join("hiragino.ttc"), index: 0 } }],
        };
        let mut page = FakeSystem { asked: Vec::new(), loaded: Vec::new() };
        let inputs = DocumentInputs { url: "app:page", ..DocumentInputs::default() };
        let outcome = FontPlan::default()
            .prepare_with_system(&mut page, || Ok(inputs), &json!({"commands":[]}), [390, 844],
                Some(&inventory),
                |page, font| {
                    let bytes = files.read_checked(font)?;
                    page.loaded.push((font.family.clone(), font.sha256.clone(), font.mode, bytes.len()));
                    Ok(json!({"family":font.family,"glyphs":1}))
                },
                |page, face| {
                    let bytes = inventory.bytes(&face.id)?;
                    page.loaded.push((face.family.clone(), face.name.clone(), face.mode, bytes.len()));
                    Ok(json!({"family":face.family,"glyphs":1}))
                })
            .unwrap()
            .unwrap();
        assert_eq!(outcome.loaded, 2, "{:?}", outcome.failures);
        // The request carries the inventory; the engine decides.
        assert_eq!(page.asked[0]["platform"], "ios");
        assert_eq!(page.asked[0]["weightScale"], "coretext");
        assert_eq!(page.asked[0]["systemFaces"][0]["family"], "Hiragino Sans");
        // The bundled sans first (mode 0 replaces the held list), then the installed face.
        assert_eq!(page.loaded, [
            ("Good".to_owned(), hex(b"good font"), 0, 9),
            ("Hiragino Sans".to_owned(), "system:file:0:Hiragino-W3".to_owned(), 1, 14)]);
        std::fs::remove_dir_all(&directory).unwrap();
    }

    #[test]
    fn a_path_outside_the_directory_is_refused() {
        let files = FontFiles::new("/nonexistent");
        let font = FontRequest { path: "../etc/passwd".into(), family: "x".into(),
            sha256: String::new(), mode: 1 };
        assert!(files.read_checked(&font).unwrap_err().to_string().contains("invalid bundled font path"));
    }
}
