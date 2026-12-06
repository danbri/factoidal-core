use std::error::Error;
use std::io;
use std::path::PathBuf;

use serde::Deserialize;
use serde_json::json;

use crate::document::Document;
use crate::download::replace_selected_file;
use crate::engine::Session;

#[derive(Deserialize)]
struct Plan {
    name: String,
    source: Source,
}

#[derive(Deserialize)]
#[serde(rename_all = "lowercase")]
enum Source {
    Original,
    Utf8,
}

pub fn save(
    page: &mut Session<'_>,
    document: &Document,
    panel: impl FnOnce(&str) -> Option<PathBuf>,
) -> Result<bool, Box<dyn Error>> {
    let original = document.original_source();
    let plan: Plan = serde_json::from_value(page.call(
        "",
        &json!({"op":"pageSavePlan", "url":document.url, "heldOriginal":original.is_some()}),
        [1, 1],
    )?)?;
    let bytes = match plan.source {
        Source::Original => original.ok_or("Save plan requested unavailable original bytes")?,
        Source::Utf8 => document.html.as_bytes(),
    };
    Ok(write_with_panel(&plan.name, bytes, panel)?)
}

fn write_with_panel(
    suggested: &str,
    bytes: &[u8],
    panel: impl FnOnce(&str) -> Option<PathBuf>,
) -> io::Result<bool> {
    let Some(path) = panel(suggested) else {
        return Ok(false);
    };
    replace_selected_file(&path, bytes)?;
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    use std::os::unix::fs::{PermissionsExt, symlink};
    use std::time::{SystemTime, UNIX_EPOCH};

    struct Scratch(PathBuf);

    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn scratch() -> io::Result<Scratch> {
        let tick = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_err(io::Error::other)?
            .as_nanos();
        let path =
            std::env::temp_dir().join(format!("foafnaut-save-test-{}-{tick}", std::process::id()));
        fs::create_dir(&path)?;
        Ok(Scratch(path))
    }

    #[test]
    fn a_cancelled_panel_writes_nothing_and_only_the_granted_leaf_changes()
    -> Result<(), Box<dyn Error>> {
        let fixture = scratch()?;
        let dir = &fixture.0;
        let suggested = dir.join("from-page.html");
        let chosen = dir.join("my archive.html");
        let sibling = dir.join("keep.html");
        fs::write(&chosen, b"old")?;
        fs::write(&sibling, b"keep")?;
        let bytes = b"<meta charset=windows-1252><p>Caf\xe9</p>";
        assert!(!write_with_panel("from-page.html", bytes, |name| {
            assert_eq!(name, "from-page.html");
            None
        })?);
        assert_eq!(fs::read(&chosen)?, b"old");
        assert!(write_with_panel("from-page.html", bytes, |_| Some(
            chosen.clone()
        ))?);
        assert_eq!(fs::read(&chosen)?, bytes);
        assert_eq!(fs::metadata(&chosen)?.permissions().mode() & 0o777, 0o600);
        assert_eq!(fs::read(&sibling)?, b"keep");
        assert!(!suggested.exists());
        assert_eq!(fs::read_dir(dir)?.count(), 2);
        Ok(())
    }

    #[test]
    fn a_failed_replacement_removes_staging_and_a_symlink_target_is_never_written()
    -> Result<(), Box<dyn Error>> {
        let fixture = scratch()?;
        let dir = &fixture.0;
        let subdir = dir.join("folder");
        let target = dir.join("existing");
        let selected = dir.join("picked.html");
        fs::create_dir(&subdir)?;
        fs::write(&target, b"untouched")?;
        symlink(&target, &selected)?;
        assert!(write_with_panel("page.html", b"source", |_| Some(subdir.clone())).is_err());
        assert_eq!(fs::read_dir(dir)?.count(), 3);
        assert!(write_with_panel("page.html", b"source", |_| Some(
            selected.clone()
        ))?);
        assert!(!fs::symlink_metadata(&selected)?.file_type().is_symlink());
        assert_eq!(fs::read(&selected)?, b"source");
        assert_eq!(fs::read(&target)?, b"untouched");
        Ok(())
    }
    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the renderer with pageSavePlan"]
    fn packaged_engine_preserves_original_and_generated_source() -> Result<(), Box<dyn Error>> {
        use crate::document::LocalFile;
        use crate::engine::Engine;
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = Engine::open(&PathBuf::from(library))?;
        let mut page = engine.session()?;
        let fixture = scratch()?;
        let dir = &fixture.0;
        let input = dir.join("April sales.html");
        let exact = b"<!doctype html><meta charset=windows-1252><p>Caf\xe9</p>";
        fs::write(&input, exact)?;
        let document = LocalFile::select(&input)?.read(&engine, true)?;
        assert!(document.html.contains("Café"));
        assert_eq!(document.original_source(), Some(exact.as_slice()));
        let archived = dir.join("my copy.html");
        let generated = dir.join("settings.html");
        assert!(save(&mut page, &document, |suggestion| {
            assert_eq!(suggestion, "April sales.html");
            Some(archived.clone())
        })?);
        assert_eq!(fs::read(&archived)?, exact);
        let built_in = Document::internal("<p>Foafnaut 設</p>".into(), "foafnaut://settings".into());
        assert!(save(&mut page, &built_in, |_| Some(generated.clone()))?);
        assert_eq!(fs::read(&generated)?, built_in.html.as_bytes());
        Ok(())
    }
}
