//! The browser's persistent cookies on the phone (issue 1473; owner, 2026-12-07: "Cookies are
//! usually kept longer than a single app session"). The engine decides which cookies are
//! persistent and which are expired (`cookies` op, action `nativeKeep`); this host only stores and
//! loads the bytes, as the desktop does (`native-desktop` `profile.rs`), through the shared
//! `bubblepop_native_core::profile_files`. Session cookies are never written.

use std::fs::DirBuilder;
use std::os::unix::fs::DirBuilderExt;
use std::path::PathBuf;
use std::time::{SystemTime, UNIX_EPOCH};

use bubblepop_native_core::Result;
use bubblepop_native_core::profile_files::{CookieWriter, read_snapshot};
use bubblepop_native_core::query::EngineQuery;
use serde_json::{Value, json};

const FILE: &str = "cookies.txt";

/// The profile directory and the thread that writes the saved snapshot.
pub(crate) struct CookieStore {
    directory: PathBuf,
    writer: Option<CookieWriter>,
}

impl CookieStore {
    /// Creates the directory (owner only) when it is missing.
    pub(crate) fn open(directory: &str) -> Result<Self> {
        let directory = PathBuf::from(directory);
        DirBuilder::new().recursive(true).mode(0o700).create(&directory)?;
        Ok(Self { directory, writer: None })
    }

    /// The saved cookies as the engine's jar text, or None when nothing is saved. The engine
    /// drops the expired cookies.
    pub(crate) fn load(&self, engine: &mut impl EngineQuery) -> Result<Option<String>> {
        let saved = read_snapshot(&self.directory.join(FILE))?;
        if saved.is_empty() {
            return Ok(None);
        }
        keep(engine, &saved).map(Some)
    }

    /// Saves the persistent cookies of the jar, on the writer thread. Writes nothing when the
    /// engine keeps none and nothing was saved before.
    pub(crate) fn save(&mut self, engine: &mut impl EngineQuery, jar: &str) -> Result<()> {
        let snapshot = keep(engine, jar)?;
        if snapshot.is_empty() {
            // The last persistent cookie is gone (deleted or expired): remove the file. The
            // writer is joined first, so a pending write cannot bring it back.
            self.writer = None;
            return match std::fs::remove_file(self.directory.join(FILE)) {
                Err(error) if error.kind() != std::io::ErrorKind::NotFound => Err(error.into()),
                _ => Ok(()),
            };
        }
        if self.writer.is_none() {
            self.writer = Some(CookieWriter::start(self.directory.clone())?);
        }
        self.writer.as_ref().ok_or("no cookie writer")?.schedule(snapshot);
        Ok(())
    }
}

/// The engine's persistent subset of a jar (its wire text).
fn keep(engine: &mut impl EngineQuery, jar: &str) -> Result<String> {
    let now = SystemTime::now().duration_since(UNIX_EPOCH)?.as_secs().to_string();
    let mut reply =
        engine.call("", &json!({"op":"cookies","action":"nativeKeep","jar":jar,"now":now}), [1, 1])?;
    match reply["jar"].take() {
        Value::String(snapshot) => Ok(snapshot),
        _ => Err("invalid persistent cookie jar reply".into()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A fake engine. A jar is lines `name=value;persistent|session`; `nativeKeep` keeps the
    /// persistent ones (the real rule, with expiry, is in Lean).
    struct Fake;

    impl EngineQuery for Fake {
        fn call(&mut self, _: &str, request: &Value, _: [u32; 2]) -> Result<Value> {
            assert_eq!(request["op"], "cookies");
            assert_eq!(request["action"], "nativeKeep");
            let kept: Vec<&str> = request["jar"].as_str().unwrap_or("").lines()
                .filter(|line| line.ends_with(";persistent")).collect();
            Ok(json!({"jar": kept.join("\n")}))
        }
    }

    fn scratch(name: &str) -> PathBuf {
        let path = std::env::temp_dir().join(format!("bpk-cookies-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&path);
        path
    }

    #[test]
    fn a_persistent_cookie_is_loaded_by_a_new_store_and_a_session_cookie_is_not() -> Result<()> {
        let dir = scratch("a").join("Foafnaut");
        let dir_text = dir.to_str().unwrap();
        let mut first = CookieStore::open(dir_text)?;
        assert_eq!(first.load(&mut Fake)?, None);
        first.save(&mut Fake, "id=1;persistent\ntmp=2;session")?;
        drop(first); // joins the writer: the file is written
        let second = CookieStore::open(dir_text)?;
        let jar = second.load(&mut Fake)?.ok_or("no saved jar")?;
        assert_eq!(jar, "id=1;persistent");
        assert!(!jar.contains("tmp"));
        let _ = std::fs::remove_dir_all(dir.parent().unwrap());
        Ok(())
    }

    #[test]
    fn a_jar_with_only_session_cookies_saves_nothing_to_load() -> Result<()> {
        let dir = scratch("b").join("Foafnaut");
        let dir_text = dir.to_str().unwrap();
        let mut store = CookieStore::open(dir_text)?;
        store.save(&mut Fake, "tmp=2;session")?;
        drop(store);
        assert_eq!(CookieStore::open(dir_text)?.load(&mut Fake)?, None);
        // A saved cookie that is later gone from the jar is removed from the file.
        let mut store = CookieStore::open(dir_text)?;
        store.save(&mut Fake, "id=1;persistent")?;
        store.save(&mut Fake, "tmp=2;session")?;
        drop(store);
        assert_eq!(CookieStore::open(dir_text)?.load(&mut Fake)?, None);
        let _ = std::fs::remove_dir_all(dir.parent().unwrap());
        Ok(())
    }
}
