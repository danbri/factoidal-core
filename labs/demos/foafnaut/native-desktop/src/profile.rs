//! The engine owns the snapshot. This module holds a profile lease while it
//! reads the old bytes, calls the engine, and durably replaces the file.

use std::fs::{self, DirBuilder, File, OpenOptions};
use std::io::{self, Read, Write};
use std::os::fd::AsRawFd;
use std::os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt};
use std::path::PathBuf;
use std::time::{SystemTime, UNIX_EPOCH};

use serde_json::{Value, json};

use crate::engine::Session;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

// The same byte boundary as WebState.profileMaxBytes.
const LIMIT: u64 = 16 * 1024 * 1024;

#[derive(Clone)]
pub struct ProfileStore {
    directory: PathBuf,
}

impl ProfileStore {
    pub fn discover() -> Option<Self> {
        if std::env::var_os("FOAFNAUT_NO_STATE").is_some_and(|value| value == "1") {
            return None;
        }
        let configured = |name| std::env::var_os(name).filter(|value| !value.is_empty());
        let root = if let Some(path) = configured("FOAFNAUT_STATE_DIR") {
            PathBuf::from(path)
        } else if cfg!(target_os = "macos") {
            PathBuf::from(configured("HOME")?).join("Library/Application Support/foafnaut")
        } else {
            configured("XDG_DATA_HOME")
                .map(PathBuf::from)
                .or_else(|| {
                    configured("HOME").map(|home| PathBuf::from(home).join(".local/share"))
                })?
                .join("foafnaut")
        };
        Some(Self {
            directory: root.join("bubblewrap"),
        })
    }

    pub fn transact(&self, page: &mut Session<'_>, mut request: Value) -> Result<Value> {
        let lease = self.take_lease()?;
        let source = self.read()?;
        request["op"] = json!("stateProfile");
        request["snapshot"] = json!(source);
        request["now"] = json!(u64::try_from(
            SystemTime::now().duration_since(UNIX_EPOCH)?.as_millis()
        )?);
        let mut answer = page.call("", &request, [1, 1])?;
        if let Some(snapshot) = answer
            .as_object_mut()
            .and_then(|answer| answer.remove("snapshot"))
        {
            self.replace(snapshot.as_str().ok_or("invalid profile snapshot effect")?)?;
        }
        drop(lease);
        Ok(answer)
    }

    pub fn search(&self, page: &mut Session<'_>, mut request: Value) -> Result<Value> {
        let _lease = self.take_lease()?;
        request["snapshot"] = json!(self.read()?);
        request["state"] = json!(true);
        page.call("", &request, [1, 1])
    }

    pub fn visit(&self, page: &mut Session<'_>, url: &str, title: &str, from: &str) -> Result<()> {
        self.transact(
            page,
            json!({"action":"visit","url":url,"title":title,"from":from}),
        )?;
        Ok(())
    }

    fn take_lease(&self) -> io::Result<File> {
        DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(&self.directory)?;
        let directory = fs::symlink_metadata(&self.directory)?;
        if !directory.is_dir() || !private(&directory) {
            return Err(io::Error::other("browser profile directory is not private"));
        }
        let lease = OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .mode(0o600)
            .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
            .open(self.directory.join("lock"))?;
        check_file(&lease)?;
        // SAFETY: the live descriptor refers to the dedicated lock file. Its drop
        // releases the advisory lock. The file remains in place across processes.
        let acquired = unsafe { libc::flock(lease.as_raw_fd(), libc::LOCK_EX | libc::LOCK_NB) };
        if acquired == 0 {
            Ok(lease)
        } else {
            Err(io::Error::last_os_error())
        }
    }

    fn read(&self) -> io::Result<String> {
        let file = match OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
            .open(self.directory.join("state.json"))
        {
            Ok(file) => file,
            Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(String::new()),
            Err(error) => return Err(error),
        };
        check_file(&file)?;
        let mut snapshot = String::new();
        file.take(LIMIT + 1).read_to_string(&mut snapshot)?;
        if snapshot.is_empty() || snapshot.len() as u64 > LIMIT {
            return Err(io::Error::other("invalid browser profile snapshot size"));
        }
        Ok(snapshot)
    }

    fn replace(&self, snapshot: &str) -> Result<()> {
        if snapshot.is_empty() || snapshot.len() as u64 > LIMIT {
            return Err("invalid browser profile snapshot effect size".into());
        }
        let time = SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos();
        let temporary = self
            .directory
            .join(format!(".state-{}-{time}.tmp", std::process::id()));
        let mut file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o600)
            .open(&temporary)?;
        let result = (|| -> io::Result<()> {
            file.write_all(snapshot.as_bytes())?;
            file.sync_all()?;
            fs::rename(&temporary, self.directory.join("state.json"))?;
            File::open(&self.directory)?.sync_all()
        })();
        if result.is_err() {
            let _ = fs::remove_file(&temporary);
        }
        Ok(result?)
    }
}

fn private(metadata: &fs::Metadata) -> bool {
    // SAFETY: geteuid has no preconditions.
    metadata.uid() == unsafe { libc::geteuid() } && metadata.mode() & 0o077 == 0
}

fn check_file(file: &File) -> io::Result<()> {
    let metadata = file.metadata()?;
    if metadata.is_file() && private(&metadata) && metadata.nlink() == 1 {
        Ok(())
    } else {
        Err(io::Error::other(
            "browser profile file is not private and regular",
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicU64, Ordering};

    struct TemporaryProfile(ProfileStore);

    impl TemporaryProfile {
        fn create() -> Result<Self> {
            static NEXT_PROFILE: AtomicU64 = AtomicU64::new(0);
            let time = SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos();
            let sequence = NEXT_PROFILE.fetch_add(1, Ordering::Relaxed);
            let directory = std::env::temp_dir().join(format!(
                "foafnaut-profile-{}-{time}-{sequence}",
                std::process::id()
            ));
            DirBuilder::new().mode(0o700).create(&directory)?;
            Ok(Self(ProfileStore { directory }))
        }
    }

    impl Drop for TemporaryProfile {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0.directory);
        }
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the renderer with desktop profile search"]
    fn packaged_engine_searches_the_private_profile_without_writing() -> Result<()> {
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = crate::engine::Engine::open(std::path::Path::new(&library))?;
        let mut page = engine.session()?;
        let profile = TemporaryProfile::create()?;
        profile
            .0
            .visit(&mut page, "https://example.test/steel", "Steel Archive", "")?;
        profile
            .0
            .visit(&mut page, "https://example.test/other", "Unrelated", "")?;
        let settings = "foafnaut:settings";
        let provider = "mojeek";
        let href = "foafnaut:search-engine/mojeek";
        let denied = page.call(
            "",
            &json!({"op":"shellRoute","nativeProfile":true,
            "document":"https://example.test/steel","base":settings,"href":href}),
            [1, 1],
        )?;
        assert!(denied["preference"].is_null());
        let trusted = page.call(
            "",
            &json!({"op":"shellRoute","nativeProfile":true,
            "document":settings,"base":settings,"href":href}),
            [1, 1],
        )?;
        assert_eq!(trusted["preference"]["argument"], provider);
        profile
            .0
            .transact(&mut page, trusted["preference"].clone())?;
        drop(page);
        let mut page = engine.session()?;
        let (preferences, _) = crate::settings::read_window(&mut page, Some(&profile.0));
        assert_eq!(preferences.search, provider);
        let original = profile.0.read()?;
        let result = profile.0.search(
            &mut page,
            json!({"op":"searchPage","url":"foafnaut:search/steel+archive"}),
        )?;
        let source = result["source"].as_str().ok_or("missing search document")?;
        assert!(source.contains("You typed: steel archive"));
        assert!(source.contains("Steel Archive"));
        assert!(!source.contains("Unrelated"));
        assert!(source.contains("https://www.mojeek.com/search?q=steel+archive"));
        let chosen = page.call(
            "",
            &json!({"op":"shellRoute","document":settings,"base":settings,
            "address":"steel archive","search":preferences.search}),
            [1, 1],
        )?;
        assert_eq!(
            chosen["url"],
            "https://www.mojeek.com/search?q=steel+archive"
        );
        let rendered = crate::settings::source(&mut page, true, &preferences)?;
        assert!(rendered.contains("class=\"chosen\" href=\"foafnaut:search-engine/mojeek\""));
        assert_eq!(profile.0.read()?, original);
        let mut session_only = crate::settings::Preferences::default();
        let mut settings_html = std::borrow::Cow::Borrowed("");
        crate::settings::apply(
            &mut page,
            None,
            &mut session_only,
            &mut settings_html,
            trusted["preference"].clone(),
        );
        assert_eq!(session_only.search, provider);
        assert!(settings_html.contains("class=\"chosen\" href=\"foafnaut:search-engine/mojeek\""));
        assert!(!settings_html.contains("href=\"foafnaut:history\""));
        assert_eq!(profile.0.read()?, original);
        Ok(())
    }

    #[test]
    fn profile_lock_serializes_the_read_and_atomic_replace() -> Result<()> {
        let profile = TemporaryProfile::create()?;
        let store = &profile.0;
        let lease = store.take_lease()?;
        assert_eq!(
            store.take_lease().unwrap_err().kind(),
            io::ErrorKind::WouldBlock
        );
        assert!(store.read()?.is_empty());
        store.replace("committed snapshot")?;
        drop(lease);
        let _lease = store.take_lease()?;
        assert_eq!(store.read()?, "committed snapshot");
        Ok(())
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to a native libweb-render with desktopSettingsRead"]
    fn packaged_engine_restores_explicit_text_zoom_from_the_profile() -> Result<()> {
        use crate::settings::{TextZoom, read_window};
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = crate::engine::Engine::open(std::path::Path::new(&library))?;
        let profile = TemporaryProfile::create()?;
        let store = &profile.0;
        let mut page = engine.session()?;
        store.transact(&mut page, json!({"action":"theme","argument":"arcade"}))?;
        assert!(read_window(&mut page, Some(store)).1.is_none());
        TextZoom {
            percent: 265,
            unit: 200,
        }
        .save(&mut page, Some(store));
        drop(page);

        let mut reopened = engine.session()?;
        let (preferences, zoom) = read_window(&mut reopened, Some(store));
        let zoom = zoom.ok_or("missing saved text zoom")?;
        assert_eq!(preferences.theme, "arcade");
        assert_eq!(zoom.on_screen(&mut reopened, 2)?, 265);
        assert_eq!(zoom.on_screen(&mut reopened, 1)?, 132);
        Ok(())
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to a native libweb-render with stateProfile"]
    fn packaged_engine_preserves_profile_visits_bookmarks_and_tombstones() -> Result<()> {
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = crate::engine::Engine::open(std::path::Path::new(&library))?;
        let profile = TemporaryProfile::create()?;
        let mut page = engine.session()?;
        let typed = page.call(
            "",
            &json!({
                "op":"shellRoute", "nativeProfile":true, "address":":bookmark a, b",
                "base":"https://example.org/"
            }),
            [1, 1],
        )?;
        assert_eq!(typed["name"], "bookmarks");
        assert_eq!(typed["profileEdit"]["action"], "bookmark");
        let link = page.call(
            "",
            &json!({
                "op":"shellRoute", "nativeProfile":true, "href":"foafnaut:bookmark/a",
                "base":"https://example.org/"
            }),
            [1, 1],
        )?;
        assert!(link.get("profileEdit").is_none());
        let first = "https://example.org/one";
        let second = "https://example.org/two";
        let store = &profile.0;
        store.visit(&mut page, first, "First page", "")?;
        store.visit(&mut page, second, "Second page", first)?;
        store.visit(&mut page, "foafnaut:history", "History", second)?;
        let first_mark = store.transact(
            &mut page,
            json!({
                "action":"bookmark", "page":"bookmarks", "url":first, "title":"First page",
                "argument":"language, rendering"
            }),
        )?;
        assert!(
            first_mark["source"]
                .as_str()
                .unwrap()
                .contains("First page")
        );
        assert!(!first_mark["source"].as_str().unwrap().contains(":sync"));

        drop(page);
        let mut page = engine.session()?;
        let read = store.transact(&mut page, json!({"action":"read"}))?;
        assert_eq!(read["visits"], 2);
        assert_eq!(
            read["bookmarks"][0]["tags"],
            json!(["language", "rendering"])
        );
        let history = store.transact(&mut page, json!({"action":"show","page":"history"}))?;
        let shown = history["source"].as_str().unwrap();
        assert!(shown.contains("First page") && shown.contains("Second page"));

        store.transact(&mut page, json!({"action":"unbookmark","url":first}))?;
        let snapshot: Value = serde_json::from_str(&store.read()?)?;
        let resources = snapshot["resources"].as_array().unwrap();
        let tombstone = resources
            .iter()
            .find(|item| {
                item["path"]
                    .as_str()
                    .is_some_and(|path| path.starts_with("/foafnaut/bookmarks/"))
            })
            .unwrap();
        let body: Value = serde_json::from_str(tombstone["body"].as_str().unwrap())?;
        assert_eq!(body["foafnaut:deleted"], true);
        assert_eq!(
            store.transact(&mut page, json!({"action":"read"}))?["bookmarks"],
            json!([])
        );
        Ok(())
    }

    #[test]
    fn profile_refuses_a_symlink_or_empty_file() -> Result<()> {
        let profile = TemporaryProfile::create()?;
        let store = &profile.0;
        let _lease = store.take_lease()?;
        let state = store.directory.join("state.json");
        std::os::unix::fs::symlink(store.directory.join("missing"), &state)?;
        assert!(store.read().is_err());
        fs::remove_file(&state)?;
        OpenOptions::new()
            .create_new(true)
            .write(true)
            .mode(0o600)
            .open(&state)?;
        assert!(store.read().is_err());
        Ok(())
    }
}
