//! The engine owns the snapshot. This module holds a profile lease while it
//! reads the old bytes, calls the engine, and durably replaces the file.

use std::fs::{self, DirBuilder, File, OpenOptions};
use std::io::{self, Read, Write};
use std::os::fd::AsRawFd;
use std::os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Condvar, Mutex};
use std::thread::{self, JoinHandle};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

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
        self.take_named_lease("lock")
    }

    pub(crate) fn cookies(&self) -> Result<(CookieProfile, String)> {
        let lease = self.take_named_lease("cookies.lock")?;
        let root = self
            .directory
            .parent()
            .ok_or("missing browser profile root")?;
        let metadata = fs::symlink_metadata(root)?;
        // A legacy root may be readable by other accounts. Require ownership and
        // sole write access on it, and owner-only permissions on the cookie file.
        if !metadata.is_dir()
            || metadata.uid() != lease.metadata()?.uid()
            || metadata.mode() & 0o022 != 0
        {
            return Err(
                "browser cookie directory is not owned and writable only by this user".into(),
            );
        }
        let jar = read_snapshot(&root.join("cookies.txt"))?;
        Ok((
            CookieProfile {
                root: root.to_owned(),
                writer: None,
                _lease: lease,
            },
            jar,
        ))
    }

    fn take_named_lease(&self, name: &str) -> io::Result<File> {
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
            .open(self.directory.join(name))?;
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
        read_snapshot(&self.directory.join("state.json"))
    }

    fn replace(&self, snapshot: &str) -> Result<()> {
        replace_snapshot(&self.directory, "state.json", snapshot)
    }
}

fn read_snapshot(path: &Path) -> io::Result<String> {
    let file = match OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
        .open(path)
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

fn replace_snapshot(directory: &Path, name: &str, snapshot: &str) -> Result<()> {
    if snapshot.is_empty() || snapshot.len() as u64 > LIMIT {
        return Err("invalid browser profile snapshot effect size".into());
    }
    let time = SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos();
    let temporary = directory.join(format!(".{name}-{}-{time}.tmp", std::process::id()));
    let mut file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(&temporary)?;
    let result = (|| -> io::Result<()> {
        file.write_all(snapshot.as_bytes())?;
        file.sync_all()?;
        fs::rename(&temporary, directory.join(name))?;
        File::open(directory)?.sync_all()
    })();
    if result.is_err() {
        let _ = fs::remove_file(&temporary);
    }
    Ok(result?)
}

pub(crate) struct CookieProfile {
    root: PathBuf,
    // Finish and join the writer before the profile lease is dropped.
    writer: Option<CookieWriter>,
    _lease: File,
}

impl CookieProfile {
    pub(crate) fn schedule(&mut self, snapshot: String) -> io::Result<()> {
        if self.writer.is_none() {
            self.writer = Some(CookieWriter::start(self.root.clone())?);
        }
        let writer = self.writer.as_ref().expect("cookie writer started");
        let (state, wake) = &*writer.pending;
        state.lock().expect("cookie writer state").snapshot = Some(snapshot);
        wake.notify_one();
        Ok(())
    }
}

#[derive(Default)]
struct CookiePending {
    snapshot: Option<String>,
    close: bool,
}

struct CookieWriter {
    pending: Arc<(Mutex<CookiePending>, Condvar)>,
    thread: Option<JoinHandle<()>>,
}

impl CookieWriter {
    fn start(root: PathBuf) -> io::Result<Self> {
        let pending = Arc::new((Mutex::new(CookiePending::default()), Condvar::new()));
        let shared = Arc::clone(&pending);
        let thread = thread::Builder::new()
            .name("foafnaut-cookies".into())
            .spawn(move || {
                let (state, wake) = &*shared;
                let mut warned = false;
                loop {
                    let waiting = state.lock().expect("cookie writer state");
                    let mut ready = wake
                        .wait_while(waiting, |s| s.snapshot.is_none() && !s.close)
                        .expect("cookie writer state");
                    if !ready.close {
                        (ready, _) = wake
                            .wait_timeout_while(ready, Duration::from_secs(1), |s| !s.close)
                            .expect("cookie writer state");
                    }
                    let snapshot = ready.snapshot.take();
                    let close = ready.close;
                    drop(ready);
                    if let Some(snapshot) = snapshot {
                        if let Err(error) = replace_snapshot(&root, "cookies.txt", &snapshot) {
                            if !warned {
                                eprintln!("Foafnaut could not save cookies: {error}");
                            }
                            warned = true;
                        } else {
                            warned = false;
                        }
                    }
                    if close {
                        break;
                    }
                }
            })?;
        Ok(Self {
            pending,
            thread: Some(thread),
        })
    }
}

impl Drop for CookieWriter {
    fn drop(&mut self) {
        let (state, wake) = &*self.pending;
        state.lock().expect("cookie writer state").close = true;
        wake.notify_one();
        if let Some(thread) = self.thread.take() {
            let _ = thread.join();
        }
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
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the packaged renderer with native cookies"]
    fn packaged_cookie_profile_restarts_with_deno_cookie_wire() -> Result<()> {
        use crate::engine::Engine;
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let parent = TemporaryProfile::create()?;
        let root = &parent.0.directory;
        let store = ProfileStore {
            directory: root.join("bubblewrap"),
        };
        let now = SystemTime::now().duration_since(UNIX_EPOCH)?.as_secs();
        let wire = format!(
            "3\nold;legacy;a.example;/;1;1;{};0;2\nsession;transient;a.example;/;1;0;;1;2\nexpired;stale;a.example;/;1;0;{};2;2\n",
            now + 600,
            now - 1
        );
        replace_snapshot(root, "cookies.txt", &wire)?;

        let request = |page: &mut Session<'_>| -> Result<Value> {
            let start = page.call_network(json!({
                "op":"navigation","action":"start","url":"https://a.example/"
            }))?;
            page.call_network(json!({
                "op":"navigation","action":"answer","id":start["id"],
                "answer":{"addresses":["93.184.216.34"]}
            }))
        };
        {
            let engine = Engine::open(Path::new(&library))?;
            let mut page = engine.session()?;
            page.attach_cookie_profile(&store)?;
            assert!(
                store.cookies().is_err(),
                "a second writer acquired the same lease"
            );
            let wire = request(&mut page)?;
            assert!(
                wire["wire"]["headers"]
                    .as_array()
                    .unwrap()
                    .contains(&json!(["Cookie", "old=legacy"]))
            );
            let answer = page.call_network(json!({
                "op":"navigation","action":"answer","id":wire["id"],"answer":{
                    "status":200, "headers":[["Set-Cookie", "next=kept; Max-Age=600; Secure; Path=/"],
                        ["Set-Cookie", "once=temporary; Secure; Path=/"]]
                }
            }))?;
            assert_eq!(answer["done"]["status"], 200);
        }
        let saved = read_snapshot(&root.join("cookies.txt"))?;
        assert!(saved.starts_with("CJ2\n"));
        assert_eq!(
            fs::metadata(root.join("cookies.txt"))?.mode() & 0o777,
            0o600
        );
        {
            let engine = Engine::open(Path::new(&library))?;
            let mut page = engine.session()?;
            page.attach_cookie_profile(&store)?;
            let wire = request(&mut page)?;
            assert!(
                wire["wire"]["headers"]
                    .as_array()
                    .unwrap()
                    .contains(&json!(["Cookie", "old=legacy; next=kept"]))
            );
        }
        Ok(())
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the packaged renderer with native Settings"]
    fn packaged_default_encoding_restores_and_yields_to_declared_charset() -> Result<()> {
        use crate::{engine::Engine, settings};
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let profile = TemporaryProfile::create()?;
        let source = b"<p>\xC0</p>";
        {
            let engine = Engine::open(Path::new(&library))?;
            let mut page = engine.session()?;
            let route = |page: &mut Session<'_>, document| {
                page.call(
                    "",
                    &json!({"op":"shellRoute","nativeProfile":true,
                    "href":"foafnaut://encoding/windows-1251","base":"foafnaut://settings",
                    "document":document}),
                    [1, 1],
                )
            };
            assert!(route(&mut page, "https://a.example")?["preference"].is_null());
            let mut reply = route(&mut page, "foafnaut://settings")?;
            let effect = reply["preference"].take();
            assert_eq!(effect["argument"], "windows-1251");
            let (mut preferences, _) = settings::read_window(&mut page, Some(&profile.0));
            let mut html = std::borrow::Cow::Borrowed("");
            settings::apply(
                &mut page,
                Some(&profile.0),
                &mut preferences,
                &mut html,
                effect,
            );
            assert!(html.contains("Default encoding: windows-1251"));
            assert_eq!(
                engine.decode_document(source, "text/html")?.source,
                "<p>А</p>"
            );
        }
        {
            let engine = Engine::open(Path::new(&library))?;
            let mut page = engine.session()?;
            settings::read_window(&mut page, Some(&profile.0));
            assert_eq!(
                engine.decode_document(source, "text/html")?.source,
                "<p>А</p>"
            );
            assert_eq!(
                engine
                    .decode_document(source, "text/html; charset=windows-1252")?
                    .source,
                "<p>À</p>"
            );
            assert_eq!(
                engine
                    .decode_document(b"<meta charset=windows-1252><p>\xC0</p>", "text/html")?
                    .source,
                "<meta charset=windows-1252><p>À</p>"
            );
        }
        Ok(())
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
        let settings = "foafnaut://settings";
        let provider = "mojeek";
        let href = "foafnaut://search-engine/mojeek";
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
            json!({"op":"searchPage","url":"foafnaut://search/steel+archive"}),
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
        assert!(rendered.contains("class=\"chosen\" href=\"foafnaut://search-engine/mojeek\""));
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
        assert!(settings_html.contains("class=\"chosen\" href=\"foafnaut://search-engine/mojeek\""));
        assert!(!settings_html.contains("href=\"foafnaut://history\""));
        assert_eq!(profile.0.read()?, original);
        Ok(())
    }

    fn runtime_setting_effect(page: &mut Session<'_>, command: &str) -> Result<Value> {
        let route = page.call(
            "",
            &json!({"op":"shellRoute","nativeProfile":true,
                "document":"foafnaut://settings","base":"https://example.test/",
                "address":command}),
            [1, 1],
        )?;
        route.get("preference").cloned().ok_or_else(|| {
            format!("missing native preference effect for {command}: {route}").into()
        })
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the engine with native runtime Settings"]
    fn packaged_engine_restores_runtime_settings_before_the_first_page() -> Result<()> {
        use crate::{Viewport, document::Document, engine::Engine, settings, start_document};

        const SOURCE: &str =
            "<script>console.log('settings-author-ran')</script><p>Restored settings page</p>";
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let profile = TemporaryProfile::create()?;
        let store = &profile.0;
        let unrelated;
        {
            let engine = Engine::open(Path::new(&library))?;
            let mut page = engine.session()?;
            store.visit(&mut page, "https://example.test/kept", "Kept history", "")?;
            store.transact(
                &mut page,
                json!({"action":"bookmark",
                "url":"https://example.test/bookmark","title":"Kept bookmark"}),
            )?;
            for request in [
                json!({"action":"theme","argument":"arcade"}),
                json!({"action":"textZoom","textZoom":215,"textZoomUnit":200}),
                json!({"action":"search","argument":"https://www.mojeek.com/search?q={query}"}),
                json!({"action":"encoding","argument":"windows-1252"}),
            ] {
                store.transact(&mut page, request)?;
            }
            unrelated = store.transact(&mut page, json!({"action":"read"}))?;
            let (mut preferences, _) = settings::read_window(&mut page, Some(store));
            let mut source = std::borrow::Cow::Borrowed("");
            for (command, warning) in [(":scripts None", false), (":permit-audio on", true)] {
                let effect = runtime_setting_effect(&mut page, command)?;
                let notices = settings::apply(
                    &mut page,
                    Some(store),
                    &mut preferences,
                    &mut source,
                    effect,
                );
                let diagnostics = notices["diagnostics"]
                    .as_array()
                    .ok_or("missing Settings diagnostics")?;
                assert_eq!(!diagnostics.is_empty(), warning, "{command}");
            }
            assert_eq!(page.runtime_preferences().scripts, "none");
            assert!(page.runtime_preferences().permit_audio);
        }

        // A new Engine has no in-memory choice from the old window. The actual
        // restore path must install the saved choice before any page can start.
        let engine = Engine::open(Path::new(&library))?;
        let mut page = engine.session()?;
        let (mut preferences, zoom) = settings::read_window(&mut page, Some(store));
        assert_eq!(preferences.theme, "arcade");
        assert_eq!(
            preferences.search,
            "https://www.mojeek.com/search?q={query}"
        );
        assert_eq!(page.document_encoding().as_str(), "windows-1252");
        let zoom = zoom.ok_or("missing preserved text zoom")?;
        assert_eq!((zoom.percent, zoom.unit), (215, 200));
        assert_eq!(page.runtime_preferences().scripts, "none");
        assert!(page.runtime_preferences().permit_audio);
        assert!(
            !preferences.take_diagnostics()["diagnostics"]
                .as_array()
                .ok_or("missing restore warning")?
                .is_empty()
        );
        assert_eq!(preferences.take_diagnostics()["diagnostics"], json!([]));

        let restored = store.transact(&mut page, json!({"action":"read"}))?;
        assert_eq!(unrelated["visits"], 1);
        assert!(
            unrelated["bookmarks"]
                .as_array()
                .is_some_and(|items| items.len() == 1)
        );
        for key in ["bookmarks", "visits"] {
            assert_eq!(
                restored[key], unrelated[key],
                "{key} changed with a runtime setting"
            );
        }
        let viewport = Viewport::unscaled([480, 320]);
        let mut document = Document::embedded(SOURCE, "file:///restored-runtime-settings.html");
        let details = document.describe(&mut page, viewport.size)?;
        assert!(
            details.scripts > 0,
            "the fixture must contain an actual author source"
        );
        assert!(
            start_document(
                &mut page,
                &mut document,
                details.scripts,
                details.has_form,
                viewport
            )?
            .is_none()
        );
        let rendered = crate::frame_at(&mut page, &document, &json!([]), viewport.size)?;
        assert!(
            rendered["webRender"]["boxes"]
                .as_array()
                .is_some_and(|boxes| !boxes.is_empty()),
            "declining scripts must retain the local document: {rendered}"
        );
        Ok(())
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the engine with native runtime Settings"]
    fn packaged_engine_uses_the_same_runtime_settings_reducer_without_a_profile() -> Result<()> {
        use crate::{engine::Engine, settings};

        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = Engine::open(Path::new(&library))?;
        let mut page = engine.session()?;
        let profile = TemporaryProfile::create()?;
        profile
            .0
            .visit(&mut page, "https://example.test/persisted", "Untouched", "")?;
        let saved = profile.0.read()?;
        let (mut preferences, _) = settings::read_window(&mut page, None);
        let mut source = std::borrow::Cow::Borrowed("");
        assert_eq!(page.runtime_preferences().scripts, "bubblepop");
        assert!(!page.runtime_preferences().permit_audio);
        for (command, scripts, permit, warning) in [
            (":theme arcade", "bubblepop", false, false),
            (":scripts QuickJS-NG", "quickjs", false, false),
            (":permit-audio toggle", "quickjs", true, true),
            (":permit-audio on", "quickjs", true, false),
            (":permit-audio toggle", "quickjs", false, false),
            (":scripts BubblePopJS", "bubblepop", false, false),
        ] {
            let effect = runtime_setting_effect(&mut page, command)?;
            let notices = settings::apply(&mut page, None, &mut preferences, &mut source, effect);
            assert_eq!(page.runtime_preferences().scripts, scripts, "{command}");
            assert_eq!(page.runtime_preferences().permit_audio, permit, "{command}");
            assert_eq!(
                preferences.theme, "arcade",
                "unrelated memory-only theme was lost"
            );
            let diagnostics = notices["diagnostics"]
                .as_array()
                .ok_or("missing memory-only diagnostics")?;
            assert_eq!(!diagnostics.is_empty(), warning, "{command}");
            assert_eq!(
                profile.0.read()?,
                saved,
                "memory-only mutation wrote the saved profile"
            );
        }
        assert!(source.contains("foafnaut://scripts/bubblepop"));
        assert!(!source.contains("href=\"foafnaut://history\""));
        let before = page.runtime_preferences();
        settings::apply(
            &mut page,
            None,
            &mut preferences,
            &mut source,
            json!({"action":"scripts","argument":"unknown-engine"}),
        );
        assert_eq!(
            page.runtime_preferences(),
            before,
            "an invalid choice changed host preferences"
        );
        assert_eq!(profile.0.read()?, saved);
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
                "op":"shellRoute", "nativeProfile":true, "href":"foafnaut://bookmark/a",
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
        store.visit(&mut page, "foafnaut://history", "History", second)?;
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
