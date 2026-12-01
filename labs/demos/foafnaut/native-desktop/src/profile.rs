//! The privileged browser state uses a sealed in-process Guest lease.
//! The previous native snapshot is read only for migration.

use std::cell::OnceCell;
use std::fs::{self, DirBuilder, File, OpenOptions};
use std::io::{self, Read, Write};
use std::os::fd::AsRawFd;
use std::os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::sync::{Arc, Condvar, Mutex};
use std::thread::{self, JoinHandle};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use serde_json::{Value, json};

use crate::{engine::Session, guest_profile::GuestProfile};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

// The same byte boundary as WebState.profileMaxBytes.
const LIMIT: u64 = 16 * 1024 * 1024;

#[derive(Clone)]
pub struct ProfileStore {
    directory: PathBuf,
    guest: Rc<OnceCell<std::result::Result<GuestProfile, String>>>,
    #[cfg(test)]
    snapshot_fixture: bool,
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
        let root = if root.is_absolute() {
            root
        } else {
            std::env::current_dir().ok()?.join(root)
        };
        Some(Self::at(root.join("bubblewrap")))
    }

    fn at(directory: PathBuf) -> Self {
        Self {
            directory,
            guest: Rc::new(OnceCell::new()),
            #[cfg(test)]
            snapshot_fixture: false,
        }
    }

    fn guest(&self, page: &Session<'_>) -> Result<&GuestProfile> {
        let opened = self.guest.get_or_init(|| {
            (|| -> Result<GuestProfile> {
                let lease = self.take_lease()?;
                let previous = self.read()?;
                GuestProfile::open(page.native_library(), &self.directory, lease, &previous)
            })()
            .map_err(|error| format!("Guest profile unavailable. Previous data kept: {error}"))
        });
        opened.as_ref().map_err(|error| error.clone().into())
    }

    pub fn transact(&self, page: &mut Session<'_>, mut request: Value) -> Result<Value> {
        #[cfg(test)]
        if self.snapshot_fixture {
            return self.transact_snapshot_fixture(page, request);
        }
        request["op"] = json!("stateProfile");
        self.guest(page)?.request(request)
    }

    #[cfg(test)]
    fn transact_snapshot_fixture(
        &self,
        page: &mut Session<'_>,
        mut request: Value,
    ) -> Result<Value> {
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
        #[cfg(test)]
        if self.snapshot_fixture {
            let _lease = self.take_lease()?;
            request["snapshot"] = json!(self.read()?);
            request["state"] = json!(true);
            return page.call("", &request, [1, 1]);
        }
        let mut response = self.guest(page)?.request(json!({"op":"stateSnapshot"}))?;
        let Value::String(snapshot) = response["snapshot"].take() else {
            return Err("Guest did not return a browser profile snapshot".into());
        };
        request["snapshot"] = json!(snapshot);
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

    #[cfg(test)]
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
            Ok(Self(ProfileStore {
                snapshot_fixture: true,
                ..ProfileStore::at(directory)
            }))
        }
    }

    impl Drop for TemporaryProfile {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0.directory);
        }
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the packaged renderer with native Settings"]
    fn packaged_settings_text_size_is_trusted_bounded_and_restored() -> Result<()> {
        use crate::{Viewport, engine::Engine, settings};

        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = Engine::open(Path::new(&library))?;
        let profile = TemporaryProfile::create()?;
        let mut page = engine.session()?;
        let (mut preferences, zoom) = settings::read_window(&mut page, Some(&profile.0));
        assert!(zoom.is_none());
        let html = settings::source(&mut page, true, &preferences)?;
        assert!(html.contains("href=\"foafnaut:zoom/150\""));
        let mut html = std::borrow::Cow::Owned(html);
        let route = |page: &mut Session<'_>, document, argument: &str| {
            page.call(
                "",
                &json!({"op":"shellRoute","nativeProfile":true,"href":format!("foafnaut:zoom/{argument}"),
                    "base":"foafnaut:settings","document":document}),
                [1, 1],
            )
        };
        let refused = route(&mut page, "https://example.test/", "150")?;
        assert!(refused["preference"].is_null());
        let mut viewport = Viewport {
            size: [800, 600],
            backing_scale: 2,
            text_scale: None,
        };
        for (argument, expected) in [("0", 100), ("999999", 2000), ("100", 200), ("150", 300)] {
            let mut reply = route(&mut page, "foafnaut:settings", argument)?;
            let zoom = settings::apply_window(
                &mut page,
                Some(&profile.0),
                &mut preferences,
                &mut html,
                reply["preference"].take(),
                viewport,
            )?
            .ok_or("Settings did not change text size")?;
            assert_eq!(zoom.percent, expected);
            viewport.text_scale = Some(zoom.percent);
        }
        drop(page);
        let mut reopened = engine.session()?;
        let (_, persisted) = settings::read_window(&mut reopened, Some(&profile.0));
        let persisted = persisted.ok_or("Settings did not persist text size")?;
        assert_eq!(persisted.on_screen(&mut reopened, 1)?, 150);
        assert_eq!(persisted.on_screen(&mut reopened, 2)?, 300);
        Ok(())
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the packaged renderer with native cookies"]
    fn packaged_cookie_profile_restarts_with_deno_cookie_wire() -> Result<()> {
        use crate::engine::Engine;
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let parent = TemporaryProfile::create()?;
        let root = &parent.0.directory;
        let store = ProfileStore::at(root.join("bubblewrap"));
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
                    "href":"foafnaut:encoding/windows-1251","base":"foafnaut:settings",
                    "document":document}),
                    [1, 1],
                )
            };
            assert!(route(&mut page, "https://a.example")?["preference"].is_null());
            let mut reply = route(&mut page, "foafnaut:settings")?;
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
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the renderer with the production Guest ABI"]
    fn packaged_guest_attaches_and_keeps_the_pre_migration_profile() -> Result<()> {
        use crate::engine::Engine;
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = Engine::open(std::path::Path::new(&library))?;
        let mut session = engine.session()?;
        let parent = TemporaryProfile::create()?;
        let directory = parent.0.directory.join("bubblewrap");
        let previous = ProfileStore {
            snapshot_fixture: true,
            ..ProfileStore::at(directory.clone())
        };
        let old_url = "https://example.org/legacy";
        previous.transact(
            &mut session,
            json!({"action":"bookmark","url":old_url,"title":"Legacy bookmark"}),
        )?;
        previous.transact(
            &mut session,
            json!({"action":"scriptMode","argument":"none"}),
        )?;
        previous.transact(
            &mut session,
            json!({"action":"encoding","argument":"windows-1251"}),
        )?;
        let snapshot_before = fs::read(directory.join("state.json"))?;
        {
            let guest = ProfileStore::at(directory.clone());
            let read = guest.transact(&mut session, json!({"action":"read"}))?;
            assert_eq!(read["bookmarks"][0]["url"], old_url);
            let _cookies = guest.cookies()?.0;
            let settings = guest.transact(&mut session, json!({"action":"desktopSettingsRead"}))?;
            assert_eq!(settings["scripts"], "none");
            assert_eq!(settings["encoding"], "windows-1251");
            let write = guest.transact(
                &mut session,
                json!({"action":"scriptMode","argument":"bubblepop"}),
            )?;
            assert_eq!(write["scripts"], "bubblepop");
            let write = guest.transact(
                &mut session,
                json!({"action":"encoding","argument":"locale"}),
            )?;
            assert_eq!(write["encoding"], "locale");
            let contended = ProfileStore::at(directory.clone());
            let error = contended
                .transact(
                    &mut session,
                    json!({"action":"bookmark","url":"https://example.org/refused"}),
                )
                .unwrap_err();
            assert!(error.to_string().contains("Previous data kept"));
            assert_eq!(fs::read(directory.join("state.json"))?, snapshot_before);
            guest.visit(&mut session, old_url, "Guest visit", "")?;
        }
        let reopened = ProfileStore::at(directory.clone());
        let read = reopened.transact(&mut session, json!({"action":"read"}))?;
        assert_eq!(read["bookmarks"][0]["title"], "Legacy bookmark");
        assert_eq!(read["visits"], 1);
        crate::settings::read_window(&mut session, Some(&reopened));
        assert_eq!(session.script_mode().as_str(), "bubblepop");
        assert_eq!(session.document_encoding().as_str(), "locale");
        assert_eq!(fs::read(directory.join("state.json"))?, snapshot_before);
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
