//! The engine owns the snapshot. This module holds a profile lease while it
//! reads the old bytes, calls the engine, and durably replaces the file.

use std::fs::{self, DirBuilder, File, OpenOptions};
use std::io::{self, Read, Write};
use std::os::fd::AsRawFd;
use std::os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt};
use std::path::PathBuf;
use std::time::{SystemTime, UNIX_EPOCH};

use serde::Deserialize;
use serde_json::{Value, json};

use crate::engine::Session;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

// The same byte boundary as WebState.profileMaxBytes.
const LIMIT: u64 = 16 * 1024 * 1024;
// Device-only bootstrap, outside both the synced profile snapshot and the Guest pod.
const POD_SELECTION: &str = "pod-selection.json";
const POD_SELECTION_LIMIT: u64 = 16 * 1024;

#[derive(Debug, Deserialize, PartialEq, Eq)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum PodSelection {
    Guest,
    Configured { root: String, origin: String },
}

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

    /// A trusted Settings effect writes the device-only selection. With no effect,
    /// the same Lean decoder validates the saved record or selects Guest.
    pub fn pod_selection(
        &self,
        page: &mut Session<'_>,
        effect: Option<Value>,
    ) -> Result<PodSelection> {
        let _lease = self.take_lease()?;
        let saved = self.read_file(POD_SELECTION, POD_SELECTION_LIMIT)?;
        let write = effect.is_some();
        let mut request = effect.unwrap_or_else(|| json!({"action":"read","record":saved}));
        request["op"] = json!("podSelection");
        let mut answer = page.call("", &request, [1, 1])?;
        let selection = serde_json::from_value(answer["selection"].take())?;
        if write {
            self.replace_file(
                POD_SELECTION,
                answer["record"]
                    .as_str()
                    .ok_or("missing Lean pod selection record")?,
                POD_SELECTION_LIMIT,
            )?;
        }
        Ok(selection)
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
        Ok(self.read_file("state.json", LIMIT)?.unwrap_or_default())
    }

    fn read_file(&self, name: &str, limit: u64) -> io::Result<Option<String>> {
        let file = match OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
            .open(self.directory.join(name))
        {
            Ok(file) => file,
            Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(None),
            Err(error) => return Err(error),
        };
        check_file(&file)?;
        let mut body = String::new();
        file.take(limit + 1).read_to_string(&mut body)?;
        if body.is_empty() || body.len() as u64 > limit {
            return Err(io::Error::other("invalid private browser record size"));
        }
        Ok(Some(body))
    }

    fn replace(&self, snapshot: &str) -> Result<()> {
        self.replace_file("state.json", snapshot, LIMIT)
    }

    fn replace_file(&self, name: &str, body: &str, limit: u64) -> Result<()> {
        if body.is_empty() || body.len() as u64 > limit {
            return Err("invalid private browser record effect size".into());
        }
        let time = SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos();
        let temporary = self
            .directory
            .join(format!(".{name}-{}-{time}.tmp", std::process::id()));
        let mut file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o600)
            .open(&temporary)?;
        let result = (|| -> io::Result<()> {
            file.write_all(body.as_bytes())?;
            file.sync_all()?;
            fs::rename(&temporary, self.directory.join(name))?;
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

    struct TemporaryProfile(ProfileStore);

    impl TemporaryProfile {
        fn create() -> Result<Self> {
            let time = SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos();
            let directory = std::env::temp_dir()
                .join(format!("foafnaut-profile-{}-{time}", std::process::id()));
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
    fn pod_selection_file_is_private_and_separate() -> Result<()> {
        let profile = TemporaryProfile::create()?;
        let store = &profile.0;
        let _lease = store.take_lease()?;
        assert_eq!(store.read_file(POD_SELECTION, POD_SELECTION_LIMIT)?, None);
        store.replace("synced settings")?;
        store.replace_file(POD_SELECTION, "first local record", POD_SELECTION_LIMIT)?;
        let selected = store.directory.join(POD_SELECTION);
        let mode = fs::metadata(&selected)?.mode();
        assert_eq!(mode & 0o777, 0o600);
        assert_eq!(fs::read_to_string(&selected)?, "first local record");
        let mut reader = File::open(&selected)?;
        store.replace_file(POD_SELECTION, "replacement record", POD_SELECTION_LIMIT)?;
        let mut previous = String::new();
        reader.read_to_string(&mut previous)?;
        assert_eq!(previous, "first local record");
        assert!(
            store
                .replace_file(POD_SELECTION, "", POD_SELECTION_LIMIT)
                .is_err()
        );
        assert!(store.replace_file(POD_SELECTION, "too large", 1).is_err());
        assert_eq!(fs::read_to_string(&selected)?, "replacement record");
        assert_eq!(store.read()?, "synced settings");
        assert!(!store.directory.join("guest-pod").exists());
        assert_eq!(fs::read_dir(&store.directory)?.count(), 3);

        use std::os::unix::fs::PermissionsExt as _;
        fs::set_permissions(&selected, fs::Permissions::from_mode(0o640))?;
        assert!(store.read_file(POD_SELECTION, POD_SELECTION_LIMIT).is_err());
        fs::set_permissions(&selected, fs::Permissions::from_mode(0o600))?;
        let link = store.directory.join("linked-copy");
        fs::hard_link(&selected, &link)?;
        assert!(store.read_file(POD_SELECTION, POD_SELECTION_LIMIT).is_err());
        fs::remove_file(&link)?;
        fs::remove_file(&selected)?;
        std::os::unix::fs::symlink(store.directory.join("state.json"), &selected)?;
        assert!(store.read_file(POD_SELECTION, POD_SELECTION_LIMIT).is_err());
        assert_eq!(store.read()?, "synced settings");
        Ok(())
    }

    #[test]
    #[ignore = "set FOAFNAUT_TEST_ENGINE to the matching libweb-render with podSelection"]
    fn packaged_engine_persists_only_the_canonical_pod_choice() -> Result<()> {
        let library = std::env::var_os("FOAFNAUT_TEST_ENGINE").ok_or("missing engine path")?;
        let engine = crate::engine::Engine::open(std::path::Path::new(&library))?;
        let profile = TemporaryProfile::create()?;
        let store = &profile.0;
        let mut page = engine.session()?;
        assert_eq!(store.pod_selection(&mut page, None)?, PodSelection::Guest);
        assert!(!store.directory.join(POD_SELECTION).exists());

        let choose = |store: &ProfileStore, page: &mut Session<'_>, input: &str| {
            store.pod_selection(page, Some(json!({"action":"storageRoot","argument":input})))
        };
        let chosen = choose(store, &mut page, "https://POD.example:443/profile/")?;
        assert_eq!(
            chosen,
            PodSelection::Configured {
                root: "https://pod.example/profile/".into(),
                origin: "https://pod.example".into(),
            }
        );
        let selected = store.directory.join(POD_SELECTION);
        assert_eq!(
            fs::read_to_string(&selected)?,
            r#"{"format":"foafnaut-pod-selection-1","root":"https://pod.example/profile/"}"#
        );
        assert!(choose(store, &mut page, "http://pod.example/").is_err());
        drop(page);

        let mut page = engine.session()?;
        assert_eq!(store.pod_selection(&mut page, None)?, chosen);
        assert_eq!(choose(store, &mut page, "")?, PodSelection::Guest);
        assert_eq!(store.pod_selection(&mut page, None)?, PodSelection::Guest);
        assert!(!store.directory.join("state.json").exists());
        assert!(!store.directory.join("guest-pod").exists());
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
