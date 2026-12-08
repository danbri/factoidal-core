//! The browser profile of the iOS host: bookmarks, history and settings (issue 1473; owner,
//! 2026-12-07: "Bookmarks/history should be in lws pods which could be remote").
//!
//! The engine owns the store (`WebState.profileTransaction`, op `stateProfile`). It keeps each
//! bookmark, each day of history and the settings as a Linked Web Storage resource at a fixed
//! path of the pod layout (`/foafnaut/bookmarks/<FNV-1a of the URL>.jsonld`,
//! `/foafnaut/history/<day>.jsonld`, `/foafnaut/settings.jsonld`), each a JSON-LD document with
//! the schema.org vocabulary (`BookmarkAction` with an `object` `WebPage`). The local pod is one
//! snapshot file of those resources (`profile.json`, format `foafnaut-profile-1`) in the app's
//! `<Application Support>/Foafnaut`, as the desktop's `native-desktop` `profile.rs` keeps it. The
//! host only stores and loads the bytes; it never chooses a path or writes a document.
//!
//! The remote pod (Settings, "Bookmarks pod") is a setting of the profile; its access token is
//! not (the app's Keychain on iOS, a file of the app's private storage on Android: `set_pod_token`).
//! With a pod address, bookmarks and history are the pod's: each transaction carries the
//! device's copy of the pod (`native-core` `pod::PodHost`, file `pod.json`, Lean's format), and a
//! change goes to the copy, queued for the pod; `pod.rs` runs the syncs that Lean says are due
//! (https://github.com/danbri/factoidal-core/issues/1500).

use std::cell::RefCell;
use std::path::PathBuf;
use std::rc::Rc;
use std::sync::OnceLock;
use std::time::{SystemTime, UNIX_EPOCH};

use bubblepop_native_core::pod::PodHost;
use bubblepop_native_core::profile_files::{read_snapshot, replace_snapshot};
use bubblepop_native_core::query::EngineQuery;
use serde_json::{Value, json};

use crate::Result;

const FILE: &str = "profile.json";

/// The profile directory of the app (`bpk_view_set_profile_dir`); unset: memory only.
static DIRECTORY: OnceLock<PathBuf> = OnceLock::new();

/// Sets the profile directory once, before the browser opens. Answers false when it was set.
pub(crate) fn set_directory(directory: PathBuf) -> bool {
    DIRECTORY.set(directory).is_ok()
}

/// The access token of the bookmarks pod (Settings, "Access token"): the app keeps it in the iOS
/// Keychain and gives it here at start (`bpk_view_set_pod_token`); a Settings change gives it to
/// the app (host action `podToken`). It is never in the profile file, never logged, and goes only
/// in the `Authorization` header of a request to the pod.
static POD_TOKEN: std::sync::Mutex<Option<String>> = std::sync::Mutex::new(None);

/// Tests that set the token hold this lock (the token is one value of the process).
#[cfg(test)]
pub(crate) static TOKEN_TEST_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

/// Sets the pod's access token; an empty one removes it.
pub(crate) fn set_pod_token(token: &str) {
    if let Ok(mut slot) = POD_TOKEN.lock() {
        *slot = (!token.is_empty()).then(|| token.to_owned());
    }
}

/// The pod's access token, when one is set.
pub(crate) fn pod_token() -> Option<String> {
    POD_TOKEN.lock().ok().and_then(|slot| slot.clone())
}

/// One profile for all tabs: the file, or a snapshot in memory when the app gave no directory.
pub(crate) struct Profile {
    directory: Option<PathBuf>,
    memory: String,
    /// The device's copy of the remote pod (bookmarks and history when a pod is set).
    pub(crate) pod: PodHost,
    /// The sync of the pod that runs on its own thread (`BrowserView::pod_tick`); one for all tabs.
    pub(crate) job: Option<PodJob>,
}

/// A sync of the pod that runs on its own thread, and its result when it ends.
pub(crate) struct PodJob {
    pub job: String,
    pub started: std::time::Instant,
    pub receiver: std::sync::mpsc::Receiver<std::result::Result<Value, String>>,
}

pub(crate) type SharedProfile = Rc<RefCell<Profile>>;

impl Profile {
    /// The profile of the app's directory, or one in memory.
    pub(crate) fn shared() -> SharedProfile {
        let directory = DIRECTORY.get().cloned();
        Rc::new(RefCell::new(Self { pod: PodHost::open(directory.clone()), directory, memory: String::new(), job: None }))
    }

    /// A profile in memory only (tests).
    #[cfg(test)]
    pub(crate) fn memory() -> SharedProfile {
        Rc::new(RefCell::new(Self { directory: None, memory: String::new(), pod: PodHost::open(None), job: None }))
    }

    /// True when the profile is kept in a file.
    #[cfg(test)]
    pub(crate) fn saved(&self) -> bool {
        self.directory.is_some()
    }

    /// One engine transaction (`stateProfile`): the stored snapshot and the clock go with the
    /// request; a new snapshot in the answer replaces the stored one.
    pub(crate) fn transact(&mut self, engine: &mut impl EngineQuery, mut request: Value) -> Result<Value> {
        let snapshot = match &self.directory {
            Some(directory) => read_snapshot(&directory.join(FILE))?,
            None => self.memory.clone(),
        };
        request["op"] = json!("stateProfile");
        request["snapshot"] = json!(snapshot);
        // The copy of the pod: Lean reads bookmarks and history from it when a pod is set.
        request["pod"] = json!(self.pod.copy());
        request["now"] = json!(u64::try_from(SystemTime::now().duration_since(UNIX_EPOCH)?.as_millis())?);
        let mut answer = engine.call("", &request, [1, 1])?;
        self.pod.absorb(&mut answer)?;
        if let Some(next) = answer.as_object_mut().and_then(|fields| fields.remove("snapshot")) {
            let next = next.as_str().ok_or("invalid profile snapshot effect")?;
            match &self.directory {
                Some(directory) => {
                    std::fs::create_dir_all(directory)?;
                    replace_snapshot(directory, FILE, next)?;
                }
                None => next.clone_into(&mut self.memory),
            }
        }
        Ok(answer)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_pod_token_is_set_and_removed() {
        let _lock = TOKEN_TEST_LOCK.lock();
        set_pod_token("abc");
        assert_eq!(pod_token().as_deref(), Some("abc"));
        set_pod_token("");
        assert_eq!(pod_token(), None);
    }

    /// Answers `stateProfile` as Lean's transaction does in small: a bookmark writes a snapshot
    /// with the URL; `bookmarked` reads it.
    struct Store(Vec<Value>);

    impl EngineQuery for Store {
        fn call(&mut self, _: &str, request: &Value, _: [u32; 2]) -> Result<Value> {
            self.0.push(request.clone());
            let snapshot = request["snapshot"].as_str().unwrap_or("");
            Ok(match request["action"].as_str() {
                Some("bookmark") => json!({"snapshot": format!("{snapshot}|{}", request["url"].as_str().unwrap_or(""))}),
                Some("bookmarked") => json!({"bookmarked": snapshot.split('|').any(|url| Some(url) == request["url"].as_str())}),
                _ => json!({}),
            })
        }
    }

    #[test]
    fn a_memory_profile_keeps_the_engines_snapshot() -> Result<()> {
        let profile = Profile::memory();
        let mut store = Store(Vec::new());
        let url = "https://example.test/";
        profile.borrow_mut().transact(&mut store, json!({"action":"bookmark","url":url}))?;
        let answer = profile.borrow_mut().transact(&mut store, json!({"action":"bookmarked","url":url}))?;
        assert_eq!(answer["bookmarked"], true);
        assert_eq!(store.0[0]["op"], "stateProfile");
        assert!(store.0[0]["now"].as_u64().is_some_and(|now| now > 0));
        assert_eq!(store.0[1]["snapshot"], format!("|{url}"));
        assert!(!profile.borrow().saved());
        Ok(())
    }

    #[test]
    fn a_directory_profile_writes_the_snapshot_file() -> Result<()> {
        let directory = std::env::temp_dir().join(format!("bubblepop-profile-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&directory);
        let profile = Rc::new(RefCell::new(Profile { directory: Some(directory.clone()), memory: String::new(),
            pod: PodHost::open(None), job: None }));
        let mut store = Store(Vec::new());
        profile.borrow_mut().transact(&mut store, json!({"action":"bookmark","url":"https://a.test/"}))?;
        assert_eq!(std::fs::read_to_string(directory.join(FILE))?, "|https://a.test/");
        let answer = profile.borrow_mut().transact(&mut store, json!({"action":"bookmarked","url":"https://a.test/"}))?;
        assert_eq!(answer["bookmarked"], true);
        assert!(profile.borrow().saved());
        std::fs::remove_dir_all(&directory)?;
        Ok(())
    }
}
