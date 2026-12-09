//! The pod sync of bookmarks and history against `factoidal lws-serve`, with the real engine
//! (Lean decides every request: `WebPod.lean`), the shared host loop (`native-core` `pod`) and
//! the socket and HTTP code of page loads (`socket_http1.rs`, the code that the iOS and Android
//! view host includes). Issue https://github.com/danbri/factoidal-core/issues/1500.
//!
//!     FOAFNAUT_TEST_ENGINE=labs/demos/foafnaut/.build/web-render/engines/libweb-render.so \
//!     FOAFNAUT_TEST_FACTOIDAL=npm/factoidal/bin/factoidal.mjs \
//!     cargo test pod_tests -- --ignored --test-threads=1
//!
//! Run by `tools/ios/test_pod_sync.py`.

use std::future::Future;
use std::net::TcpListener;
use std::path::{Path, PathBuf};
use std::pin::pin;
use std::process::{Child, Command, Stdio};
use std::task::{Context, Poll, Waker};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use bubblepop_native_core::pod::{PodHost, run_sync};
use bubblepop_native_core::query::EngineQuery;
use serde_json::{Value, json};

use crate::socket_http1::{SocketWorker, complete_wire};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

fn block<T>(future: impl Future<Output = T>) -> T {
    let mut future = pin!(future);
    let mut context = Context::from_waker(Waker::noop());
    loop {
        if let Poll::Ready(answer) = future.as_mut().poll(&mut context) {
            return answer;
        }
        std::thread::sleep(Duration::from_millis(1));
    }
}

fn now_ms() -> u64 {
    u64::try_from(SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_millis()).unwrap()
}

/// `factoidal lws-serve` on a fixed port; killed when dropped.
struct Server(Child);

impl Server {
    fn start(dir: &Path, port: u16, extra: &[&str]) -> Result<Self> {
        let cli = std::env::var("FOAFNAUT_TEST_FACTOIDAL")?;
        let mut args = vec![cli, "lws-serve".into(), dir.display().to_string(), "--port".into(),
            port.to_string(), "--host".into(), "127.0.0.1".into()];
        args.extend(extra.iter().map(|a| (*a).to_owned()));
        let child = Command::new("node").args(&args).stdout(Stdio::null()).stderr(Stdio::null()).spawn()?;
        let deadline = Instant::now() + Duration::from_secs(20);
        while std::net::TcpStream::connect(("127.0.0.1", port)).is_err() {
            if Instant::now() > deadline {
                return Err("lws-serve did not start".into());
            }
            std::thread::sleep(Duration::from_millis(100));
        }
        Ok(Self(child))
    }
}

impl Drop for Server {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

fn free_port() -> Result<u16> {
    Ok(TcpListener::bind("127.0.0.1:0")?.local_addr()?.port())
}

/// One device: the engine's profile snapshot (in memory) and its copy of the pod.
struct Device {
    snapshot: String,
    pod: PodHost,
    token: String,
}

impl Device {
    fn new(pod_address: &str, page: &mut impl EngineQuery) -> Result<Self> {
        let mut device = Self { snapshot: String::new(), pod: PodHost::open(None), token: String::new() };
        device.transact(page, json!({"action":"storageRoot","argument":pod_address}))?;
        Ok(device)
    }

    /// `stateProfile` as the view host's `Profile::transact` sends it.
    fn transact(&mut self, page: &mut impl EngineQuery, mut request: Value) -> Result<Value> {
        request["op"] = json!("stateProfile");
        request["snapshot"] = json!(self.snapshot);
        request["pod"] = json!(self.pod.copy());
        request["now"] = json!(now_ms());
        let mut answer = page.call("", &request, [1, 1])?;
        if let Some(error) = answer.get("error") {
            return Err(format!("stateProfile: {error}").into());
        }
        self.pod.absorb(&mut answer)?;
        if let Some(Value::String(next)) = answer.get("snapshot") {
            self.snapshot = next.clone();
        }
        Ok(answer)
    }

    fn bookmarked(&mut self, page: &mut impl EngineQuery, url: &str) -> Result<bool> {
        Ok(self.transact(page, json!({"action":"bookmarked","url":url}))?["bookmarked"] == true)
    }

    /// Runs the syncs that Lean says are due now, to the end; answers the jobs and the last fact.
    fn sync(&mut self, page: &mut crate::engine::Session<'_>, worker: &SocketWorker) -> Result<(Vec<String>, String)> {
        let codec = page.http1()?;
        let mut jobs = Vec::new();
        let mut reach = String::new();
        while let Some(job) = self.pod.due(page, now_ms())? {
            let mut carry = |wire: &Value| -> Result<(Value, Vec<u8>)> {
                block(complete_wire(&codec, worker, wire, 4 << 20, Instant::now() + Duration::from_secs(10), true))
            };
            let result = run_sync(page, &mut carry, self.pod.copy(), &job, &self.token.clone(), false)?;
            reach = self.pod.settle(page, &result, now_ms())?;
            jobs.push(job);
            if jobs.len() > 4 {
                break;
            }
        }
        Ok((jobs, reach))
    }

    fn queued(&self) -> usize {
        let copy: Value = serde_json::from_str(self.pod.copy()).unwrap_or(Value::Null);
        copy["entries"].as_array().map_or(0, |e| e.iter().filter(|x| x["queued"] == true).count())
    }
}

fn temp_dir(name: &str) -> Result<PathBuf> {
    let dir = std::env::temp_dir().join(format!("foafnaut-pod-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir)?;
    Ok(dir)
}

fn get(port: u16, path: &str) -> Result<String> {
    use std::io::{Read, Write};
    let mut socket = std::net::TcpStream::connect(("127.0.0.1", port))?;
    write!(socket, "GET {path} HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nAccept: application/ld+json\r\nConnection: close\r\n\r\n")?;
    let mut text = String::new();
    socket.read_to_string(&mut text)?;
    Ok(text)
}

#[test]
#[ignore = "set FOAFNAUT_TEST_ENGINE and FOAFNAUT_TEST_FACTOIDAL (tools/ios/test_pod_sync.py)"]
fn bookmarks_and_history_go_to_the_pod_and_back() -> Result<()> {
    let engine = crate::engine::Engine::open(Path::new(&std::env::var("FOAFNAUT_TEST_ENGINE")?))?;
    let mut page = engine.session()?;
    let worker = SocketWorker::launch(crate::tls::connect_stream)?;
    let dir = temp_dir("open")?;
    let port = free_port()?;
    let server = Server::start(&dir, port, &["--insecure-no-auth"])?;
    let pod = format!("http://127.0.0.1:{port}/me/");
    let url = "https://example.org/a-bookmarked-page";

    // Device 1: a bookmark goes to the copy, queued; the sync (a load, then a flush) writes it.
    let mut one = Device::new(&pod, &mut page)?;
    one.transact(&mut page, json!({"action":"bookmark","url":url,"title":"A page"}))?;
    assert!(one.bookmarked(&mut page, url)?);
    assert_eq!(one.queued(), 1);
    let (jobs, reach) = one.sync(&mut page, &worker)?;
    assert!(jobs.contains(&"flush".to_owned()), "jobs {jobs:?}");
    assert_eq!(reach, "reachable");
    assert_eq!(one.queued(), 0);
    let listing = get(port, "/me/foafnaut/bookmarks/")?;
    assert!(listing.contains("\"DataResource\""), "{listing}");

    // Device 2 reads it back from the pod: a new copy, a load.
    let mut two = Device::new(&pod, &mut page)?;
    assert!(!two.bookmarked(&mut page, url)?);
    let (jobs, _) = two.sync(&mut page, &worker)?;
    assert_eq!(jobs.first().map(String::as_str), Some("load"));
    assert!(two.bookmarked(&mut page, url)?, "device 2 did not read the bookmark");

    // Device 1 removes it (a tombstone resource, so the removal reaches other copies too).
    one.transact(&mut page, json!({"action":"unbookmark","url":url}))?;
    one.sync(&mut page, &worker)?;
    let mut three = Device::new(&pod, &mut page)?;
    three.sync(&mut page, &worker)?;
    assert!(!three.bookmarked(&mut page, url)?, "the removal did not reach the pod");

    // History in a batch: 9 visits make no request; the tenth makes one flush.
    for i in 0..9 {
        one.transact(&mut page, json!({"action":"visit","url":format!("https://example.org/{i}"),"title":"","from":""}))?;
    }
    let (jobs, _) = one.sync(&mut page, &worker)?;
    assert!(jobs.is_empty(), "a flush before the batch: {jobs:?}");
    one.transact(&mut page, json!({"action":"visit","url":"https://example.org/9","title":"","from":""}))?;
    let (jobs, reach) = one.sync(&mut page, &worker)?;
    assert_eq!((jobs, reach.as_str()), (vec!["flush".to_owned()], "reachable"));
    assert_eq!(one.queued(), 0);

    // The pod is down: the change stays queued, the next try waits; when the pod is back, the
    // queued change goes.
    drop(server);
    one.transact(&mut page, json!({"action":"bookmark","url":"https://example.org/offline","title":""}))?;
    let (jobs, reach) = one.sync(&mut page, &worker)?;
    assert_eq!(jobs, ["flush"]);
    assert!(reach.starts_with("no connection"), "{reach}");
    assert_eq!(one.queued(), 1);
    let (jobs, _) = one.sync(&mut page, &worker)?;
    assert!(jobs.is_empty(), "a try before the wait: {jobs:?}");
    let _server = Server::start(&dir, port, &["--insecure-no-auth"])?;
    // The wait after one failure is 30 s (WebPod `podBackoff`): ask as at that time.
    let result = {
        let codec = page.http1()?;
        let mut carry = |wire: &Value| -> Result<(Value, Vec<u8>)> {
            block(complete_wire(&codec, &worker, wire, 4 << 20, Instant::now() + Duration::from_secs(10), true))
        };
        let later = now_ms() + 31_000;
        let job = one.pod.due(&mut page, later)?.ok_or("no sync due after the wait")?;
        assert_eq!(job, "flush");
        let result = run_sync(&mut page, &mut carry, one.pod.copy(), &job, "", false)?;
        one.pod.settle(&mut page, &result, later)?
    };
    assert_eq!(result, "reachable");
    assert_eq!(one.queued(), 0);
    let mut four = Device::new(&pod, &mut page)?;
    four.sync(&mut page, &worker)?;
    assert!(four.bookmarked(&mut page, "https://example.org/offline")?);
    let _ = std::fs::remove_dir_all(&dir);
    Ok(())
}

/// Expected failure of https://github.com/danbri/factoidal-core/issues/1515 (address-bar search
/// does not read the history kept in the pod). Device 1 writes history to the pod; device 2 loads
/// the pod and asks `searchPage` for a prefix of it. Today the page has no result, so the case
/// passes as an expected failure; when search reads the pod copy the case fails with
/// "unexpected pass", and the fix flips it to a plain assertion and closes the issue.
#[test]
#[ignore = "set FOAFNAUT_TEST_ENGINE and FOAFNAUT_TEST_FACTOIDAL (tools/ios/test_pod_sync.py)"]
fn xfail_address_bar_search_finds_history_kept_only_in_the_pod() -> Result<()> {
    let engine = crate::engine::Engine::open(Path::new(&std::env::var("FOAFNAUT_TEST_ENGINE")?))?;
    let mut page = engine.session()?;
    let worker = SocketWorker::launch(crate::tls::connect_stream)?;
    let dir = temp_dir("search")?;
    let port = free_port()?;
    let _server = Server::start(&dir, port, &["--insecure-no-auth"])?;
    let pod = format!("http://127.0.0.1:{port}/me/");
    let mut one = Device::new(&pod, &mut page)?;
    for i in 0..10 {
        let url = format!("https://example.org/zanzibar-ledger-{i}");
        one.transact(&mut page, json!({"action":"visit","url":url,"title":"Zanzibar ledger","from":""}))?;
    }
    one.sync(&mut page, &worker)?;
    assert_eq!(one.queued(), 0);
    let mut two = Device::new(&pod, &mut page)?;
    two.sync(&mut page, &worker)?;
    let request = json!({"op":"searchPage","url":"foafnaut://search/zanzibar","snapshot":two.snapshot,"pod":two.pod.copy()});
    let reply = page.call("", &request, [1, 1])?;
    let found = reply["source"].as_str().unwrap_or("").contains("zanzibar-ledger-");
    let _ = std::fs::remove_dir_all(&dir);
    if found {
        return Err("unexpected pass: flip to an assertion and close https://github.com/danbri/factoidal-core/issues/1515".into());
    }
    eprintln!("xfail https://github.com/danbri/factoidal-core/issues/1515: search did not find pod-only history");
    Ok(())
}

#[test]
#[ignore = "set FOAFNAUT_TEST_ENGINE and FOAFNAUT_TEST_FACTOIDAL (tools/ios/test_pod_sync.py)"]
fn a_pod_with_authorization_answers_401_and_the_change_stays_queued() -> Result<()> {
    let engine = crate::engine::Engine::open(Path::new(&std::env::var("FOAFNAUT_TEST_ENGINE")?))?;
    let mut page = engine.session()?;
    let worker = SocketWorker::launch(crate::tls::connect_stream)?;
    let dir = temp_dir("auth")?;
    let port = free_port()?;
    let _server = Server::start(&dir, port, &["--issuer", "https://issuer.invalid"])?;
    let mut one = Device::new(&format!("http://127.0.0.1:{port}/me/"), &mut page)?;
    one.token = "not-a-token-the-pod-knows".to_owned();
    one.transact(&mut page, json!({"action":"bookmark","url":"https://example.org/x","title":""}))?;
    let (jobs, reach) = one.sync(&mut page, &worker)?;
    assert_eq!(jobs, ["load"]);
    assert!(reach.starts_with("HTTP 401: the pod asks for a login"), "{reach}");
    assert_eq!(one.queued(), 1);
    let _ = std::fs::remove_dir_all(&dir);
    Ok(())
}

/// Parity of the desktop with the phones (owner, 2026-12-08: "In general we must have parity
/// between platforms wherever possible"): a bookmark made in the desktop browser's profile
/// (`profile.rs`: the copy in `pod.json`, the main-loop step `pod_tick`, the runner of `main.rs`
/// that opens the engine again on its own thread) reaches the pod, and the phone path (`Device`,
/// as the iOS and Android view host keeps its profile) reads it back. Settings says where the
/// bookmarks are and where the token is kept: the macOS Keychain (text only; the test writes no
/// Keychain item) or, on Linux, a private file.
#[test]
#[ignore = "set FOAFNAUT_TEST_ENGINE and FOAFNAUT_TEST_FACTOIDAL (tools/ios/test_pod_sync.py)"]
fn a_desktop_bookmark_reaches_the_pod_and_a_phone_reads_it() -> Result<()> {
    let engine = crate::engine::Engine::open(Path::new(&std::env::var("FOAFNAUT_TEST_ENGINE")?))?;
    let mut page = engine.session()?;
    let worker = SocketWorker::launch(crate::tls::connect_stream)?;
    let dir = temp_dir("desktop")?;
    let port = free_port()?;
    let _server = Server::start(&dir, port, &["--insecure-no-auth"])?;
    let pod = format!("http://127.0.0.1:{port}/me/");
    let url = "https://example.org/bookmarked-on-the-desktop";

    let profile_dir = temp_dir("desktop-profile")?;
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(&profile_dir, std::fs::Permissions::from_mode(0o700))?;
    }
    let store = crate::profile::ProfileStore::at(profile_dir.clone());
    store.transact(&mut page, json!({"action":"storageRoot","argument":pod}))?;
    store.transact(&mut page, json!({"action":"bookmark","url":url,"title":"Desktop page"}))?;
    assert_eq!(store.transact(&mut page, json!({"action":"bookmarked","url":url}))?["bookmarked"], true);
    assert!(std::fs::read_to_string(profile_dir.join("pod.json"))?.contains("queued"));

    // The main loop's step, as `show_document` runs it, until the pod has the bookmark.
    let runner = crate::pod_runner(engine.path().to_owned());
    let deadline = Instant::now() + Duration::from_secs(30);
    let mut settled = 0;
    while Instant::now() < deadline {
        if store.pod_tick(&mut page, now_ms(), &runner)? {
            settled += 1;
            if get(port, "/me/foafnaut/bookmarks/")?.contains("\"DataResource\"") {
                break;
            }
        }
        std::thread::sleep(Duration::from_millis(20));
    }
    assert!(settled >= 1, "no sync settled");
    assert_eq!(store.pod_settings(&mut page)?["podState"], "reachable");

    // The phone path reads it back from the pod.
    let mut phone = Device::new(&pod, &mut page)?;
    phone.sync(&mut page, &worker)?;
    assert!(phone.bookmarked(&mut page, url)?, "the phone did not read the desktop's bookmark");

    // Settings: the pod section, with the platform's token store.
    let html = crate::settings::source(&mut page, true, Some(&store), &crate::settings::Preferences::default())?;
    assert!(html.contains("Bookmarks: stored at 127.0.0.1"), "{html}");
    if cfg!(target_os = "macos") {
        // Only the text: the test never writes the owner's Keychain.
        assert!(html.contains("It is kept in the macOS Keychain."), "macOS token text");
        assert!(!html.contains("not in a system keyring"), "macOS token text");
    }
    if cfg!(target_os = "linux") {
        assert!(html.contains("not in a system keyring"), "Linux token text");
        store.save_pod_token(&mut page, "t0k")?;
        assert!(crate::settings::source(&mut page, true, Some(&store), &crate::settings::Preferences::default())?
            .contains("Pod token: set"));
        // Issue 1555: the field shows a fixed mask, never the token.
        assert!(!crate::settings::source(&mut page, true, Some(&store), &crate::settings::Preferences::default())?
            .contains("t0k"), "the token is in the Settings source");
        assert!(!std::fs::read_to_string(profile_dir.join("state.json"))?.contains("t0k"));
        assert!(!std::fs::read_to_string(profile_dir.join("pod.json"))?.contains("t0k"));
        store.save_pod_token(&mut page, "")?;
        assert!(!profile_dir.join("pod-token").exists());
    }
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&profile_dir);
    Ok(())
}
