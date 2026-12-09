//! The host side of the browser's bookmarks and history in a remote LWS pod
//! (https://github.com/danbri/factoidal-core/issues/1500).
//!
//! Lean decides everything (`labs/demos/foafnaut/WebPod.lean`, `WebState.PodCopy`): which
//! resources the device keeps for the pod, when a sync is due (`podDue`), every request of a sync
//! (`podSync`: the project's LWS client, each request as one wire of the browser's network code,
//! a DNS lookup or one HTTP exchange), and what the copy is after it (`podSettle`). This module
//! keeps the copy's text (and its file), asks Lean when to sync, runs the loop of one sync with a
//! byte carrier that the platform gives, and gives the result back. The iOS and Android view host
//! carries the wires through the socket and TLS code of page loads (`tools/ios/view-host/src/pod.rs`),
//! the desktop browser through the same code (`native-desktop/src/pod_carrier.rs`, which the view
//! host includes). `PodHost::tick` is the step of the main thread on every platform: it starts a
//! due sync on its own thread with the platform's runner, and settles its result.
//!
//! The access token goes only into the `begin` request of `podSync`, where Lean puts it in the
//! LWS client's session as a token for the pod's root. It is never written to a log line, to the
//! copy, or to a file by this module.

use std::path::PathBuf;
use std::sync::Arc;
use std::sync::mpsc::{Receiver, TryRecvError};
use std::time::Instant;

use base64::{Engine as _, engine::general_purpose::STANDARD};
use serde_json::{Value, json};

use crate::Result;
use crate::profile_files::{read_snapshot, replace_snapshot};
use crate::query::EngineQuery;

/// The file of the copy in the profile directory (format `foafnaut-pod-1`, Lean's).
pub const FILE: &str = "pod.json";
/// Steps of one sync, at most: Lean's own bound (`WebPod.maxWires`) plus its tasks.
pub const MAX_STEPS: usize = 25_000;
/// The largest copy that is read from its file.
pub const MAX_FILE: usize = 32 * 1024 * 1024;

/// Runs one sync (`job`: `load` or `flush`) of the copy `copy` to its end and answers Lean's
/// result for `podSettle`. `carry` moves one wire: a DNS lookup gives `{"id","addresses"}`, an
/// exchange gives the response head `{"id","status","statusText","headers"}` and the body. A
/// carrier error is a failed wire: no address, or status 0 with the error's text.
/// `tor` is the host's Tor mode: with it on, Lean gives no wire and the sync ends with the fact
/// "not made while Tor is on" (`WebPod.stepOut_tor_no_wire`), because this carrier has no Tor
/// route (https://github.com/danbri/factoidal-core/issues/1524).
pub fn run_sync(
    engine: &mut impl EngineQuery,
    carry: &mut impl FnMut(&Value) -> Result<(Value, Vec<u8>)>,
    copy: &str,
    job: &str,
    token: &str,
    tor: bool,
) -> Result<Value> {
    let begin = json!({"op":"podSync","action":"begin","pod":copy,"job":job,"token":token,"tor":tor});
    let mut answer = engine.call("", &begin, [1, 1])?;
    for _ in 0..MAX_STEPS {
        if let Some(done) = answer.get("done") {
            return Ok(done.clone());
        }
        let wire = answer.get("wire").ok_or("podSync gave neither a wire nor a result")?.clone();
        let sync = answer.get("sync").ok_or("podSync gave a wire with no sync state")?.clone();
        let reply = match carry(&wire) {
            Ok((mut head, body)) => {
                if wire["resolve"] != true {
                    head["bodyBase64"] = json!(STANDARD.encode(&body));
                }
                head
            }
            Err(_) if wire["resolve"] == true => json!({"id":wire["id"],"addresses":[]}),
            Err(error) => json!({"id":wire["id"],"status":0,"error":error.to_string()}),
        };
        answer = engine.call("", &json!({"op":"podSync","action":"reply","sync":sync,"reply":reply,"tor":tor}), [1, 1])?;
    }
    Err("the pod sync did not end in its step bound".into())
}

/// Runs one sync of the pod on its own thread: (copy, job, token) to Lean's result for
/// `podSettle`, or the reason that it gave none. The platform's runner carries the wires through
/// the socket and TLS code of page loads.
pub type PodRunner = Arc<dyn Fn(String, String, String) -> std::result::Result<Value, String> + Send + Sync>;

/// A sync that runs on its own thread, and its result when it ends.
#[derive(Debug)]
pub struct PodJob {
    pub job: String,
    pub started: Instant,
    receiver: Receiver<std::result::Result<Value, String>>,
}

/// What one `tick` did.
#[derive(Debug, PartialEq, Eq)]
pub enum Tick {
    /// Nothing ended and nothing started.
    Idle,
    /// A due sync started on its own thread.
    Started,
    /// A sync ended and its result went to Lean (`podSettle`): the copy can be different.
    Settled,
}

/// The milliseconds before a sync that ended with no result is tried again.
pub const RETRY_MS: u64 = 30_000;

/// The log line of one carried wire: the method, the origin and path (no query, no fragment),
/// whether it was a lookup, the status or the error, the size and the time. Never a header, a
/// body or the token.
pub fn log_wire(wire: &Value, outcome: &Result<(Value, Vec<u8>)>, ms: f64) {
    let url = wire["url"].as_str().unwrap_or("").split(['?', '#']).next().unwrap_or("");
    let line = match outcome {
        Ok((head, body)) => json!({"bubblepopPodWire":{"method":wire["method"],"url":url,
            "resolve":wire["resolve"],"status":head["status"],"bytes":body.len(),"ms":ms}}),
        Err(error) => json!({"bubblepopPodWire":{"method":wire["method"],"url":url,
            "resolve":wire["resolve"],"error":error.to_string(),"ms":ms}}),
    };
    eprintln!("{line}");
}

/// The device's copy of the pod and when to ask Lean again. One for the browser's profile.
#[derive(Debug, Default)]
pub struct PodHost {
    copy: String,
    directory: Option<PathBuf>,
    /// Milliseconds since 1970 before which `due` does not ask Lean; `u64::MAX`: after the next
    /// change of the copy.
    next_check_ms: u64,
    running: bool,
    /// The sync of `tick` that runs now.
    job: Option<PodJob>,
}

impl PodHost {
    /// A sync runs on its own thread: its result comes with a later `tick` (see `FeedHost::busy`).
    pub fn busy(&self) -> bool {
        self.job.is_some()
    }

    /// The time (ms since 1970) at which `tick` next asks Lean (`podDue`); None while a sync runs,
    /// with no copy yet, or when Lean gave no time (`waitMs` 0: after the next change). A host
    /// that ticks only when something changes wakes at this time (issue 1553).
    pub fn next_due_ms(&self) -> Option<u64> {
        if self.job.is_some() || self.running || self.copy.is_empty() || self.next_check_ms == u64::MAX {
            None
        } else {
            Some(self.next_check_ms)
        }
    }

    /// The copy kept in `directory` (`pod.json`), or one in memory.
    pub fn open(directory: Option<PathBuf>) -> Self {
        let copy = directory
            .as_ref()
            .and_then(|d| read_snapshot(&d.join(FILE)).ok())
            .filter(|text| text.len() <= MAX_FILE)
            .unwrap_or_default();
        Self { copy, directory, next_check_ms: 0, running: false, job: None }
    }

    /// Reads the copy's file again, when another process of the same profile can write it (the
    /// desktop). A different text is a change: Lean is asked at the next check.
    pub fn reload(&mut self) {
        let Some(directory) = &self.directory else { return };
        let text = read_snapshot(&directory.join(FILE)).ok().filter(|text| text.len() <= MAX_FILE).unwrap_or_default();
        if text != self.copy {
            self.copy = text;
            self.next_check_ms = 0;
        }
    }

    /// The copy's text, for the `pod` field of a profile transaction.
    pub fn copy(&self) -> &str {
        &self.copy
    }

    /// A sync runs now (its result is not settled yet).
    pub fn running(&self) -> bool {
        self.running
    }

    fn keep(&mut self, text: &str) -> Result<()> {
        if text == self.copy {
            return Ok(());
        }
        text.clone_into(&mut self.copy);
        if let Some(directory) = &self.directory {
            std::fs::create_dir_all(directory)?;
            replace_snapshot(directory, FILE, text)?;
        }
        // A change: ask Lean at the next check whether a sync is due.
        self.next_check_ms = 0;
        Ok(())
    }

    /// Takes the `pod` field of a profile transaction's answer: the copy after the change.
    pub fn absorb(&mut self, answer: &mut Value) -> Result<()> {
        if let Some(Value::String(text)) = answer.as_object_mut().and_then(|f| f.remove("pod")) {
            self.keep(&text)?;
        }
        Ok(())
    }

    /// The sync that is due now (`load` or `flush`), if any (`podDue`). Lean is not asked before
    /// the time it gave at the last ask, unless the copy changed. A sync that is due is marked as
    /// running until `settle` or `failed`.
    pub fn due(&mut self, engine: &mut impl EngineQuery, now_ms: u64) -> Result<Option<String>> {
        if self.running || now_ms < self.next_check_ms || self.copy.is_empty() {
            return Ok(None);
        }
        let answer = engine.call("", &json!({"op":"podDue","pod":self.copy,"now":now_ms}), [1, 1])?;
        let job = answer["job"].as_str().unwrap_or("").to_owned();
        let wait = answer["waitMs"].as_u64().unwrap_or(0);
        self.next_check_ms = if wait == 0 { u64::MAX } else { now_ms.saturating_add(wait) };
        if job.is_empty() {
            return Ok(None);
        }
        self.running = true;
        Ok(Some(job))
    }

    /// The copy after a sync (`podSettle`). Answers the fact about the pod (`reachable` or the
    /// reason), for Settings and the log.
    pub fn settle(&mut self, engine: &mut impl EngineQuery, result: &Value, now_ms: u64) -> Result<String> {
        self.running = false;
        let answer = engine.call("", &json!({"op":"podSettle","pod":self.copy,"result":result,"now":now_ms}), [1, 1])?;
        let text = answer["pod"].as_str().ok_or("podSettle gave no copy")?.to_owned();
        self.keep(&text)?;
        // Lean says when the next sync is due (a failure waits; more changes may be queued).
        self.next_check_ms = 0;
        Ok(answer["reach"].as_str().unwrap_or("").to_owned())
    }

    /// A sync that ended with no result (its thread failed): ask again after `retry_ms`.
    pub fn failed(&mut self, now_ms: u64, retry_ms: u64) {
        self.running = false;
        self.next_check_ms = now_ms.saturating_add(retry_ms);
    }

    /// One step of the pod sync on the thread that owns the copy (issue 1500): the result of a
    /// sync that ended goes to Lean (`podSettle`); else, when Lean says a sync is due (`podDue`),
    /// it starts on its own thread with `runner` and the token that `token` gives then. The log
    /// line has the job, the fact about the pod, the time and the count of resources, never the
    /// token. With no runner no sync starts (the copy keeps the changes).
    pub fn tick(
        &mut self,
        engine: &mut impl EngineQuery,
        now_ms: u64,
        runner: Option<&PodRunner>,
        token: impl FnOnce() -> String,
    ) -> Result<Tick> {
        if let Some(running) = &self.job {
            let outcome = match running.receiver.try_recv() {
                Ok(outcome) => outcome,
                Err(TryRecvError::Empty) => return Ok(Tick::Idle),
                Err(TryRecvError::Disconnected) => Err("the pod sync thread ended with no result".to_owned()),
            };
            let job = self.job.take().ok_or("no pod job")?;
            let ms = job.started.elapsed().as_secs_f64() * 1000.0;
            match outcome {
                Ok(result) => {
                    let reach = self.settle(engine, &result, now_ms)?;
                    eprintln!("{}", json!({"bubblepopPod":{"sync":job.job,"reach":reach,"ms":ms,
                        "resources":result["got"].as_array().map_or(0, Vec::len)}}));
                }
                Err(error) => {
                    self.failed(now_ms, RETRY_MS);
                    eprintln!("{}", json!({"bubblepopPod":{"sync":job.job,"error":error,"ms":ms}}));
                }
            }
            return Ok(Tick::Settled);
        }
        let Some(runner) = runner.cloned() else { return Ok(Tick::Idle) };
        let Some(job) = self.due(engine, now_ms)? else { return Ok(Tick::Idle) };
        let (copy, name, token) = (self.copy.clone(), job.clone(), token());
        let (sender, receiver) = std::sync::mpsc::channel();
        let spawned = std::thread::Builder::new().name("bubblepop-pod-sync".into()).spawn(move || {
            let _ = sender.send(runner(copy, name, token));
        });
        if let Err(error) = spawned {
            self.failed(now_ms, RETRY_MS);
            return Err(error.into());
        }
        self.job = Some(PodJob { job, started: Instant::now(), receiver });
        Ok(Tick::Started)
    }

    /// The time of the last sync try in the copy (ms since 1970; 0: none), for Settings (issue
    /// 1500: the time beside the fact, so an old failure is not read as a new one).
    pub fn last_try(&self) -> u64 {
        serde_json::from_str::<Value>(&self.copy).ok().and_then(|copy| copy["lastTry"].as_u64()).unwrap_or(0)
    }

    /// The last fact about the pod in the copy: "" (not tried), `reachable`, or the reason.
    pub fn reach(&self) -> String {
        serde_json::from_str::<Value>(&self.copy)
            .ok()
            .and_then(|copy| copy["reach"].as_str().map(str::to_owned))
            .unwrap_or_default()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A pod that Lean would sync in two wires: a lookup, then one exchange, then done.
    struct Script {
        calls: Vec<Value>,
    }

    impl EngineQuery for Script {
        fn call(&mut self, _: &str, request: &Value, _: [u32; 2]) -> Result<Value> {
            self.calls.push(request.clone());
            Ok(match (request["op"].as_str(), request["action"].as_str()) {
                (Some("podSync"), Some("begin")) => {
                    json!({"sync":{"n":1},"wire":{"id":1,"resolve":true,"url":"https://pod.example/x"}})
                }
                (Some("podSync"), Some("reply")) if request["sync"]["n"] == 1 => {
                    json!({"sync":{"n":2},"wire":{"id":2,"method":"PUT","url":"https://pod.example/x"}})
                }
                (Some("podSync"), Some("reply")) => json!({"done":{"reach":"reachable","got":[]}}),
                (Some("podDue"), _) => json!({"job":"flush","waitMs":0}),
                (Some("podSettle"), _) => json!({"pod":"{\"reach\":\"reachable\"}","reach":"reachable"}),
                _ => json!({}),
            })
        }
    }

    #[test]
    fn a_sync_carries_each_wire_and_gives_the_body_back() -> Result<()> {
        let mut engine = Script { calls: Vec::new() };
        let mut carried = Vec::new();
        let mut carry = |wire: &Value| -> Result<(Value, Vec<u8>)> {
            carried.push(wire.clone());
            Ok(if wire["resolve"] == true {
                (json!({"id":1,"addresses":["203.0.113.5"]}), Vec::new())
            } else {
                (json!({"id":2,"status":201,"statusText":"Created","headers":[]}), b"ok".to_vec())
            })
        };
        let done = run_sync(&mut engine, &mut carry, "{}", "flush", "secret", false)?;
        assert_eq!(done["reach"], "reachable");
        assert_eq!(carried.len(), 2);
        // The token goes only in `begin`; a reply carries the body as base64.
        assert_eq!(engine.calls[0]["token"], "secret");
        assert!(engine.calls.iter().all(|c| c["tor"] == false), "direct mode on every step");
        assert!(engine.calls[1..].iter().all(|c| !c.to_string().contains("secret")));
        assert_eq!(engine.calls[2]["reply"]["bodyBase64"], "b2s=");
        assert!(engine.calls[1]["reply"]["bodyBase64"].is_null());
        Ok(())
    }

    #[test]
    fn a_failed_wire_is_a_failed_reply() -> Result<()> {
        let mut engine = Script { calls: Vec::new() };
        let mut carry = |_: &Value| -> Result<(Value, Vec<u8>)> { Err("refused".into()) };
        run_sync(&mut engine, &mut carry, "{}", "flush", "", false)?;
        assert_eq!(engine.calls[1]["reply"], json!({"id":1,"addresses":[]}));
        assert_eq!(engine.calls[2]["reply"]["status"], 0);
        assert_eq!(engine.calls[2]["reply"]["error"], "refused");
        Ok(())
    }

    #[test]
    fn the_host_asks_lean_only_after_a_change_or_its_time() -> Result<()> {
        let mut engine = Script { calls: Vec::new() };
        let mut pod = PodHost::open(None);
        assert_eq!(pod.due(&mut engine, 1)?, None, "no copy: nothing to ask");
        pod.absorb(&mut json!({"pod":"{\"pod\":\"https://pod.example/\"}"}))?;
        assert_eq!(pod.due(&mut engine, 2)?.as_deref(), Some("flush"));
        assert!(pod.running());
        assert_eq!(pod.due(&mut engine, 3)?, None, "one sync at a time");
        assert_eq!(pod.settle(&mut engine, &json!({}), 4)?, "reachable");
        assert_eq!(pod.reach(), "reachable");
        pod.failed(5, 1000);
        let asked = engine.calls.len();
        assert_eq!(pod.due(&mut engine, 6)?, None);
        assert_eq!(engine.calls.len(), asked, "not asked before the retry time");
        Ok(())
    }

    #[test]
    fn a_tick_runs_a_due_sync_on_its_own_thread_and_settles_it() -> Result<()> {
        let mut engine = Script { calls: Vec::new() };
        let mut pod = PodHost::open(None);
        assert_eq!(pod.tick(&mut engine, 1, None, String::new)?, Tick::Idle, "no copy, no runner");
        pod.absorb(&mut json!({"pod":"{\"pod\":\"https://pod.example/\"}"}))?;
        let (sender, receiver) = std::sync::mpsc::channel();
        let runner: PodRunner = Arc::new(move |copy, job, token| {
            let _ = sender.send((copy, job, token));
            Ok(json!({"reach":"reachable","got":[]}))
        });
        assert_eq!(pod.tick(&mut engine, 2, Some(&runner), || "t0k".to_owned())?, Tick::Started);
        let (copy, job, token) = receiver.recv_timeout(std::time::Duration::from_secs(5))?;
        assert_eq!((copy.as_str(), job.as_str(), token.as_str()), ("{\"pod\":\"https://pod.example/\"}", "flush", "t0k"));
        let deadline = Instant::now() + std::time::Duration::from_secs(5);
        while pod.tick(&mut engine, 3, Some(&runner), String::new)? != Tick::Settled {
            assert!(Instant::now() < deadline, "the sync did not settle");
            std::thread::sleep(std::time::Duration::from_millis(1));
        }
        assert_eq!(pod.reach(), "reachable");
        assert!(engine.calls.iter().any(|c| c["op"] == "podSettle"));
        assert!(engine.calls.iter().all(|c| !c.to_string().contains("t0k")), "the token goes to the runner only");
        Ok(())
    }

    /// Issue 1553: a host that ticks only when something changes reads when the next sync is due.
    #[test]
    fn the_next_due_time_follows_lean_and_the_running_sync() -> Result<()> {
        let mut host = PodHost::open(None);
        assert_eq!(host.next_due_ms(), None, "no copy yet: nothing is due");
        host.keep("{}")?;
        assert_eq!(host.next_due_ms(), Some(0), "a new copy: due now");
        let mut engine = Script { calls: Vec::new() };
        assert_eq!(host.due(&mut engine, 1_000)?.as_deref(), Some("flush"));
        assert_eq!(host.next_due_ms(), None, "a sync runs");
        host.failed(2_000, RETRY_MS);
        assert_eq!(host.next_due_ms(), Some(2_000 + RETRY_MS));
        Ok(())
    }

    /// Issue 1500 (moto g06): after a restart the copy keeps its failure wait (Lean answers a
    /// wait); the host gives the wake time of that wait, so a loop that stopped at rest can tick
    /// then; and a copy that `podSyncNow` changed (a token or "Sync now") is asked at once.
    #[test]
    fn a_restart_keeps_the_wait_and_a_sync_now_asks_at_once() -> Result<()> {
        struct Wait;
        impl EngineQuery for Wait {
            fn call(&mut self, _: &str, request: &Value, _: [u32; 2]) -> Result<Value> {
                Ok(if request["pod"].as_str().unwrap_or("").contains("\"failures\":0") {
                    json!({"job":"load","waitMs":0})
                } else {
                    json!({"job":"","waitMs":240_000})
                })
            }
        }
        let directory = std::env::temp_dir().join(format!("bubblepop-pod-restart-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&directory);
        PodHost::open(Some(directory.clone())).absorb(&mut json!({"pod":"{\"failures\":3,\"lastTry\":1000}"}))?;
        let mut host = PodHost::open(Some(directory.clone()));
        assert_eq!(host.last_try(), 1000);
        assert_eq!(host.next_due_ms(), Some(0), "after a restart: ask Lean at once");
        assert_eq!(host.due(&mut Wait, 10_000)?, None, "Lean says: wait");
        assert_eq!(host.next_due_ms(), Some(250_000), "the wake time of the wait");
        host.absorb(&mut json!({"pod":"{\"failures\":0,\"lastTry\":1000}"}))?;
        assert_eq!(host.next_due_ms(), Some(0), "a changed copy: ask Lean at once");
        assert_eq!(host.due(&mut Wait, 10_001)?.as_deref(), Some("load"));
        std::fs::remove_dir_all(&directory)?;
        Ok(())
    }

    #[test]
    fn reload_takes_the_file_that_another_process_wrote() -> Result<()> {
        let directory = std::env::temp_dir().join(format!("bubblepop-pod-reload-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&directory);
        let mut pod = PodHost::open(Some(directory.clone()));
        pod.absorb(&mut json!({"pod":"{\"n\":1}"}))?;
        let mut other = PodHost::open(Some(directory.clone()));
        assert_eq!(other.copy(), "{\"n\":1}");
        other.absorb(&mut json!({"pod":"{\"n\":2}"}))?;
        pod.reload();
        assert_eq!(pod.copy(), "{\"n\":2}");
        std::fs::remove_dir_all(&directory)?;
        Ok(())
    }
}
