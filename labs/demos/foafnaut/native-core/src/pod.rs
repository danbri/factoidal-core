//! The host side of the browser's bookmarks and history in a remote LWS pod
//! (https://github.com/danbri/factoidal-core/issues/1500).
//!
//! Lean decides everything (`labs/demos/foafnaut/WebPod.lean`, `WebState.PodCopy`): which
//! resources the device keeps for the pod, when a sync is due (`podDue`), every request of a sync
//! (`podSync`: the project's LWS client, each request as one wire of the browser's network code,
//! a DNS lookup or one HTTP exchange), and what the copy is after it (`podSettle`). This module
//! keeps the copy's text (and its file), asks Lean when to sync, runs the loop of one sync with a
//! byte carrier that the platform gives, and gives the result back. The iOS and Android view host
//! carries the wires through the socket and TLS code of page loads (`tools/ios/view-host/src/pod.rs`).
//!
//! The access token goes only into the `begin` request of `podSync`, where Lean puts it in the
//! LWS client's session as a token for the pod's root. It is never written to a log line, to the
//! copy, or to a file by this module.

use std::path::PathBuf;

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
pub fn run_sync(
    engine: &mut impl EngineQuery,
    carry: &mut impl FnMut(&Value) -> Result<(Value, Vec<u8>)>,
    copy: &str,
    job: &str,
    token: &str,
) -> Result<Value> {
    let begin = json!({"op":"podSync","action":"begin","pod":copy,"job":job,"token":token});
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
        answer = engine.call("", &json!({"op":"podSync","action":"reply","sync":sync,"reply":reply}), [1, 1])?;
    }
    Err("the pod sync did not end in its step bound".into())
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
}

impl PodHost {
    /// The copy kept in `directory` (`pod.json`), or one in memory.
    pub fn open(directory: Option<PathBuf>) -> Self {
        let copy = directory
            .as_ref()
            .and_then(|d| read_snapshot(&d.join(FILE)).ok())
            .filter(|text| text.len() <= MAX_FILE)
            .unwrap_or_default();
        Self { copy, directory, next_check_ms: 0, running: false }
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
        let done = run_sync(&mut engine, &mut carry, "{}", "flush", "secret")?;
        assert_eq!(done["reach"], "reachable");
        assert_eq!(carried.len(), 2);
        // The token goes only in `begin`; a reply carries the body as base64.
        assert_eq!(engine.calls[0]["token"], "secret");
        assert!(engine.calls[1..].iter().all(|c| !c.to_string().contains("secret")));
        assert_eq!(engine.calls[2]["reply"]["bodyBase64"], "b2s=");
        assert!(engine.calls[1]["reply"]["bodyBase64"].is_null());
        Ok(())
    }

    #[test]
    fn a_failed_wire_is_a_failed_reply() -> Result<()> {
        let mut engine = Script { calls: Vec::new() };
        let mut carry = |_: &Value| -> Result<(Value, Vec<u8>)> { Err("refused".into()) };
        run_sync(&mut engine, &mut carry, "{}", "flush", "")?;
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
}
