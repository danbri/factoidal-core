//! The host side of the feeds of the new tab page (owner, 2026-12-08, verbatim: "Also we need a
//! start page - i can't watch that animation every time we browse. Maybe rss feeds widget in new
//! tabs page?"). Design record: `docs/designissues/2026-12-08-foafnaut-start-page-feeds.md`.
//!
//! Lean decides everything (`labs/demos/foafnaut/WebFeeds.lean`): which feeds are due
//! (`stateProfile` `feedsDue`), every request of a fetch (`feedSync`: one top-level GET of
//! `Net.Navigation` for each feed, with the scheme, address and redirect rules of page loads), the
//! parse of RSS 2.0 and Atom 1.0, and the cache after a fetch (`stateProfile` `feedsSettle`). This
//! module runs the loop of one fetch with a byte carrier that the platform gives (the carrier of the
//! pod sync: `native-desktop/src/pod_carrier.rs`), on its own thread, and gives the result to the
//! profile.

use std::sync::Arc;
use std::sync::mpsc::{Receiver, TryRecvError};
use std::time::Instant;

use base64::{Engine as _, engine::general_purpose::STANDARD};
use serde_json::{Value, json};

use crate::Result;
use crate::query::EngineQuery;

/// Steps of one fetch, at most (Lean bounds each feed to 48 steps and the list to 20 feeds).
pub const MAX_STEPS: usize = 2_000;
/// The milliseconds before a fetch that ended with no result, or a profile that gave no answer,
/// is tried again.
pub const RETRY_MS: u64 = 60_000;

/// Runs one fetch of `feeds` to its end and answers Lean's result for `feedsSettle`
/// (`{"results":[...]}`). `carry` moves one wire as for the pod sync: a DNS lookup gives
/// `{"id","addresses"}`, an exchange gives the response head and the body. A carrier error is a
/// failed wire. `tor` is the host's Tor mode: with it on, Lean gives no wire and each feed gets
/// the state "not fetched while Tor is on" (`WebFeeds.syncOp_tor_no_wire`), because this carrier
/// has no Tor route (https://github.com/danbri/factoidal-core/issues/1524).
pub fn run_sync(
    engine: &mut impl EngineQuery,
    carry: &mut impl FnMut(&Value) -> Result<(Value, Vec<u8>)>,
    feeds: &[String],
    tor: bool,
) -> Result<Value> {
    let mut answer =
        engine.call("", &json!({"op":"feedSync","action":"begin","feeds":feeds,"tor":tor}), [1, 1])?;
    for _ in 0..MAX_STEPS {
        if let Some(done) = answer.get("done") {
            return Ok(done.clone());
        }
        let wire = answer.get("wire").ok_or("feedSync gave neither a wire nor a result")?.clone();
        let sync = answer.get("sync").ok_or("feedSync gave a wire with no sync state")?.clone();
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
        answer = engine.call("", &json!({"op":"feedSync","action":"reply","sync":sync,"reply":reply,"tor":tor}), [1, 1])?;
    }
    Err("the feed fetch did not end in its step bound".into())
}

/// Runs one fetch of the feed URLs on its own thread: Lean's result for `feedsSettle`, or the
/// reason that it gave none. The platform's runner carries the wires through the socket and TLS
/// code of page loads.
pub type FeedRunner = Arc<dyn Fn(Vec<String>) -> std::result::Result<Value, String> + Send + Sync>;

/// What one `tick` did.
#[derive(Debug, PartialEq, Eq)]
pub enum Tick {
    Idle,
    Started,
    /// A fetch ended and its result is in the profile: the new tab page can be drawn again.
    Settled,
}

/// When to ask the profile again and the fetch that runs now. One for the browser's profile.
#[derive(Debug, Default)]
pub struct FeedHost {
    next_check_ms: u64,
    job: Option<(Instant, usize, Receiver<std::result::Result<Value, String>>)>,
}

impl FeedHost {
    /// A fetch runs on its own thread: its result comes with a later `tick`, so a host that ticks
    /// only when something changes keeps ticking until then (issue 1553).
    pub fn busy(&self) -> bool {
        self.job.is_some()
    }

    /// The time (ms since 1970) at which `tick` next asks Lean for due feeds; None while a fetch
    /// runs. A host that ticks only when something changes wakes at this time (issue 1553).
    pub fn next_due_ms(&self) -> Option<u64> {
        if self.job.is_some() { None } else { Some(self.next_check_ms) }
    }

    /// A fetch runs now.
    pub fn running(&self) -> bool {
        self.job.is_some()
    }

    /// One step on the thread that owns the profile: the result of a fetch that ended goes to the
    /// profile (`transact` with `feedsSettle`); else, when the profile says feeds are due
    /// (`feedsDue`), a fetch starts on its own thread with `runner`. The log line has the count of
    /// feeds, the results that failed and the time; never a body.
    pub fn tick(
        &mut self,
        now_ms: u64,
        runner: Option<&FeedRunner>,
        mut transact: impl FnMut(Value) -> Result<Value>,
    ) -> Result<Tick> {
        if let Some((started, count, receiver)) = &self.job {
            let outcome = match receiver.try_recv() {
                Ok(outcome) => outcome,
                Err(TryRecvError::Empty) => return Ok(Tick::Idle),
                Err(TryRecvError::Disconnected) => Err("the feed fetch thread ended with no result".to_owned()),
            };
            let (ms, count) = (started.elapsed().as_secs_f64() * 1000.0, *count);
            self.job = None;
            return match outcome {
                Ok(result) => {
                    let failed: Vec<Value> = result["results"].as_array().map_or_else(Vec::new, |rs| {
                        rs.iter().filter(|r| r.get("error").is_some())
                            .map(|r| json!({"url":r["url"],"error":r["error"]})).collect()
                    });
                    transact(json!({"action":"feedsSettle","result":result,"now":now_ms}))?;
                    eprintln!("{}", json!({"bubblepopFeeds":{"feeds":count,"failed":failed,"ms":ms}}));
                    self.next_check_ms = 0;
                    Ok(Tick::Settled)
                }
                Err(error) => {
                    self.next_check_ms = now_ms.saturating_add(RETRY_MS);
                    eprintln!("{}", json!({"bubblepopFeeds":{"feeds":count,"error":error,"ms":ms}}));
                    Ok(Tick::Idle)
                }
            };
        }
        let Some(runner) = runner.cloned() else { return Ok(Tick::Idle) };
        if now_ms < self.next_check_ms {
            return Ok(Tick::Idle);
        }
        let due = match transact(json!({"action":"feedsDue","now":now_ms})) {
            Ok(due) => due,
            Err(error) => {
                self.next_check_ms = now_ms.saturating_add(RETRY_MS);
                return Err(error);
            }
        };
        let feeds: Vec<String> = due["feeds"].as_array().map_or_else(Vec::new, |fs| {
            fs.iter().filter_map(|f| f.as_str().map(str::to_owned)).collect()
        });
        if feeds.is_empty() {
            let wait = due["waitMs"].as_u64().filter(|w| *w > 0).unwrap_or(RETRY_MS * 10);
            self.next_check_ms = now_ms.saturating_add(wait);
            return Ok(Tick::Idle);
        }
        let (sender, receiver) = std::sync::mpsc::channel();
        let count = feeds.len();
        let spawned = std::thread::Builder::new().name("bubblepop-feeds".into()).spawn(move || {
            let _ = sender.send(runner(feeds));
        });
        if let Err(error) = spawned {
            self.next_check_ms = now_ms.saturating_add(RETRY_MS);
            return Err(error.into());
        }
        self.job = Some((Instant::now(), count, receiver));
        Ok(Tick::Started)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Script {
        calls: Vec<Value>,
    }

    impl EngineQuery for Script {
        fn call(&mut self, _: &str, request: &Value, _: [u32; 2]) -> Result<Value> {
            self.calls.push(request.clone());
            Ok(match request["action"].as_str() {
                Some("begin") => json!({"sync":{"n":1},"wire":{"id":1,"resolve":true,"url":"https://a.test/rss"}}),
                Some("reply") if request["sync"]["n"] == 1 => {
                    json!({"sync":{"n":2},"wire":{"id":1,"method":"GET","url":"https://a.test/rss"}})
                }
                _ => json!({"done":{"results":[{"url":"https://a.test/rss","title":"A","items":[]}]}}),
            })
        }
    }

    /// Issue 1553: the host reads when Lean next asks for due feeds, and a due fetch runs with
    /// no input to the view.
    #[test]
    fn the_next_due_time_follows_lean_and_a_due_fetch_starts() -> Result<()> {
        let mut host = FeedHost::default();
        assert_eq!(host.next_due_ms(), Some(0), "at start: due now");
        let runner: FeedRunner = std::sync::Arc::new(|_feeds: Vec<String>| Ok(json!({"results":[]})));
        let tick = host.tick(1_000, Some(&runner), |_| Ok(json!({"feeds":[],"waitMs":5_000})))?;
        assert_eq!(tick, Tick::Idle);
        assert_eq!(host.next_due_ms(), Some(6_000), "Lean's waitMs");
        let tick = host.tick(6_000, Some(&runner), |_| Ok(json!({"feeds":["https://a.test/rss"]})))?;
        assert_eq!(tick, Tick::Started);
        assert!(host.busy());
        assert_eq!(host.next_due_ms(), None, "a fetch runs");
        let mut settled = Tick::Idle;
        for _ in 0..1000 {
            settled = host.tick(6_100, Some(&runner), |_| Ok(json!({})))?;
            if settled != Tick::Idle { break; }
            std::thread::sleep(std::time::Duration::from_millis(1));
        }
        assert_eq!(settled, Tick::Settled);
        assert_eq!(host.next_due_ms(), Some(0), "after a fetch: ask Lean again at once");
        Ok(())
    }

    #[test]
    fn a_fetch_carries_each_wire_and_gives_the_body_back() -> Result<()> {
        let mut engine = Script { calls: Vec::new() };
        let mut carry = |wire: &Value| -> Result<(Value, Vec<u8>)> {
            Ok(if wire["resolve"] == true {
                (json!({"id":1,"addresses":["93.184.215.14"]}), Vec::new())
            } else {
                (json!({"id":1,"status":200,"headers":[]}), b"<rss/>".to_vec())
            })
        };
        let done = run_sync(&mut engine, &mut carry, &["https://a.test/rss".to_owned()], false)?;
        assert_eq!(done["results"][0]["title"], "A");
        assert_eq!(engine.calls[0]["feeds"], json!(["https://a.test/rss"]));
        assert!(engine.calls.iter().all(|c| c["tor"] == false), "direct mode on every step");
        assert!(engine.calls[1]["reply"]["bodyBase64"].is_null(), "a lookup has no body");
        assert_eq!(engine.calls[2]["reply"]["bodyBase64"], "PHJzcy8+");
        Ok(())
    }

    /// Lean in Tor mode answers `done` at `begin` (`WebFeeds.syncOp_tor_no_wire`).
    struct TorScript {
        calls: Vec<Value>,
    }

    impl EngineQuery for TorScript {
        fn call(&mut self, _: &str, request: &Value, _: [u32; 2]) -> Result<Value> {
            self.calls.push(request.clone());
            Ok(json!({"done":{"results":[{"url":"https://a.test/rss","error":"not fetched while Tor is on"}]}}))
        }
    }

    #[test]
    fn tor_mode_is_sent_to_lean_and_nothing_is_carried() -> Result<()> {
        let mut engine = TorScript { calls: Vec::new() };
        let mut carried = 0;
        let mut carry = |_: &Value| -> Result<(Value, Vec<u8>)> {
            carried += 1;
            Err("no wire may be carried in Tor mode".into())
        };
        let done = run_sync(&mut engine, &mut carry, &["https://a.test/rss".to_owned()], true)?;
        assert_eq!(carried, 0);
        assert_eq!(engine.calls.len(), 1);
        assert_eq!(engine.calls[0]["tor"], true);
        assert_eq!(done["results"][0]["error"], "not fetched while Tor is on");
        Ok(())
    }

    #[test]
    fn a_tick_asks_the_profile_runs_the_fetch_and_settles_it() -> Result<()> {
        let mut host = FeedHost::default();
        let mut asked = Vec::new();
        let runner: FeedRunner = Arc::new(|feeds| Ok(json!({"results":[{"url":feeds[0],"error":"HTTP 404"}]})));
        let mut transact = |request: Value| -> Result<Value> {
            asked.push(request.clone());
            Ok(if request["action"] == "feedsDue" { json!({"feeds":["https://a.test/rss"],"waitMs":0}) } else { json!({}) })
        };
        assert_eq!(host.tick(1, None, &mut transact)?, Tick::Idle, "no runner: nothing starts");
        assert_eq!(host.tick(2, Some(&runner), &mut transact)?, Tick::Started);
        let deadline = Instant::now() + std::time::Duration::from_secs(5);
        while host.tick(3, Some(&runner), &mut transact)? != Tick::Settled {
            assert!(Instant::now() < deadline, "the fetch did not settle");
            std::thread::sleep(std::time::Duration::from_millis(1));
        }
        let settle = asked.iter().find(|r| r["action"] == "feedsSettle").ok_or("no settle")?;
        assert_eq!(settle["result"]["results"][0]["error"], "HTTP 404");
        Ok(())
    }

    #[test]
    fn nothing_due_waits_for_the_time_that_the_profile_gives() -> Result<()> {
        let mut host = FeedHost::default();
        let runner: FeedRunner = Arc::new(|_| Ok(json!({"results":[]})));
        let mut calls = 0;
        let mut transact = |_: Value| -> Result<Value> {
            calls += 1;
            Ok(json!({"feeds":[],"waitMs":5000}))
        };
        assert_eq!(host.tick(1000, Some(&runner), &mut transact)?, Tick::Idle);
        assert_eq!(host.tick(2000, Some(&runner), &mut transact)?, Tick::Idle);
        assert_eq!(calls, 1, "the profile is not asked again before its time");
        Ok(())
    }
}
