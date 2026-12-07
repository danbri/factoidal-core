//! The transport-independent part of script network requests (`fetch`, XMLHttpRequest,
//! WebSocket opens): the engine's `netRequests` and `netCancels` of a script turn, the
//! desktop limits, the failure replies, and the synchronous continuation loop (`netSync`).
//! Lean decides each request, CORS, credentials, redirects and cookies (Fetch); a host only
//! carries a wire (a DNS lookup or one HTTP exchange) to its byte transport and gives the
//! reply back in a `net` turn. The desktop (`native-desktop/src/script_network.rs`) and the
//! iOS host (`tools/ios/view-host/src/script_network.rs`) share this module
//! (https://github.com/danbri/factoidal-core/issues/1473).

use std::collections::VecDeque;
use std::time::{Duration, Instant};

use serde_json::{Value, json};

use crate::Result;
use crate::runtime::validate_complete_turn;

/// The deadline of one wire from the turn that asked for it.
pub const TIMEOUT: Duration = Duration::from_secs(10);
/// Requests that wait for the transport; the excess gets a transport failure at once.
pub const MAX_PENDING: usize = 64;
/// The bytes of the waiting wires (method, URL, address, partition, body, headers).
pub const MAX_QUEUED_BYTES: usize = 32 * 1024 * 1024;
/// Synchronous effects (`netSync`, synchronous XMLHttpRequest) in one turn.
pub const MAX_SYNC_EFFECTS: usize = 64;

/// The transport failure reply of a wire: no addresses for a DNS lookup, status 0 for an
/// exchange. Lean turns it into a network error of Fetch.
pub fn failure(wire: &Value) -> Value {
    if wire["resolve"] == true {
        json!({"id":wire["id"],"addresses":[]})
    } else {
        json!({"id":wire["id"],"status":0})
    }
}

/// The bytes that a waiting wire holds.
pub fn wire_bytes(wire: &Value) -> usize {
    let text_bytes = |value: &Value| value.as_str().map_or(0, str::len);
    let fields = ["method", "url", "address", "partition", "bodyBase64"]
        .into_iter()
        .map(|field| text_bytes(&wire[field]))
        .sum::<usize>();
    let headers = wire["headers"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(Value::as_array)
        .flatten()
        .map(text_bytes)
        .sum::<usize>();
    fields.saturating_add(headers)
}

/// A wire that waits for the transport.
pub struct Queued {
    pub id: u64,
    pub wire: Value,
    pub deadline: Instant,
    pub bytes: usize,
}

/// The waiting wires and the replies not yet given to the engine, of one script session.
#[derive(Default)]
pub struct Requests {
    pub queue: VecDeque<Queued>,
    pub replies: Vec<Value>,
}

impl Requests {
    /// True when a wire waits or a reply is not yet given to the engine.
    pub fn pending(&self) -> bool {
        !self.queue.is_empty() || !self.replies.is_empty()
    }

    /// Takes the `netCancels` and `netRequests` of a turn. A cancelled wire leaves the queue
    /// and its reply is discarded; a request over the limits gets a failure reply. Answers the
    /// cancelled ids, so that the host can drop its transfer in progress.
    pub fn observe(&mut self, turn: &Value) -> Vec<u64> {
        let cancelled: Vec<u64> = turn["netCancels"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(Value::as_u64)
            .collect();
        if !cancelled.is_empty() {
            self.queue.retain(|work| !cancelled.contains(&work.id));
            self.replies
                .retain(|reply| !reply["id"].as_u64().is_some_and(|id| cancelled.contains(&id)));
        }
        if let Some(requests) = turn["netRequests"].as_array() {
            let mut queued_bytes: usize = self.queue.iter().map(|item| item.bytes).sum();
            for wire in requests {
                let Some(id) = wire["id"].as_u64() else {
                    continue;
                };
                if cancelled.contains(&id) {
                    continue;
                }
                let bytes = wire_bytes(wire);
                if self.queue.len() >= MAX_PENDING
                    || queued_bytes.saturating_add(bytes) > MAX_QUEUED_BYTES
                {
                    self.replies.push(failure(wire));
                } else {
                    queued_bytes += bytes;
                    self.queue.push_back(Queued {
                        id,
                        wire: wire.clone(),
                        deadline: Instant::now() + TIMEOUT,
                        bytes,
                    });
                }
            }
        }
        cancelled
    }

    /// Gives a failure reply to each waiting wire whose deadline has passed.
    pub fn expire(&mut self, now: Instant) {
        while self.queue.front().is_some_and(|item| item.deadline <= now) {
            if let Some(item) = self.queue.pop_front() {
                self.replies.push(failure(&item.wire));
            }
        }
    }

    /// Forgets every wire and reply (the document was replaced).
    pub fn clear(&mut self) {
        self.queue.clear();
        self.replies.clear();
    }
}

/// The reply of a completed exchange, in the form of the desktop's `network::script_wire`:
/// the response head and, for an HTTP reply (with `status`), the body in `bodyBase64`.
pub fn exchange_reply(mut head: Value, body: &[u8]) -> Value {
    use base64::{Engine as _, engine::general_purpose::STANDARD};
    if head.get("status").is_some() {
        head["bodyBase64"] = json!(STANDARD.encode(body));
    }
    head
}

/// The `net` turn request that gives the transport replies to the engine.
pub fn net_turn(session: &Value, replies: Vec<Value>, elapsed_ms: u64) -> Value {
    json!({"op":"scriptSession","action":"net","session":session,"results":replies,
        "elapsedMs":elapsed_ms})
}

/// Lean rolls back a turn that waits for a synchronous effect and resumes it with each reply
/// (`syncAnswer`). Only a completed turn updates the displayed session.
pub fn finish_script_turn(
    mut turn: Value,
    mut continue_turn: impl FnMut(Value) -> Result<Value>,
    mut answer: impl FnMut(&Value) -> Value,
) -> Result<Value> {
    let mut suspended_session = None;
    for effects in 0..=MAX_SYNC_EFFECTS {
        let session = turn["session"].as_u64();
        if suspended_session.is_some() && suspended_session != session {
            return Err("script turn changed session during a continuation".into());
        }
        let Some(request) = turn.get("netSync") else {
            validate_complete_turn(&turn)?;
            return Ok(turn);
        };
        let Some(session) = session else {
            return Err("malformed engine script continuation".into());
        };
        let Some(id) = request["id"].as_u64() else {
            return Err("malformed engine script continuation".into());
        };
        let resolve = request["resolve"] == true;
        if !turn.as_object().is_some_and(|fields| {
            fields
                .keys()
                .all(|key| matches!(key.as_str(), "session" | "netSync" | "nextSession"))
        }) || turn.get("nextSession").is_some_and(|value| !value.is_u64())
            || request
                .get("resolve")
                .is_some_and(|value| !value.is_boolean())
            || !request["method"]
                .as_str()
                .is_some_and(|method| method.is_empty() == resolve)
            || !request["url"].as_str().is_some_and(|url| !url.is_empty())
            || !request["headers"].as_array().is_some_and(|headers| {
                headers.iter().all(|field| {
                    field
                        .as_array()
                        .is_some_and(|pair| pair.len() == 2 && pair.iter().all(Value::is_string))
                })
            })
        {
            return Err("malformed engine script continuation".into());
        }
        if effects == MAX_SYNC_EFFECTS {
            break;
        }
        suspended_session = Some(session);
        let response = answer(request);
        if response["id"].as_u64() != Some(id) {
            return Err("script continuation received a different effect ID".into());
        }
        turn = continue_turn(json!({
            "op":"scriptSession","action":"syncAnswer","session":session,
            "answer":response
        }))?;
    }
    Err("engine script turn exceeded the continuation limit".into())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_cancel_discards_queued_and_deferred_replies_and_names_the_ids() {
        let mut requests = Requests::default();
        requests.observe(&json!({"netRequests":[{"id":2},{"id":4}]}));
        requests.replies.push(json!({"id":3,"status":200}));
        let cancelled = requests.observe(&json!({"netCancels":[1,2,3],"netRequests":[{"id":3}]}));
        assert_eq!(cancelled, [1, 2, 3]);
        assert!(requests.replies.is_empty());
        assert_eq!(requests.queue.iter().map(|item| item.id).collect::<Vec<_>>(), [4]);
    }

    #[test]
    fn queued_byte_limit_refuses_before_retaining_an_effect() {
        let mut requests = Requests::default();
        requests.queue.push_back(Queued {
            id: 20,
            wire: Value::Null,
            deadline: Instant::now() + TIMEOUT,
            bytes: MAX_QUEUED_BYTES - 2,
        });
        requests.observe(&json!({"netRequests":[{"id":21,"bodyBase64":"QQ=="}]}));
        assert_eq!(requests.queue.len(), 1);
        assert_eq!(requests.replies, [json!({"id":21,"status":0})]);
    }

    #[test]
    fn saturation_returns_transport_failure_for_the_excess_wire() {
        let mut requests = Requests::default();
        let wires: Vec<_> = (0..=MAX_PENDING).map(|id| json!({"id":id})).collect();
        requests.observe(&json!({"netRequests":wires}));
        assert_eq!(requests.queue.len(), MAX_PENDING);
        assert_eq!(requests.replies, [json!({"id":MAX_PENDING,"status":0})]);
    }

    #[test]
    fn an_exchange_reply_carries_the_body_and_a_lookup_does_not() {
        assert_eq!(
            exchange_reply(json!({"id":1,"status":200}), b"hi"),
            json!({"id":1,"status":200,"bodyBase64":"aGk="})
        );
        assert_eq!(
            exchange_reply(json!({"id":2,"addresses":["192.0.2.1"]}), b""),
            json!({"id":2,"addresses":["192.0.2.1"]})
        );
    }

    #[test]
    fn an_expired_wire_gets_the_failure_of_its_kind() {
        let mut requests = Requests::default();
        requests.observe(&json!({"netRequests":[{"id":1,"resolve":true},{"id":2,"method":"GET"}]}));
        requests.expire(Instant::now() + TIMEOUT + Duration::from_millis(1));
        assert!(requests.queue.is_empty());
        assert_eq!(
            requests.replies,
            [json!({"id":1,"addresses":[]}), json!({"id":2,"status":0})]
        );
    }
}
