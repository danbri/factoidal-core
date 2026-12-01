//! Feed Lean's document-session effects to the native byte transport. One
//! asynchronous socket can be active across the tabs, with independent
//! cancellation and replies held in each document's session.
use std::collections::VecDeque;
use std::future::Future;
use std::pin::Pin;
use std::sync::atomic::{AtomicBool, Ordering};
use std::task::{Context, Poll, Waker};
use std::time::{Duration, Instant};

use serde_json::{Value, json};

use crate::{engine::Session, http1::Http1, network};

pub(crate) const TIMEOUT: Duration = Duration::from_secs(10);
const MAX_PENDING: usize = 64;
const MAX_QUEUED_BYTES: usize = 32 * 1024 * 1024;
static BUSY: AtomicBool = AtomicBool::new(false);

struct Lease;

impl Lease {
    fn take() -> Option<Self> {
        BUSY.compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed)
            .ok()
            .map(|_| Self)
    }
}

impl Drop for Lease {
    fn drop(&mut self) {
        BUSY.store(false, Ordering::Release);
    }
}

pub(crate) fn failure(wire: &Value) -> Value {
    if wire["resolve"] == true {
        json!({"id":wire["id"],"addresses":[]})
    } else {
        json!({"id":wire["id"],"status":0})
    }
}

async fn answer(
    codec: Option<&Http1<'_>>,
    wire: &Value,
    deadline: Instant,
    background: bool,
) -> Value {
    if let Some(codec) = codec
        && deadline > Instant::now()
        && let Ok(reply) = network::script_wire(codec, wire, deadline, background).await
    {
        return reply;
    }
    failure(wire)
}

pub(crate) fn sync_answer(codec: Option<&Http1<'_>>, wire: &Value, deadline: Instant) -> Value {
    pollster::block_on(answer(codec, wire, deadline, false))
}

fn wire_bytes(wire: &Value) -> usize {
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

struct Queued {
    id: u64,
    wire: Value,
    deadline: Instant,
    bytes: usize,
}

struct Transfer<'engine> {
    id: u64,
    future: Pin<Box<dyn Future<Output = Value> + 'engine>>,
}

#[derive(Default)]
pub(crate) struct Pending<'engine> {
    queue: VecDeque<Queued>,
    active: Option<Transfer<'engine>>,
    replies: Vec<Value>,
}

impl<'engine> Pending<'engine> {
    pub(crate) fn in_flight(&self) -> bool {
        self.active.is_some()
    }

    pub(crate) fn pending(&self) -> bool {
        self.active.is_some() || !self.queue.is_empty() || !self.replies.is_empty()
    }

    pub(crate) fn observe(&mut self, turn: &Value) {
        if let Some(cancelled) = turn["netCancels"].as_array() {
            let cancelled = |id: u64| cancelled.iter().any(|value| value.as_u64() == Some(id));
            if self.active.as_ref().is_some_and(|work| cancelled(work.id)) {
                // Drops the DNS lease or shuts down the connected socket.
                self.active = None;
            }
            self.queue.retain(|work| !cancelled(work.id));
            self.replies
                .retain(|reply| !reply["id"].as_u64().is_some_and(cancelled));
        }
        if let Some(requests) = turn["netRequests"].as_array() {
            let mut queued_bytes: usize = self.queue.iter().map(|item| item.bytes).sum();
            for wire in requests {
                let Some(id) = wire["id"].as_u64() else {
                    continue;
                };
                if turn["netCancels"].as_array().is_some_and(|cancelled| {
                    cancelled.iter().any(|value| value.as_u64() == Some(id))
                }) {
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
    }

    pub(crate) fn progress(&mut self) {
        if let Some(transfer) = self.active.as_mut()
            && let Poll::Ready(reply) = transfer
                .future
                .as_mut()
                .poll(&mut Context::from_waker(Waker::noop()))
        {
            self.active = None;
            self.replies.push(reply);
        }
    }

    pub(crate) fn next(&mut self, page: &Session<'engine>) -> Vec<Value> {
        self.progress();
        while self
            .queue
            .front()
            .is_some_and(|item| item.deadline <= Instant::now())
        {
            if let Some(item) = self.queue.pop_front() {
                self.replies.push(failure(&item.wire));
            }
        }
        if self.replies.is_empty()
            && self.active.is_none()
            && !self.queue.is_empty()
            && let Some(lease) = Lease::take()
            && let Some(item) = self.queue.pop_front()
        {
            let codec = page.http1().ok();
            self.active = Some(Transfer {
                id: item.id,
                future: Box::pin(async move {
                    let _lease = lease;
                    answer(codec.as_ref(), &item.wire, item.deadline, true).await
                }),
            });
            self.progress();
        }
        std::mem::take(&mut self.replies)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::Cell;
    use std::rc::Rc;

    #[test]
    fn an_engine_cancel_discards_active_queued_and_deferred_replies() {
        struct DropNotice(Rc<Cell<bool>>);

        impl Drop for DropNotice {
            fn drop(&mut self) {
                self.0.set(true);
            }
        }

        let dropped = Rc::new(Cell::new(false));
        let notice = DropNotice(dropped.clone());
        let mut pending = Pending::default();
        pending.active = Some(Transfer {
            id: 1,
            future: Box::pin(async move {
                let _notice = notice;
                std::future::pending().await
            }),
        });
        pending.observe(&json!({"netRequests":[{"id":2},{"id":4}]}));
        pending.replies.push(json!({"id":3,"status":200}));
        pending.observe(&json!({"netCancels":[1,2,3],"netRequests":[{"id":3}]}));
        assert!(dropped.get());
        assert!(pending.replies.is_empty());
        assert_eq!(
            pending.queue.iter().map(|item| item.id).collect::<Vec<_>>(),
            [4]
        );
    }

    #[test]
    fn queued_byte_limit_refuses_before_retaining_an_effect() {
        let mut pending = Pending::default();
        pending.queue.push_back(Queued {
            id: 20,
            wire: Value::Null,
            deadline: Instant::now() + TIMEOUT,
            bytes: MAX_QUEUED_BYTES - 2,
        });
        pending.observe(&json!({"netRequests":[{"id":21,"bodyBase64":"QQ=="}]}));
        assert_eq!(pending.queue.len(), 1);
        assert_eq!(pending.replies, [json!({"id":21,"status":0})]);
    }

    #[test]
    fn saturation_returns_transport_failure_for_the_excess_wire() {
        let mut pending = Pending::default();
        let wires: Vec<_> = (0..=MAX_PENDING).map(|id| json!({"id":id})).collect();
        pending.observe(&json!({"netRequests":wires}));
        assert_eq!(pending.queue.len(), MAX_PENDING);
        assert_eq!(pending.replies, [json!({"id":MAX_PENDING,"status":0})]);
    }
}
