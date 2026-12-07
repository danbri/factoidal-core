//! Feed Lean's document-session effects to the native byte transport. One
//! asynchronous socket can be active across the tabs, with independent
//! cancellation and replies held in each document's session.
use std::future::Future;
use std::pin::Pin;
use std::sync::atomic::{AtomicBool, Ordering};
use std::task::{Context, Poll, Waker};
use std::time::Instant;

use serde_json::Value;

use crate::{engine::Session, http1::Http1, network};

pub(crate) use bubblepop_native_core::script_network::{TIMEOUT, failure};
use bubblepop_native_core::script_network::Requests;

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

struct Transfer<'engine> {
    id: u64,
    future: Pin<Box<dyn Future<Output = Value> + 'engine>>,
}

#[derive(Default)]
pub(crate) struct Pending<'engine> {
    requests: Requests,
    active: Option<Transfer<'engine>>,
}

impl<'engine> Pending<'engine> {
    pub(crate) fn in_flight(&self) -> bool {
        self.active.is_some()
    }

    pub(crate) fn pending(&self) -> bool {
        self.active.is_some() || self.requests.pending()
    }

    pub(crate) fn observe(&mut self, turn: &Value) {
        let cancelled = self.requests.observe(turn);
        if self
            .active
            .as_ref()
            .is_some_and(|work| cancelled.contains(&work.id))
        {
            // Drops the DNS lease or shuts down the connected socket.
            self.active = None;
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
            self.requests.replies.push(reply);
        }
    }

    pub(crate) fn next(&mut self, page: &Session<'engine>) -> Vec<Value> {
        self.progress();
        self.requests.expire(Instant::now());
        if self.requests.replies.is_empty()
            && self.active.is_none()
            && !self.requests.queue.is_empty()
            && let Some(lease) = Lease::take()
            && let Some(item) = self.requests.queue.pop_front()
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
        std::mem::take(&mut self.requests.replies)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;
    use std::cell::Cell;
    use std::rc::Rc;

    #[test]
    fn an_engine_cancel_drops_the_active_transfer() {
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
        pending.observe(&json!({"netCancels":[1,2]}));
        assert!(dropped.get());
        assert!(!pending.in_flight());
        assert_eq!(
            pending.requests.queue.iter().map(|item| item.id).collect::<Vec<_>>(),
            [4]
        );
    }
}
