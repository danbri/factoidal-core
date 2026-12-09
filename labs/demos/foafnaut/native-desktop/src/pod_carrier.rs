//! The byte carrier of the pod sync of bookmarks and history
//! (https://github.com/danbri/factoidal-core/issues/1500), for the desktop browser and for the iOS
//! and Android view host, which includes this file as it includes `socket_http1.rs`.
//!
//! Lean decides each request of a sync (`WebPod.lean`; the loop is `native-core` `pod::run_sync`).
//! This file moves the bytes of each wire through the socket worker, the HTTP/1.1 and HTTP/2 codec
//! and the TLS stream of page loads, with an engine session that only the sync's thread uses. The
//! host follows no redirect: a 3xx is an answer that goes to Lean. The log line of a wire is
//! `native-core` `pod::log_wire`: never a header, a body or the token.

use std::future::Future;
use std::pin::pin;
use std::sync::{Mutex, OnceLock};
use std::task::{Context, Poll, Waker};
use std::time::{Duration, Instant};

use bubblepop_native_core::query::EngineQuery;
use serde_json::Value;

use crate::http1::Http1;
use crate::socket_http1::{self, SocketWorker};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

/// The largest answer of one request to the pod (a bookmark, a day of history, a listing).
pub(crate) const MAX_ANSWER: usize = 4 * 1024 * 1024;
/// The time of one wire.
pub(crate) const WIRE_TIMEOUT: Duration = Duration::from_secs(15);

/// The pod sync and the feed fetch share `worker()`, which takes one job at a time (one queue
/// slot, `socket_http1::queue`). A wire takes this lock for its whole exchange, so a wire of the
/// other job waits for it and is not refused (issue https://github.com/danbri/factoidal-core/issues/1553:
/// on the iPhone the pod's history write at start failed with "HTTP socket worker is busy" while
/// the feeds were fetched). A panic in an earlier wire leaves the lock usable.
static WIRE_LANE: Mutex<()> = Mutex::new(());

fn take_lane() -> std::sync::MutexGuard<'static, ()> {
    WIRE_LANE.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

/// The socket worker of pod syncs: one for the process, with the TLS stream of page loads.
pub(crate) fn worker() -> Result<&'static SocketWorker> {
    static WORKER: OnceLock<std::io::Result<SocketWorker>> = OnceLock::new();
    WORKER
        .get_or_init(|| SocketWorker::launch(crate::tls::connect_stream))
        .as_ref()
        .map_err(|error| error.to_string().into())
}

/// The Tor mode of this host, sent with each `podSync` and `feedSync` request. The Rust hosts
/// (the desktop browser, and the iOS and Android view host) have no Tor client: Settings says
/// "Tor is off in this build", and the HTTP/1 binding refuses a wire marked `tor`. A host that
/// gets a Tor client answers its Tor setting here. Lean then makes no wire for a feed or a pod
/// sync (`WebFeeds.syncOp_tor_no_wire`, `WebPod.stepOut_tor_no_wire`) until this carrier can send
/// them through Tor; else they would go direct and show the person's IP address to the feed
/// server or the pod (https://github.com/danbri/factoidal-core/issues/1524).
pub(crate) fn tor_mode() -> bool {
    false
}

/// Runs `future` to its end on this thread. The socket worker's futures (`socket_http1.rs`) take
/// no waker: they read their channel at each poll. So they are polled again after 1 ms, never
/// left to wait for a wake. `pollster::block_on` waits for a wake that never comes: the first
/// iOS and Android carrier used it, and a sync stopped at its first wire (found 2026-12-08).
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

/// Runs one sync (`job`) of the copy `copy` to its end, on this thread, with the engine session
/// `session` and the codec `codec` of the same engine. Answers Lean's result for `podSettle`.
pub(crate) fn carry(
    session: &mut impl EngineQuery,
    codec: &Http1<'_>,
    worker: &SocketWorker,
    copy: &str,
    job: &str,
    token: &str,
) -> Result<Value> {
    let mut carry = |wire: &Value| -> Result<(Value, Vec<u8>)> {
        let _lane = take_lane();
        let started = Instant::now();
        let outcome = block(socket_http1::complete_wire(
            codec,
            worker,
            wire,
            MAX_ANSWER,
            started + WIRE_TIMEOUT,
            true,
        ));
        bubblepop_native_core::pod::log_wire(wire, &outcome, started.elapsed().as_secs_f64() * 1000.0);
        outcome
    };
    bubblepop_native_core::pod::run_sync(session, &mut carry, copy, job, token, tor_mode())
}

/// Runs one fetch of the feeds of the new tab page (`native-core` `feeds::run_sync`; Lean's
/// `WebFeeds.syncOp`) on this thread, through the same socket worker, codec and TLS stream. The log
/// line of a wire is the pod sync's (`pod::log_wire`): method, URL with no query, status, size.
pub(crate) fn carry_feeds(
    session: &mut impl EngineQuery,
    codec: &Http1<'_>,
    worker: &SocketWorker,
    feeds: &[String],
) -> Result<Value> {
    let mut carry = |wire: &Value| -> Result<(Value, Vec<u8>)> {
        let _lane = take_lane();
        let started = Instant::now();
        let outcome = block(socket_http1::complete_wire(
            codec,
            worker,
            wire,
            MAX_ANSWER,
            started + WIRE_TIMEOUT,
            true,
        ));
        bubblepop_native_core::pod::log_wire(wire, &outcome, started.elapsed().as_secs_f64() * 1000.0);
        outcome
    };
    bubblepop_native_core::feeds::run_sync(session, &mut carry, feeds, tor_mode())
}

#[cfg(test)]
mod lane_tests {
    use super::*;

    /// Issue 1553: a wire of the feeds waits for a pod wire in progress (it is not refused).
    #[test]
    fn a_second_wire_waits_for_the_lane() {
        let first = take_lane();
        let (sent, got) = std::sync::mpsc::channel();
        let other = std::thread::spawn(move || {
            let _lane = take_lane();
            sent.send(Instant::now()).unwrap();
        });
        std::thread::sleep(Duration::from_millis(50));
        assert!(got.try_recv().is_err(), "the second wire waits while the first holds the lane");
        let released = Instant::now();
        drop(first);
        let entered = got.recv_timeout(Duration::from_secs(5)).expect("the second wire runs");
        assert!(entered >= released);
        other.join().unwrap();
    }
}
