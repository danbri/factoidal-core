//! The byte carrier of the pod sync on iOS and Android (issue
//! https://github.com/danbri/factoidal-core/issues/1500): the runner of `BrowserView::pod_tick`.
//!
//! Lean decides each request of a sync (`WebPod.lean`; the loop is `native-core` `pod::run_sync`).
//! This module moves the bytes of each wire through the socket worker, the HTTP/1.1 and HTTP/2
//! codec and the TLS stream of page loads (`network.rs`), with the trust anchors of Settings
//! (`tls_roots.rs`), on the thread of the sync, with a new engine session that only this thread
//! uses. The host follows no redirect: a 3xx is an answer that goes to Lean. A log line names the
//! method, the origin and path, the status, the time and the size; never a header, a body or the
//! token.

use std::sync::OnceLock;
use std::time::{Duration, Instant};

use serde_json::{Value, json};

use crate::Result;
use crate::engine::LIBRARY;
use crate::http1::Http1;
use crate::socket_http1::{self, SocketWorker};

/// The largest answer of one request to the pod (a bookmark, a day of history, a listing).
const MAX_ANSWER: usize = 4 * 1024 * 1024;
/// The time of one wire.
const WIRE_TIMEOUT: Duration = Duration::from_secs(15);

fn worker() -> Result<&'static SocketWorker> {
    static WORKER: OnceLock<std::io::Result<SocketWorker>> = OnceLock::new();
    WORKER
        .get_or_init(|| SocketWorker::launch(crate::tls::connect_stream))
        .as_ref()
        .map_err(|error| error.to_string().into())
}

/// Origin and path of a URL for the log line (no query).
fn where_of(url: &str) -> String {
    url.split(['?', '#']).next().unwrap_or("").to_owned()
}

/// Runs one sync: the runner that the view host gives `BrowserView::set_pod_runner`.
pub(crate) fn run(copy: String, job: String, token: String) -> std::result::Result<Value, String> {
    let outcome = (|| -> Result<Value> {
        let mut session = crate::SESSION_API.session()?;
        let codec = Http1::load(&LIBRARY)?;
        let mut carry = |wire: &Value| -> Result<(Value, Vec<u8>)> {
            let started = Instant::now();
            let result = pollster::block_on(socket_http1::complete_wire(
                &codec, worker()?, wire, MAX_ANSWER, started + WIRE_TIMEOUT, true));
            let ms = started.elapsed().as_secs_f64() * 1000.0;
            match &result {
                Ok((head, body)) => eprintln!("{}", json!({"bubblepopPodWire":{
                    "method":wire["method"],"url":where_of(wire["url"].as_str().unwrap_or("")),
                    "resolve":wire["resolve"],"status":head["status"],"bytes":body.len(),"ms":ms}})),
                Err(error) => eprintln!("{}", json!({"bubblepopPodWire":{
                    "method":wire["method"],"url":where_of(wire["url"].as_str().unwrap_or("")),
                    "resolve":wire["resolve"],"error":error.to_string(),"ms":ms}})),
            }
            result
        };
        bubblepop_native_core::pod::run_sync(&mut session, &mut carry, &copy, &job, &token)
    })();
    outcome.map_err(|error| error.to_string())
}
