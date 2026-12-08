//! The runner of the pod sync on iOS and Android (issue
//! https://github.com/danbri/factoidal-core/issues/1500), that `BrowserView::pod_tick` gives to
//! `native-core` `pod::PodHost::tick`.
//!
//! Lean decides each request of a sync (`WebPod.lean`; the loop is `native-core` `pod::run_sync`).
//! The bytes go through the carrier that the desktop browser also uses
//! (`native-desktop/src/pod_carrier.rs`, included here as `socket_http1.rs` is): the socket worker,
//! the HTTP/1.1 and HTTP/2 codec and the TLS stream of page loads, with the trust anchors of
//! Settings (`tls_roots.rs`). The sync runs on its own thread, with a new engine session that only
//! this thread uses.

use serde_json::Value;

use crate::Result;
use crate::engine::LIBRARY;
use crate::http1::Http1;

/// Runs one sync: the runner that the view host gives `BrowserView::set_pod_runner`.
pub(crate) fn run(copy: String, job: String, token: String) -> std::result::Result<Value, String> {
    let outcome = (|| -> Result<Value> {
        let mut session = crate::SESSION_API.session()?;
        let codec = Http1::load(&LIBRARY)?;
        crate::pod_carrier::carry(&mut session, &codec, crate::pod_carrier::worker()?, &copy, &job, &token)
    })();
    outcome.map_err(|error| error.to_string())
}

/// Runs one fetch of the feeds of the new tab page (`native-core` `feeds`): the runner that the
/// view host gives `BrowserView::set_feed_runner`. The same carrier as the pod sync.
pub(crate) fn run_feeds(feeds: Vec<String>) -> std::result::Result<Value, String> {
    let outcome = (|| -> Result<Value> {
        let mut session = crate::SESSION_API.session()?;
        let codec = Http1::load(&LIBRARY)?;
        crate::pod_carrier::carry_feeds(&mut session, &codec, crate::pod_carrier::worker()?, &feeds)
    })();
    outcome.map_err(|error| error.to_string())
}
