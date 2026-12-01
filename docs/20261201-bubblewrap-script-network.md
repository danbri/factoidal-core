# BubbleWrap page fetch and XHR

The released host declines every network continuation of a page script.
The older Deno desktop sends the existing Lean `netRequests` and
`netSync` effects through its pinned transport, then feeds replies back
using `net` and `syncAnswer`. BubbleWrap now drives these same effects for
remote documents using the native Lean HTTP/1.1 codec and the existing
socket and rustls adapter.

At startup the host supplies the final URL and the raw CSP,
CSP-Report-Only and Referrer-Policy response fields. Lean continues to
decide local address reachability, DNS pinning, redirects, method and
credentials policy, CORS, preflight and CSP. The host passes ordered
headers and binary bodies, runs the requested DNS, TCP or TLS effects
and returns transport failures in Lean's existing envelope. The page's
cookie state remains with its Lean script session.

Async requests share one socket lease. Each page keeps its own queue
and results. A completed response returns to its originating session.
Only the active tab starts new requests or resumes script callbacks.
An already started request can finish while a tab is hidden, and the
answer waits for that tab to be shown. Lean cancellation removes a
queued request or result and drops a pending transfer, which abandons
its resolver lease or closes its socket. Closing or replacing the tab
also drops its work. A resolver already blocking in the OS may finish
internally after cancellation.

The host bounds queued effects per document to 64 entries and 32 MiB of
string payload. The native HTTP limit is 16 MiB of response body. Each
effect expires after ten seconds, including queue time. Synchronous
continuations share a ten-second per-turn socket deadline and a 64-step
bound. The caller waits while Lean has a synchronous effect pending,
including module startup. Async requests use a separate worker from
that caller wait and from document transfers. Ordinary requests that
yield no page network effect start no script socket worker.

The headless normal entry point now collects pending async responses
within a ten-second and 256-turn budget so the local fixture can
exercise the same start, cancellation and reply path. Tests with the
unmodified, published Apple Silicon 0.39.0 renderer covered synchronous
XHR, same-origin POST and echo, redirect plus binary fetch, a refused
CORS response, an allowed cross-origin OPTIONS preflight followed by
POST, and loading a classic page's external module entry point. The
server transcript had no request for a cancelled XHR or a fetch denied
by the document's repeated CSP headers. The capture records methods
and fixture paths only. All 52 ordinary and installed-renderer tests and
Clippy passed. The fixture used the new Rust host and the
SHA-verified release renderer from `79361b6b828c8c90ee7235ab7949bf66a88810de`.
The Lean source and ABI are unchanged. No new theorem or Lean build is
part of this change.

WebSocket upgrades and streams remain a separate transport task, as do
the separate worker and frame loading effects. Local-file and built-in
documents keep their existing network capability. A visible signed
package replay, in-flight cancellation on the window path, and UI
responsiveness across long synchronous continuations remain to be
measured. The existing socket tests cover closing a pending transfer.
The limits above are stricter than Deno's and may refuse a larger
transfer.

[Desktop migration checklist](https://github.com/danbri/factoidal-core/blob/19c333e65/docs/20261130-bubblewrap-desktop-ts-checklist.md#post-release-audit-of-0390) ·
[Foafnaut 0.39.0 Apple Silicon package](https://github.com/danbri/factoidal-builds/releases/tag/build-79361b6b828c-foafnaut-native-darwin-arm64)
