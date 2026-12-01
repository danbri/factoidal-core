# BubbleWrap dedicated worker entry scripts

Checklist #32 of Core issue #1233. BubbleWrap enables the Lean worker entry
transport for remote documents. Lean gives each entry a page-wide transfer ID
and uses the DNS, HTTP and cancellation effects already carried by BubbleWrap.
Each document session owns its own worker loader and script results. When the
last worker waiting for a script terminates, Lean withdraws the corresponding
transfer and ignores late results. Existing embedders can still use `fetches`
and `fetched`.

Lean checks the owner origin and its `worker-src` policy before emitting an
effect. It admits a successful response with a JavaScript MIME type, decodes
the bytes as UTF-8 and installs the worker response's CSP and referrer policy.
Local-scheme workers inherit the document's CSP. Same-origin redirects use
Fetch's existing hop limit and DNS pins. Lean applies the owner's `worker-src`
again with redirect matching and gives the worker the final approved URL for
`location`, module specifiers and relative requests. The constructor URL stays
as the key for pending and cached entry scripts.
[HTML worker script fetching](https://html.spec.whatwg.org/multipage/workers.html#fetch-a-classic-worker-script),
[CSP redirect matching](https://w3c.github.io/webappsec-csp/#match-url-to-source-expression).

The native worker realm starts with an empty import table. Neither classic
`importScripts` nor the module graph can read a sibling's cached entry. Native
worker dependencies are refused until the scheduler can bind a distinct
request and cache to each worker's response policy. Frame resource delivery is
still pending.

Lean proves rejection at the network planner for a cross-origin entry and
removal of a transfer when its script is no longer requested. Guards cover
DNS-to-HTTP sequencing, CSP, termination and late answers, redirects, MIME and
the entry response policy. The worker suite runs a JS round trip through a
redirected entry and runtime Fetch, exercising the final path for both
`location` and a relative URL. It also verifies termination before host effects
and a two-worker refusal where one worker's entry is already cached.

Run `labs/demos/foafnaut/native-desktop/check-script-network.py HOST ENGINE
--worker-scripts` against a matched new package. Its loopback receipt expects the
entry script, message and Fetch response, and verifies the absence of requests
for cancelled entries, blocked redirects and CSP-denied work. The published
0.39.0 engine supports the existing network regression tests. It predates this
worker opt-in, so the new package replay and paired no-worker timing are still
pending. The no-worker path adds two array-emptiness checks per opted-in turn.
