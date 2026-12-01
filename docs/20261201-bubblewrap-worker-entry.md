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
Local-scheme workers inherit the document's CSP. A sandbox that restricts
scripts or creates an opaque origin blocks worker startup. Same-origin redirects use
Fetch's existing hop limit and DNS pins. Lean applies the owner's `worker-src`
again with redirect matching and gives the worker the final approved URL for
`location`, module specifiers and relative requests. The constructor URL stays
as the key for pending and cached entry scripts.
[HTML worker script fetching](https://html.spec.whatwg.org/multipage/workers.html#fetch-a-classic-worker-script),
[CSP redirect matching](https://w3c.github.io/webappsec-csp/#match-url-to-source-expression),
[CSP sandbox initialization](https://www.w3.org/TR/CSP3/#sandbox-initialization).

The native worker realm starts with an empty import table. Classic
`importScripts` may request same-origin sources through that worker's own
`script-src-elem` policy and base URL. The native lane cancels unneeded imports
by worker ID, checks the type and isolates the results from other workers and
the document's entry cache. The retained import table is limited to 32 records
and 4 MiB of decoded script per worker. Import redirects, cross-origin classic
imports, module dependencies, worker import CSP violation events and external
frame resource delivery remain pending.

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
for cancelled entries, blocked redirects and CSP-denied work. Add
`--worker-imports` to qualify classic startup and runtime imports, the response
referrer policy and denied import redirects. The published
0.39.0 engine supports the existing network regression tests. It predates this
worker opt-in, so the new package replay and paired no-worker timing are still
pending. The no-worker path checks the empty request and transfer tables
without allocating another session or opening a socket.
