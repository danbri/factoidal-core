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
Local-scheme workers inherit the document's CSP. The first increment declines
redirects until workers can retain the response URL as their script base.
Imported worker scripts need separate fetch policies for classic
`importScripts` and the module graph. Frame resource delivery is still pending.

Lean proves rejection at the network planner for a cross-origin entry and
removal of a transfer when its script is no longer requested. Guards cover
DNS-to-HTTP sequencing, CSP, termination and late answers, redirects, MIME and
the entry response policy. The worker suite also runs a real JS round trip
through the entry and runtime network effects, including an immediately
terminated worker and worker/document realm separation.

Run `labs/demos/foafnaut/native-desktop/check-script-network.py HOST ENGINE
--worker-scripts` against a matched new package. Its loopback receipt expects the
entry script, message and Fetch response, and verifies the absence of requests
for cancelled entries, blocked redirects and CSP-denied work. The published
0.39.0 engine supports the existing network regression tests. It predates this
worker opt-in, so the new package replay and paired no-worker timing are still
pending. The no-worker path adds two array-emptiness checks per opted-in turn.
