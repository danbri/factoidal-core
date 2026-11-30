# Deno-free desktop navigation

The Apple Silicon and Linux prototype remains an optional build alongside
Deno. The next cutover milestone is a packaged app that opens HTTPS, visibly
renders an external stylesheet and image, follows a link and restores the
first page with Back. Keep the Deno build option through the migration.

The Rust host now starts Lean's existing `navigation` operation and gets a
resolve-only or HTTP wire back. It returns all addresses supplied by the
resolver. Lean chooses the allowed address and decides whether to follow
each redirect. Libcurl pins the connection to that address, keeps TLS
hostname verification on the URL authority, and returns the response
without following redirects. Direct transfers currently support GET.

On Apple Silicon, the verified engine at `5364aadfd4ef` followed an HTTPS
redirect to `https://httpbin.org/html`. The engine returned a scene with
121,948 floats. The native transport tests pinned a synthetic hostname
to a loopback listener and returned its 302 intact, and refused wires
without the matching endpoint. These were runtime checks. No Lean proof
changed. The local-file and embedded-fixture paths do no network work.

The first checkpoint loads the initial document. Fetching resources
listed by the engine, linking and Back, moving loads off the window
thread and verifying the packaged flow on Linux are pending.

## Linked stylesheet and script loading

The Rust host sends Lean's `subresource` wires for the linked sheets and
classic scripts that `inspect` lists. It gives Lean the final response
headers before handing the allowed bytes to the document. The rendered
layout and script layout calls both receive the sheets. During normal
web browsing, the engine uses its existing liberal rendering mode.
Lean also decides whether the main response is a page or a download.

The native host loaded `https://example.com/` with its external script.
It loaded `https://www.iana.org/help/example-domains` with one external
stylesheet and three classic scripts, then compiled the scene. A
controlled visible stylesheet/image/link/Back test is still pending.

## Rust compiler compatibility

wgpu 29.0.4 replaces the affected Metal dependency `block 0.1.6` with
`objc2-metal` and `block2`. The recovered Metal window waits and retries
when an occluded surface or a timeout interrupts acquisition. The
prebuilt Mac and Linux packages passed their focused CI checks.
[Apple Silicon](https://github.com/danbri/factoidal-builds/actions/runs/46312120876)
[Linux X11](https://github.com/danbri/factoidal-builds/actions/runs/46312120793)

The same engine, animated fixture and 960 × 480 backing viewport were
used for five interleaved warm launches per build on the Mac. A
separate build from the networking checkpoint provided the wgpu 28
baseline. There are too few launches for p99.

| Metric | wgpu 28 p50 | wgpu 29 p50 | wgpu 28 p95 / max | wgpu 29 p95 / max |
| --- | ---: | ---: | ---: | ---: |
| Spawn to first present report | 316.2 ms | 387.5 ms | 320.2 ms | 392.0 ms |
| First-frame host work | 15.8 ms | 9.7 ms | 16.0 ms | 9.9 ms |
| Peak resident memory | 170.8 MiB | 179.5 MiB | 170.9 MiB | 179.8 MiB |

## External images

The document loader fetches engine-listed images via `subresource`.
It registers the approved bytes once in the same engine session that
lays out the page. Frame requests refer to each stored image by key
and SHA-256. Missing or refused images use the engine's existing fallback.

On Apple Silicon, the IANA example-domains page supplied one linked
stylesheet, one image and three external scripts. The native host
compiled that page and successfully presented a 960 × 480 Metal frame
in 1,296 ms from process launch, including HTTPS and engine startup.
The embedded scripted fixture and the transport regressions still passed.
Pixel-level checking of the individual stylesheet and image remains part
of the packaged navigation acceptance test.

## Following links and going Back

The host captures the link regions of its last presented frame. It asks
the existing Lean hit, pointer, link-routing and history operations about
the input. A successful navigation opens and prepares the new document
in a fresh engine session before replacing the current page. The previous
page stays visible if the request fails. Mac Back uses AppKit's menu
command, and Linux uses SDL key input translated through Lean's key table.

The Mac window presented `https://httpbin.org/links/2/0`, followed a
real click to `/links/2/1` and presented the first page again after
Command–[. The scripted fixture and engine proofs were unchanged.
The Linux packaged window check drives the same URLs using X11 click
and Alt–Left. The combined controlled test that also samples pixels
for the stylesheet and image remains open.

The packaged Ubuntu CI check passed its resource and input checks.
The Apple Silicon Finder package passed CI, SHA-256 verification and
strict code-signature verification.
[Linux x86-64 archive](https://github.com/danbri/factoidal-builds/actions/runs/46314677649/artifacts/15332065160)
[Apple Silicon archive](https://github.com/danbri/factoidal-builds/actions/runs/46314677457/artifacts/15331557148)

## Network waits after a link or Back

A navigation triggered in the window now polls one prepared load
while the current display and its timers remain live. Only a
Lean-issued DNS or HTTP wire goes to the worker. Lean continues to
choose redirects and endpoints. One load runs at a time. Initial
`--url` loading still happens before the window opens.

The transport regression held the response pending until the test
released it, then returned the redirect to the caller. The Mac
window again presented both HTTPS pages and returned to the first
on Command–[.

## Transport review

An independent Claude Code review of `41c9c54b0` found that a stalled
resolver could hold a browser load open. The host now bounds each
answer wait, including DNS, to the request deadline. One live worker
and one queue slot bound outstanding resolver work. Libcurl no longer
adds implicit Accept or compression preferences. The host sends
stylesheet failures to Lean's existing resource diagnostics, and
unavailable images use the existing layout fallback.

Three transport tests passed on Apple Silicon. They cover expired DNS,
endpoint refusal and a pinned redirect with explicit headers. The
native host still loaded the stylesheet and image from IANA and
followed the HTTPBin redirect to its HTML page.
