# Native browser UX source coverage, 5 December 2026

This is a read-only source audit of the working reconciliation branch, based
on `937d36eca18ba1022722a600c583ce360bf66aa7`, against the
[48-item acceptance record](20261201-foafnaut-parity-acceptance.md) and the
retained TypeScript/Deno implementation. It does not close any acceptance
item. That record requires identified native packages, platforms and
observable replays. Tests named below are source entry points to reuse,
not new claims that they passed in this audit. Items 15, 17, 20 and 42 were
already signed off by the historical record; the 44 remaining items are
listed below.

Paths without a prefix are under `labs/demos/foafnaut/`. Desktop source
observations do not establish that the existing iPhone/iPad browser calls
the same operations. The new `native-core` and `native-renderer` provide
shared machinery; UI, network and platform wiring still need their own
receipts.

Follow-up on 5 December 2026: the branch now implements a Lean-admitted,
lazy default-input session and preserves the triggering native event.
See [the implementation and current verification record](20261205-native-default-input-session.md).
The audit below records the pre-repair source findings. The subsequent shared
controller and late-image layout repair have engine-level regression results.
The combined source also implements
[CSS-only startup after final resource loading](20261205-native-css-runtime.md)
and [binary layout sections for browser frames](20261205-native-browser-layout-sections.md).
Their first matching-engine suite passed 72 of 75 checks and exposed standalone
SVG cascade and signed-zero serialization defects. The subsequent source
repairs retain those failure receipts; the later 7e68 run passed 75/77,
followed by a corrected 2/2 URL/file SVG fixture rerun. The Settings candidate
at `7843b009…` subsequently passed all previous 77 cases, first reported 83/85,
then passed a fresh full 85/85 after correcting two new fixtures without
changing production code. The [Settings record](20261205-native-runtime-settings.md)
pins the engine, modified test file, null audio sink and exact native compiler
CI receipt. Rows 9 and 28 below now distinguish that executed evidence from
their wider acceptance obligations. The
[iOS touch cancellation repair](20261205-native-ios-touch-cancellation.md)
has a separate 20-check engine replay and an added Apple SDK compiler gate.
General scripting-disabled interaction and the installed acceptance register
remain open. These follow-ups do not rewrite the historical findings or close
any row below.

The later [shared loading and document-input extraction](20261205-native-browser-loading.md)
moves the desktop's actual request/answer/cancel path and prepared resource
fields into the portable core. The same host passes a fresh 85/85 browser
suite, including cookie, POST, streamed-download, late-image and Settings
regressions, plus 51 core tests. It strengthens session/job reply ownership
and keeps JSON/binary document inputs identical. This removes duplicated
transport that mobile adapters would otherwise need to recreate; their full
controller, I/O and installed acceptance remain open.

## Session startup is the next substantive missing behaviour

The present native loader equates needing a DOM session with having page
scripts or a form-owned input. `native-desktop/src/main.rs` sends the real
script count to `scriptPlan`, and `WebRenderScript.plan` returns `run:false`
for zero scripts. `WebDocument.inspectIn` reports `hasForm` only for an
enabled, non-hidden control with a form owner. The special `formInputPlan`
starts such scriptless forms, but a standalone `input`, `textarea` or
editing host is not covered. The event loop then skips page input whenever
`scripting` is absent. These are source-level gaps in default editing, not
only in animation speed.

The Deno reference differs in a relevant way: `native_html_document.ts`
exposes `startScripts`, and `run_html.ts` calls it lazily for page input.
Its cached `askPlan` sends `scripts:1`, so a scriptless page can obtain a
session when first used. This explains why merely reproducing the native
form hint does not recover the whole interaction contract. It is not a
reason to fabricate a script count in Rust.

CSS-only animation has the same missing session boundary. Neither
`WebDocument.inspectIn` nor `scriptSession/info` currently reports a
pre-session CSS-animation decision. `scriptSession/info` lists capabilities.
`WebDocument.compositedFrame` needs an existing `held.leanSession` and its
compositor snapshot. The render's `hasAnimations` is the presence of SMIL
paint animations or such a snapshot. Thus `nativeAnimation`, layer
`animations` and `compositorValues` cannot bootstrap a CSS-only page that
has never had a session. `compositorValues` explicitly reports
`noScriptSession` in that case.

The retained Deno loader also starts only script/handler pages at initial
load. Its scriptless lazy start can discover CSS animations after user
input; it is not evidence that CSS-only pages animated immediately at load.
The startup defect is therefore partly shared with the reference, while
the missing lazy default-input session is a direct migration omission.

The next Lean change should decide **whether a document needs a DOM/input/
animation session separately from whether page scripts may execute**.
Reuse the existing animation candidate discovery in `WebDocument.measure`
operation 28 and `Page.Host.measureNow` in
`formal/lean4/L4Factoidal/WasmVM/Hosts/Page.lean`, with the loaded stylesheet
and import request. The current native `Description` is cached before
external styles are fetched; adding an animation hint only to that first
inspection would miss linked/imported CSS. A final session plan or a
refresh after resource admission must account for those resources. A
script setting of `none` must not disable CSS or default editing, and a
session started for those purposes must not accidentally execute scripts.

Useful focused cases for that slice are standalone text input, textarea,
contenteditable, keyboard focus before a pointer, a scriptless ordinary
link, inline and linked/imported CSS animations, a static page, scripts
off, and navigation while a lazy start is pending. Preserve the raw first
event and replay it into the session selected by Lean. Then run the same
visible editing and animation pages on macOS, iPhone and iPad.

## Coverage of the open acceptance items

| Item | Current source coverage | Remaining implementation or evidence obligation |
| ---: | --- | --- |
| 1 | `navigation::Browser`, `trackpad.rs`, native scroll requests and the large retained-link-frame test cover signed motion, bounds and hit tokens. | Physical momentum/bounds/click replay remains. The newer Lean `FrameCost.ScrollPlan` has tooling callers, but no production desktop planner call was found; retained-band scheduling still needs integration. |
| 2 | `shellPendingNavigation`, `Browser::begin_navigation`/`finish_navigation`, address editing and the pending-history test are present. | Replay delayed redirects, replacement typing, failure and Stop in the actual field, including focus restoration. |
| 3 | The loop owns a `PendingPage` per tab and renders loading/Stop while navigation is polled. | Show the cue before the first response and prove by observed replay that Stop and stale completions preserve the intended tab. |
| 4 | `Viewport`, backing-scale application and AppKit window sizing exist; the CSS-pixel/backing-scale test is present. | Observe real display bounds, initial controls and resize hit positions at 1×/2×. |
| 5 | `Tab`, `apply_tab_intent`, Lean tab effects and independent history/scroll tests are present. | Repeat pointer/shortcut switching, changed titles, active close and last-tab/window behaviour on the native package. |
| 6 | Lean `linkGesture`, closed-tab records and the reopen test are present. | Visible modifier/middle-click and reopen replay must check background/foreground choice and restored state. |
| 7 | `WindowFind` calls `findWindow` and `findInPage`; the wrap/reveal test is present. | Visible Escape, offscreen reveal and tab-switch ownership remain. Current synchronous calls do not establish the future asynchronous stale-result contract. |
| 8 | `load_page` routes bundled start/new-tab/Settings pages and uses Lean routes; Home tests are present. | Verify normal and typed Home cause no network request and repeat trusted/untrusted Settings actions through history. |
| 9 | Native preferences carry theme/search/encoding and restored text zoom. Lean-owned script/audio choices and warnings, portable startup plans, profile/memory adapters, pending-load invalidation, selected-engine refusal and document-owned status now pass the matching-engine Settings cases within the fresh 85/85 browser suite. | The [Settings record](20261205-native-runtime-settings.md) pins the engine and test-only fixture correction. Installed UI, full scripting-disabled interaction, guest loading, provider, exact-consent and Tor isolation remain open; engine execution does not close this acceptance row. |
| 10 | Per-tab `Console` uses `consolePage`; this branch restores diagnostic deduplication and optional-field/default-severity semantics in Lean. | Retention differs deliberately: native last 500 versus Deno first 1,000/lifetime diagnostic keys. A visible two-tab log/error/return replay remains; see the dedicated Console note. |
| 11 | `ProfileStore` locks and atomically replaces a Lean `stateProfile` snapshot; bookmark/history tests are present. | This is not the required in-process Guest LWS store. Legacy import and configured pod client remain; native `STORAGE_ROOT_FORM` is still false. |
| 12 | `DownloadWriter` stages bytes and `network.rs` consumes Lean download decisions; collision and transfer fixtures exist. | Visible delayed Stop, timeout, truncation, size/storage failures and final owning-Console results remain. Review the existing Rust collision-name and transfer limits against Lean ownership before claiming the entire migration item. |
| 13 | Address clipboard, document selection and Save Page use native effects and Lean source-save planning. | No production native PDF/print route was found in the inspected desktop files. Restore the Deno print contract and test cancellation/write errors as well as readable output. |
| 14 | `load_page` has About, source, search, Wasm and SPARQL branches; dedicated routing/source tests exist. | The graph and accessibility-inspection built-in pages were not among these routes. The accessibility platform tree is a different path. Replay all usual entries and authority restrictions. |
| 16 | Lean command/history routes and native address controls are present, with history and pending-state tests. | Visible buttons, shortcuts, fresh reload content and independent tab focus/history remain. |
| 18 | Lean navigation decisions, HTTP/1.1 transport and redirect/TLS refusal tests exist. | Complete the controlled redirect-loop/timeout/error/recovery transcript and visible final URL/history result on the target package. |
| 19 | Current source includes cookie-profile restart and interleaved-tab merge tests, plus native cookie transport. | Verify the compatible-profile/public-suffix/attribute/resource matrix and observed headers; older release notes do not substitute for this branch's receipts. |
| 21 | Bundled-font plans, external web fonts and backing-scale handling are wired. | Typography needs matched display captures. `Document.image_viewport` intentionally remains the initial viewport, as its resize test records; responsive-image reselection after resize is still a concrete gap to address. |
| 22 | Tabs hold separate engine sessions/generations, network queues and images; ownership tests exist. | Hidden tabs currently progress an in-flight network future but do not run their timer turns in this loop. Deno defaulted hidden timers to stopped but offered throttled/running modes. The full timing/worker/cancellation/ownership matrix remains. |
| 23 | This branch repairs first-presentation input and shared frame number transport. Five isolated long-HTML runs measure binary layout decoding on the matching Linux engine. | No matched-device startup/input/scroll/pacing/memory comparison is established by that host measurement. Synchronous engine calls still block the event pump; queue proofs are not latency bounds. |
| 24 | The acceptance and migration documents name prior paired WPT and real-page evidence. | Run the same revision/manifests/scorer on the exact candidate and baseline. No new WPT or live-page result is asserted here. |
| 25 | Shared browser scene rendering is being reconciled. | No consumer of page `gpu`/`gpuPage` turns or `gpuReplay` capability was found in the production desktop loop/core. Browser scene GPU rendering does not implement page WebGL replay/readback. |
| 26 | The shared native renderer executes engine browser rendering plans. | The page WebGPU adapter/device/command/reply route still needs to be connected, with per-document ownership and real render/compute readback fixtures. |
| 27 | Lean page sessions contain canvas behaviour, while the native frame path consumes its scene. | This audit found no native page-GPU effect adapter; full Canvas 2D incremental composition, readback and tab isolation still need identified end-to-end evidence. Do not infer them from scene transport equality. |
| 28 | Existing native audio fixtures cover activation/sink requests. Script/audio Settings reach the shared new-session transport, with Lean permission reduction and warnings. Default/permitted audio and old/new-session lifetime cases passed in the matching-engine 85/85 suite using an explicit null sink. | Verify audible physical output, blocked autoplay and baseline HTML media separately. Null-sink delivery establishes the tested host/session effects, not physical-device audio or installed UI acceptance. |
| 29 | Native form startup, route admission and GET/POST fixtures exist. The branch also adds Lean source-admitted lazy sessions for standalone editing and first-event replay, with matching-engine regressions. | Author-bearing scripting-disabled pages need a separate interactive policy. Repeat real receiver method/body/303/cancellation/history cases and installed editing/IME delivery. |
| 30 | `nativeKey` dispatch and key-phase/repeat/focus-release tests are now present in source; pointer turns honour Lean click defaults. | Verify actual committed composition and platform key delivery. No script `window.open`/popup-effect consumption was found in the inspected desktop loop. |
| 31 | `script_network.rs` carries async/sync Fetch/XHR wires, cancellations and replies into Lean. | Deno branches `WEBSOCKET` effects into a socket lifecycle; native currently sends every wire through HTTP completion. WebSocket lifecycle and the full origin/CORS/cancellation transcript remain. |
| 32 | Native worker scripts use Lean's network transport; progressive script-free images and CSS import loading have test entries. | No equivalent of Deno `fetchAdded` for arbitrary live DOM-created sheets/images was found in the current document path. Repeat worker types/origins and first-present-before-images on the candidate. |
| 33 | Startup/input/timer turns report page errors and record them in the tab's Console; a continuing-after-exception test exists. | Visible two-tab initial/timer/click exceptions and subsequent interaction remain. |
| 34 | SMIL clocks/clicks exist; the branch shares script presentation clocks and compositor timeline fields. CSS-only final-resource startup now passes six engine cases, including URL/local SVG at both scales and opacity layout reuse. | Hover/state changes that introduce the first animation still need a lifecycle decision. Installed intermediate/end frames, non-composited properties, backgrounding and reduced motion remain to be replayed. |
| 35 | `AccessibilityView` and `native_window.m` carry Lean trees, focus, activation and announcements to AppKit. | Actual VoiceOver interaction, live announcements and tab ownership remain. This path does not establish UIKit accessibility parity. |
| 36 | Keyboard-scroll engine calls and Lean wheel-gesture routing are wired with focused tests. | Physical horizontal gestures, momentum and incidental-drift rejection remain; no timing guarantee follows from the reducer. |
| 37 | `LocalFile` is created from the native panel and preserves the selected URL for history; exact-path and denial tests exist. | The current local reader handles the selected document and a Lean-admitted local stylesheet. Broader relative HTML assets within the directory grant still need implementation/evidence and remote denial replay. |
| 38 | `LocalFile::read` now calls `nativeEpubLimit`, `epubReader`, local stylesheet decoding and `xslt`. | These are current source routes beyond the older checklist. Run the baseline EPUB/XML fixtures, output comparison and local grant/refusal cases on the exact package. |
| 39 | `TextZoom`, `restoreTextZoom`, profile persistence and zoom-shortcut tests exist. | Visible geometry, bounds, reset and hit targets at matched backing scale remain. Full Settings parity is a separate row. |
| 40 | Per-tab title updates and deferred Lean-selected/prepared favicons are wired, with source tests. | Check visible live changes/fallback after presentation, correct-tab ownership and refused icons. |
| 41 | The default native browser path uses bundled start content; startup splash and reduced-motion receipts have test entries. | Observe ordinary CLI/app launch with no network and an empty profile on Mac, including explicit-URL behaviour. |
| 43 | Native context menu, selection, clipboard, cursor and Lean link-hit paths exist. This branch restores bounded first-frame press ordering. | Visible drag/double-click/address selection/press feedback/cursor/scroll-hit replay remains. Busy-pointer coalescing and async render/input lanes have not been recovered by the early-input change. |
| 44 | The external-program confirmation page, committed-authority checks and one-shot open tests are present. | Repeat visible acceptance/cancel and unsupported-scheme zero-effect cases using the native hand-off. |
| 45 | Current TLS advertises only `http/1.1`; a test explicitly refuses an h2-only peer. Rustls resumption is disabled pending a Lean partition. | Lean HTTP/2/HPACK multiplexing, permitted connection reuse and partitioned DNS caching remain production integration work, followed by the controlled transcript. |
| 46 | Individual Lean state/ownership proofs and host checks exist. | No comprehensive production host-trace checker call was found in the inspected desktop/core paths. Capture actual calls and compare the required startup/tab/render/input/network/shutdown contract, separating proof assumptions from observed traces. |
| 47 | Native package workflows and launcher/build identity checks exist; this branch adds shared crates and Apple build integration. | Inspect and build the exact normal/bleeding-edge packages, absence of embedded Deno, and retained Textnaut path. Source structure alone cannot close packaging acceptance. |
| 48 | `decode_resource`, stylesheet import loading and missing-resource dispositions are present with byte-decoding/import tests. | Run the non-UTF-8, redirected, malformed, refused and partial-page cases through packaged transfers, not only engine helpers. |

## Follow-on ordering

The source-admitted DOM-session, final-resource CSS startup and native
Settings effects now have matching-engine regressions. Lean profile
transactions, pending-plan invalidation, refusal notices and audio permission
lifetimes pass within the fresh 85/85 suite on the exact `7843b009…` engine,
alongside successful Apple, Linux/macOS and Android shared-crate compiler
checks. Continue the wider scripting-disabled input policy, unavailable guest
loader and mobile adapter consumption without weakening original-source
admission. The complete historical acceptance rows remain open until their
required installed evidence exists.

The larger responsiveness step is a shared asynchronous engine lane with
Lean admission and the existing `FrameCost.ScrollPlan` wired into real
scrolling. Merely recovering the old busy-pointer reducer would add
roundtrips to today's synchronous loop without allowing OS pumping during
an engine call. The iPhone work's GPU improvements need to coexist with
input, navigation cancellation and the exact presented hit frame.

Printing, page-GPU effect replay, live resource changes, Guest LWS and
HTTP/2 are separate substantive missing slices. Their acceptance fixtures
already provide clearer completion criteria than inventing another demo.
Visible Mac/iPhone/iPad browser replays should accompany each shared slice;
none of the source observations in this note is an installed UX sign-off.
