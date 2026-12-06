# Native UI migration integration

Continue [#1233](https://github.com/danbri/factoidal-core/issues/1233) and
[#1338](https://github.com/danbri/factoidal-core/issues/1338) on the existing native browser, including iPhone/iOS,
iPadOS, macOS, Android, Linux and further native platforms. The common browser
codebase is the deliverable. Lean owns browser decisions and UI; Rust is
permitted for necessary I/O, ABI transport and GPU execution. The pre-demo
Deno browser remains the UX reference. No production TypeScript dependency or
host-side copy of web semantics.

## Baseline

PR [#1336](https://github.com/danbri/factoidal-core/pull/1336) is merged (da335e65366b2311f0d241986d3a7268102c08ae). The December 1 handover counts (9/48 verified) are historical; reconcile every case against current main and exact installed receipts before changing status. Preserve the full acceptance checklist.

## Integration order

1. Compare saved early-pointer, scroll look-ahead and animation pacing ports (ae5cf6dfb38edbce961c657deeffde28069ebb8f, eb4c650efcdef1d9ca22401290510c4ec44f16f0) against current main. Reuse only missing work. Wire native input and scrolling through Lean decisions, preserving FIFO, cancellation and first-frame input.
2. Bring the phone's binary packet, timelineMs, compositor layers and wake/idle behaviour to the existing native browser path. Share the packet decoder and layer request/reply handling between desktop and iOS rather than copy them. Keep native scroll, shell, selection and resource fields intact. Separate host monotonic time from interpreter budgets.
3. Resume remaining [#1233](https://github.com/danbri/factoidal-core/issues/1233) UI cases: startup, navigation, Stop, tab switching, settings, clipboard, Console, panels, bookmarks/history, session restoration and other open cases. Recover saved Lean implementations before writing replacements. Platform adapters execute effects only.
4. Use the existing iOS browser and macOS browser for installed checks; iPadOS viewport/orientation checks are separate. The ident is ordinary URL-loaded content, not a special renderer mode. No autoplay exception for untrusted content.

## Gates

- Exact-head Linux build and premerge; target SDK builds and installed checks separately. No claims from skipped tests.
- Differential traces against historical TypeScript behaviour and common native requests, including scroll, input, navigation and tab lifecycle.
- Compare bundled demo and URL-loaded ident with the same payload digest, engine revision, viewport, resolution and activation state. Report first play, replay, audio, p50/p95/p99/max frame times, missed deadlines, memory and thermal state. The reported 55 Hz is a target pending reproduction, not a verified baseline here.
- Multiple unrelated HTML/SVG pages, plain versus composited pixel checks, no page-specific code in engine or shaders. Preserve origin, resource and session security.
- No new Lean proof escape hatches; keep existing proof and resource-bound gates.

## Status

The initial commit was a planning record. The branch now implements common
native session/packet and renderer crates, uses the binary transport in the
desktop browser, restores first-presentation input and Console diagnostic
deduplication in Lean, and adopts the phone's presentation/timeline contract
for the desktop browser. It also extracts the existing navigation,
history, tab, selection and context-menu controller into the shared core,
retaining platform key translation and opaque file grants in adapters. It
also reconciles live-session geometry after deferred image completion.

The combined source adds Lean admission for scriptless CSS animation startup
after final stylesheet loading, plus binary text-layout sections for frames
with browser chrome. The first matching engine built successfully, but its
browser suite reported 72 passes and three failures: SVG documents did not
receive the shared CSS cascade, and the JSON scene writer lost negative zero
in two exact binary comparisons. The source now repairs those boundaries;
the matching engine now passes the preceding three failures with exact
comparisons retained. The first expanded suite passed 75/77; correcting two
new SVG fixture assumptions produced a separate 2/2 URL/file pass, including
painted-shape hits and animation reuse. Five isolated paired measurements
show lower binary layout decoding costs on long HTML, together with a measured
static-page startup cost that still needs reduction. A separate UIKit adapter fix carries touch cancellation through
the existing engine cancellation action; its engine replay passed 20 checks.
Implementation boundaries, results and remaining work are recorded in
[the common browser record](../20261205-native-browser-core.md),
[the image-layout record](../20261205-native-late-image-layout.md),
[the CSS-runtime record](../20261205-native-css-runtime.md) and
[the binary-layout record](../20261205-native-browser-layout-sections.md).
The [iOS cancellation record](../20261205-native-ios-touch-cancellation.md)
distinguishes the behavioural engine test, Apple SDK compilation and installed
callback acceptance. The
[scripting and sound Settings](../20261205-native-runtime-settings.md) slice
now supplies Lean choice/authority/refusal policy, portable Rust runtime
transport, profile/memory adapters and document-owned startup status. A clean
native engine built at `7843b009088a929183503532935ca0d6c1a4c535` with all
19 lab test files and unchanged hygiene gates passing. The first browser run
passed 83/85, including all prior 77 cases; correcting two new test fixtures
without changing production code produced a fresh **85/85 pass**. The
Settings record retains both results, the earlier missing-import build
refusal, exact engine/test hashes and the explicit null audio sink.

The [exact-commit native compiler workflow](https://github.com/danbri/factoidal-core/actions/runs/47562262550)
passed the UIKit device/Simulator SDK gates, both Apple mobile Rust targets,
Linux/macOS core/renderer/desktop checks and Android compilation of the shared
crates. Five paired runs with an optimized Rust host and the same engine also
completed; their [retained samples and receipts](../20261205-native-browser-optimized-measurements.json)
and the layout/CSS worknotes preserve the measured tails and CPU-only scope.
The remaining acceptance register still includes the unavailable guest
loader, wider scripting-disabled interaction policy, full mobile adapter
wiring and installed device evidence. The native workflow is not a complete
application installation or a reproduction of 55 Hz; the separate full Lean
corpus workflow was still in progress when this receipt was checked.

The subsequent [shared loading and document-input extraction](../20261205-native-browser-loading.md)
is implemented and consumed by the desktop browser. It retains the existing
streamed-download and cookie adapters, adds session/job lifetime identities,
and shares source/resource/runtime fields across JSON, binary and session
layout requests. The current host passes 51 core tests and a fresh 85/85
engine-backed suite against the byte-matched Settings engine; the first 84/85
result and its test-only event-envelope correction remain in the record.
The phone collector's 93 fixtures also pass. Full mobile controller and
cookie-aware loading adapters remain to be connected to this common path.

The [browser compositor integration](2026-12-05-browser-compositor-integration.md)
records its model and statements before the engine implementation:
page layers retain chrome and native hit metadata, a separate view identity
protects same-layout chrome/scroll changes, and the shared renderer skips
drawing only after a matching successful presentation. Existing overlay,
isolation, clip and resource fallbacks remain. Its focused Lean checks and
ordinary Rust/Android checks pass. The matching engine at `249f90d0` now passes
all 20 lab roots and 87 browser runtime tests; the Apple device/simulator,
macOS/Linux and Android shared-crate compiler gates also pass. The
[compositor validation record](../20261205-browser-compositor-validation.md)
retains full CPU picture comparisons, paired call measurements and the resource
configuration failures and corrections. Pure HTML transforms still require
the layout path. The fixture matrix preserves that limitation alongside
supported SVG targets within an ordinary HTML page.

## Shared startup and first input, 6 December

[Issue 1454](https://github.com/danbri/factoidal-core/issues/1454) records the
next boundary before implementation. The [dated worknote](../20261206-native-startup-and-incremental-builds.md)
separates its original Lean count checkpoint from the subsequent host changes.

`native-core::runtime` now accepts the existing borrowed `DocumentInputs`,
runtime preferences, authoritative inspection count and current viewport. It
transports Lean's author-runtime decision, then asks `documentRuntimePlan` only
when the author plan did not start a realm. `defaultInputSessionPlan` admits a
later input-only start. The original author marker, notice and render fields
remain attached to the document; a new-start audio permission does not replace
that receipt. Desktop consumes these helpers and keeps its font, resource,
header and network-effect plumbing.

The UIKit adapter owns a bounded first-frame queue and scalar session/viewport
state, borrowing its existing Objective-C document string when needed. The queue
uses the existing Lean algorithm with a generic serialized payload. It retains
the touch's action sequence and original timestamp; cancellation contains only
`pointerCancel`. A successfully submitted frame commits the link token and
scale used for hit admission. A missing drawable or an initial `compositeSame`
does not release the first input. A valid start is applied before the same
queued event is sent to the new session.

A late-created session maps the view clock as `startClock +
saturating_sub(viewTime, startViewTime)`, with saturating addition. The view's
first-presentation origin remains separate. Whole completed-turn envelopes are
validated before displayed state changes. Rust-owned serialized answers and
Lean-owned answers retain different, paired deallocators.

Sessionless viewport changes re-use `documentRuntimePlan`, without repeating
author startup or querying on an unchanged frame. A failed initial inspection
cannot enter this path. Touch and resize starts take the current native audio
permission as a separate argument, so event JSON cannot grant it and revocation
before a lazy start removes it. The committed author preference snapshot is
preserved. The desktop's existing 320@1x to 640@2x to 960@2x CSS transition is
also covered by the mobile transport control.

Two costs found during review are prevented by regression controls: active
touches do not scan the document source, and owned frame preparation does not
clone the cumulative commands array. `DocumentInputs` shares one augmentation
implementation between borrowed and owned callers. Static retries do not cause
first-input queue copies or engine admission queries.

These are consumed host changes around existing Lean decisions and proofs.
The transport checks and Apple Rust target checks do not establish SDK linkage
or installed-device interaction. Ordinary mobile URL/resource loading, cookie
and cancellation adapters, mobile chrome/navigation and the full acceptance
matrix remain subsequent milestones. New HTML layer targets remain a separate
rendering extension; this source does not complete mobile browser parity.

Check shared-machine coordination before builds; do not duplicate another
worker's changes. The current source work uses an isolated Linux checkout.
No merge or release is authorised by this record.
