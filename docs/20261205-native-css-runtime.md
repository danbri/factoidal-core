# Start the existing runtime for CSS-only browser pages

This continues the [default-input repair](20261205-native-default-input-session.md)
and the [native parity work](20261201-foafnaut-parity-acceptance.md). A document
with no author scripts could previously render its initial CSS but receive no
session to advance its animations. The ordinary script plan correctly reported
zero scripts; it did not answer whether CSS itself needed the existing runtime.

The new Lean document plan separates those decisions. A CSS animation can request
the built-in runtime with `inputOnly:true` and `runPageScripts:false`. The host
does not fabricate a script count, parse CSS in Rust, or add a new interpreter.
The subsequent startup rechecks the actual source under the existing narrow
input-only admission rule.

**Latest validation:** the verified `7843b009` engine passes all 85 applicable
browser integration tests. Five paired measurements with the optimised Rust
host are [recorded below](#optimised-host-measurements-on-the-final-settings-engine).

**Earlier `7e68e95d` checkpoint:** the clean `7e68e95d` engine
passes the original four CSS behavior tests and the added actual URL-loaded and
selected-file SVG tests, including both scales, painted-shape hits and opacity
layout reuse. The first full native suite reported 75 passing and two failing
tests; both new SVG cases contained incorrect assumptions about omitted empty
diagnostics and page-relative box coordinates. Their corrected targeted rerun
passed 2/2 against the same engine. The earlier `7291cd24` SVG rendering failure
and both harness corrections are retained below. Five isolated startup
measurements also passed: static pages stayed session-free, but the extra check
has a measurable cost, including about 0.52 ms for the 91,520-byte text fixture.
No browser frame-rate, zero-overhead or installed Apple-device claim is made.

## Statements before implementation

These statements were recorded in the scratch proposal before applying the code:

- With no initial animation state requiring a runtime, the CSS plan requests no
  session. Candidate declarations alone are insufficient evidence.
- A positive decision requires both an initial animation result and admission
  of the actual DOM under the input-only source predicate.
- The selected plan is the existing `formInputPlan`. It is a runtime decision,
  distinct from permission to execute author sources.
- The caller must use final loaded stylesheets/imports and the current CSS
  viewport. These are host obligations, not consequences of the admission
  theorems.
- A subsequent input-only start must revalidate the actual source. General
  scripting-off pages containing author code or nested browsing contexts remain
  outside this narrow mode.

[`WebRenderScript`](../labs/demos/foafnaut/WebRenderScript.lean) contains the four
corresponding theorem statements:

| Theorem | Property | Limit |
| --- | --- | --- |
| `cssSessionPlan_static` | A false animation result returns no plan. | The caller's parsing and CSS discovery may still cost time. |
| `cssSessionPlan_admitted` | A positive plan implies `inputOnlyAllowed` for the supplied DOM. | It does not prove that the host supplied all final resources or the current viewport. |
| `cssSessionPlan_animation` | A positive plan requires a true animation result. | A represented animation may be paused, delayed, or retaining a fill effect. |
| `cssSessionPlan_input` | A positive plan is the existing built-in input plan. | It does not grant permission to run author sources. |

The preflight checked these statements in their actual modules. Their axiom
reports contain no names beyond `propext`, `Classical.choice` and `Quot.sound`.
No new axiom, `sorry`, unchecked implementation or interpreter is introduced by
the source changes. These are admission/bookkeeping properties, not a new proof
of CSS conformance, the native library or host event delivery.

## Reuse of the existing animation engine

[`WebDocument.initialCssAnimations`](../labs/demos/foafnaut/WebDocument.lean)
uses the same initial style-change construction as
[`Page.Host.measureNow`](../formal/lean4/L4Factoidal/WasmVM/Hosts/Page.lean):

1. The existing `WebDocument.measure` supplies connected candidates through
   operation 28, their cascaded animation declarations through operation 24,
   and the admitted stylesheet text through operation 25.
2. `Page.animationAccess` adapts those answers for the existing animation engine.
3. `Rendering.Animation.styleChange` starts from the empty initial animation
   state. Its existing name/keyframe resolution decides what is represented.
4. `Animation.State.idle` distinguishes an empty/dead initial state from one
   needing runtime state.

This avoids treating any occurrence of the word `animation` or `transition` as
a startup decision. An unknown keyframe name, `animation:none`, an unmatched
selector, and a transition with no previous style do not create an initial
animation. Paused, delayed and retained fill effects still need their state.
The decision does not instantiate either JavaScript engine or sample an effect
stack. It inherits the existing engine's supported CSS and animation semantics;
it does not expand them by adding a second parser.

The `documentRuntimePlan` operation returns the same explicit wire distinction
as the input starter:

```json
{
  "startSession": true,
  "engine": "bubblepop",
  "inputOnly": true,
  "runPageScripts": false
}
```

The source predicate rejects executable classic/module scripts, conservative
event-handler attributes and frame owners, including code in currently inert
template contents. Data script blocks remain data. As described in the input
worknote, this is an initial-source boundary; it is not persistent permission
state for arbitrary future trusted host commands or WebDriver evaluation.

## Final resources and the page viewport

[`start_document`](../labs/demos/foafnaut/native-desktop/src/main.rs) asks the new
plan only when the ordinary script/form plan declines to start a session.
Ordinary author-script and form startup remain on their existing path. The
runtime request uses `Document.request`, the actual document URL/syntax, the
current loaded linked/imported CSS and the current page size and scale. It runs
after the resource loader has completed those stylesheet steps.

If the reply requests a runtime, the existing complete `start_document_session`
path prepares fonts, carries resources/response metadata, starts with
`inputOnly:true`, and completes any startup effects. Normal tab setup observes
the returned commands, title, Console and wake/presentation state.

A real tab resize also reconsiders a page that still has no session. This lets
a media query introduce its first animation at the new CSS viewport. Device
pixels are not used directly for media admission: 640 device pixels at 2x are
320 CSS pixels. For a browser with chrome, session calls receive the derived
page area; frame requests receive the full window and its shell, so the engine
subtracts chrome exactly once.

Pure hover/state-dependent introduction of the first animation is a separate
interaction boundary. This source/resize decision does not by itself establish
that case. Later resources must also reach an existing session; the
[late-image layout repair](20261205-native-late-image-layout.md) handles that
already-observed resource update path without queuing an old viewport.

## Static pages and startup cost

No-session admission is not the same as zero startup overhead. A static page
now asks an additional document plan when its ordinary plan declines. That
operation may parse or reuse the DOM, inspect candidate declarations and read
loaded CSS. Even a page with a cached ordinary plan can now make this additional
engine request. The `cssSessionPlan_static` theorem does not bound the elapsed
time of that preceding work.

The compiled ignored measurement uses the actual production starter on a
matching engine and compares it with the former ordinary-plan-only path on the
same loaded document. Representative fixtures include short static HTML, the
existing long-text page, standalone editors and a static image page with an
engine-produced cached startup plan. The measurement distinguishes the
first decision after description from 21 repeated warm decisions, reports
minimum/median/p95/p99/maximum nanoseconds, source size and scale, and verifies
that no runtime was created. The percentiles use nearest rank; with only 21
observations, p99 is the maximum sample and does not establish reliable tail
latency. Warm samples alternate path order on the same prepared
document. The cached image plan is returned by the real engine; the test opens
no image transfer. Existing form startup is a positive ordinary-plan control,
not a session-free static case.

### Measured query cost on the matching engine

Five isolated paired runs used the clean host and engine revision
`7e68e95d007e2657ca1a0a3064f66d52a03eb80b`, with library SHA-256
`74d6deaa0b1004c0ad3f22e12b6cbf6e995eb677e6c6206588975170d4d111f1`.
Each run recorded 21 warm observations per path per fixture/scale, alternating
ordinary-only and production-starter order. The first decision after document
description was recorded separately, always ordinary-only first. All eight
static fixture/scale combinations remained session-free in all five runs; the
existing form-startup positive control passed too.

These are elapsed query-path times in **microseconds**. “Typical” is the median
of five run medians, not a pooled median. The parenthesized range spans those
five medians. Added cost is the median of the five paired differences between
run medians, rather than a subtraction of unpaired extremes.

| Fixture | Scale | Source bytes | Ordinary-only typical | Production typical (run-median range) | Added cost |
| --- | --- | ---: | ---: | ---: | ---: |
| Short static HTML | 1x | 67 | 11.70 | 29.04 (28.63–29.12) | +17.30 |
| Long text | 1x | 91,520 | 18.29 | 537.63 (527.08–541.36) | +518.58 |
| Standalone editors | 1x | 68 | 11.63 | 29.05 (28.71–29.23) | +17.42 |
| Cached image plan | 1x | 80 | 0.15 | 21.08 (20.75–22.00) | +20.95 |
| Short static HTML | 2x | 67 | 11.67 | 33.18 (32.74–33.29) | +21.51 |
| Long text | 2x | 91,520 | 18.25 | 538.00 (536.49–574.19) | +519.75 |
| Standalone editors | 2x | 68 | 11.61 | 33.28 (33.16–35.53) | +21.70 |
| Cached image plan | 2x | 80 | 0.15 | 25.26 (24.87–25.89) | +25.11 |

The additional production-path distributions are below. “Observed range” spans
all recorded sample minima and maxima, while “p95 range” spans the five
individual 21-sample p95 summaries. Neither is a population-tail estimate.

| Fixture | Scale | Warm observed range | Per-run p95 range | First after description: median (range of five) |
| --- | --- | ---: | ---: | ---: |
| Short static HTML | 1x | 27.85–80.77 | 34.05–38.44 | 75.39 (72.04–114.69) |
| Long text | 1x | 491.19–692.62 | 567.51–646.41 | 1127.03 (1121.82–1164.82) |
| Standalone editors | 1x | 27.99–66.20 | 34.30–41.00 | 46.27 (44.77–81.32) |
| Cached image plan | 1x | 19.90–113.31 | 22.60–55.00 | 33.87 (32.36–43.16) |
| Short static HTML | 2x | 31.76–153.87 | 35.61–38.01 | 48.76 (45.61–76.97) |
| Long text | 2x | 502.91–1646.38 | 571.04–802.02 | 643.84 (606.03–775.20) |
| Standalone editors | 2x | 32.18–329.57 | 38.53–139.08 | 50.47 (49.14–53.13) |
| Cached image plan | 2x | 24.33–137.14 | 29.33–49.17 | 37.74 (37.02–40.81) |

The harness retained per-run distributions, not all raw observations. Although
there were 105 warm observations per fixture/path across the five runs, those
summaries cannot reconstruct a pooled p95 or p99. Each run's reported p99 is just
its maximum because it has only 21 observations; it is not used as a reliable
p99 claim here. The first-after-description figures start after document preparation; they
are not cold-process startup timings. Fixed ordering also limits their use
as a controlled before/after comparison.

The host was Linux x86-64 with nine visible/affinity CPUs. CPU quota and
power/thermal state were not exposed. One-minute load before the five runs
ranged from 0.16 to 0.66; no other project build or engine benchmark ran in the
measurement slot. The production Lean library used its native optimized build;
the Rust test harness used the development/test profile with debug information
disabled. Each complete measurement test took 0.218–0.268 seconds including
Cargo and recorded a peak child RSS of 94,080 KiB. These observations include
Rust serialization, FFI and the Lean decision. They exclude a window, GPU,
presentation and real network transfers; they establish neither first paint nor
display cadence.

The source/hash/host receipts and test logs are in
`repaired-browser-measurements/css_measure.{json,log}` and the corresponding
`repaired-browser-measurements-run2` through `-run5` directories of this work
session. `css-runtime-validation/five-startup-runs-summary.json` retains the
per-run records used for these tables. All five receipts record a clean source
at start, unchanged source during execution and exit status zero.

### Next cost reduction, not yet implemented

The long-text increase is substantive: roughly 0.51–0.55 ms across the paired
warm run medians, with a maximum observed production sample of 1.65 ms. The new
path performs a full document request where the old script plan sent no document
source. In Lean, `initialCssAnimations` reaches `measure` operation 28, which
obtains the animation rules and walks the connected tree to test inline styles
and rule matches. `rulesWith` and sheet access also inspect the final document
resources. The timing does not isolate how much belongs to transport, cache
comparisons, sheet collection or candidate traversal; attributing the entire
increase to one scan would require a stage-level measurement.

A contained next change is to reuse the parsed document's Lean-owned animation
candidate metadata and final stylesheet identity. A conservative negative receipt
could avoid rebuilding candidate data for a document with no inline animation
candidates and no animation-bearing rules, while retaining the existing
`Animation.Css` parser and `Animation.styleChange` decision for all positive or
uncertain cases. A retained result must be keyed by the actual prepared DOM and
commands, final loaded/imported CSS, media environment and viewport/scale; a
cached early image plan alone does not identify those final inputs. A soundness
statement should show that every negative fast path agrees with the current
`documentRuntimePlan`, with regression cases for late stylesheet completion,
media resize and source admission. This is a proposed Lean optimization, not an
implemented speedup. A Rust substring check or a second CSS parser would not
meet that boundary.

There is no generic time threshold in the measurement. The existing compiled
test can be rerun from `labs/demos/foafnaut/native-desktop` against a matching
library on an otherwise idle host:

```sh
FOAFNAUT_TEST_ENGINE=/absolute/path/to/libweb-render.so \
  cargo test --locked --offline css_runtime_measure_static_startup_decision_cost \
    -- --ignored --test-threads=1 --nocapture
```

## Behavior regressions

[`WebRuntimePlanTests.lean`](../labs/demos/foafnaut/WebRuntimePlanTests.lean)
contains the engine guards for negative candidates, positive/paused/
delayed/fill states, author-code/frame admission, linked/imported resources,
media queries at different scales, and the absence of a created interpreter
session during plan discovery. All 23 guards passed in the preflight. An initial
fixture incorrectly treated `zoomUnit:200` alone as the native 2x configuration:
with the default `textScalePercent:100` it represents 50% relative text zoom.
The corrected pair checks that case separately from the actual native 2x
request, which supplies both fields as 200. No runtime policy was changed to
make the fixture pass.

[`css_runtime_tests.rs`](../labs/demos/foafnaut/native-desktop/src/document/css_runtime_tests.rs)
contains six real-engine behavior tests:

- Normal loading of scriptless HTML transform and width animations and a
  URL-inferred standalone SVG opacity animation. All three use ordinary browser
  chrome at 1x and 2x. The width case also checks an expanded-region hit against
  the actual presented animation sample below the engine-reported chrome area.
- Actual URL-loaded standalone SVG from a bounded loopback HTTP response with
  `image/svg+xml`, using the ordinary navigation/resource path at 1x and 2x.
- Actual selected local SVG bytes read through `LocalFile::select` and
  `LocalFile::read`, preserving the file URL and strict document mode at 1x and
  2x. The original file remains present through both reads; the test does not
  substitute a reconstructed document.
- Linked and imported CSS loaded through the actual resource loader from
  deterministic data URLs, including a media condition at 2x. Missing CSS must
  initially leave the runtime absent; the final installed stylesheet must start it.
- A real resize from 320 CSS pixels at 1x to 320 CSS pixels at 2x, then 480 CSS
  pixels at 2x. Only the final viewport admits the fixture's first animation.
- Static, none, unknown-keyframe, transition-only and unmatched-selector pages
  stay session-free through the production starter.

The motion helper drives existing `Wake`/`ScriptPresentation` and production
frame transports at 16ms engine-time intervals, comparing scenes at 0, 512 and
1024ms. That cadence models the engine's wake/callback ordering; it is not a
measurement of physical screen updates. The SVG checks also require no reported
diagnostics, the actual page-relative SVG box at its CSS size, and a hit on the
painted source rectangle below the engine-derived chrome area in window
coordinates. Consecutive opacity samples must increase the existing paint-only
counter without increasing the layout counter. These assertions pass on
`7e68e95d`; `e7f83b8` predates `documentRuntimePlan` and `7291cd24` predates the SVG
repair.

## Standalone SVG finding and repair

The full native regression run with the clean `7291cd24` library returned three
passing CSS behavior tests and one failing CSS behavior test. Adding only a
case/scale label located the first failure at **standalone SVG opacity, 1x**,
after the two HTML cases at that scale had passed. The strict embedded document
reported `Lean refused GPU frame: CSS at-rules unsupported`.

An additional test then loaded the SVG through the actual URL navigation path.
That matters because remote pages use the existing liberal document mode while
selected files do not. Both 1x and 2x URL loads acquired the CSS runtime, but
reported a System diagnostic with action `SVG not drawn`, feature `inline SVG`
and message `CSS at-rules unsupported`. Their 160 by 100 CSS-pixel replaced boxes
remained in layout, but the omitted SVG produced no animation change at 512ms.
Thus a successful session start and an occupied box were insufficient evidence
that the browser could display the animation.

The tested library SHA-256 was
`b1ef2966098a40211861c2de9790f3f724338c81c1500dfb6af57c661adf8e14`.
The labelled run failed in 0.73 seconds of test-harness time; the URL-path probe
failed in 0.63 seconds. These are diagnostic-run durations, not performance
claims. The source checkpoint was `7291cd24b970f022dec3e950b5b8239c19a40079`;
the diagnostic reruns changed only their test harness.

The existing browser layout already collected the SVG stylesheet and computed
its cascade. However,
[`WebDocument.layOutDOMIn`](../labs/demos/foafnaut/WebDocument.lean) handed that
cascade to the SVG adapter only for HTML document roots. A standalone SVG root
therefore fell back to the restricted raw SVG stylesheet reader, which refuses
at-rules. In the liberal path the same refusal became an omitted SVG and visible
diagnostic rather than a whole-frame error. The selected-file path has the same
root distinction and retains strict mode.

The repair introduces `usesDocumentSvgCascade`: an actual HTML root keeps its
existing handoff; an element named `svg` in the SVG namespace now receives the
same handoff. Other XML roots retain their prior path. The existing
`WebRender.documentNamespaceTree` consumes the already-resolved stylesheet nodes
and computed author properties before the restricted SVG paint reader runs.
There is no new CSS parser, synthetic author script or liberal override for
local files. `NativeSVG.parse` retains its independent explicit refusal profile.

The same predicate gates `opacitySlots`. This keeps the layout key and the SVG
paint reader in agreement: eligible standalone SVG opacity animation can reuse
the existing paint slots, while an element whose transform is laid out remains
excluded from that opacity shortcut.

The three accompanying theorems state the precise root boundary:

| Theorem | Property | Limit |
| --- | --- | --- |
| `usesDocumentSvgCascade_html` | An actual HTML document root retains the handoff. | It does not prove all CSS values or features. |
| `usesDocumentSvgCascade_svg` | An actual element root named `svg` in the SVG namespace receives the handoff. | It does not widen arbitrary XML roots or `NativeSVG.parse`. |
| `usesDocumentSvgCascade_noRoot` | A document with no element root receives no handoff. | It does not explain a parser or layout refusal. |

Additional Lean guards cover namespace/case rejection, normal author and inline
precedence, `!important`, presentation-attribute fallback, unmatched rules, the
unchanged raw-reader refusal, and opacity slot marking/exclusion. The combined
Lean preflight passed all 35 runtime-plan guards against the repaired SVG import
closure. The three new root-predicate theorems report only standard Lean axioms,
with no `sorryAx`. One proof needed an explicit reflexive equality for the
`NodeType.element` boolean comparison; its statement and implementation did not
change. The successful final preflight reported 28.52 seconds and a peak
2,299,220 KiB, preserving the 7,218 production cache artifacts. The subsequent
matching native tests below establish the tested scene geometry, painted-shape
hit, animation and layout reuse for the URL and selected-file paths. Those
outcomes are not inferred from the source theorems.

For the expanded Rust fixture source, desktop formatting and all-target Clippy
with `-D warnings` passed; Clippy reported 2.04 seconds. The ordinary desktop
suite passed 48 tests with 81 ignored and no failures (0.26 seconds of test time,
3.43 seconds of compilation). This compiles the ignored engine tests; it does
not execute their SVG assertions or the startup measurement.

## Matching-engine execution and corrected test assumptions

The exact `7e68e95d` production build passed all 18 Lean lab test files, including
35 runtime-plan guards, and its build gates. The package's source witness was
clean and the 38 adjacent font files were hash-verified. The matching native
suite then passed **75 of 77** applicable tests in 29.05 seconds. The original
four CSS behavior cases passed, including standalone SVG animation; the two new
URL/local-file cases stopped at a diagnostic-shape assertion. That result is
retained rather than reported as an initially green suite.

The first incorrect assumption was that requesting diagnostics always produces
`diagnostics:[]`. In fact,
[`WebDocument.withDiagnostics`](../labs/demos/foafnaut/WebDocument.lean) omits the
member when both diagnostics and limits are empty. Indexing an absent member in
Rust produced `Null`, causing the fixture failure. The corrected assertion
accepts an absent member or an explicitly empty array, and still rejects a
nonempty array, present null or other wrong type.

The next targeted rerun exposed the second assumption: the test expected the
SVG's layout box to include browser chrome. `WebRender.layoutHead`/`boxesJSON`
serializes page-relative boxes, and `WebDocument.plainArtifact` composes chrome
into the scene without translating that metadata. At 1x the observed SVG box
was correctly `[1,0,0,160,100]`. The test now checks the exact page-relative
rectangle and separately checks window-coordinate hit testing at
`(10*scale, chromeTop + 10*scale)`.

That hit must identify the original source rectangle with `id="box"`, whose
node ID comes from raw document inspection. The existing `WebHit.svgTarget`
uses the rendered SVG primitives to resolve it. An occupied replaced-element
box alone therefore cannot satisfy the test when the SVG paint was omitted.
No production rendering policy was relaxed to repair either harness assumption.

After those corrections, the actual URL-load and selected-file tests passed
**2/2** against the same engine, exercising both 1x and 2x. This includes scene
changes at 512 and 1024 ms, exact box scale, the positive rectangle hit and
consecutive opacity paint reuse without a new layout. The focused test harness
reported 1.28 seconds, with 1.92 seconds of compilation and 3.36 seconds including
Cargo; peak child RSS was 402,892 KiB. These are validation-run receipts, not
frame-rate measurements. The final focused test source SHA-256 is
`faa2a6a2b883c6f2d541189bdf928876698f4916b3f20dce595b136bbbc558f8`.

The full failed suite receipt is `repaired-browser-validation/suite.log`; the
intermediate coordinate failure is `svg-corrected-two-tests.log`. The passing
focused receipts are
`css-runtime-validation/url-local-svg-7e68e95.{log,json}`. Across the original
full run and the corrected targeted rerun, all six CSS behavior cases now have
passing evidence; the complete suite was not repeated solely to replace the
historical failure record.

The shared Lean operation is available to the iPhone, iPad and macOS engine
hosts. This slice connects the Rust desktop startup/resize path. It does not
establish complete UIKit wiring, installed-device animation, full migration
acceptance, or the 55 Hz result sought for normal browser pages.

## Optimised host measurements on the final Settings engine

Five new paired invocations used the verified `7843b009088a929183503532935ca0d6c1a4c535`
engine, SHA-256
`542c315d99d712569a4d2103dce999026d59ee46b63a4ae41d5cefb7d8beb4ab`.
The production host matches that revision; the only source patch corrects two
Settings fixtures, as recorded in [the Settings verification](20261205-native-runtime-settings.md).
Rust 1.100.1 used Cargo's **release/optimised profile**. All source hashes stayed
unchanged. The build finished before the timing lock's measurement phase;
no other project build or engine workload ran concurrently. Host facts and
exact commands are retained in the [retained measurement data](20261205-native-browser-optimized-measurements.json).

Each fixture/path/scale has 21 warm observations in each of five invocations.
The two paths alternate on the same prepared document. All eight static
fixture/scale combinations remained session-free and all five form-start
positive controls passed. The ordinary-plan reference and production starter
both use the current Settings-aware planning transport; this is not a
before/after benchmark of the Settings change itself.

Times below are **microseconds**. Typical means the median of the five run
medians. Added cost is the median of their five paired differences. The
parenthesised range spans the five production run medians. The retained
per-run distributions cannot reconstruct a pooled p95 or p99; no such
quantile is claimed.

| Fixture | Scale | Ordinary typical | Production typical (run-median range) | Added typical | Production run-median CV |
| --- | ---: | ---: | ---: | ---: | ---: |
| Short static HTML | 1x | 6.54 | 19.28 (19.17–19.77) | +12.78 | 1.2% |
| Long text | 1x | 11.61 | 521.34 (511.26–523.13) | +509.80 | 1.0% |
| Standalone editors | 1x | 6.47 | 19.45 (19.30–19.55) | +12.94 | 0.5% |
| Cached image plan | 1x | 0.49 | 14.31 (14.22–14.52) | +13.82 | 0.8% |
| Short static HTML | 2x | 6.34 | 21.36 (21.22–21.62) | +15.02 | 0.8% |
| Long text | 2x | 11.05 | 516.79 (512.87–548.66) | +505.74 | 2.9% |
| Standalone editors | 2x | 6.41 | 21.76 (21.17–22.62) | +15.31 | 2.8% |
| Cached image plan | 2x | 0.47 | 17.03 (17.01–17.23) | +16.55 | 0.5% |

| Fixture | Scale | Production observed range | Per-run p95 range | First after description: median (range of five) |
| --- | ---: | ---: | ---: | ---: |
| Short static HTML | 1x | 18.75–82.08 | 22.20–36.31 | 81.09 (73.27–117.51) |
| Long text | 1x | 478.91–5122.06 | 538.62–1965.52 | 1156.14 (1104.83–1435.98) |
| Standalone editors | 1x | 18.67–51.52 | 22.09–43.91 | 34.82 (34.31–40.90) |
| Cached image plan | 1x | 13.83–40.13 | 15.44–18.18 | 26.47 (25.83–29.32) |
| Short static HTML | 2x | 20.63–108.76 | 22.98–51.54 | 36.59 (33.17–73.95) |
| Long text | 2x | 479.66–777.33 | 534.41–664.50 | 592.89 (562.68–641.31) |
| Standalone editors | 2x | 20.99–119.01 | 23.55–64.77 | 37.29 (36.66–39.07) |
| Cached image plan | 2x | 16.48–44.71 | 18.19–20.73 | 31.73 (28.87–39.51) |

The first-after-description endpoint excludes document preparation and always
runs the ordinary path first; it is not a cold-process or first-paint measure.
Warm distributions describe these 21 samples per invocation. The Linux host
reported nine logical/affinity CPUs; one-minute load before the CSS invocations
ranged from 1.39 to 1.59. CPU quota, power and thermal state were not exposed.

Optimising the Rust host does not remove the roughly 0.51 ms added median cost
for the 91,520-byte text fixture. Its 1x production path reached an observed
5.122 ms maximum and a per-run p95 of 1.966 ms. Those tails are retained;
they do not support a zero-overhead claim. This endpoint includes request
transport, FFI and the Lean decision, so it still cannot attribute all the
extra time to one CSS walk. The conservative Lean cache proposal above remains
unimplemented. The separate layout-section optimisation reduces frame
transport cost and must not be presented as removing startup-query cost.

The final matching-engine suite now passes all 85 applicable browser cases,
including the earlier CSS, default editing and actual URL/file SVG cases.
This closes the specific runtime-test gap in this worknote. It does not close
the wider scripting-disabled interaction policy, mobile adapter wiring or
installed iPhone/iPad/macOS/Android acceptance, and it provides no displayed
55 Hz result.
