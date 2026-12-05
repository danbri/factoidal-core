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

**Validation status at this source checkpoint:** the clean `7291cd24` engine
passed all 23 runtime-plan guards and the linked/imported CSS, real-resize and
static-page native regressions. The normal-load regression failed on standalone
SVG: its CSS animation had a runtime, but the browser did not hand the computed
document cascade to the SVG reader. The actual URL-loaded path confirmed the
same omission at both scales. The bounded document-cascade repair and additional
URL/local-file regressions are now applied. The combined Lean preflight passed
all 35 runtime-plan guards; matching engine execution is pending. The failed
receipt is retained below. No CSS-only
browser frame-rate or zero-overhead claim is made here.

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

There is no generic time threshold and no Rust CSS shortcut. Actual figures
are pending the new engine and an otherwise idle measurement slot. They will
be query-path observations on this host, not first-paint, display cadence,
startup guarantees or measurements of an installed Apple browser.

The measurement compiled with all-target Clippy and `-D warnings` in 1.45
seconds; it has not executed. After the matching engine is ready, run from
`labs/demos/foafnaut/native-desktop`:

```sh
FOAFNAUT_TEST_ENGINE=/absolute/path/to/libweb-render.so \
  cargo test --locked --offline css_runtime_measure_static_startup_decision_cost \
    -- --ignored --test-threads=1 --nocapture
```

## Prepared regressions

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
measurement of physical screen updates. The SVG checks also require an empty
diagnostic list and the actual SVG box at its CSS size below the engine-derived
chrome area. Consecutive opacity samples must increase the existing paint-only
counter without increasing the layout counter. The new assertions have compiled
but require the engine containing the document-cascade repair. `e7f83b8` predates
`documentRuntimePlan`; `7291cd24` predates the SVG repair.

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
2,299,220 KiB, preserving the 7,218 production cache artifacts. The matching native rerun must
then establish actual drawing, geometry, animation and layout reuse for the URL
and selected-file paths; those outcomes are not inferred from these source
theorems.

For the expanded Rust fixture source, desktop formatting and all-target Clippy
with `-D warnings` passed; Clippy reported 2.04 seconds. The ordinary desktop
suite passed 48 tests with 81 ignored and no failures (0.26 seconds of test time,
3.43 seconds of compilation). This compiles the ignored engine tests; it does
not execute their SVG assertions or the startup measurement.

The shared Lean operation is available to the iPhone, iPad and macOS engine
hosts. This slice connects the Rust desktop startup/resize path. It does not
establish complete UIKit wiring, installed-device animation, full migration
acceptance, or the 55 Hz result sought for normal browser pages.
