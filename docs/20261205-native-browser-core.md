# Common native browser: reconciling UX and the phone renderer

Branch: `wip/bubblewrap-native-ui-reconciliation`, based on
`73ff37dea4a803b937bdfbfb84ea6f49ad49c8d3`.

This continues [#1233](https://github.com/danbri/factoidal-core/issues/1233)
and [#1338](https://github.com/danbri/factoidal-core/issues/1338). The target
is the existing browser, retaining the pre-demo Deno UX while its host work
moves to Lean and Rust. The same core must underpin iPhone, iPad, macOS,
Android, Linux and subsequent ports. The phone demo supplies reusable engine
and rendering improvements; its measurements are not browser acceptance.

## Ownership and source layout

| Component | Responsibility | Consumers |
| --- | --- | --- |
| Existing Lean `WebDocument`, `WebShell`, `WebGesture`, `WebConsole`, `WebScripts` and imported browser modules | Document semantics, UI, navigation decisions, hit regions, animation eligibility, resource policy and scheduling receipts | Every host through the same engine ABI |
| `labs/demos/foafnaut/native-core` | Owned C engine sessions/replies, binary frame transport, first-frame input transport, monotonic presentation clock and retained animation receipts | Desktop and UIKit; no window, network, GPU backend or dynamic loader dependency |
| `labs/demos/foafnaut/native-renderer` | The existing GPU executor, compositor, texture cache, shader and device-plan execution | Desktop and UIKit, via explicit backend features |
| `native-desktop` | Current desktop browser orchestration, dynamic linkage and desktop I/O adapters | Linux and macOS |
| `tools/ios/view-host` and UIKit adapter | Static linkage, native view/surface, touch, lifecycle and device effects | Existing iPhone/iPad host |

The renderer calls a small `RenderEngine` interface to obtain the Lean render
plan. The platform adapter supplies the matching static or dynamic engine.
UIKit no longer imports `gpu.rs` and `layers.rs` from inside the desktop
application through `#[path]`. The renderer's Metal, Vulkan, GLES and DX12
features are opt-in; a backend feature alone is not a finished platform port.

Desktop navigation/tab orchestration and platform effects still have further
extraction work. The common Lean UI already exists, but the host-specific
integration and installed acceptance must be checked separately.

## Divergences addressed in this revision

### Browser frames now use the phone's binary transport

The desktop's production page and Console render calls previously requested
the full JSON scene, then deserialised its floating-point words. They now
call `web_session_call_bin` through the shared session owner. The packet
decoder borrows sections under an allocation guard; it supports arbitrary
section counts and checks lengths before allocating the section table.

`Document::prepared_request` remains the common request augmentation for
both transports. It preserves syntax, remote resources, failed resources,
held images, imported stylesheets, fonts and the image viewport. The complete
frame header remains available to the browser: chrome, scroll, selection,
Find, diagnostics, splash, accessibility inputs and native link-frame
receipts are not discarded with the old JSON scene arrays.

The binary differential test uses independent sessions receiving the same
requests. It compares HTML text, forms and mixed HTML/SVG, at backing scales
1 and 2, for initial/repeated paint, wheel movement, Find, selection, splash
and resize: **42 comparisons**, including exact scene words and metadata.
It also queries the issued hit frames. This establishes request/transport
equivalence, not installed pixel or interaction acceptance.

That test exposed an existing JSON rounding problem: `466.18080139160156`
was parsed one binary64 step too high by the default serde_json parser, then
rounded to the wrong binary32 neighbour. The shared dependency now enables
`float_roundtrip`, and the strict comparator remains exact. See
[the numeric receipt](20261205-native-frame-number-parity.md).

### Presentation and animation values reach the browser

The desktop previously advanced page scripts but did not forward the
`animated` receipt or `timelineMs` field used by the phone. The common
`ScriptPresentation` transport now retains animation values, maps elapsed
monotonic time to the engine clock, and carries the engine's `nextWake`.
The desktop runs an initial presentation turn before rendering, then follows
engine wakes. It reports its frame-time capability with `compositor:true`
and passes `timelineMs` on ordinary browser renders.

Lean still decides whether animations can use a compositor snapshot. When
an animation requires layout, the browser forwards the engine's sampled
`animated` values. A turn omitting those values keeps the last sample;
an explicit empty array clears it. Unchanged turns do not request full
command replay. Input, timer and network replies retain their existing
engine continuation path.

The new engine integration test runs three cases through 65 display steps
each: HTML transform with text, SVG opacity inside HTML, and HTML width
animation. All retain browser chrome and issued native link frames. It
checks that the middle and later scenes change for both compositor and
layout paths. The shown sample is retained only after successful GPU
presentation and reused by scripted `nodeAt` hit testing, so drawing and
pointer targeting use the same animation inputs. It does not measure a
real display or a frame-rate target.

### First input and Console details return to Lean

The old desktop startup loop drained initial events while keeping only
resize events. A failed/no-drawable first render could also leave input
without a usable presented hit frame. The recovered Lean reducer keeps
the first press and ordered input behind it until presentation, while
allowing lifecycle events through. The shared Rust adapter preserves
coordinates, flags and queue timestamps, and drains held events even when
the next OS batch is empty. Queue limits/refusal diagnostics are in Lean.
The steady-state path does not add an engine round-trip.

Console system diagnostics are deduplicated in Lean while repeated page
logs remain repeated. Optional feature/location information is retained.
The rolling bound remains the current engine's 500 entries, rather than
silently reinstating the old TypeScript storage policy.

Proof statements, source provenance, checks and their limits are in
[the input record](20261205-native-first-frame-input.md) and
[the Console record](20261205-native-console-diagnostics.md).

## Verification and provenance

Source-level checks have run in an isolated Linux checkout with Rust 1.100.1
and Lean 4.33.1. The initial real-engine transport/animation checks used the
published engine from the exact base revision above, verified against the
release build-info file:

```
libweb-render.so SHA-256
7879c16bb8b0fc490357432e395952e0e2aca7fe2874182c941fae7a2f5e7b3b
```

That engine tests the new Rust caller against the existing ABI. It does not
contain this branch's new Lean input/Console code; the branch engine build
and those integration receipts must be recorded independently.

| Local check | Observed result |
| --- | --- |
| Portable core format, Clippy with warnings denied, tests | Pass; 22 tests, none ignored |
| Shared Vulkan renderer format, Clippy with warnings denied, tests | Pass; 28 tests, 10 real-adapter tests explicitly ignored |
| Desktop format and all-target Clippy with warnings denied | Pass |
| Desktop tests independent of an engine | 47 passed; 61 engine/GPU-dependent tests not run by that command |
| Desktop engine-dependent tests with the verified base engine and streaming ABI | 59 passed, 0 failed; the 2 GPU/picture-run tests were excluded |
| Android `aarch64-linux-android`, portable core and Vulkan renderer | Both locked target checks passed; no NDK/app linkage |
| `tools/ios/test_phone.py` and source collection | 86 checks passed; new Cargo path dependencies found |
| Changed Lean `WebConsole` and `WebGesture` | Typechecked; 21 and 26 guards, respectively; axiom reports recorded in their notes |
| Host policy audit | 125 host runtime files, 689 recorded policy sites, 0 errors |

The engine-dependent suite exposed a stale existing tab-close assertion:
it expected `about:blank` for the new-tab page that the same fixture had
already checked as `foafnaut:newtab`. The assertion now follows that
existing tab identity; the browser's tab behavior was not changed for it.

The native Rust workflow now includes Linux/macOS core, renderer and desktop
checks; Android core and Vulkan renderer compilation; and iOS
device/Simulator Rust host target checks. Target compilation does not establish a linked UIKit/Android app,
installed browser parity, or mobile performance. The phone source collector
follows the new Cargo path dependencies without a hand-maintained file list.

## Remaining reconciliation work

1. **Complete page/chrome composition.** `WebDocument.compositeLayersFrame`
   currently receives the page scene. A native link-frame request forces a
   fallback; the successful compositor return occurs before ordinary chrome,
   scroll, splash and diagnostic metadata are attached. Removing that guard
   would lose browser behaviour. Extend the Lean composition contract to
   retain page, chrome and overlays together, then compare pictures and hit
   regions through navigation, resize, scrolling, selection and Find.
2. **Carry the layout metadata improvement to browser frames.** Phone frames
   use binary boxes/glyph-run sections. The plain frame path currently enables
   those sections only with no shell. Extending that contract to chrome-bearing
   browser frames is a direct candidate for long-text/ordinary HTML gains.
3. **Finish host orchestration convergence.** Move reusable tab/document/effect
   coordination behind the shared core while platform adapters retain windows,
   touch/IME, file grants, accessibility and lifecycle. Continue the entire
   [48-case acceptance register](20261201-foafnaut-parity-acceptance.md), using
   its historical TypeScript paths and fixtures. Source presence does not
   change an installed verification status.
4. **Default editing and CSS-only document startup.** Native script planning currently starts a
   session for scripts/handlers or forms. There is no pre-session CSS-animation
   receipt, and the description is computed before external stylesheets arrive.
   A Lean-owned document-runtime plan must consider the completed stylesheet
   set while keeping animation/session need separate from permission to execute
   scripts. Standalone inputs and editing hosts also fall outside the native
   form hint. The old Deno path lazily starts their session on first input;
   its CSS-only initial-load gap is not evidence of correct load-time behaviour.
5. **Installed platform and performance checks.** Use the existing browsers
   on iPhone, iPad and macOS, and the common Linux path; add the Android surface,
   lifecycle and text-input adapter against the same core. Compare the ordinary
   URL-loaded ident with the bundled demo using identical payload, engine,
   viewport, resolution and activation state. Record distributions, missed
   deadlines, memory, first play/replay, audio and thermal state. The historical
   55 Hz result has not been reproduced by this branch.

These are implementation and acceptance gates for the same browser. No main
merge, release, mobile installation or new performance result is implied by
this branch's source changes.

The [source coverage audit](20261205-native-ux-coverage-audit.md) maps all 44
still-open acceptance rows to current source and concrete missing behaviour.
It recognises already implemented native work while preserving the separate
installed verification requirement.
