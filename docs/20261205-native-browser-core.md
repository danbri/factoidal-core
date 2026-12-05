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
| `labs/demos/foafnaut/native-core` | Owned engine sessions/replies, loading continuations, document inputs, runtime preferences, binary frames, browser chrome/history/tab/link transport, selection/context-menu transport, first-frame input and presentation receipts | Desktop uses the shared browser controller, loading and document inputs; desktop and UIKit use the shared session/renderer foundation. No window, network backend, GPU backend or dynamic loader dependency |
| `labs/demos/foafnaut/native-renderer` | The existing GPU executor, compositor, texture cache, shader and device-plan execution | Desktop and UIKit, via explicit backend features |
| `native-desktop` | Current desktop browser orchestration, dynamic linkage and desktop I/O adapters | Linux and macOS |
| `tools/ios/view-host` and UIKit adapter | Static linkage, native view/surface, touch, lifecycle and device effects | Existing iPhone/iPad host |

The renderer calls a small `RenderEngine` interface to obtain the Lean render
plan. The platform adapter supplies the matching static or dynamic engine.
UIKit no longer imports `gpu.rs` and `layers.rs` from inside the desktop
application through `#[path]`. The renderer's Metal, Vulkan, GLES and DX12
features are opt-in; a backend feature alone is not a finished platform port.

The browser controller, loading continuation and document request inputs are
shared. Complete asynchronous document ownership, tab application and platform
effects still have further extraction work. The common Lean UI already exists,
but each host adapter and installed acceptance must be checked separately.

## Divergences addressed in this revision

### Browser frames now use the phone's binary transport

The desktop's production page and Console render calls previously requested
the full JSON scene, then deserialised its floating-point words. They now
call `web_session_call_bin` through the shared session owner. The packet
decoder borrows sections under an allocation guard; it supports arbitrary
section counts and checks lengths before allocating the section table.

Desktop `Document::prepared_request` delegates to the portable
`DocumentInputs` augmentation for both transports. It preserves syntax, remote resources, failed resources,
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

### A shared navigation controller, with explicit host capabilities

`native-core::navigation::Browser` now carries the existing native address,
history, tab routing, pending-navigation generation, presented link-frame,
selection and press-ownership transport. Context-menu and selection replies
move with it. Desktop uses the shared implementation through a small adapter;
its AppKit/SDL key translation and OS effects stay in that adapter. The same
controller accepts the statically linked core `Session` used by UIKit.

`EngineQuery` abstracts the existing operation transport. `Host` supplies
platform key facts and supported native effects; Lean still chooses the
commands and routes. Unsupported hosts do not automatically advertise desktop
Console, profile or external-application capabilities. Desktop explicitly
retains those capabilities. A host's selected-file permission is an opaque
`FileGrant`: the controller can retain an existing grant through the engine's
history, but cannot construct one from a matching path or URL string.

This extraction preserves the existing requests and controller behaviour.
It does not yet connect the UIKit view or an Android activity to every returned
effect. Their touch/IME, surface, lifecycle, clipboard, file picker and
navigation loaders must call this controller, rather than acquire their own
copies of its state machine. iOS point coordinates must be converted at the
adapter boundary to the presented frame's device-coordinate convention.

### Late resources refresh the owning session's layout

A scriptless editor can create its input session before deferred images have
finished loading. Image completion previously changed the rendered document
without updating the session's retained `heldImages` layout request. A later
geometry read could therefore disagree with the page on screen.

After an image batch changes its owning document, `Tab::refresh_document_layout`
sends a presentation turn with no additional host elapsed time, the current
document resources and page viewport scale. Lean's existing `takeLayout` invalidation drops stale
layout reads. The ordinary completed-turn path retains commands, wake and
animation receipts, title and Console output. The host does not manufacture a
resize event or supply extra elapsed time for a resource update. Already-due
work may still advance the engine's clock, which the host observes in the
returned receipt. The regular presentation path continues to supply monotonic
elapsed time.

The refresh runs only for changed batches with an existing session. It does
not add work to idle frames or create a session for a static page. It constructs
the request at completion, so a previously queued value cannot restore an old
scale after a real resize. The existing session/generation ownership guard
still rejects delivery to another tab or replacement document. The shown
animation snapshot continues to change only after successful GPU presentation.

The matching-engine regression and its exact geometry comparison are recorded
in [the late-image worknote](20261205-native-late-image-layout.md).

### Scriptless CSS animation uses the same engine runtime

The combined source adds `documentRuntimePlan`, a Lean operation that asks the
existing CSS animation implementation whether the loaded document has an initial
animation. The host calls it after the ordinary script/form startup plan declines,
using the final linked/imported stylesheets and the current page viewport. A
positive answer starts the existing built-in input-only session. No author script
count is fabricated, and Rust does not parse or classify CSS.

The initial-animation test distinguishes actual animations from declarations
that create none: static pages, `animation:none`, unknown names, unmatched
selectors and initial transition-only rules keep no session. Paused, delayed or
fill effects may still need state. A real resize can introduce the first animation
through a media query, so session-free tabs reconsider the same Lean decision at
their new CSS viewport. The strict input-only source admission still applies.

The extra startup query has a cost even when it returns no session. Its proof
claims concern admission, not zero processing overhead. The six production-path
regressions now pass within the 85-case matching-engine suite, covering HTML
transform and width animation, actual URL/file SVG, final linked/imported CSS,
both backing scales and media-query activation. Five paired optimized-host
measurements retain the measured static startup cost and tails; see
[the CSS-runtime worknote](20261205-native-css-runtime.md).

### Binary layout sections include browser chrome

The phone's binary layout transport now also applies to plain browser frames
with a shell. It carries boxes, glyph runs and links as numeric and UTF-8 sections,
avoiding decimal JSON for every layout record. Production scene decoding keeps
these arrays binary. Lean supplies the same translated link regions as its
composed scene; native link-frame tokens retain their existing separate hit map.

Shell translation depends on chrome height and scroll. These frames therefore
cannot reuse the layers path's layout-section cache keyed only by layout serial
and band top. They still use the whole-answer cache, whose key includes the shell
and viewport. The source includes a composition equality and strict differential
checks of every layout record, scene word and remaining metadata. Those runtime
comparisons pass within the matching-engine suite. Five paired optimized-host
long-text measurements retain both typical decoding gains and adverse tails;
details are in [the binary-layout worknote](20261205-native-browser-layout-sections.md).

## Verification and provenance

The complete native engine build passed on 2026-12-05 at 18:16:24 UTC for
clean published commit `e7f83b8b58415bdee803258e8b1551306af577b0`, tree
`78edff911eb86f1b8d53084aa7e835a22a91e303`. That library contains the branch's
Lean input and Console changes. Its source witness, runtime build gates and
package hashes are recorded below. The input, Console and controller
integration results against that library are recorded separately from the
earlier base-engine results and the subsequent CSS/binary-layout additions.

Source-level checks have run in an isolated Linux checkout with Rust 1.100.1
and Lean 4.33.1. The initial real-engine transport/animation checks used the
published engine from base revision
`73ff37dea4a803b937bdfbfb84ea6f49ad49c8d3`, verified against its release
build-info file:

```
libweb-render.so SHA-256
7879c16bb8b0fc490357432e395952e0e2aca7fe2874182c941fae7a2f5e7b3b
```

That base engine tests the new Rust caller against the existing ABI. It does
not contain this branch's new Lean input/Console code; those results remain
distinct from the branch engine build and its integration receipts.

The local receipts below record the first published slice. Later proof and
admission-source checks are recorded separately from that revision's CI.

| Local check | Observed result |
| --- | --- |
| Portable core format, Clippy with warnings denied, tests | Pass; 22 tests, none ignored |
| Shared Vulkan renderer format, Clippy with warnings denied, tests | Pass; 28 tests, 10 real-adapter tests explicitly ignored |
| Desktop format and all-target Clippy with warnings denied | Pass |
| Desktop tests independent of an engine | 47 passed; 61 engine/GPU-dependent tests not run by that command |
| Desktop engine-dependent tests with the verified base engine and streaming ABI | 59 passed, 0 failed; the 2 GPU/picture-run tests were excluded |
| Android `aarch64-linux-android`, portable core and Vulkan renderer | Both locked target checks passed; no NDK/app linkage |
| `tools/ios/test_phone.py` and source collection | 86 checks passed; the published revision's 40 required and 1 optional host files were read from git blobs and hashed; both shared crates and their lockfiles are included, with no desktop-source import |
| Changed Lean `WebConsole` and `WebGesture` | Typechecked; 21 and 26 guards, respectively; axiom reports recorded in their notes |
| Host policy audit | 125 host runtime files, 689 recorded policy sites, 0 errors |

The engine-dependent suite exposed a stale existing tab-close assertion:
it expected `about:blank` for the new-tab page that the same fixture had
already checked as `foafnaut:newtab`. The assertion now follows that
existing tab identity; the browser's tab behavior was not changed for it.

### Published platform CI receipt

The [native Rust workflow run](https://github.com/danbri/factoidal-core/actions/runs/47548350038)
completed successfully on 2026-12-05 for published commit
`e7f83b8b58415bdee803258e8b1551306af577b0`, including the default-input
session and final Float16 proof changes.

| Platform job | Checks that actually passed |
| --- | --- |
| [Ubuntu 24.04](https://github.com/danbri/factoidal-core/actions/runs/47548350038/job/145762033328) | Core, Vulkan renderer and desktop formatting, lint and tests; locked `aarch64-linux-android` compilation of the core and Vulkan renderer |
| [macOS 15](https://github.com/danbri/factoidal-core/actions/runs/47548350038/job/145762033314) | Core, Metal renderer and desktop formatting, lint and tests |
| [iPhone/iPad targets on macOS](https://github.com/danbri/factoidal-core/actions/runs/47548350038/job/145762032995) | Locked UIKit Rust host checks for `aarch64-apple-ios` and `aarch64-apple-ios-sim`, including the shared core and renderer dependencies |

The phone host collector was run again at `e7f83b8b`: its 40 required and
1 optional file were read from committed git blobs and SHA-256 checked.
All 41 match the previously verified host closure, including both shared
crates and lockfiles, with no dependency on desktop source files.

The [earlier native Rust run](https://github.com/danbri/factoidal-core/actions/runs/47546315841),
[npm/dataflow](https://github.com/danbri/factoidal-core/actions/runs/47546315880),
[assurance](https://github.com/danbri/factoidal-core/actions/runs/47546315878) and
[AES](https://github.com/danbri/factoidal-core/actions/runs/47546315916) workflows
completed successfully for the first published slice,
`73f4e931e7b18c74e8c0e411720fc49a73fcbc49`, tree
`9066c14c9e69653550726a1354a974e67cc1df4d`. Its tree equals the local
`fa8b474bd194666a4afe5019d1eb2f844e9a3ca5` receipt; publication changed
commit metadata. Those earlier receipts precede the subsequent default-input
session and Float16 proof changes.

The same-revision
[full Lean CI job](https://github.com/danbri/factoidal-core/actions/runs/47548350076/job/145762122419)
completed successfully, as checked at 18:29:41 UTC. The Lean corpus build,
scoped query-grant check, escape-hatch audit, claims check, safety scan,
QT4 runner/native-dispatch build, XML routing/date/resource-base regressions,
compiled recursion/replacement gates and subsequent conformance stages passed.

The Rust checks do not link the Lean engine into a UIKit/Android app, install
a browser, or measure a display. The real-adapter renderer tests remain
explicitly ignored by the ordinary test command. The phone source collector
does follow the new Cargo path dependencies without a second manual list of
renderer/core files. The separate `verify-lean4` workflow does not trigger
on lab Lean changes, so green Rust jobs leave the exact-branch engine and
lab-guard build as a separate gate.

### Native engine build receipt

The first full branch engine attempt reached the formal dependency build
and stopped before the lab pass on the unchanged `Prim.Float16` exhaustive
kernel proof. Its source at the first published revision has SHA-256
`5abe61458cadb120bffc7485a175b091fabe3e120d2a6ba3cf72fbce37813706`.
Isolating that one target established a resource limit, with no theorem
failure reported:

| Isolated Float16 check | Observed result |
| --- | --- |
| 4 GiB virtual cap, 16 MiB thread stacks | Out of memory after 11.7 s; peak child RSS 2,377,564 KiB |
| 6 GiB virtual cap, 16 MiB thread stacks | `bad_alloc` after 13.2 s; peak child RSS 2,647,980 KiB |
| 8 GiB virtual cap, 16 MiB thread stacks | Process killed after 27.4 s; peak child RSS 4,556,616 KiB, with Lake itself holding about 844,712 KiB |

Serial elaboration did not resolve the 4 GiB case. A subsequent
[proof-only repair](20261205-float16-proof-blocks.md) checks the same 65,536
patterns in separate kernel-checked blocks. Its full source check passed in
41.69 s at 656,820 KiB peak RSS; all 66 axiom reports were empty and all nine
original guards passed. The public theorem statements and executable
conversion definitions are unchanged. Compilation through the repository's
production setup, including `.olean`, `.ilean` and generated C outputs,
then passed in 42.23 s at 666,392 KiB peak RSS under a 4 GiB address-space
cap. Importing that fresh module confirmed empty axiom lists for both
public theorems. The subsequent stock Lake build also exposed parallel
declaration creation under the normal compiler settings. A scoped
`Elab.async=false` option around the 64 blocks and aggregate theorem now
serializes those reductions, restoring the default before `nan_all` and
the guards. Normal `lake build L4Factoidal.Prim.Float16` then passed in
44.77 s at 846,772 KiB peak child RSS (including Lake), under the same
4 GiB address-space cap and 16 MiB stacks, with no compiler-worker or
async command-line override. Both public theorems again reported no axioms
when imported from that final build. The successful complete engine build
below uses this final scoped proof repair.

The exact-source probe of the subsequent default-input admission changes
passed 20 guards and eight theorem checks in 0.644 s at 858,460 KiB peak
RSS, under a 4 GiB cap. Its reported axioms were confined to `propext`,
`Classical.choice` and `Quot.sound`. This narrow extracted-source probe
does not replace compiling the complete lab modules or exercising the
new operations through the linked engine.

The native runtime prerequisite also completed: the matching
Lean 4.33.1 GMP-free runtime compiled and linked with clang 19/libc++, passed
the symbol/TLS checks, and passed the `cstr_to_nat` differential test on
1,021 texts with zero mismatches. The successful full build reused this
runtime archive and the already completed formal artifacts. The unchanged
`Rendering.Layout` C object took 682 s in the earlier Lake pass; the distinct
native object, compiled with the production no-heartbeat flags, completed
in about 736 s during the successful native pass.

The build environment exported `LEAN_STACK_SIZE_KB=16384`; otherwise this
Lean release reserves 1 GiB per worker stack, which caused the earlier
process/thread failures under a virtual-memory cap. The full retry used an
8 GiB address-space cap, `COMPILE_JOBS=2`, `LAB_SKIP=1` and `LAB_TESTS=1`,
with the sources frozen for the entire pass. It ran from 17:32:03 to
18:16:24 UTC: 44 minutes 21 seconds, including previously completed formal
and runtime artifacts reused from the bounded attempts above. This is build
elapsed time, not a rendering-performance measurement.

| Complete branch build gate | Observed result |
| --- | --- |
| All 62 lab engine modules, including `WebRenderScript`, `WebGesture`, `WebScripts`, `WebConsole` and `WebDocument` | Compiled successfully through the complete production dependency path |
| Lab and native HTTP hygiene ratchets | Passed; 62 lab modules, with 625 formal modules in the base closure and 627 in the native HTTP closure; counts are included in the witness |
| Lean lab tests | All 17 test files passed, including `WebDocumentTests` and the SVG/HTML/script/font/image checks |
| Native CPU raster differential tests | 16 passed, 0 failed |
| Native HTTP and streaming HTTP ABI transcripts | Both passed, including exchange lifetime checks |
| Native shared-library linkage | No GNU MP symbols; dynamic dependencies confined to C-library components; no Lean compiler/meta initializer symbols |
| Paint budgets | `default.html`: 703 items, 19,668 floats; `status.html`: 14,966 items, 418,792 floats; both passed |
| Linux shared-library size | 84,903,944 bytes; the separate binary gate passed its symbol check, but there is no recorded Linux size ceiling |

The engine's own build facts identify version `0.42.0`, commit
`e7f83b8b58415bdee803258e8b1551306af577b0`, `dirty=false` and
`release=false`. The source witness records an empty working tree and
`nativeProducedAfterCurrentC=true`. After completion, all 2,787 tracked
source hashes captured before the build still matched; all 707 witness
source hashes and 692 generated-C hashes were also rechecked.

```
libweb-render.so SHA-256
8c591649116033c7a87a7fab7536fcd1b95589ca926fdb52c9a8c17b0f0229a4

source-witness.json SHA-256
0a88e91fbd191d0a6a73014e7489e2e3bde6a2c96fc8312a5e9de4404bdb6744

complete build.log SHA-256
78f037535a6849b54d2634f9bab2ab24a8544c6b6d053739b951281d0cd6e43a
```

The local test package is
`/workspace/scratch/8ef2949b0563/branch-engine-e7f83b8/`. It contains the
new library, actual copies of all 38 bundled font files rehashed against the
Lean catalogue, `engine-build.txt`, `source-witness.json`,
`verification-receipt.json`, the source-start snapshot and the complete
build log. It does not substitute the earlier base engine. The separate
package preserves the adjacent font directory required by the Rust loader
without placing a directory into the build script's engine-file witness.

After witness generation, one zero-byte temporary olean left by the earlier
failed build was moved outside the artifact tree. All 2,673 genuine
olean/trace/hash and native artifact files were checked byte-for-byte and
timestamp-identical across that move. The formal fingerprint now resolves,
and the native Layout and JS interpreter objects satisfy the existing
reuse rules for a later lab-only change. No cache hashes or fingerprint
records were written by hand.

All seven new input-session tests passed against this exact packaged library.
The late-image regression then passed both the ordinary and changed-scale
sequences. With the shared navigation extraction and late-image repair applied,
the full applicable ignored desktop suite ran 68 tests: 67 passed and the new
Console test failed. That test requested an unsupported `close` action; the
production browser uses `toggle`. Correcting that single test request made the
focused Console test pass, with all deduplication, per-tab and reopen assertions
retained. No production Console or Lean change was needed. The two GPU/picture
tests were excluded, and this is a suite plus focused-rerun receipt, not a
second all-green full run.

The subsequent combined Rust checkout, including CSS startup and binary layout
sections, passes desktop all-target Clippy with warnings denied and 48 ordinary
tests; 78 engine/GPU/measurement tests were explicitly ignored by that command.
One additional ignored startup-cost measurement was then added and passed
all-target Clippy; it was not executed against the preceding engine.
The extracted shared controller passes core formatting, all-target Clippy,
all 29 core tests and a locked offline `aarch64-linux-android` target check.
The combined checkout still needs a newly built matching engine for the new
operations and layout contract. Installed iPhone, iPad and macOS behaviour and
the historical 55 Hz result remain separate acceptance gates.

The combined Lean source passed a focused preflight in a separate output tree:
`WebRenderScript`, `WebScripts`, `WebAudioRun` and `WebDocument` compiled against
the unchanged formal dependencies, then all 23 `WebRuntimePlanTests` guards
passed. The four new CSS theorems and `plainLayoutSections_compose` reported only
`propext`, `Classical.choice` and `Quot.sound`. The full module pass used an
8 GiB address-space cap, one compiler worker and 16 MiB stacks; it took 36.55 s
at 2,301,104 KiB peak child RSS. A test-only retry corrected a scale fixture:
native 2x supplies both `zoomUnit=200` and `textScalePercent=200`; setting only
the former also applies 50% relative page zoom. Both meanings now have guards.
All 7,220 protected production build files remained byte- and timestamp-identical.
This verifies the source changes without substituting the scratch outputs for
the next exact-source native library.

### Published candidate 7291cd2: build, platform and runtime receipts

The combined candidate was published as
`7291cd24b970f022dec3e950b5b8239c19a40079`, tree
`cccec1f809f334f975947b22f96f9bb5173e04f8`. Its complete native engine build
passed on 2026-12-05 from 18:40:32 to 18:48:58 UTC: **8 minutes 26 seconds**.
It used the same pinned Lean 4.33.1 toolchain, 8 GiB address-space cap,
16 MiB stacks, two C workers, `LAB_SKIP=1` and `LAB_TESTS=1` as the successful
preceding build. The log confirms that 656 unchanged C objects were reused,
including the expensive Layout and JS interpreter objects.

All 18 registered lab test files passed, including all 23 new runtime-plan
guards. Both hygiene ratchets passed with unchanged counts. Native CPU raster
checks passed 16/16; native HTTP and streaming HTTP exchange/lifetime
transcripts passed; no-GMP and self-contained library checks passed. Both
paint-budget fixtures retained their previous passing counts. The separate
binary gate found no Lean compiler/meta initializer symbols; Linux still has
no recorded binary-size ceiling.

The resulting library is **84,907,248 bytes**, with build facts naming
`7291cd24…`, `dirty=false` and `release=false`. The source witness records an
empty working tree and `nativeProducedAfterCurrentC=true`. All 2,832 hashes
in the start snapshot were rechecked after the build; this snapshot covers
all tracked `.lean` files and the engine's `tools/wasmvm/quickjs/prelude.js`.
All 707 witness source hashes and 692 generated-C hashes also matched.

```
libweb-render.so SHA-256
b1ef2966098a40211861c2de9790f3f724338c81c1500dfb6af57c661adf8e14

source-witness.json SHA-256
017d58b3361d51e9583f5e095d897c55fb5cac8119e42e5f190e13c544ba6237

source-start.json SHA-256
dafed911424b12a74a6dfcdb9be2f7912c64a732a37bf151e45f72df069efd51

complete build.log SHA-256
45e54b358a001d64cc00c925b5856046d85bcda1c434d25395e3d80e43cd6764
```

The separate local package is
`/workspace/scratch/8ef2949b0563/branch-engine-7291cd2/`. It contains the
library, actual copies of all 38 bundled fonts checked against the Lean
catalogue, build facts, source witness, start snapshot, complete build log,
verification receipt and the focused preflight receipt. The preceding e7
package remains available with its original bytes and receipts.

The [native Rust CI workflow](https://github.com/danbri/factoidal-core/actions/runs/47555029935)
completed successfully for this exact published candidate:

| Platform job | Checks that passed |
| --- | --- |
| [Ubuntu 24.04](https://github.com/danbri/factoidal-core/actions/runs/47555029935/job/145783192556) | Core, Vulkan renderer and desktop checks; locked Android target compilation of both shared crates |
| [macOS 15](https://github.com/danbri/factoidal-core/actions/runs/47555029935/job/145783192656) | Core, Metal renderer and desktop checks |
| [iPhone/iPad targets](https://github.com/danbri/factoidal-core/actions/runs/47555029935/job/145783192308) | Locked UIKit Rust host compilation for both `aarch64-apple-ios` and `aarch64-apple-ios-sim`, including the shared dependencies |

The candidate's [assurance](https://github.com/danbri/factoidal-core/actions/runs/47555029992)
and [AES](https://github.com/danbri/factoidal-core/actions/runs/47555029941)
workflows also passed, as did
[npm/dataflow](https://github.com/danbri/factoidal-core/actions/runs/47555029948).
Its [full Lean corpus](https://github.com/danbri/factoidal-core/actions/runs/47555029952)
workflow was still in progress at the latest observation. These platform
receipts establish compilation and the workflow's tests, not app installation
or display timing.

The actual phone source collector read and SHA-256 checked **45 required and
1 optional committed file** at `7291cd24…`, with no desktop-source dependency.
Its five added files are the shared core's `context_menu.rs`, `navigation.rs`,
`navigation/tests.rs`, `query.rs` and `selection.rs`; `native-core/src/lib.rs`
is the only changed previously collected file. The collector's separate unit
suite passed **86/86**. This verifies source packaging of the extracted
controller; it does not build or install the UIKit application.

The first desktop integration run against this exact package reported
**72 passed and 3 failed**. The failures concern CSS startup for a standalone
SVG and exact JSON/binary scene comparisons that expose signed-zero
canonicalization while scrolling. Those failures are under investigation;
the successful build and platform checks do not make this an all-green
browser-runtime receipt. GPU/picture tests and the two measurements were
excluded from that run, and no installed-device frame-rate result is recorded.

### Published candidate 7e68e95: SVG repair and exact engine receipt

The repair candidate was published as
`7e68e95d007e2657ca1a0a3064f66d52a03eb80b`, tree
`5e3c0449691e20b7c1e6b271f175a841e840fe93`. A focused scratch preflight
checked its 18 affected lab modules and all 35 runtime-plan guards. The final
retry reused the 17 completed modules whose source and import hashes were
unchanged, then checked the corrected SVG-root proof and guard file. The new
signed-zero formatter and SVG-root theorem reports contain only the standard
`propext`, `Classical.choice` and `Quot.sound` axioms. All 7,218 protected
production build files retained their bytes and timestamps during the preflight.

The complete native engine build then passed on 2026-12-05 from 19:12:15 to
19:22:15 UTC: **10 minutes**. It used the same pinned Lean 4.33.1 toolchain,
8 GiB address-space cap, 16 MiB stacks, two C workers, `LAB_SKIP=1` and
`LAB_TESTS=1`. The build reused 641 unchanged C objects. All 18 lab test files
passed, including all 35 runtime-plan guards. Both hygiene ratchets retained
their previous counts; all 16 native CPU raster checks and both HTTP
exchange/lifetime transcripts passed. No-GMP, self-contained library and
paint-budget checks passed.

The library is **84,908,968 bytes**. Its build facts name `7e68e95d…`,
`dirty=false` and `release=false`; the source witness records an empty working
tree and `nativeProducedAfterCurrentC=true`. After the build, all 2,832 source
snapshot hashes, 707 witness source hashes and 692 generated-C hashes matched.

```
libweb-render.so SHA-256
74d6deaa0b1004c0ad3f22e12b6cbf6e995eb677e6c6206588975170d4d111f1

source-witness.json SHA-256
189ab493bfcefed930cb816f6d97857a015126007b24232dcbf95356da52dcc2

source-start.json SHA-256
5855294535dc4252358e90a88d93ece5aa973e0eb5f8c8b6ac6959c8b4a7e9c5

complete build.log SHA-256
078f9af282b4fb9d7de490f06194aa1164fcbf47e4a771bff5baca26ed24e8a6
```

The separate package is
`/workspace/scratch/8ef2949b0563/branch-engine-7e68e95/`. It contains the
library, all 38 adjacent bundled font files checked by SHA-256, build facts,
start snapshot, source witness, complete build log, focused preflight and
verification receipts. The preceding packages are preserved.

The first desktop integration suite against this exact package reported
**75 passed and 2 failed**. The preceding standalone SVG animation failure and
both strict JSON/binary scene-number comparisons now pass. Two new URL/local
SVG tests fail at the diagnostic assertion in `css_runtime_tests.rs:192`:
they require an empty array while the response field is absent or `Null`.
The diagnostic assertions were corrected to honour the optional response field
while retaining mandatory source-rectangle hits, frame motion and paint/layout
reuse checks. Both targeted URL/local SVG tests then passed against this exact
engine at 1x and 2x. The receipt is the initial **75/77 run plus a corrected 2/2
targeted rerun**, not a fresh complete 77-test run. Its test source SHA-256 is
`faa2a6a2b883c6f2d541189bdf928876698f4916b3f20dce595b136bbbc558f8`;
the local log and JSON receipt are `css-runtime-validation/url-local-svg-7e68e95.log`
and `css-runtime-validation/url-local-svg-7e68e95.json`.
GPU/picture checks and the isolated layout/CSS measurements were excluded from
the original suite run. The separate measurement receipts belong to the
[layout-sections](20261205-native-browser-layout-sections.md) and
[CSS-runtime](20261205-native-css-runtime.md) worknotes; no installed-device
frame-rate result is asserted here.

The first platform CI run for this candidate passed the Ubuntu/macOS Rust
checks and locked Android compilation of both shared crates. Its new UIKit
SDK syntax check failed on an existing unused Objective-C notification block
parameter (`note`, `BubblePopView.m:558`) with warnings denied. The following
iOS Rust target checks were therefore skipped in that run. Their earlier
successful receipts above remain attached to their earlier commits. The scoped
one-line source correction was applied for the follow-up candidate; the SDK
warning gate is unchanged.

The follow-up [platform run](https://github.com/danbri/factoidal-core/actions/runs/47560768595)
on `30cb8c247e5806a57e1acdc912aa7950f6399cfc` subsequently passed all three
jobs. The Apple mobile job executed both UIKit SDK syntax checks and the
device/Simulator Rust checks. Linux and macOS checks passed, including the
Android shared-crate target checks on Linux. This resolves the compiler
warning failure; it does not establish installed touch behaviour.

### Published candidate 7843b00: Settings execution and platform receipt

The [Settings worknote](20261205-native-runtime-settings.md) records the
complete build, proof, source-package and browser-runtime evidence for
`7843b009088a929183503532935ca0d6c1a4c535`, tree
`efb9e50e7915096b3f9a5fa09d2490680be90e9f`. Its first predecessor build at
`7fee6ad` stopped at the explicit hygiene-import gate. Adding the missing
`WebRuntimeSettings` import preserved the gate and its baseline; the failed
attempt and targeted recheck remain in that record.

The clean matching native engine built on 5 December 2026 from 19:55:00 to
20:01:40 UTC, using pinned Lean 4.33.1, an 8 GiB address-space cap, 16 MiB
stacks and two native C workers. It reused 57 lab modules and 656 native C
objects. All 19 registered lab test files passed, including 45 new Settings
guards and 35 runtime-plan guards; the 12 shared Settings guards retain their
source-matched module/preflight receipt. The 63-module hygiene counts and
ratchets, all 16 native CPU raster checks, both HTTP transcripts, native
linkage checks and paint budgets passed without relaxed gates.

| Artifact | Verified value |
| --- | --- |
| `libweb-render.so` | 84,946,488 bytes; SHA-256 `542c315d99d712569a4d2103dce999026d59ee46b63a4ae41d5cefb7d8beb4ab` |
| Source witness | SHA-256 `07435c7ff3d846f7a79d86f4d4b0323b4d77a6198f26513dccb19ed32fee7a4b` |
| Source-start snapshot | SHA-256 `7cecccc15833bc2bde8ad1edf504dcdac15db2c908716fc1b2989fc1c547de80` |
| Complete build log | SHA-256 `be0e4e0c905b4747c767831c6a341dd1024c468df571c8d35ea3323e939bdfdf` |

The separate `branch-engine-7843b00` package contains the verified library,
38 actual adjacent font files checked by SHA-256, build facts and receipts.
All 2,834 start-snapshot hashes (tracked Lean plus the engine prelude), 708
witness source hashes and 693 generated-C hashes matched after the build.
The focused preflight separately pins both embedded HTML templates. The
source witness records a clean tree and `nativeProducedAfterCurrentC=true`;
the engine facts name this exact commit, `dirty=false` and `release=false`.

The first browser suite against these bytes passed 83/85, including all prior
77 cases. Two new fixtures were invalid: a data-URI image created no pending
resource plan, and a CSS case omitted its baseline width. Correcting only
those fixtures, then rerunning the complete applicable suite, passed
**85/85 in 31.80 seconds**. The host was the exact `7843b009…` production
source plus `native-desktop/src/document/runtime_settings_tests.rs` at SHA-256
`781eb5d7e40c5da5aed94a1e59c0f9a3fcf537c34271f3cec0aead1b4ca97d36`.
The run used `FOAFNAUT_AUDIO_SINK=null`, serial engine-backed tests and the
unoptimized Rust test profile; GPU and measurement tests were excluded.
The retained receipt is `settings-browser-validation-corrected/suite.json`;
its full log SHA-256 is
`4395dd1e79e5c2f0f13248fb95eb83a0344506f0035fc7e80c0aed4ecf4183a3`.
The initial 83/85 result remains part of the verification history.

The exact-commit [native compiler workflow](https://github.com/danbri/factoidal-core/actions/runs/47562262550)
passed all three jobs: UIKit device/Simulator SDK syntax and both Apple mobile
Rust targets; Linux shared-core/Vulkan-renderer/desktop checks plus Android
compilation of both shared crates; and macOS shared-core/Metal-renderer/desktop
checks. The phone collector verified 46 required plus one optional committed
file, including `native-core/src/runtime.rs`, without a desktop source
dependency. Its 93-case suite ran at `7fee6ad`; all collector inputs and all
47 host-source blobs are identical at `7843b00`, as the package records.
These are compiler and source-packaging receipts, not installed applications.
The separate [full Lean corpus workflow](https://github.com/danbri/factoidal-core/actions/runs/47562262673)
was still in progress when this receipt was checked.

Five subsequent paired measurements used an optimized Rust host with this
same engine. The [retained dataset](20261205-native-browser-optimized-measurements.json)
and the [layout](20261205-native-browser-layout-sections.md) and
[CSS](20261205-native-css-runtime.md) worknotes retain the profiles, samples,
tail results and limits. No installed iPhone/iPad/macOS/Android interaction,
physical audio, GPU display timing or reproduction of the reported 55 Hz is
established by these CPU-side results.

### Shared loading and document inputs

The next host-only extraction moves the existing loading continuation and
document request preparation into `native-core::loading` and
`native-core::document`. The desktop buffered and streamed navigation paths
consume that continuation, while sockets, TLS, file grants, byte decoding,
stream readers and download writers remain in their adapters. JSON and binary
frames share the same prepared source/resource/runtime fields.

Retained session identities distinguish reused native handles; separate job
identities distinguish equal continuation IDs from different Lean tables.
The shared controller rejects stale replies before querying the existing
cookie envelope. Cancellation and malformed-reply errors are locally terminal,
and buffered body limits are checked before accepting a response. This adds no
Lean page or networking policy.

The combined host passes 51 core tests, 48 ordinary desktop tests and a fresh
85/85 engine-backed browser suite. It includes independent JSON/binary checks
for imported CSS and runtime-refusal notices. All 2,844 captured engine inputs
remain identical to the verified Settings build. The
[loading worknote](20261205-native-browser-loading.md) records the API,
ownership boundaries, first 84/85 fixture failure, corrected full result,
Android/compiler/collector checks and remaining platform integration.

The published loading checkpoint also passed the native compiler workflow on
Linux, macOS, both Apple mobile Rust targets and Android shared crates, with
both UIKit SDK syntax checks. Its exact phone closure has 48 required and one
optional file. A subsequent desktop-only follow-up replaces the accessibility
cache's raw session pointer with the same retained `SessionId`, so a reopened
page cannot inherit an obsolete AX tree through pointer or numeric-serial
reuse. Formatting, lint and the affected accessibility/Settings lifetime
engine regressions pass; all 49 phone files remain byte-identical. The
[lifetime receipt](20261205-native-browser-session-lifetime-checks.json)
records the checks separately from the preceding full-suite result.

## Remaining reconciliation work

The [script and sound Settings](20261205-native-runtime-settings.md) slice
now passes the complete 85-case matching-engine browser suite: one Lean
preference reducer, portable typed runtime plans, profile/memory restore,
pending-plan invalidation and per-document markers. Its selected-engine
refusal is tested without fallback. The guest loader, broader interactive
scripting-disabled policy and full mobile adapter consumption remain separate
implementation obligations, followed by installed acceptance.

1. **Complete page/chrome composition.** `WebDocument.compositeLayersFrame`
   currently receives the page scene. A native link-frame request forces a
   fallback; the successful compositor return occurs before ordinary chrome,
   scroll, splash and diagnostic metadata are attached. Removing that guard
   would lose browser behaviour. Extend the Lean composition contract to
   retain page, chrome and overlays together, then compare pictures and hit
   regions through navigation, resize, scrolling, selection and Find.
2. **Validate layout transport on installed browsers.** The binary layout
   differential and five isolated long-text measurements now pass on the
   matching Linux engine. Include the same contract in installed browser
   checks. Host decoding measurements do not establish displayed frame time.
3. **Finish host orchestration convergence.** The shared loading continuation
   and exact document inputs are now consumed by desktop. Move remaining
   tab/document/effect coordination behind the shared core while platform adapters retain windows,
   touch/IME, file grants, accessibility and lifecycle. Continue the entire
   [48-case acceptance register](20261201-foafnaut-parity-acceptance.md), using
   its historical TypeScript paths and fixtures. Source presence does not
   change an installed verification status.
4. **Complete CSS lifecycle and general scripting-off policy.** Standalone
   editing has a Lean-admitted lazy session and matching-engine regressions.
   CSS startup now has a decision using completed stylesheets and the current
   page viewport; its six linked-engine cases pass, including actual URL and
   selected-file SVG at both scales. Reduce the measured static-startup cost
   through Lean-owned retained decisions. The strict input-only mode
   deliberately refuses author code and frame owners, so it does not yet implement
   general interactive browsing with scripting disabled. Hover/state changes that introduce
   the first animation also need a runtime lifecycle decision.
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
