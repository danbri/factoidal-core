# Browser page/chrome compositor: bounded implementation plan

5 December 2026. Statements and design recorded before implementation on the native reconciliation
branch at `9224b04bb721bdd6e2a7b0dbdac67e845c44ac41`. The implementation at
`249f90d0fad4123609d9a3a1367f6c06543a7ec6` now has a matching 20-root engine
build, 87 passing browser runtime tests and passing native platform compiler
checks. The [validation record](../20261205-browser-compositor-validation.md)
contains the complete CPU comparison and paired-measurement results, resource
failures and their corrections. Results identify their exact source digests;
installed application and GPU presentation evidence remain separate.
Item: <https://github.com/danbri/factoidal-core/issues/1383>; this advances the
incremental/full equivalence area of
[the existing theorem pipeline](https://github.com/danbri/factoidal-core/issues/513).

## Observed blocker

At the recorded base, `WebDocument.answerWith` gives `compositeLayersFrame` the unpatched
page `laid.scene`. It passes `!marks.isEmpty || nativeFrame.isSome` as `marks`.
The native browser's hit-frame request therefore forces plain fallback. Merely
removing that condition would lose chrome, page clipping and scroll placement.
The successful composite branch also returns before native link issuance,
`scrollPosition`, splash, diagnostics, next zoom and layout metadata are attached.

`WebLayers.frameOf` identifies its tree and unchecked same-slice raster reuse by
layout serial. That is insufficient once the scene contains chrome: theme,
address, tab state, collapse, scroll and scroll-indicator changes can happen
without a new page layout. Replacing the tree alone would still allow stale
chrome raster reuse under the same serial/layer/slice tuple.

## Chosen scope

Enable ordinary unmarked browser frames with existing SVG paint targets to use
actual page layers **with their chrome and page clip**. Those targets can occur
in a standalone SVG document or in an HTML document with text and HTML links.
Pure HTML transforms retain the existing layout path; adding their own layer
targets requires a separate paint/layout contract. Keep selection, Find highlights and active
splash on the defined plain fallback. Keep isolation, general clips, budget,
thermal and raster refusal fallbacks. This preserves those interactions; it
does not claim that every browser frame becomes a layered frame.

Keep `lean-composite-v1`, the externally reported layout serial and the raw
shell-free phone scene/cache semantics. No Rust page geometry or UI drawing is
introduced. The existing renderer can carry additional indexed sections and
browser header fields; shared_frames owns the Rust enum/presentation changes.

## Lean source changes

### 1. Share outer visual preparation, without pruning animated bases

Extract the common decoration/composition part of `plainArtifact`: append marks
and `WebShell.scrollIndicator`, then use `WebShell.compose` for page placement,
the page clip and chrome. The helper does not prune or patch the page.

The plain path continues supplying its already painted page after its existing
`nearNodes` optimisation and then `WebPaint.cull`. The layer path supplies the
**whole unpatched base tree** from `laid.scene`; `WebLayers` applies paint values
once through its existing layer plan. Applying `nearNodes` to that base could
discard a target whose base is offscreen but whose animation brings it into
view. Applying the painted scene and paint values together would double-apply
animation. Both are prohibited by this design.

The complete chrome/page base scene is retained in one optional entry. Its
exact typed key contains the positive `laid.serial`, the complete post-scroll
`WebShell.Shell`, full device width/height, `scrollContent` used by the indicator
and `holds.fontNames` used by the address font. Mapping/page geometry belong to
the layout serial; zero-serial uncached layouts are never cache hits. No hash
or partial shell key is used. A changed key gets a monotonically fresh view ID.
Only the latest entry is retained, so A→B→A gets another ID. A shell-free layered
render clears this browser entry and uses view ID zero. A marks frame resolves
the same browser view before fallback, so it cannot erase a refusal for that
view. Pages with no paint targets avoid constructing a browser layer scene.

### 2. Pair layout and view identities inside WebLayers

Add `Input.view : Nat := 0` and `Raster.view : Nat := 0`, internal only. Keep
`Raster.serial` and its JSON meaning unchanged. The tree key becomes
`(layoutSerial, viewId)`. Unchecked same-slice reuse requires both identities,
layer and slice. Refusal records also carry both identities, because layer
indices can differ after chrome changes. Cross-view reuse goes through the
existing same-name, bounds/scale and exact sub-scene byte comparison, just as
cross-layout reuse does now. Retained rasters are updated to the current view
only after that check. Release/budget logic remains the existing bounded array
logic; do not clear held rasters without accounting for their host release.

The shell-free phone path supplies zero and its existing page scene/serial;
all of its retained rasters have zero. This preserves its cache decisions and
wire serials. No unbounded map of browser views is introduced.

### 3. Common browser metadata and native hit finalisation

Both a successful composite outcome and the existing plain/fallback outcome
must reach the current finalisation tail. Remove the early composite return.
Issue `NativeLinkFrames` from the already **painted** `scene` using the existing
`plainLinkRegions scene shell width`; this preserves the exact reference hit
geometry, previous-presented token retention and native link omission from
inline layout. Do not generate links from the unpatched layer base or textures.

Attach `webRender` metadata on browser composite requests (shell, native link
frame or explicit layout-section request), using the existing font header,
page-relative boxes/glyphs and translated links. Raw phone requests with none
of those fields need not start copying a layout they did not previously use.
When `layoutSections:true`, call the existing `WebRender.layoutSections`, with
the same zero-band link operation as the current plain path. Append its two
arrays at the **current section count**, after all raster/pixel/op sections,
and reference those exact indices. Existing section indices remain unchanged.
Without sections, use `WebRender.layoutJSON` on the same metadata inputs.

Run both outcomes through the existing wrappers for diagnostics, font wants,
scroll, optional splash state, compositor wake time, native animation and next
zoom. Outer `withFrameClass` remains unchanged. Non-render operations already
return earlier from the painted layout: nodeAt, selection, Find, accessibility
and print keep that path. The old two-band `layers:true` protocol is untouched.

Native hit tokens and metadata still commit only when the host reports a frame
shown. A generated composite answer is not a presentation. Shared_frames is
repairing the renderer's separate `compositeSame`/NoDrawable receipt issue.

## Tests and boundaries

Root coordinates the sole Lean slot and matching engine build. Apple prepares
the CPU composite/reference harness; shared_frames owns Rust transport and
presentation. Before this can be called complete:

- Compile affected lab modules, focused guards and new axiom reports, retaining
  all existing hygiene roots and thresholds.
- Compare complete composite CPU pictures against the plain reference in
  independent sessions at 1×/2×, with actual browser chrome. Cover static chrome
  around an animated SVG, viewport and chrome-height boundaries, scroll and
  clamping, theme/address/tab/loading changes, and an offscreen-base target that
  animates into view. Retain the existing documented compositor pixel criterion;
  do not invent a broad tolerance to make a failed picture pass.
- Compare native hit tokens/results and layout records with the plain path at
  the sampled frame, plus diagnostics/scroll/wake/zoom/splash metadata. Exercise
  layout sections when there are zero new rasters, several new rasters and CPU
  pixel sections, so append indices are not accidentally hard-coded.
- Require a successful composite frame followed by a repeated frame, and
  same-layout A→B→A shell/scroll/font changes. Verify changed chrome is not
  `compositeSame` and old raster bytes cannot survive unchecked. Test cross-view
  exact-byte reuse and refusal records with equal layer indices.
- Retain explicit plain fallback and working selection/Find/splash, isolation,
  general clips and budget refusals. Resume composition correctly after those
  fallbacks. Test previous native link-token retention through failed/no drawable
  presentation and same-picture logical commits in the Rust controller.
- Re-run the existing shell-free phone replay against the new engine and
  inspect the view-zero cache/wire identity boundary. Installed iPhone/iPad/Mac
  pictures, input, cadence, thermal state and the historical 55 Hz comparison
  remain separate acceptance evidence.

## Tractability

This is a contained two-module Lean change plus focused guards/host tests. It
reuses the current compositor and does not need new shaders, blend policy,
isolation or clip support. Source implementation and matching-engine acceptance
are tractable in this continuation. The largest risks are complete view-key
construction, preserving the raw phone default, full packet section indices
and distinguishing generated from actually presented frames. No speedup is
claimed until the same workload is measured on the integrated candidate.

## Proposed Lean statements and existing lemmas

These statements were recorded before implementation. They now match the checked
helpers; the focused axiom reports and their limits are recorded below.
Item: <https://github.com/danbri/factoidal-core/issues/1383> ([theorem pipeline](https://github.com/danbri/factoidal-core/issues/513)).

## Existing lemmas found

`tools/lean-lemma-index.py --kind theorem
'split_reassemble|frame_opacity_zero|valid_translation|rasterBytes_le|hitLink_band|moveLinks_getElem'`
searches the formal tree without a Lean build; output is retained in
`prior-lemma-search.log`. The script does not index labs, so lab declarations
were also inspected with `rg` and their full source read.

| Existing declaration | Reuse and limit |
| --- | --- |
| `Rendering.Layers.split_reassemble` | Base-tree leaves, order, transforms and clips match `Node.lowerList` exactly. It explicitly does **not** prove frame op order or animated/pixel equality. |
| `Rendering.Layers.frame_opacity_zero` | Zero effective opacity produces no op for the relevant layer. Keep current renderer conditions. |
| `Rendering.Layers.valid_translation` | Existing full-raster validity under translation; does not cover arbitrary viewport-cropped raster reuse. |
| `Rendering.Layers.rasterBytes_le` | Existing raster dimension arithmetic bound; no new budget policy. |
| `WebShell.composeWithFont_page_clipped`, `compose_page_clipped` | Every lowered page primitive carries the page clip. Reuse for the shared browser composition helper. |
| `WebShell.compose_links` and `WebDocument.plainLinkRegions_compose` | Exact chrome-height-minus-scroll translation of the reference links. No claim that every translated link is itself clipped. |
| `WebDocument.plainLayoutSections_compose` | Section inputs equal composed-scene boxes/runs/links, preserving the zero-band Float operation. Does not identify decimal JSON and binary Float values. |
| `WebDocument.NativeLinkFrames.issue_retains_presented`, `hit_stale` | Preserve the last actually presented token; stale unknown token returns null. No claim that the host truthfully reports presentation. |
| `WebDocument.startupSplash_finished`, `withNativeAnimation_static` | Existing overlay deadline and omitted animation receipt behaviour. Keep their statements and definitions. |
| `WebRender.layoutJSON_of_head` | Page-relative box/run metadata independent of link translation. |

## 1. Direct raster reuse requires the complete scene identity

Introduce executable helpers used by `frameOf`:

```lean
def Raster.sameScene (r : Raster) (serial view : Nat) : Bool :=
  r.serial == serial && r.view == view

def Raster.sameSlice (r : Raster) (serial view layer slice : Nat) : Bool :=
  r.sameScene serial view && r.layer == layer && r.slice == slice

theorem Raster.sameSlice_identity (r : Raster) (serial view layer slice : Nat)
    (h : r.sameSlice serial view layer slice = true) :
    r.serial = serial ∧ r.view = view ∧ r.layer = layer ∧ r.slice = slice

theorem Raster.sameScene_default (r : Raster) (serial : Nat) (h : r.view = 0) :
    r.sameScene serial 0 = (r.serial == serial)
```

Kind: cache admission. **Says:** the unchecked direct-reuse predicate admits
only the same layout and view, and default-zero views reduce to the prior
layout-serial check. **Does not say:** equal IDs prove equal source pixels;
that still depends on the engine's view-key/serial construction and unchanged
same-slice validity rules. Cross-view reuse remains explicitly byte-checked.

## 2. One-entry browser view IDs cannot alias a changed retained key

The proposed `BrowserLayersKey` contains layout serial, complete shell, device
size, indicator content extent and held font names. The one-entry state stores
the exact key, its base composed scene and its nonzero view ID, with a monotonic
`serial` counter. Its lookup requires a positive layout serial and equality of
the complete key. On a miss it stores a newly built scene at `serial + 1`.

State the simple pure selection helper before its scene-producing caller:

```lean
def nextBrowserView (serial : Nat) (kept : Option Nat) : Nat × Nat :=
  match kept with
  | some id => (id, serial)
  | none => (serial + 1, serial + 1)

theorem nextBrowserView_miss (serial : Nat) :
    (nextBrowserView serial none).1 > serial

theorem nextBrowserView_hit (serial id : Nat) :
    nextBrowserView serial (some id) = (id, serial)

theorem nextBrowserView_bound (serial : Nat) (kept : Option Nat)
    (h : ∀ id, kept = some id → id ≤ serial) :
    (nextBrowserView serial kept).1 ≤ (nextBrowserView serial kept).2
```

Kind: lifetime bookkeeping. **Says:** a cache miss gets a fresh larger ID; a
valid hit keeps its ID; the counter bounds every ID issued/retained by this
helper. **Does not say:** the caller put every dependency in its key or that a
host retains the corresponding GPU texture. Exact key construction is reviewed
at its production call site and tested with shell, scroll, viewport and fonts
changing under one layout serial. No hash-collision assumption is introduced.

## 3. Shared browser decoration preserves reference metadata and clipping

The helper `browserScene` takes a supplied page scene, marks, optional shell,
window width/height, address font and the indicator content extent. It appends
the same decorations used by `plainArtifact` and calls `WebShell.compose`.
It neither prunes nor patches the supplied page. Proposed statements:

```lean
theorem browserScene_links (page : Rendering.Scene) (marks : List Rendering.Node)
    (shell : Option WebShell.Shell) (width height : Nat)
    (font : WebShell.AddressFont) (content : Nat) :
    (browserScene page marks shell width height font content).links =
      plainLinkRegions page shell width

theorem browserScene_glyphRuns (page : Rendering.Scene) (marks : List Rendering.Node)
    (shell : Option WebShell.Shell) (width height : Nat)
    (font : WebShell.AddressFont) (content : Nat) :
    (browserScene page marks shell width height font content).glyphRuns = page.glyphRuns
```

For page clipping, instantiate `WebShell.composeWithFont_page_clipped` on the
decorated page, rather than duplicate its proof. For base-leaf preservation,
instantiate `Rendering.Layers.split_reassemble` on the composed scene.

Kind: transport/composition equality. **Says:** decorations and chrome retain
the existing link motion and page-relative glyph metadata; the already-proved
clip and split lemmas apply to that full browser scene. **Does not say:** plain
and composited animated pixels are identical. The plain path prunes its painted
scene, whereas the compositor must retain the whole unpatched base; Float
association, sampling, animated clip and layer order remain differential tests.

## 4. Appended layout sections cannot shift existing raster/op references

The packet helper appends `nums` and `text` after all existing sections and emits
their indices as the old section count and count plus one. Its executable array
operation is the existing `sections ++ #[nums,text]` used by plainArtifact.
Proposed helper statements, with `appendLayoutSections` naming that operation:

```lean
theorem appendLayoutSections_size (sections : Array ByteArray) (nums text : ByteArray) :
    (appendLayoutSections sections nums text).size = sections.size + 2

theorem appendLayoutSections_prefix (sections : Array ByteArray) (nums text : ByteArray)
    (i : Nat) (h : i < sections.size) :
    (appendLayoutSections sections nums text)[i]? = sections[i]?

theorem appendLayoutSections_numbers (sections : Array ByteArray) (nums text : ByteArray) :
    (appendLayoutSections sections nums text)[sections.size]? = some nums

theorem appendLayoutSections_strings (sections : Array ByteArray) (nums text : ByteArray) :
    (appendLayoutSections sections nums text)[sections.size + 1]? = some text
```

Kind: packet-index invariant. **Says:** every prior indexed raster/pixel/op
section survives, and the two appended sections occupy the indices the writer
uses. **Does not say:** the JSON head parser, C ABI or Rust decoder is correct;
the binary differential must parse the real head and exercise variable raster
and CPU-section counts. Do not infer decimal/binary Float equality from this.

## 5. Shared finalisation and fallback remain runtime obligations

Both plain and composite outcomes must call the same native-link issuance and
metadata tail. Reuse `issue_retains_presented` and `hit_stale`; test that both
production branches actually call it. Keeping those wrappers shared is more
useful than adding a theorem about an unused second finaliser.

The marks/isolation/general-clip/budget fallbacks are kept executable as today.
The first slice does not claim a formal whole-pixel equivalence theorem or a
proof of the host's GPU presentation receipt. Those remain the bounded CPU
picture and real-engine/controller tests described in README, under the Lean
compiler/runtime, FFI and host assumptions. Report each actual axiom check and
test separately after the coordinator grants the build slot.

## Shared Rust transport and presentation receipt

Base: `9224b04bb7` on `wip/bubblewrap-native-ui-reconciliation`.

The engine keeps every browser decision: shell/page composition and clipping, layer selection,
scroll limits, links, animation, overlays and fallback reasons. This Rust slice transports a
complete frame and records which frame was actually shown. It does not create a new browser.

## Exact file scope

- New `labs/demos/foafnaut/native-core/src/render.rs`, plus its `lib.rs` export: pure compositor
  request facts, explicit request purpose, and stable session/document ownership. No GPU dependency.
- New `labs/demos/foafnaut/native-renderer/src/frame.rs`, plus its `lib.rs` export: unchanged JSON
  header with a checked plain/composite payload, and pure successful-presentation receipt logic.
- `labs/demos/foafnaut/native-renderer/src/gpu.rs` and `layers.rs`: owner-scoped cache feedback,
  complete frame dispatch, conservative cache/receipt retirement, and a checked Same fast path.
- `labs/demos/foafnaut/native-desktop/src/{engine,document,main}.rs`: shared request facts at the
  existing session boundary, borrowed packet decoding, one frozen request for composite and plain
  retry, complete metadata consumption, and separate logical satisfaction from physical submission.
- Existing `native-desktop/src/frame_tests.rs`, its new focused compositor fixture and renderer tests:
  frame/header/hit/layout equivalence, real fallback recovery, ownership and presentation contracts.
- `tools/ios/view-host/src/lib.rs`: reuse the same request/decode/dispatch
  helpers, retain existing C ABI signatures and phone counters. Add a surface-invalidation
  export for the UIKit lifecycle adapter.
- `tools/ios/BubblePopView.m`: report window detach/attach and same-window foregrounding
  on the existing main runloop. The observer is removed with the view.

This Rust transport part changes no manifest, dependency or generated asset.
The Lean implementation and separate Python validation harness are described in
their own sections.

## Contract

1. `FrameOwner` retains `SessionId` plus document generation. A new owner drops all old raster IDs,
   pending refusals and the displayed-composite receipt before feedback is advertised. Console and
   tabs bind their actual session. The phone currently has one session/document and can use epoch 0.
2. Preserve all response header fields beside the checked GPU payload. The existing v1 composite
   record already accepts browser metadata and appended layout sections; the GPU sees only its
   payload. Extra section indices still refer to the borrowed packet: consumers decode layout
   inside its callback, before the native packet is released. Ordinary presentation does not
   copy unused layout arrays into the retained frame.
3. `compositeSame` is an engine cache hint. Skip submission only when its exact op words, clear,
   shader identity, target size and owner match a previously successful presentation, every raster
   is still held, and the target configuration remains valid. NoDrawable/refusal never advances
   that receipt. A successful plain frame retires it. Surface invalidation forces a draw.
4. A composite decode or GPU refusal keeps the previous display, reports refused IDs once, and
   retries the exact frozen request once with `compositeLayers:0`. No extra author turn, clock
   sample, wheel accumulation or shell update occurs between the two calls. Only the successful
   answer supplies links/scroll/animation/splash/diagnostics. Generic malformed packet/engine errors
   remain errors, not successful empty frames. Resource policy remains the engine's.
5. Distinguish Presented, Same and NoDrawable. Presented advances physical-frame measurements;
   Same may commit matching logical metadata without claiming a submit or first presentation;
   NoDrawable retains the last shown token, animation and displayed scroll, and schedules retry.
   The controller still retains desired scroll separately, so an already consumed wheel event
   is not lost before a drawable becomes available.
6. The UIKit GPU replay control remembers the last successfully presented payload kind.
   Composite replay retains its small op list and uses held textures; it cannot fall back to
   stale plain buffers from an earlier picture. Missing/released textures or replaced shaders
   produce a replay failure. Surface invalidation forces a draw without changing the document
   or its animation clock.

## Focused checks after the build slot is granted

- Pure receipt tests: attempted changed frame followed by Same after NoDrawable; same numeric
  raster IDs across owners; plain frame between composites; target retirement; missing textures;
  shader/clear/op-word changes. No source-string tests.
- Pure packet tests: metadata retained beside a valid composite; malformed section/scene refusal;
  query versus render one-shot fields and plain fallback request preserving all original fields.
- Existing real-engine browser fixtures extended to explicit composites after the matching Lean
  change: chrome/page/scroll/resize, native link tokens/hits, layout arrays, animation, Console,
  Find/selection/splash fallback and recovery. Separate sessions get identical requests.
- Extend existing GPU picture fixture machinery, not a new demo: static chrome/page regions use
  the current strict non-edge rule plus focused missing-control/clip controls; declared fractional
  motion may use the existing edge rule. The existing rule called exact is a bounded pixel
  difference gate, not byte equality. Require composite where supported; do not postpone a failed
  state to a later frame to make it pass.

Compilation and engine execution run in coordinated slots after the baseline measurements.
The source changes do not establish installed browser acceptance.

## Evidence status

The preceding shared-loading and AX checkpoints pass their recorded tests and
native compiler checks. This integration's matching engine at `249f90d0` also
passes all 20 lab roots and the 87-case browser runtime suite. Its exact-source
native compiler workflow passes on Linux, macOS and both Apple mobile targets,
including Android compilation of the shared crates. The
[validation worknote](../20261205-browser-compositor-validation.md) and
[source/build/runtime receipt](../20261205-browser-compositor-validation.json)
supersede the pending gates recorded during implementation. CPU pictures and
call measurements retain their separate scope; neither establishes device
presentation or the reported 55 Hz.

### Focused Lean preflight

[The source-pinned receipt and complete logs](../20261205-browser-compositor-preflight.json)
record the two changed production modules, all **10 new browser guards** and
the **376 existing `WebDocumentTests` guards** passing. All **11 new theorem
reports** contain only the standard Lean axioms `propext`, `Classical.choice`
and `Quot.sound`, as applicable; `nextBrowserView_hit` uses none. These are
the limited cache, metadata, lifetime and packet-index statements above,
not whole-picture or host-presentation proofs.

The check ran with separate outputs, an 8 GiB address-space cap and one compiler
worker. Its test retry took 164.85 seconds and peak child RSS was 2,328,360 KiB.
All 7,221 protected production artifacts retained their bytes and timestamps.
The first attempts exposed a reserved local name and a fixture indentation
error; the failed logs and exact corrections remain in the receipt. The two
production modules were reused only after their source and output hashes
matched the successful module phase.

The build script now includes 20 test roots, including `WebBrowserLayersTests`.
That full root list and the unchanged hygiene counts are recorded as
**expectations**, not as executed results of the focused check. The subsequent
clean `249f90d0` engine build ran all 20 roots and both unchanged hygiene gates
before its library was used for browser acceptance tests. The full build and
the focused preflight are retained as distinct receipts.

### Baseline eligibility findings

The first quick run on the verified `7843b00` engine found `no-layers` for a
pure HTML transform. Source review confirms that `WebPaint.paintable` currently
admits SVG targets. The original pure HTML fixture remains a required plain
fallback comparison. A separate mixed HTML fixture adds an eligible animated
SVG beside ordinary text and an HTML anchor; it must actually use layers after
this integration. It does not replace or relabel the pure HTML case.

The first standalone SVG fixture contained an SVG `<a href>` element. The
engine reported an unsupported-attribute diagnostic and did not draw that SVG;
its empty layer count therefore did not establish an animation eligibility
failure. The original fixture is retained as an explicit unsupported-source
control. The compositor fixture uses supported SVG content without that anchor;
positive native-link coverage remains in the separate HTML cases. SVG anchor
validation, drawing and link-region construction still need implementation.
Both gaps remain part of
[the browser reconciliation](https://github.com/danbri/factoidal-core/issues/1233)
and [the layer work](https://github.com/danbri/factoidal-core/issues/1383).

The harness also assumed an unconditional scroll receipt at the untouched top
of a document. The real host updates scroll only when the engine returns it;
the harness now follows that existing optional field. The initial failed
receipt is retained. None of these changes weakens the pixel criterion, exact
layout comparisons or the requirement for actual layers in supported cases.

[The baseline receipt](../20261205-browser-compositor-baseline.json) retains
all four attempts and the raw observations. The original full process passed
115 of the 122 planned pairs before a phone sample hit the existing 8 GiB
address-space bound; six subsequent phone samples were not attempted. The
seven phone samples passed in a fresh process under the same bound. Combined
coverage therefore contains **122 distinct passing pairs**, rather than a
single-process 122/122 pass. There are also 12 eligibility renders and two
explicit unsupported-SVG-link diagnostic controls.

In that baseline, both mixed and standalone browser SVG still fell back on
`marks` because of the native hit-token request. Its 14 raw phone composite
pictures passed the existing CPU reference gate: no channel difference above
64, maximum fraction above 8 of 0.002908, no missing raster, maximum channel
difference 50. These are CPU reconstruction comparisons, not GPU or screen
capture results.

The tracked [harness contract](../../tools/ios/browser-compositor-contract.md)
keeps the five workloads separate. The coordinator now isolates each workload
and scale in a subprocess for both correctness and measurement, retaining the
same memory cap and complete denominator. The corrected protocol explicitly
sets the native pool through `FOAFNAUT_LEAN_THREADS=2`; the earlier compiler
environment variables did not size that pool. Fresh complete baseline and
candidate comparisons precede the five alternating before/after run pairs,
with 660 render calls per engine per logical run, for 6,600 calls. The
[validation record](../20261205-browser-compositor-validation.md) retains the
failed candidate allocation attempts and the corrected results. No early
baseline timing series is represented as interleaved measurement.

### Native presentation boundary

[The Rust receipt](../20261205-browser-compositor-rust-checks.json) records
**54 core**, **33 renderer** and **49 desktop** ordinary tests passing, with
all three formatting and all-target Clippy checks passing. The core and
renderer also pass compilation for `aarch64-linux-android`, with Vulkan enabled
for the renderer. The 10 ignored renderer tests and 92 ignored desktop tests
are not included in those pass counts. The new matching-engine fixtures now
pass within the fresh 87/87 browser suite at `249f90d0`. Its browser composition
case makes 68 plain/composite comparisons, including 26 mixed SVG composites;
the refusal fixture exercises actual packets and the production retry boundary.

The desktop retry fixture calls the same closure boundary used by production.
It decodes actual engine packets, deliberately refuses the first one, and
checks that only one plain retry occurs with unchanged browser/time/wheel
inputs. A second deliberate refusal must propagate without a third call. It
does not model or claim a physical GPU submission.

The local Vulkan probe requested the renderer's Vulkan feature and actually
ran its translated-raster GPU test. Adapter creation failed with no active
backend; this environment has not supplied a usable GPU adapter. That failed
probe is retained. GPU picture tests remain compiled but unexecuted here;
CPU reconstruction tests and platform compiler checks cannot substitute for
their result.

UIKit source review found and corrected two wake-up paths: a static frame
which receives `NoDrawable` after foregrounding keeps a pending display-link
retry, and the diagnostic GPU loop restarts its display link after window
reattachment. Permanent render errors do not create a retry loop. Foreground
and window notifications invalidate the shown-picture receipt on the existing
main runloop without resetting the document or animation clock. The weak
notification observer is removed in `dealloc`.

These callback paths have source review and passing checks against both Apple
mobile SDKs at `249f90d0`. There is no actual `BubblePopView` callback-execution
harness in this checkout, so detach/attach, foreground and drawable recovery on a device remain
explicit acceptance gaps. No duplicate lifecycle model is used as a runtime
substitute.

[The phone source receipt](../20261205-browser-compositor-phone-checks.json)
records **93/93 collector checks** and a working closure of **50 required files
plus one optional file**. The new common request and frame modules are included;
no desktop source is needed by that closure. All four consumer lockfiles are
unchanged from the base. All 51 published blobs at `249f90d0` now match the
reviewed working closure; the exact check and successful compiler jobs are
retained in the [validation receipt](../20261205-browser-compositor-validation.json).
This establishes source packaging, not app linkage or installed browser parity.

## Next boundary for HTML content

The immediate browser migration priority is consumption of the common loaded-page
controller by the existing mobile surface, followed by complete URL/resource
loading. The [validation worknote](../20261205-browser-compositor-validation.md)
records that ordering and its concrete startup/input seams. The following
rendering extension remains a separate proposal.

Source review identifies a concrete HTML rendering slice: retain an ordinary HTML block's
layout fragment and apply a sampled transform to its paint **and geometry**.
This is a proposal, not functionality of the current candidate. Text, borders,
backgrounds and ordinary HTML links would then be eligible content within one
typed fragment, rather than depending on an SVG paint target.

Two existing contracts prevent simply adding HTML tags to `WebPaint.paintable`:

- [`PositionStyle.containsAbsolutes`](../../formal/lean4/L4Factoidal/Rendering/BoxPosition.lean)
  treats a nonempty transform as an absolute-position containing block. Clearing
  that style during layout can move descendants. `none` and a nonempty identity
  transform must retain distinct structural identities.
- [`Result.transformed`](../../formal/lean4/L4Factoidal/Rendering/Fragment.lean)
  transforms paint, box bounds, glyph positions and pending positioned content
  together, while preserving surrounding flow. The current `Engine.paint`
  returns only a `Scene`; render still reads `laid.boxes` and `laid.scrollRows`.
  An HTML scene-only patch would leave interaction and scroll geometry stale.

The proposed producer seam is immediately before
[`Layout.transformBlockResult`](../../formal/lean4/L4Factoidal/Rendering/Layout.lean).
Layout already knows the actual untransformed border box, transform origin,
resolved typed transform and fragment membership there. A retained receipt
must carry those facts, ordered paint/geometry ownership, structural transform
presence, dependency identity and ancestor composition context. Plain frames,
composites, native hits, selection/Find, script geometry and accessibility must
use the same sampled geometry. Reuse `Result.transformed_flow` and
`Result.transformed_sources`; establish equivalence with that typed operation
before making a no-relayout performance claim. Neither real-number associativity
nor the base-tree split theorem establishes binary64 or GPU pixel equality.

A bounded first admission can cover one non-root ordinary block with a stable
finite 2D transform and origin. Nested animated fragments, unresolved positioned
descendants, root canvas backgrounds, split inline/table fragments, unsupported
clips and opacity isolation should keep the existing layout fallback until
their own contracts are established. Inline-box baselines and partial HTML
opacity need separate treatment. The pure-HTML baseline remains a real control
until an admitted HTML fixture produces an actual layer while preserving text,
links, geometry and scroll behaviour at both device scales.
