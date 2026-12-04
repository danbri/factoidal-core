# BubblePopView frame path: read of every call, measurements, and plan

Status: review and measurements, 2026-12-03. Fixes are tracked in section 7.
Owner request, 2026-12-03, verbatim: "Reread every call and the entire drawing and gpu code
path, with a view to perf and optimisation and to verify assumptions, check suspicions etc."
Goal (owner, earlier): "webxr-speeds ie 60-90hz without breaking a sweat" for the Foafnaut
ident page on the iPhone, with our own engine.

Tracking: https://github.com/danbri/factoidal-core/issues/1337 (iOS host and BubblePopView).

## 1. The path of one frame

All of this runs on the main thread of the app, once for each display refresh.

1. `CADisplayLink` calls `drawFrame` (`tools/ios/BubblePopView.m`).
2. `updatePresentationAt`: when the clock reaches `nextWake`, a script turn
   (`scriptSession`, action `presentation`). The reply gives the `animated` list (CSS values
   as text) and the `commands` list.
3. `bpk_view_render` (`tools/ios/view-host/src/lib.rs`): the request is written as JSON
   (6.3 KB for the ident page) and given to the engine with the full document text (38 KB).
4. `web_session_call_bin` (C, `labs/demos/foafnaut/web_render_shim.c`), then
   `WebDocument.answerWith` (Lean, `labs/demos/foafnaut/WebDocument.lean`):
   - JSON parse of the request; lookup of the layout by `LayoutKey` (compares the document
     text and the request);
   - `WebPaint.slotKey`: the animated values are taken out of the layout key;
   - `WebPaint.state` and `Engine.paint` (`WebPaint.patch`): the values are put on the kept
     layout's scene;
   - the host sends no `shell` and no `layers`, so the engine uses `plainArtifact`:
     `WebPaint.cull`, `WebRenderSVG.toScene`, `NativeSVG.Scene.make` (lower the tree, then
     `compilePrimitive` for each primitive: curve flatten, stroke pieces),
     `Scene.jsonWith` (data bytes, tile lists, head JSON).
5. The answer packet: a head JSON (24 KB, of which the WGSL text is 22 KB), the scene rows
   (binary32) and the tile words.
6. `decode_packet` (serde_json), `scene_from_frame` (two copies), then `gpu.present`
   (`labs/demos/foafnaut/native-desktop/src/gpu.rs`): a scan of every float, a plan lookup,
   an error scope, two `queue.write_buffer` calls with the full data, one draw of a
   full-screen triangle, `PresentMode::Fifo`.
7. The fragment shader (`sceneShader` in `labs/demos/foafnaut/SVG.lean`): for each pixel, 4
   samples; for each sample, a loop over every primitive that the pixel's 32 px tile lists,
   in paint order. A pixel whose 4 samples differ takes 12 more samples when the scene has at
   most 65,536 rows.

## 2. Method

Machine: Linux cloud VM, 4 vCPU. Engine: `libweb-render.so` of `main` 87878179. Page:
`tools/ios/pages/foafnaut-ident-cut-paper.html`. Size: 1206 x 2334 pixels (402 x 778 points at
scale 3, the iPhone view inside the safe area).

- `python3 tools/ios/replay-frame-loop.py --lib LIB --html PAGE --points 402x778 --scale 3
  --frames 240 --step 50 --record REC` gives the time of each call and the scene sizes.
- A render-only loop sends the recorded requests again with no script turn.
- `valgrind --tool=callgrind --instr-atstart=no`, with instrumentation turned on by
  `callgrind_control -i on` after the warm-up, counts the instructions of 8 calls.
- A reader of the packet counts the primitives, the rows of each kind and the items in each
  tile.

The phone numbers are from the build of 2026-12-03 05:22 (console frame records).

## 3. Measurements

Linux, per frame of the story:

- Script turn (`presentation`): median 89 ms, 716 M instructions.
- Render call: median 27 to 31 ms in the render-only loop (42 ms in the full loop), 350 M
  instructions. Layout changes give single calls of 200 to 425 ms.
- The same request sent again and again still costs 29 ms: the plain path keeps no answer
  when paint values are present.
- Scene: 90 primitives (58 paths, 22 circles, 10 rectangles). Data 0.3 to 2.16 MB, tiles
  0.4 to 1.3 MB. Items in a tile: mean 5 to 10, 90th percentile 10 to 18, most 25.

Phone: script turn 70 to 78 ms, render call 57 to 62 ms (this includes the wait for the
drawable), 7 frames per second. With an empty animation list and no script turn the app showed
30 frames per second.

Where the 350 M instructions of one render call go (inclusive shares; they overlap where
one row contains another):

- `compilePrimitive` 34.5%: curve flatten 26.5%, stroke pieces (`NativeSVGStroke.retain`) 7.9%.
- `Scene.jsonWith` 24.8%: data bytes (`float32BytesFast`) 12.7%, tile words and the rest 12%.
- Tile listing on the task threads (`Primitive.tileListing`) 21%: `edgeBands` 16%.
- `WebPaint.slotKey` 9.9%: each animated transform is parsed from text in every frame; the
  matrix is then written as text (`toTextPrecise` 3.9%) and parsed again by the SVG reader
  (`transformList` 3.3%).
- `WebPaint.state` 3.3 to 7%, `WebPaint.cull` 5.6%, `DisplayNode.lowerTR` 4.9%.
- Memory: `lean_dec_ref_cold` 6.9%, `mi_free` 5%, `lean_byte_array_push` 11.8% (one call for
  each byte of the data).
- Request JSON parse 1.8%; quoting of the WGSL text for the head 1.5%.

Where the 716 M instructions of one script turn go: `Animation.Effect.propertyKeyframes`
39% and `CSS.restyleWith` 49% (they overlap). Each turn matches every keyframe value against
the CSS value grammar again (`CssValues.matchG`), and computes the style of each animated
element again.

## 4. Findings

Each finding says what was verified and how.

### 4.1 Four invisible ellipses are most of each frame's data (verified)

The four ripple ellipses of the page (`.rip`: no fill, stroke width 3, `opacity:0` outside
their 2 s animation) are compiled in every frame. Each becomes a path of arcs with stroke
pieces. During the zoom of the story ("the view dives through its eye", scale about 166) each
one is flattened into 2,049 edges and 6,144 stroke pieces, 32,779 rows. They are then off the
screen and have opacity 0.

- At 7.5 s the four ellipses are 16,428 of 21,287 rows (77%). At 10.5 s they are 131,116 of
  134,363 rows (97%), and the data is 2.16 MB.
- Test: the same page without the four elements. Render call 13.6 to 14.8 ms (from 27 to 31).
  Data 62 KB (from 2.16 MB). Tiles 326 KB (from 850 KB).
- The engine has a cull (`WebPaint.cull`), but it only replaces an off-canvas quadratic or
  cubic segment by a line. It does not handle arcs, a primitive that is wholly off the canvas,
  or a primitive with opacity 0.
- Tile listing of an off-canvas primitive. `Primitive.tileListing` does not test the canvas: it
  clamps the tile index, so a primitive with no clip that is off the canvas would be listed in
  the tiles at the edge. On this page that does not happen: at requests 0, 150 and 210 the
  off-canvas primitives (53, 31 and 40 of 90) are listed in no tile, because a clip cuts their
  paint box to nothing (measured by the frame budget tool, 2026-12-03). The first version of
  this record said that the shader tests them at the edge; that came from the read of
  `tileIndex` alone and was wrong for this page. Their cost is the compile and the scene rows,
  not the shader.
- With more than 65,536 rows the shader takes 4 samples on edge pixels in place of 16
  (`pixelSampleRefineRowLimit`). So the invisible ellipses also lower the edge quality of the
  zoom frames.

Rule to add: a primitive whose effective opacity is 0, or which an enclosing opacity scope of
0 hides, or whose paint box does not meet the canvas, paints no pixel. The engine must not
flatten it, make its stroke pieces, write its rows or list it in a tile. The blend of the
shader with opacity 0 is `rgb = element*0 + rgb*1`, so the picture does not change.

Result (branch `wip/cull-invisible`, 2026-12-03, Linux, engine `-O3`). `WebPaint.paintsNothing`
skips a primitive whose opacity is 0, which is not visible, which an opacity scope of 0 holds, or
whose hull (`geometryHull`; arcs by `arcBox`, checked by guards against flattened points) is
outside the cull box by more than 2 pixels, `minDeviceWidth` and the stroke reach
(`strokeReachFactor`: the miter limit, at least 1.5 for a square cap). Such a primitive becomes
`skipRecord`: an empty rectangle of opacity 0, listed in no tile. A primitive with stroke pieces
from its source, or a hull that is not finite, is not skipped. `Primitive.tileListing` now lists
a primitive of opacity 0, or a box outside the tile grid, in no tile (guard `offGridScene`).
Measured on the recording of this page (scale 3, 240 frames):

- Rows at requests 150 and 210: 21,287 to 2,572 and 134,363 to 932. The four ellipses have no
  stroke piece rows.
- Render call median (`render-loop.py`, requests 200 to 230): 31.5 to 7.9 ms; data at that frame
  2,156,768 to 21,872 bytes.
- Instructions for each render call (`frame-budget.py`, requests 205 to 215): 350.4 M to 94.1 M.
- Over all 240 frames: data 2,160,352 to 408,576 bytes, rows 135,022 to 25,536. The largest
  frame is now request 47, where two ripples are visible (opacity 0.2 and 0.03) and are compiled
  with their stroke pieces (8,203 rows each). The 100 KB target is not met by this change.
- The rows of opacity 0 and off the canvas that remain at requests 150 and 210 (832 and 330) are
  the skip records (10 rows each: header, inverse transform, one clip) and 28 to 102 rows of
  shapes under a singular transform (`scale(1,0)`). A target of 250 rows needs a smaller record or
  none, which changes the indices that hit testing and the kept compile use.
- Pages at 1280 by 800 (`tools/ios/perf/page-rows.py`): `status.html` 62,089 to 54,865 rows
  (3,638 records off the canvas); `showcase-dataviz.html` 23,483 to 22,248 rows (804 off the
  canvas, 1 for another reason: a scope of opacity 0, or a box the tool does not read).
- Hit testing reads the scene before the cull (`WebHit.sceneOf` of `Laid.scene`), so a shape of
  opacity 0 is still a pointer target. The kept compile never moves a skip record
  (`LeafKey.movedOf_skips`). A scroll inside the band needs no engine call and the band is the
  cull box, so no row that the host can show holds a skipped primitive.
- Pixels (`replay-frame-loop.py`, recording at scale 1, CPU pixels, old and new engine): 193 of
  240 frames are the same, requests 32 to 70 (the ripples) included. The 47 frames that differ
  (191 to 239, up to 1,383 pixels, largest channel difference 58) are all frames where the old
  scene had more than 65,536 rows (67,799 and more), so the old sampler took 4 samples at edges in
  place of 16 (`pixelSampleRefineRowLimit`). No frame of 65,536 rows or fewer differs. The new
  scene has at most 15,288 rows in this recording.

### 4.2 Lean core: every Nat to Float conversion parses a 16-digit literal (verified)

`Float.ofScientific` of Lean 4.33.1 (`Init/Data/OfScientific.lean`) starts with the test
`m < 2 ^ 53`. The compiled code of the toolchain's `libInit.a` makes the number 2^53 by a call
of `lean_cstr_to_nat("9007199254740992")` in every call (disassembly of `l_Float_ofScientific`:
`lea` of the string, then `call lean_cstr_to_nat`, at offsets +15 and +22). `Float.ofNat`,
`Nat.toFloat` and `Float.ofInt` all go through it.

With the big-number code of our runtime (no GMP) one call costs about 4,900 instructions:
an allocation, then 16 multiply and 16 add steps. One render call makes 18,074 such calls:
88 M instructions, 25.3% of the call. Most come from the arc loop of
`NativeSVGCurves.flattenArcInto` (`Float.ofNat (index+1)/Float.ofNat pieces`). A script turn
spends 2.3% there; the audio bench 0.4%.

This cost was already known. `skills/lean4-performance/SKILL.md`, section "Integers through
GMP" (paid for 2026-11-09), has the cause, the upstream issue
(https://github.com/leanprover/lean4/issues/16007, Nat literal read from text at each call) and
the repair: a module that imports `L4Factoidal.Prim.FloatOfNat` gets fast twins of the core
conversions through `csimp` theorems. `SVG.lean` has the import. `SVGCurves.lean` and
`Graphics.lean` do not, so the arc loop calls the core function. The audit tool finds it in one
command:

```sh
python3 tools/lean-literal-parse-audit.py --conversions labs/demos/foafnaut/.build/web-render/ir
```

On `main` d18300106 it prints 17 calls in 5 files: `Graphics.c` 8, `SVGCurves.c` 5,
`ImagePNG.c` 2, `GraphicsPrepared.c` 1, `WebSelection.c` 1. The trap came back because the tool
only lists (its text said "it is not a gate") and no build step ran it. In the first version of
this record (commit d18300106) this finding was written as a new defect of third-party code;
that was wrong, and the read of the existing skill would have shown it.

Repair, two parts (branch `wip/cstr-to-nat-fast`): the import in the five modules; and a fast
path in `lean_cstr_to_nat` of the runtime that we build
(`labs/demos/foafnaut/build-leanrt-no-gmp.sh`), which reads a decimal text of at most 18 digits
as a 64-bit number, so that a site that the theorems do not reach costs tens of instructions
and not 4,900. The gate that keeps the count from rising: `tools/frame-budget.py`
(https://github.com/danbri/factoidal-core/issues/1381, frame path and frame budget gate).

Result (2026-12-03, Linux x86-64, callgrind, 8 render calls of requests 205 to 215 of the ident
page, 402 x 778 points at scale 3). Two steps, each measured alone.
Step 1, runtime fast path (`labs/demos/foafnaut/leanrt_cstr_fast.cpp`; `object.cpp` is compiled with
`-Dlean_cstr_to_nat=lean_cstr_to_nat_big`; differential test `leanrt_cstr_fast_test.cpp`, 1,021
texts, run by `build-leanrt-no-gmp.sh`): total 2.80 G to 2.11 G instructions; `lean_cstr_to_nat`
710 M to 17.1 M (about 120 instructions a call); `lean::mpz::init_str` no longer called from it;
`l_Float_ofScientific` 23.6 M. Frame packets identical to the old library (60 frames, 0 pixel
sections differ). Landed on `main` in commit `8cd27e839`. Targets: the native runtime of
`build-leanrt-no-gmp.sh` (run on macOS arm64 on 2026-12-03 with `LEANRT_LTO=0` and `LEANRT_LTO=1`:
1,021 texts, 0 mismatches in both) and the iOS runtime of `tools/ios/build-device.sh`
(`tools/ios/build_device_lib.py` compiles the fast file when the checkout has it; not yet run on a
Mac with it). Not changed: the wasm runtime (`formal/lean4/Wasm/build-wasm.sh`) and
`labs/demos/foafnaut/leanrt-lto.sh`; the import of step 2 applies to every target, so these two
keep the slow function only for sites that the import does not reach (item in
https://github.com/danbri/factoidal-core/issues/1381, frame path).
Step 2, at the source: `import L4Factoidal.Prim.FloatOfNat` in the five modules.
`--conversions --count`: 17 calls to 0; `--float-literals --count`: 3 core literals to 0. Total
2.11 G to 2.09 G; `l_Float_ofScientific` 1.07 M; `lean_cstr_to_nat` 0.77 M. Packets identical again.
The trap was known since 2026-11-09 and came back because `SVGCurves.lean` had no import and no
gate ran the audit tool.

### 4.3 The iOS host uses the path that keeps nothing (verified)

The desktop host sends `shell` and `layers:true`; the engine then keeps the compile of each
primitive between frames (`NativeSVG.compileRetained`, `WebPaint.retainedAnswer`). The iOS host
sends neither, so `plainArtifact` compiles every primitive in every frame. The retained path
needs a `shell` value (the browser chrome), which a page view does not have.

The retained path keeps a moved primitive's flattened curves only when the linear part of
its transform is the same (`LeafKey.movedOf`): a translation. A rotation or a scale compiles
the primitive again. The shader already applies an affine for each record, so the flattened
geometry is valid under any transform that keeps the flatness bound.

### 4.4 The shader tests every listed item for every sample (verified by reading)

- No skip of items hidden by an opaque item above them, and no early exit.
- 4 samples for each device pixel at scale 3 (2.8 M pixels), 16 on edge pixels.
- The ident page uses group opacity, so it gets the grouped shader. That shader declares
  arrays of 65 `vec4f`, 64 `u32` and 64 `f32` in each sample call (`gpuOpacityDepth` = 64).
  The page's nesting depth is small.
- The curve flatness tolerance is 1/64 device pixel (`NativeSVGCurves.flatten`, default
  0.015625), measured after the full transform. The test is also 2 times stricter than the
  true deviation of a quadratic. At 460 pixels per inch this gives many edges and stroke
  pieces for each curve.

The GPU time on the phone is not measured apart from the Lean time. One observation bounds
it: with an unchanged scene and no script turn the phone showed 30 frames per second. The
Lean call returns a kept answer then, so the GPU pass (or the wait for it) takes more than one
60 Hz refresh. This must be measured directly before any shader change is chosen.

Result (measured on the phone, 2026-12-03 12:15 UTC; ident page, scale 3 = 1206x2334, medians
of 4 s to 30 s):

- Normal shader: 7.3 frames per second, frame 126.5 ms, wait for the drawable 48.7 ms (the GPU
  limits the frame).
- The three arrays `groups`, `ids`, `alphas` at 9, 8, 8 entries in place of 65, 64, 64: 12.3
  frames per second, frame 62.1 ms, wait 0.01 ms (the CPU limits the frame). The picture looked
  right on the phone.
- One sample for each pixel: 15.0 frames per second, wait 0.01 ms. Constant colour: 14.0 frames
  per second. Arrays of 64 with no item loop: wait 0.01 ms.

So the arrays of 64, used inside the item loop, cause the GPU limit on this page. The cause
inside the GPU compiler is not known.

Change (branch `wip/shader-group-depth`): `SVG.lean` makes the grouped shader for each size of
`gpuDepthSteps` = 2, 4, 8, 16, 32, 64, once for the process (`groupedShaderJSONs`, a module
constant; the C code calls `sceneShader` only from module initialisers). A frame takes the text of
`gpuDepthFor nesting`, where the nesting is the largest `opacityScopes.length` of the scene; a
nesting above 64 is refused as before. The plain shader and the grouped text at 64 are byte for
byte the texts of before (`#guard`). The ident page has nesting 2 in all 240 frames of the frame
budget run, so it gets step 2 in every frame, and no state holds the step.
Test: `labs/demos/foafnaut/group_depth_gpu_test.ts` (WGSL compile of the six grouped texts and
the plain text; a scene of nesting 3 drawn on lavapipe at step 4 and step 64, pixels equal).

### 4.5 Build flags of the phone engine (verified in the build scripts)

Lean core (`Init`, `Std`) is compiled for the phone at `-O1`, the engine C at `-O2`, the
runtime at `-O2`. The Linux library uses the toolchain's core at `-O3` and the engine at `-O3`.
The effect on the phone was measured later the same day (section 9.4): the same engine source at
`-O3` for all of them gives no gain in frame rate on this page.

The core build for the phone (`/private/tmp/ios1337-device-core.sh` on the Mac) also has no
`-fwrapv` and no `-ffp-contract=off`; the engine C has both. On arm64 clang may then join a
multiply and an add of core `Float` code into one fused operation, which gives a result that
differs in the last bit from the Linux x86-64 build. No difference has been observed; the
flags must be the same for all C that Lean generates. These scripts are in a temporary
directory of one Mac and in no repository
(https://github.com/danbri/factoidal-core/issues/1381, item 6).

### 4.6 Smaller items (verified by reading; cost from the profile where given)

- The head JSON carries the WGSL text in every frame (22 KB); the engine quotes it again in
  every frame (1.5%); the host parses it and compares it with the kept text.
- `Engine.paint` keys its cache by a text of all values (`paintKey`); it never hits while
  values change.
- `WebPaint.patch` finds each shape with a linear search (`shapes.find?`).
- `LayoutKey` compares the document text and the request JSON in every frame.
- `gpu.present` scans every float for `is_finite`, and pushes and pops an error scope with
  `pollster::block_on` in every frame.
- The `CADisplayLink` has no `preferredFrameRateRange`, and the app's Info.plist has no
  `CADisableMinimumFrameDurationOnPhone`: the app cannot go above 60 Hz.
- Script turn, render and GPU calls all run on the main thread. A touch turn takes 170 to
  230 ms on the phone.

### 4.7 Assumptions that were wrong

- "The head JSON is a large cost." It is 24 KB; the parse is small against the other costs.
- "The data upload is small." It was 2.16 MB in each frame, because of finding 4.1.
- "`Float.ofNat` is a machine conversion." In Lean 4.33.1 it is a call into Lean core with a
  text parse (finding 4.2). The repository had this rule since 2026-11-09.
- "The Nat to Float cost is a new finding." It was in `skills/lean4-performance` with a tool
  and a repair. A rule in a skill with no check in the build did not stop the next module.

## 5. Sound (found in the same pass)

The causes of no sound on the phone are in the engine, not in the page or the touch path:

1. `ConvolverNode` is not on `main`; `createConvolver` throws inside a promise callback, and
   the engine does not report an unhandled rejection in the turn's `errors`.
2. The audio render thread computes the whole render plan again for each graph operation
   (`RenderSide.applyOp`), and `mutedIds` computes `mutedNodes` again for each node. Time from
   the batch to the first sound: 35 nodes 0.16 s, 67 nodes 1.56 s, 83 nodes 3.41 s. The ident
   score has 769 nodes.
3. The script clock charges 500 steps per millisecond; the measured rate is about 7,300 to
   8,000. The turn that builds the score (5.3 M steps) moves the page clock by about 10 s.

The owner decided on 2026-12-03 that our own app starts audio with no tap (CLAUDE.md, "Our
own app: audio with no tap").

## 6. Design: animated transforms on the GPU

Question from the owner, 2026-12-03: can animation values be computed ahead and kept in GPU
buffers, with compute shaders where useful?

What the code allows:

- Each record already has an affine and an opacity that the shader reads. A changed transform
  needs new values in 2 rows and 1 opacity field of that record. The edges and stroke pieces
  are in the primitive's own space.
- The tile lists depend on the transform (which tiles a primitive touches, and which edges
  meet each row band of a tile in the primitive's own space).

Steps, each measured before the next:

1. The render computes compositor values (transform, opacity) from the timeline time, with
   no script turn (branch `wip/css-compositor`).
2. Keep the compiled geometry of a primitive under any affine that keeps the flatness bound.
   For flattening at screen map L with tolerance t, the result holds for a screen map L' when
   `norm(L' * inverse(L)) * t` is within the tolerance allowed. This is a statement over the
   reals that Lean can prove once; the float code keeps its padding and a differential test.
3. For a primitive whose transform is animated, list it in the tiles of the box that it
   sweeps in a time window, computed away from the main thread. In each frame write only the
   affine and opacity rows.
4. Then evaluate the keyframe values in a compute shader from a buffer of keyframes, so that
   a frame needs only the time value from the CPU.

Step 4 is of use only after steps 1 to 3: today the cost is the compile and the tile lists,
not the evaluation of the values.

**Corrected by the measurement of section 9.15 (2026-12-03).** The second half of that sentence
was not measured when it was written. In a steady frame the evaluation of the values is 16.6%
of the engine call at scale 2 and 11.9% at scale 3. The tile lists are the largest part, as the
sentence says. Step 4 and the data kept between frames now have their own issue:
https://github.com/danbri/factoidal-core/issues/1389 (steady frame: data kept between frames and
on the GPU).

**Changed by the phone result of section 9.6 (2026-12-03).** Steps 2 and 3 keep the present
shader, and its cost for each pixel is the measured limit at the screen's own scale (about 125
ms for a frame, whatever the scene content). They are replaced by compositor layers: each
animated subtree is drawn one time into a texture, and a frame draws the textures with a new
matrix and opacity. Design: `docs/designissues/2026-12-03-gpu-compositor-layers.md`; tracking
https://github.com/danbri/factoidal-core/issues/1383 (compositor layers on the GPU). Step 1
stays and is a condition for it.

## 7. Plan, in order of measured gain

1. Skip invisible primitives (finding 4.1). Expected: render call 29 ms to 14 ms on Linux,
   data 2.16 MB to 62 KB. Branch `wip/cull-invisible`.
2. Number conversions (finding 4.2): import `L4Factoidal.Prim.FloatOfNat` in the five render
   modules that lack it, and a fast path for `lean_cstr_to_nat` in our runtime. Expected: up
   to 25% of the render call where arcs are flattened. Branch `wip/cstr-to-nat-fast`.
3. No script turn for CSS transform and opacity animations (branch `wip/css-compositor`,
   in work). Removes 70 to 89 ms from each frame of this page.
4. Phone build with these three, with the render time split in the frame record (Lean call,
   decode and upload, wait for the drawable, submit) and the GPU time, with Lean core and the
   engine at `-O3`, and with `preferredFrameRateRange` and the Info.plist key.
5. Keep the compile between frames on the plain path (finding 4.3), with reuse under any
   affine within the flatness bound (section 6, step 2), and write animated values as numbers,
   not text (the 9.9% of `slotKey`).
6. GPU work (raised by section 9.5: on the phone the GPU is the limit in most seconds, so
   this item is needed together with items 1 and 3), chosen from the phone's GPU time: group
   stack depth from the scene's real
   nesting; drop items that an opaque item covers in a whole tile; one sample in a tile that
   no edge crosses; render scale and sample count as a setting for dense screens; flatness
   tolerance.
7. Script turns away from the main thread; keyframes parsed once for each effect (39% of a
   turn); audio clock as in `docs/designissues/2026-12-02-audio-animation-clock.md`.

Each step reports its number before and after, on Linux and on the phone. Tracking:
https://github.com/danbri/factoidal-core/issues/1381 (frame path and frame budget gate). Checklist
and tools for later work: [`skills/rendering-performance/SKILL.md`](../../skills/rendering-performance/SKILL.md).

## 8. Related work, and how general each finding is (added 2026-12-03, after the owner's questions)

### 8.1 Earlier work that this joins

- https://github.com/danbri/factoidal-core/issues/398 (BubblePopKit: keep scene state on the GPU;
  2026-11-10): primitives kept in GPU buffers with only changes uploaded, a group transform as one
  matrix write, layer textures kept for scroll and zoom in a tolerance, a glyph atlas, binning in
  compute, group opacity. Its comment of 2026-11-15 has the `GpuKernel` modules (kernels from a
  Lean IR with theorems; `Resident.lean`: `plan_noReupload`, `plan_steady`), which are on `main`.
  Section 6 of this record (animated transforms on the GPU) is step 1 of that issue, not a new
  direction.
- https://github.com/danbri/factoidal-core/issues/1124 (kept display list and binary answer;
  2026-11-25 and 26): stage A keeps the last answer for equal inputs (`PlainKey`, `ChromeKey`);
  stage B sends layout as binary sections; stage C lets the host say which page answer it holds
  (`have`) and get `{"kept":id}` or byte patches. Its stage A report says of the path with no
  layers: "which neither host uses". The iPhone host was written a week later on that path.
- https://github.com/danbri/factoidal-core/issues/1363 (group opacity in the GPU scene path; on
  `main`): the grouped shader of finding 4.4.
- https://github.com/danbri/factoidal-core/issues/1365 (iOS cut-paper preview, handoff): asks for
  frame pacing on the device and a split of Lean and GPU cost. Sections 3 and 4 give the Lean
  part; the GPU part is still open.
- https://github.com/danbri/factoidal-core/issues/495 (animation frames fixed at 16 ms slots):
  a page's `requestAnimationFrame` cannot run at 90 or 120 Hz in any host. CSS animations
  computed in the render call do not need it; script-driven animation at those rates does.
- https://github.com/danbri/factoidal-core/issues/1309 (native host: startup, scroll, input and
  frame parity) and https://github.com/danbri/factoidal-core/issues/1233 (desktop host with no
  Deno): the Rust desktop host.

### 8.2 Which host sends which request (verified by a search of each host's source)

| Host | Sends | Engine path |
|---|---|---|
| Deno desktop host (`native_html_engine.ts`, `run_html.ts`) | `layers:true`, `have` | `layersJSON`, `pageArtifact`: kept page layer, kept compile (`WebPaint.retainedAnswer`), byte patches; a scroll in the band makes no engine call |
| Hub (`docs/web/hub/foafnaut/browser-worker.mjs`, `layers.mjs`) | `layers:true`; no `have` | `layersJSON`, `pageArtifact`: kept page layer and kept compile; whole sections sent |
| Rust desktop host (`labs/demos/foafnaut/native-desktop/src/main.rs`) | `shell`, `nativeScroll`, `nativeAnimation`; no `layers`, no `have` | `plainArtifact` |
| iPhone host (`tools/ios/view-host/src/lib.rs`) | `nativeAnimation`; no `shell`, no `layers` | `plainArtifact` |

`plainArtifact` gives the kept answer only when the key is equal and `laid.paint` is empty
(`WebDocument.lean`, `plainKey`), so a frame with an animation value is built whole. The work of
issues 398 and 1124 is therefore not reached by the two Rust hosts. Proposed for item 7 of the
plan (not decided): both Rust hosts use one shared Rust module for the GPU side and the request
contract of the first row, and the reuse rule of section 6 is added to the kept compile, in
place of a third variant on the plain path.

### 8.3 How general each finding is (measured on `main` d18300106, Linux)

- Finding 4.1 (invisible primitives). For HTML the scene already holds only a band near the
  viewport: `web-render/fixtures/status.html` at width 1280 gives 6,264 primitives at height
  400, 8,879 at 800, 14,625 at 1,600 and 14,693 at 3,200. So an ordinary page gains only for
  content with opacity 0 or hidden, and for large shapes and zoomed content. It does not make
  every page faster. The count on real pages is not measured yet.
- Finding 4.2 (number conversion). On the first render of `status.html` (1280x800; 476 M
  instructions in the process, 354 M in the engine call) `Float.ofScientific` is below the
  profile's print threshold. The cost is in arcs (SVG) and in `Graphics`.
- Keyframe values parsed again (section 3). Every page with a CSS animation pays it in each
  script turn. On the first render of `status.html` the grammar match (`CssValues.matchG`) is
  10 M instructions, 2%: no gain for a page with no animation.
- Costs that every page pays in every render call that builds a scene, from the same profile:
  the scene written as bytes (`Scene.jsonWith` 104 M, 22%; of it `float32BytesFast` 70 M),
  the scene build (`WebRenderSVG.toScene` 86 M, 18%), the compile (`Scene.make` 78 M, 16%), the
  tile listing (29 M, 6%), and the release of memory (`lean_dec_ref_cold` 108 M and `mi_free`
  47 M, 33% together, counted inside the other figures). The scene is a list of boxed numbers
  that is turned into bytes and then released. Writing the numbers into a byte array when a
  primitive is compiled is the change that would help every page on every host; it is item 11
  of https://github.com/danbri/factoidal-core/issues/1381.
- Finding 4.3 (nothing kept): every animated or changing frame on both Rust hosts.
- Finding 4.4 (shader): every pixel of every page; HTML is drawn through the same scene and
  shader as SVG.
- Finding 4.5 (build flags): all engine work on the phone; measured effect on this page: none on
  the frame rate (section 9.4).


## 9. Phone builds so far, and the estimate for the next build (2026-12-03)

Owner question, 2026-12-03: "So given all the issues you identified is the next build going to be
much better? Can you summarize the perf improvements we have already shipped since the first
version ran on phone?"

### 9.1 Builds on the phone

The app prints one frame record each second (commit e9689ebbc). The numbers below are medians
over the seconds of a run that had animation and at least 3 frames. Source: the console files of
each run, `/private/tmp/ios-o2/console-*.txt` on the owner's Mac (in no repository).

1. First version (2026-12-02). `Layout`, `WebRender` and `WebDocument` compiled at `-O0`, the
   other engine files at `-O1`. No frame record. The owner reported jank.
2. Every engine file at `-O2` (2026-12-02 22:15). No frame record. Owner: "Yeah i think that is
   improved".
3. GPU scene buffers and the render plan kept between frames (commit e78260399), with the frame
   record (2026-12-02 22:32, 31 s): 3.9 frames per second, frame 251 ms, script turn 63 ms,
   render 188 ms.
4. CSS transform animations applied at the paint stage, with no new layout in each frame (commit
   788a981a1; runs of 2026-12-03 07:18 and 07:47, 42 s and 50 s): 6.3 to 6.5 frames per second,
   frame 139 to 143 ms, script turn 73 to 74 ms, render 76 to 79 ms.
5. The view inside the safe area (1206 by 2334 pixels, 11% fewer than 1206 by 2622; run of
   2026-12-03 08:12, 50 s): 7.7 frames per second, frame 122 ms, script turn 74 ms, render 48 ms.
   This change was for the hidden top of the page, not for speed.

Measured gain: 3.9 to 7.7 frames per second. The gain from build 1 to build 3 was not measured.
"Render" in these records includes the wait for the drawable (finding 4.5 and section 4.7).

### 9.2 Estimate for the next build (not measured)

The next build has the fixes of plan items 1 to 3 (section 7) and the build flags of finding 4.5.
None of them had its final measurement when this was written.

- The script turn leaves the frame (plan item 3): about 74 ms less.
- The render call does less work (plan item 1). Expected on Linux: 29 ms to about 14 ms. The
  number conversion fix (plan item 2) overlaps with it, because most conversions are in the curves
  of the invisible ellipses. `-O3` for Lean core, runtime and engine adds no gain in frame rate (measured, section 9.4).
- Sum: about 30 to 40 ms for each frame, so about 25 to 30 frames per second, 3 to 4 times the
  rate of build 5.
  **Corrected by section 9.5 (2026-12-03):** this sum counts CPU work only. The phone record
  shows a GPU limit of about 118 ms for each picture, so the estimate holds only if the GPU pass
  falls below about 35 ms.
- Limit: with an unchanged scene and no script turn the phone showed 30 frames per second, so
  the GPU pass or the wait for the display takes more than one 60 Hz refresh. 60 Hz needs the GPU
  time measured and reduced, and kept frames in the Rust hosts (items 7 and 8 of
  https://github.com/danbri/factoidal-core/issues/1381, frame path).
- CPU work for each frame on Linux: about 1,060 M instructions today (714 M script turn, 350 M
  render call); about 150 M expected. At 30 frames per second that is about half of today's CPU
  work for each second. Heat and energy on the phone are not measured yet (Checklist 3, items 7
  and 8, of `skills/rendering-performance/SKILL.md`).

Replace this section's estimate with measurements when the build exists: Linux gate values
(`tools/frame-budget.py`), then the phone frame record.

### 9.3 Device build script

`tools/ios/build-device.sh` (2026-12-03) replaces the scripts of finding 4.5 that were in
`/private/tmp` on one Mac. It has one definition of the flags (`flag_groups` in
`tools/ios/build_device_lib.py`): `-O3 -DNDEBUG -fwrapv -ffp-contract=off` for all C that Lean
generates and for the hand-written C, `-O3 -DNDEBUG -ffp-contract=off` for the runtime C++. State
on 2026-12-03: its Linux test passes (`python3 tools/ios/test_build_device.py`: 53 pass, 0 fail,
out of 53); on the Mac, for `--sdk iphoneos`, these steps passed: `runtime` (35 files), `libuv`, `core-c` and
`core` (907 files: 862 of Lean core and 45 of Std.Time, about 4 minutes), and `engine` (706 files:
625 of the engine's Lean core list, 60 of the engine, 21 hand-written; about 12 minutes with 6
jobs). All five archives are arm64. `liblean_core.a` and `liblean_time.a` have no symbol in common.
`libweb_render.a` defines `web_session_new` once and has no `main`. The steps `fetch`, `inputs`,
`app`, `install` and `console` are not yet run on a Mac.

The Mac tree of that run was the engine source of phone build 5 (commit b5d4cb60). Its
`audio_sink.c` was the macOS-only sink, and the `engine` step stopped at that file
(`'CoreAudio/CoreAudio.h' file not found`) after 705 of 706 files. The iOS sink is on `main` from
commit ef0582406.

### 9.4 Flags-only build on the phone: no gain in frame rate (measured 2026-12-03)

An app with the five `-O3` archives of section 9.3, and with the host and page of build 5, ran on
the iPhone on 2026-12-03. Engine source (commit b5d4cb60), host and page are those of build 5. Only
the compiler flags differ: build 5 had engine and runtime at `-O2` and Lean core at `-O1` with no
`-fwrapv`; this build has all of them at `-O3 -DNDEBUG -fwrapv -ffp-contract=off`.

Method: `devicectl device process launch --console` for 90 seconds; 86 frame records (one for each
second, all with 140 animated elements, 1206 x 2334 pixels); the median of each field over the
records. The medians of build 5 were computed the same way.

- Frames per second: 7.7 (build 5), 8.0 (this build).
- Frame time: 122 ms, 124.5 ms.
- Script turn (`presentationMsMean`): 74 ms, 76.6 ms.
- Render call (`renderMsMean`): 48 ms, 44.2 ms.

Result: the render call is 8% shorter, the script turn is 3% longer, and the frame time does not
change. These differences are not larger than the spread between the records of one run (render
call 34 to 140 ms, script turn 55 to 85 ms). The frame time is 7 or 8 refresh intervals of 60 Hz in
both builds.

Cause, from the Linux measurement of section 4: the watched functions with the largest share of a
frame are in the Lean runtime (`lean_cstr_to_nat` 25%, `Float.ofScientific` 26%,
`lean_byte_array_push` 12%), which build 5 already compiled at `-O2`, and their cost is the work
they do (a text-to-number conversion with memory allocation for each call), not the optimisation
level of the caller. The phone times agree with the Linux instruction counts: 714 million
instructions in 76.6 ms and 350 million in 44.2 ms are 8 to 9 thousand million instructions for
each second.

Consequence: the full flags stay (owner decision of 2026-12-03, and one flag set for every build
that gives a speed number), but no frame rate gain comes from them on this page. The gain must come
from less work for each frame: items 1 to 4 of
https://github.com/danbri/factoidal-core/issues/1381 (frame path). Finding 4.5 said that
the effect of the flags on the phone was not measured; this is that measurement. "Render" in
these records includes the wait for the drawable, so a part of the 44 ms is not engine work.

Two more readings of the same 86 records:

- Rate by second. From 38 s to the end every second has 8.0 frames per second and a frame time of
  118 to 125 ms. In the first 37 s, 9 seconds have 4.9 to 6.5 frames per second, with single
  frames of 230 to 290 ms and a render call mean of 83 to 140 ms (at about 3 s, 15 s and 18 to
  21 s). The owner saw these as jumps, most in parts with a short motion: the eye animation of the
  page is 0.35 s (`eyein .35s ease-out`), which is 2 or 3 frames at 125 ms. The page has no
  `steps()` timing.
- The script turn mean rises from 74 ms (5 s) to 85 ms (88 s) with 140 animated values in every
  record. A Linux run of 720 frames at a step of 125 ms (CPU time of each call, the minimum of
  each 60 frames, page `tools/ios/pages/foafnaut-ident-cut-paper.html`) does not show a rise with
  run time: the turn is 65.5 ms with 140 animated values, 76.3 ms with 152 values at 30 s, and
  76.0 to 77.0 ms from 37 s to 90 s (one window 80.6 ms). So the engine's work for each turn does
  not grow with time on Linux. The cause of the rise on the phone is not known; a CPU that slows
  as the phone warms is a possible cause, and the `thermal` and `cpuMs` fields of the next host
  (branch `wip/ios-frame-record`) are the check. The render call mean falls in the same records
  (44 to 37 ms) because it includes the wait for the drawable and the frame time is fixed to a
  whole number of display intervals.

Not recorded in this run: thermal state, Low Power Mode, CPU time of the process, GPU time
(Checklist 3, items 7 and 8, of `skills/rendering-performance/SKILL.md`). The host of build 5 does
not write them.

### 9.5 First record with the time split: the GPU limits the frame rate in most seconds (measured 2026-12-03)

Build: engine source `b5d4cb60` at `-O3` (the engine of section 9.4), host of branch
`wip/ios-frame-record` (commit `d5747adae`), page of build 5. Run of 2026-12-03 11:08, 84
one-second records, read with `tools/ios/frame-record.py`. Console file:
`/private/tmp/bubblepop-ios-build/console-rec.txt` on the owner's Mac (in no repository). The host
compiled against the iPhoneOS 27.3 SDK with no warning.

Medians over the 84 records:

- 7.5 frames per second; frame 124.5 ms; script turn 77.5 ms; render call 45.5 ms.
- The render call is: engine call 24.3 ms (14.8 to 170.3), wait for the drawable 20.0 ms (0.02 to
  37.6), decode 0.44 ms, plan 0.19 ms, upload 0.51 ms, encode 0.20 ms, submit 0.12 ms, present
  0.01 ms.
- Data 2,189,680 bytes and tiles 1,039,950 bytes for each frame.
- CPU time of the process 895 ms for each second: 0.85 of one core (0.64 to 1.0).
- Thermal state `nominal` in all 84 records. Low Power Mode off. `displayHz` 120.
- No tick was skipped after the first second (the idle rule did not apply: each tick had a script
  turn).

**The wait for the drawable shows a GPU limit.** The surface has 2 drawables
(`desired_maximum_frame_latency: 1` in `native-desktop/src/gpu.rs`; wgpu-hal 29.0.4 sets
`maximumDrawableCount` to that value plus 1). One drawable is on the display. `nextDrawable` waits
until the picture before is on the display and the other drawable is free. Sum of script turn,
engine call and wait, for each second:

- Seconds 23 to 62: the sum is 117.3 to 121.2 ms in every second that has no long engine call,
  while the script turn rises from 73.6 to 88.5 ms and the wait falls from 24.3 to 5.4 ms. The CPU
  share rises from 0.80 to 0.95. The frame interval (118.4 to 124.6 ms) does not follow the CPU
  work.
- Seconds 64 to 83 (the lettering): the sum is 130 to 137 ms. The script turn is 88 to 90 ms, and
  the wait is back at 16 to 23 ms. The frame interval is 131 to 141 ms.
- Seconds with a long engine call (140 to 170 ms, seconds 2 and 17): the wait is 0.02 ms. There
  the CPU is the limit.

So a free drawable comes about 118 ms after the frame before it (about 134 ms in the lettering),
and that time sets the frame rate. The GPU timer gave one sample, 107.7 ms from the start of the
vertex stage to the end of the fragment stage (first frame; the timestamp period is 1 ns on Apple
GPUs in wgpu-hal 29.0.4). The sample and the wait agree. Evidence grade: one timer sample and an
inference from 60 seconds of waits; not yet a measured series. Later timer samples did not arrive
(`gpuPassMs` is 107.743 in all 84 records): a defect in the timer or its readback, in repair on
the branch. Until it is repaired, `gpuPassMs` is not valid as a series.

**Consequences.**

1. Two limits of nearly the same size: main-thread work about 104 ms (script turn 77.5, engine
   call 24.3, other stages 2), and the GPU about 108 to 118 ms. A fix of one shows no gain in
   frame rate while the other stays. This is the reason that a CPU-only change can show nothing
   on the phone.
2. The estimate of section 9.2 (25 to 30 frames per second) counted CPU work only. It holds only
   if the GPU pass falls below about 35 ms. Plan item 6 of section 7 (GPU work; item 8 of the
   issue) is not a later item: it is a condition for any gain.
3. The change that cuts GPU work is the same as plan item 1. The shader tests every item listed
   in a tile for each of 4 samples (finding 4.4), and the invisible ellipses are listed. Branch
   `wip/cull-invisible` cuts the rows at request 210 from 134,363 to 932 on Linux. The effect on
   the GPU pass is not measured yet.
4. The next phone build needs: the cull change; timer samples by time (2 each second), with
   counts of samples and rejects in the record; a render scale option (`-BubblePopRenderScale 2`)
   for an A/B test of the GPU limit.

**Script turn.** It rises from 73 ms (second 5) to 89 ms (second 83) with thermal state `nominal`.
On Linux (CPU time for each call, `growth_cpu.py`, 720 frames) the lowest turn time rises from
65.5 to 76.3 ms in the first 30 s, while the animated values go from 140 to 152, and then stays
at 76 to 77 ms to 82 s. The rise on the phone after 30 s (75 to 89 ms) is not reproduced. Cause
not known. Not tested: CPU frequency control that the thermal state does not show; memory growth.

**Rule for the skill** (`skills/rendering-performance/SKILL.md`, Checklist 3): read the wait for
the drawable before any CPU work. A wait above 2 ms means that the GPU or the display is the
limit, and a CPU fix will show no gain in frame rate.

### 9.6 Build with the cull and the fast number conversion: no gain at the screen's own scale; the scale test (measured 2026-12-03)

Build: integration commit 141f96503 (`main` 0e17aec2c with the number conversion fix of finding
4.2, `wip/cull-invisible` 739145585 for finding 4.1, phone host of `wip/ios-frame-record`
ef5e8aaa0). Installed 11:52 UTC. Three runs from one install, 11:53 to 11:57 UTC, thermal state
`nominal` in every record, `displayHz` 120. The values are medians of the records whose start is
between 5 s and 40 s of the run (the same part of the animation in each run; a median over a
whole run is not comparable, because the runs have different lengths). "Before" is the record of
section 9.5 in the same window.

- **Scale 3, the screen's own (1206 by 2334). Before:** 7.2 frames per second, frame 122.4 ms,
  script turn 73.3 ms, engine call 34.3 ms, wait for the drawable 23.6 ms, data 2,189,680 bytes,
  tiles 1,040,168 bytes, CPU 830 ms each second (share 0.81).
- **Scale 3, new build:** 7.3 frames per second, frame 126.4 ms, script turn 61.6 ms, engine
  call 24.5 ms, wait for the drawable 45.2 ms, data 78,352 bytes, tiles 254,096 bytes, CPU 693 ms
  each second (share 0.63). In the window 40 s to 90 s: 7.8 frames per second, frame 122.5 ms,
  engine call 7.8 ms (before 24.1 ms), wait 44.8 ms, CPU 644 ms each second.
- **Scale 2 (804 by 1556), new build, `-BubblePopRenderScale 2`:** 13.3 frames per second, frame
  58.2 ms, script turn 50.5 ms, engine call 15.2 ms, wait for the drawable 0.17 ms, CPU 938 ms
  each second (share 0.90).
- **Scale 1 (402 by 778), new build, `-BubblePopRenderScale 1`:** 15.0 frames per second, frame
  53.8 ms, script turn 48.6 ms, engine call 5.1 ms, wait 0.01 ms, CPU 934 ms each second (share
  0.90).

What this shows:

1. At the screen's own scale the frame is 122 to 126 ms before and after the change. The CPU
   time that the change saved (engine call 34 to 25 ms in the busy window, 24 to 8 ms later;
   137 to 290 ms of CPU each second) became wait for the drawable (24 to 45 ms). The limit is
   the GPU or the display path.
2. The GPU cost at scale 3 does not depend on the scene content: the tile words fell from
   1.04 MB to 0.25 MB and the frame did not change. So the invisible ellipses were not the GPU
   cost (consequence 3 of section 9.5 was wrong: the shader tested them only in the few tiles
   that they cover).
3. With 4/9 of the pixels the wait is gone and the frame rate is 1.8 times higher. Then the
   limit is the main thread: script turn 50 ms and engine call 15 ms for each frame. The CSS
   compositor (branch `wip/css-compositor`) removes the script turn.
4. A cost in proportion to the pixel count fits the three runs: 125 ms at scale 3 is 44 ns for
   each pixel; the same rate gives 56 ms at scale 2 (below the 66 ms of CPU work in a frame, so
   no wait) and 14 ms at scale 1. Not shown: which part of the pass costs it (the pass itself,
   the per-sample setup, the three group arrays of 64 entries that `samplePixel` declares for
   each of 4 samples, the item loop, or the sample count).
5. GPU pass timer: 91 samples chosen, 12 accepted, 78 rejected in the scale 3 run (scale 2: 78,
   9, 69; scale 1: 73, 5, 68). Accepted values at scale 3: 14.0 to 455.1 ms, three of them
   124.9 to 125.6 ms. At 86% rejects the timer does not decide anything yet.
6. The script turn is 61.6 ms when the GPU limits the frame and 48.6 to 50.5 ms when it does
   not. Cause not known (not tested: CPU frequency control while the main thread waits).

Next step on the phone (test only, no engine change): a launch argument
`-BubblePopShaderTest <name>` in the host that swaps the fragment shader for a cut-down variant
(`flat`, `tile-only`, `arrays-only`, `depth8`, `one-sample`). One install then splits the 125 ms.
`flat` is the control: if the frame is still 125 ms with a constant-colour shader, the limit is
not the fragment shader. The shader change is chosen from that result.

### 9.7 Shader test on the phone: the 64-entry group arrays are the GPU limit (measured 2026-12-03)

Host of commit 60be98ec8 (launch argument `-BubblePopShaderTest <name>`, test only: the host
changes the WGSL text that the engine sends; `skills/foafnaut-ios/SKILL.md` says what each name
does). Engine archives of section 9.6, unchanged. One install, six runs of 35 s at scale 3
(1206 by 2334), 12:14 to 12:18 UTC, thermal state `nominal`. Medians of the records between
4 s and 30 s. A number from a variant is not a frame rate of the product.

- Normal shader: 7.3 frames per second, frame 126.5 ms, wait for the drawable 48.7 ms, script
  turn 61.1 ms, engine call 25.2 ms, CPU 645 ms each second.
- `flat` (constant colour, no shader work): 14.0 frames per second, frame 51.9 ms, wait
  0.01 ms, script turn 45.1 ms, engine call 15.9 ms, CPU 1,005 ms each second.
- `tile-only` (tile lookup, no group arrays, no item loop): 13.2 frames per second, wait
  0.01 ms. The owner closed the app during this run (14 records).
- `arrays-only` (group arrays of 64 entries written and read, no item loop): wait 0.01 ms. The
  CPU numbers of this run are not usable (the owner touched the screen: the page was white).
- `depth8` (the normal shader with the three group arrays at 9, 8 and 8 entries, not 65, 64
  and 64): 12.3 frames per second, frame 62.1 ms, wait 0.01 ms, script turn 53.6 ms, engine
  call 19.9 ms, CPU 968 ms each second. The picture looked right.
- `one-sample` (one sample for each pixel, not 4): 15.0 frames per second, frame 53.0 ms, wait
  0.01 ms.

What this shows:

1. The fragment shader is the GPU limit: with a constant colour the wait is gone.
2. The cause is the size of the three local arrays of the grouped shader
   (`groupStackShader`, `gpuOpacityDepth` = 64), used inside the item loop. With 8 entries the
   same shader, with every item and 4 samples, has no wait for the drawable at the screen's
   own scale. The mechanism in the GPU compiler is not known and is not stated here.
3. With 8 entries the limit at scale 3 is the main thread (script turn and engine call, CPU
   share 0.93), as at scale 2 and 1 in section 9.6. The GPU pass time with 8 entries is below
   the frame time of 62 ms; its value is not known (see 4).
4. The GPU pass timer is not valid on this phone: every rejected sample (53 to 61 of 60 to
   62 chosen) has its end time before its begin time (`gpuPassRejectOrder`; zero and
   all-bits-set values: 0). The few accepted values are not used.
5. The owner saw 2 or 3 runs with a white page: those are the variants that draw only the
   background. A test variant needs a label on the screen, or the owner is told before the
   run.

Change that follows: the engine sizes the three arrays to the scene's nesting, in steps (2,
4, 8, 16, 32, 64), branch `wip/shader-group-depth`. Then a phone build. Then the script turn
is the limit, and the CSS compositor branch removes it.

### 9.8 GPU loop on the phone: the GPU pass time for each shader variant (measured 2026-12-03)

Host of commit 8c32aca28 (launch argument `-BubblePopGpuLoop <seconds>`, test only: after that
time of the animation the host draws the same scene again on each display tick, with no script
turn and no engine call; the screen shows the label `TEST: GPU loop`). Engine archives of
section 9.6, unchanged (no depth steps in the engine: `depth8` is the host's text change of
section 9.7). Six runs of 26 s, loop from 10 s of the animation, 12:49 to 12:51 UTC, thermal
state `nominal`, display rate reported 120 Hz. In this mode the frame time is the GPU pass time
rounded up to a whole number of display intervals. The highest rate seen is 60 frames per
second. Medians of 13 or 14 records of one second each.

- Normal shader (group arrays of 65, 64 and 64 entries), scale 3: 8.0 frames per second,
  frame 125.0 ms, CPU 19 ms each second.
- `depth8` (arrays of 9, 8 and 8), scale 3: 29.9 frames per second, frame 33.4 ms, lowest
  second 27.0 frames per second, CPU 30 ms each second.
- `one-sample`, scale 3: 60.0 frames per second, frame 16.7 ms.
- `tile-only`, scale 3: 60.0 frames per second.
- `flat`, scale 3: 60.0 frames per second.
- `depth8`, scale 2 (804 by 1556): 59.7 frames per second, frame 16.75 ms, lowest second 59.2.

What this shows:

1. With the 64-entry arrays the GPU pass is 125 ms for this scene at the screen's own scale.
   That is the 7 to 8 frames per second of every phone build until now (sections 9.4 to 9.6).
2. With 8 entries the GPU pass is at most 33.4 ms: 3.7 times less. The GPU then permits
   30 frames per second at the screen's own scale with 4 samples for each pixel, not 60.
3. The number of samples is the next GPU factor: with one sample the pass is at most 16.7 ms.
   At scale 2 with 4 samples it is also at most 16.7 ms (2.25 times fewer pixels).
4. 60 frames per second at the screen's own scale with 4 samples needs less shader work for
   each pixel: layers kept as textures
   (`docs/designissues/2026-12-03-gpu-compositor-layers.md`,
   https://github.com/danbri/factoidal-core/issues/1383), or a shader that walks the item list
   one time for each pixel and tests the 4 samples inside the walk.
5. No value above 60 frames per second was seen with a reported display rate of 120 Hz. The
   cause is not examined here (the surface has `PresentMode::Fifo`; the app's `Info.plist` has
   no `CADisableMinimumFrameDurationOnPhone` key). A pass shorter than 16.7 ms is not
   measurable with this mode until that is changed.
6. The timer record `gpuPassOrderMs` (begin time less end time of the rejected samples) is 382
   to 500 ms in all six runs. The cause is not known. The GPU pass timer stays not valid on
   this phone; the loop mode is the measurement of the pass time.

Not measured here: the pass time with arrays of 3, 2 and 2 entries, which the engine of
`main` 00ebaa592 sends for this page (nesting 2 in all 240 frames). It is at most the `depth8`
value.

### 9.9 Build 3 on the phone: depth steps and the CSS compositor give 27 frames per second (measured 2026-12-03)

Integration commit b08a79212 (`main` 1356690b3, the shader group depth steps 9b60c8ec4, the CSS
compositor 97f5fdf30, the GPU loop host 8c32aca28), branch `wip/ios-next-build-3`. Engine at
`-O3` (71 of 706 engine objects compiled again), installed 13:13 UTC. Three runs: the screen's
own scale for 70 s, scale 2 for 45 s, the GPU loop for 26 s. Medians of the one-second records
between 5 s and 40 s. "Before" is the build of section 9.6.

- Scale 3 (1206 by 2334), before: 7.3 frames per second, frame 126.4 ms, 202 script turns of
  61.6 ms, engine call 24.5 ms, wait for the drawable 45.2 ms, CPU 693 ms each second.
- Scale 3, build 3: 27.0 frames per second (30.0 in each second that has no long frame), frame
  33.2 ms, 0 script turns, engine call 17.8 ms, wait for the drawable 16.6 ms, CPU 563 ms each
  second. Thermal state `nominal` to 35 s, then `fair`.
- Scale 2 (804 by 1556), before: 13.3 frames per second, frame 58.2 ms, script turn 50.5 ms,
  engine call 15.2 ms, wait 0.17 ms, CPU 938 ms each second.
- Scale 2, build 3: 25.9 frames per second, frame 33.2 ms, 0 script turns, engine call
  16.6 ms, wait 18.4 ms, CPU 540 ms each second. Thermal state `fair` (this run came second).
- GPU loop at scale 3 with the engine's arrays of 3, 2 and 2 entries: 26.7 frames per second,
  frame 37.45 ms, thermal state `fair`. The `depth8` run of section 9.8 had 29.9 at `nominal`.
  This mode shows no gain from 8 entries to 2.

The whole run at scale 3 has 3 script turns, all in the first 2 seconds (the Linux count of the
compositor branch is also 3 for 240 frames).

What this shows:

1. The frame rate at the screen's own scale is 3.7 times the rate before. The two causes
   removed are the 64-entry arrays of the grouped shader (section 9.7) and the script turn of
   each frame (`docs/designissues/2026-12-03-css-compositor.md`).
2. The frame time is 33.2 ms at scale 3 and at scale 2: two display intervals of 16.7 ms. At
   scale 2 the GPU pass alone fits one interval (section 9.8: 59.7 frames per second). The
   frame loop makes the engine call (14 to 18 ms) and then waits for the drawable (16 to
   18 ms), in sequence on the main thread, so one frame uses two intervals. A lower resolution
   gives no gain with this frame loop.
3. Long frames stay. Between 5 s and 55 s, 15 of 49 seconds at scale 3 have a frame of more
   than 100 ms (160 to 250 ms), and 18 of 37 at scale 2. In three stretches (near 2 to 4 s, 12
   to 15 s and 18 to 20 s) the mean engine call of a whole second is 35 to 158 ms and the rate
   is 6 to 17 frames per second. No script turn runs there, so the time is in the render call.
   The cause is not measured yet. The compositor record counts 38 frames with a layout in 240,
   because an animated `opacity` has no paint slot; a check of that against these times is
   in progress.
4. From 55 s (the lettering at the end) at scale 3 the frame time is 43 to 67 ms (15 frames
   per second) and the wait for the drawable is 23 to 47 ms, with the engine call near 20 ms.
   The GPU pass is the limit there. Not measured at scale 2 (that run stopped at 42 s).
5. Heat: the thermal state went from `nominal` to `fair` after 35 s of the first run, at
   563 ms of CPU each second and a GPU that is busy for most of each frame.

A test of the surface setting `desired_maximum_frame_latency` 2 (three drawables; `gpu.rs`
line 795 has 1) is in section 9.10.

Changes that follow, in the order of their measured effect on what a person sees:

1. No slow render call for an animated `opacity` (or the real cause of item 3, when the check
   is done).
2. A frame loop that does not put the engine call and the wait for the drawable in sequence:
   the result of the test above decides between a surface setting and an engine thread.
3. Less GPU work for each pixel (section 9.8, item 4).

### 9.10 Test host with three drawables: 36 frames per second at scale 3, 50 at scale 2 (measured 2026-12-03)

Test host, not a commit: the host files of build 3 with one line changed in `gpu.rs`
(`desired_maximum_frame_latency: 2`, so the surface has three drawables and the call that gets
the next drawable does not wait for the frame before). Engine archives of build 3, unchanged.
Installed 13:22 UTC; the first two attempts did not start (the phone was locked); runs at
13:30 to 13:32 UTC: scale 3 for 45 s, scale 2 for 40 s, GPU loop for 26 s. One-second records
between 5 s and 38 s (32 or 33 records for each run).

- Scale 3, build 3: median 25.8 frames per second, frame 33.2 ms, engine call 17.8 ms, wait
  for the drawable 16.6 ms, CPU 563 ms each second.
- Scale 3, three drawables: median 35.8 frames per second, frame 24.8 ms, engine call
  14.3 ms, wait 13.0 ms, CPU 529 ms each second.
- Scale 2, build 3: median 25.8 frames per second, frame 33.2 ms, engine call 16.6 ms, wait
  18.4 ms, CPU 545 ms each second.
- Scale 2, three drawables: median 49.8 frames per second, frame 16.5 ms, engine call 9.5 ms,
  wait 4.8 ms, CPU 521 ms each second. 15 of 33 seconds have 57 frames per second or more.
- GPU loop at scale 3, three drawables: 28.9 frames per second (26.7 with two; thermal state
  `fair` in both).
- Seconds with a frame of more than 100 ms: 15 to 18 of 32 or 33 in all four runs.

What this shows:

1. Item 2 of section 9.9 is confirmed: with two drawables each frame uses two display
   intervals. With three, the frame time at scale 2 is one interval in the steady seconds.
2. At scale 3 the GPU pass is the limit (about 28 to 36 frames per second with 4 samples for
   each pixel). At scale 2 the phone reaches 60 frames per second in the seconds that have no
   long frame.
3. The engine call is shorter with no engine change: median 9.5 ms at scale 2 (16.6 before),
   and 3.5 ms in the seconds in which the wait for the drawable is 0. The cause is not
   measured.
4. The long frames (160 to 250 ms) are now the largest defect that a person sees: they are in
   about half of the seconds, at both scales and with both settings.

Cost of three drawables: one more frame can wait in the queue, so a picture can be one display
interval later after an input. For an animation with no input that is not visible.

Changes that follow (branch `wip/ios-frame-loop`, in work): the frame latency is a setting of
the surface, 2 on the iOS view host, with a launch argument and a record field; and a Lean
rule that gives the render scale of the next frame (not more than 2 while a native animation
runs, the screen's own scale when nothing animates), so that the 60 frames per second of
scale 2 are available now, and a still picture stays at full resolution. The rule is a
stopgap for the GPU pass time at scale 3; the layers of
https://github.com/danbri/factoidal-core/issues/1383 are the fix for that.

### 9.11 The long frames are layout calls for animated `opacity` (measured on Linux, 2026-12-03)

Method: Linux, engine cd98b5aa1 (`main` 881d37351 with the CSS compositor), ident page at 402 by
778 CSS pixels, scale 3, the phone's host rule, step 17 ms, 4,118 frames (70 s of animation
time). For each render call: the engine's own work counts of that call (op `frameWork`) and
the CPU time of the process. Tool: `tools/ios/replay-frame-loop.py --frame-work` (branch
`wip/css-compositor`).

Classes of render call:

- `layout` (new layout: cascade, layout, scene, compile): 241 calls, CPU median 231 ms, 95th
  percentile 346 ms, largest 411 ms.
- `paint` (kept layout, new scene from `WebPaint.patch`: the compositor path): 2,741 calls,
  median 11.0 ms, 95th percentile 15.8 ms.
- `same` (kept layout, the scene of the frame before): 1,133 calls, median 10.8 ms.

The layout calls are 59.0 s of the 103.2 s of CPU of the run. No script turn is in them.

Cause:

- 228 of the 241 layout calls: a value of `opacity` changed. The `transform` of an SVG
  element is a paint slot (`WebPaint.animatedSlots`); an `opacity` item stays in the layout
  key, so each new value is a new key and a full layout.
- 13 of 241: an animated item was added or removed (an animation starts after its delay, or
  ends with no fill), which changes the set of slot items in the key.

Where, in animation time: 1.6 to 3.1 s (89 calls; the four `.rip` ellipses), 13.4 to 14.0 s
(34; `g.f3fade`), 17.0 to 17.7 s (10; the `g.drop2` and `g.wx` groups), 18.2 to 18.9 s (32;
`text.sub`), 22.0 to 23.0 s (60; the HTML paragraph `p.hint`), and single calls at 11 other
times. These are the stretches of the phone record in section 9.9, item 3. 20 seconds have one
or more layout calls.

Changes that follow (branch `wip/opacity-slot`, in work):

1. A paint slot for the `opacity` of SVG elements, with the element's own opacity scope, so
   that group opacity stays exact where children overlap. A scope of opacity 1 must add no GPU
   work.
2. For an HTML element the key holds only the class of the value (zero or not zero). CSS
   `opacity` between 0 and 1 on an HTML element is refused today (`Style.lean`, line 2223):
   https://github.com/danbri/factoidal-core/issues/1385 (no group compositing for HTML boxes).
3. One key item for each node that has a `transform` animation, for the life of the
   animation snapshot.
4. A reply field `frameClass` behind a request switch `"stats": true`, so that the phone's
   record counts the layout calls.

Also measured: a `same` call costs as much as a `paint` call. `compositedFrame` is 23.4 M of
the 72.5 M instructions of a render call, and all big-number work of the render call is in it
(`Easing.solveGo`, `bezNum`, `Fix.roundDiv`, `Fix.mul`). That is a later change.

### 9.12 Build 4 on the phone: the sound engine; after a tap each frame has a script turn again (measured 2026-12-03)

Build 4 is the engine of integration commit b19abec2a (build 3 merged with `main` 52d916d9a, the
Web Audio and typed array work) with the test host of section 9.10 (three drawables). Two runs:
60 s at the screen's own scale (3), 45 s at scale 2. Medians of the one-second records.

Before any touch:

| Run | Frames per second | Frame time | Engine call | Process CPU for each second |
|---|---|---|---|---|
| Scale 3 | 36.2 | 21.05 ms | 11.6 ms | 486 ms |
| Scale 2 (no touch in this run) | 51.3; 60 in the seconds 34.8 to 42.8 | | | |

These are the numbers of section 9.10. The sound engine in the build does not slow the first
play.

In the scale 3 run the owner touched the screen at 32 s. The record after that:

| Event | Time | Instructions | Notes |
|---|---|---|---|
| Touch down | 194.1 ms | 942 | answer `changed: false`, `nextWake: null` |
| Touch up | 14.6 ms | | the page's click handler calls `play(true)` |
| Presentation turn, clock 32,255 | 634.4 ms | 652,882 | the page's `score()`; `nextWake` 32,256 |
| Touch down | 2,011.5 ms | 1,827 | `changed: true` |
| Touch move | 1,597.9 ms | 1,739 | |
| Touch move | 1,796.6 ms | 1,139 | |
| Touch up | 2,037.8 ms | 8,338 | |
| Presentation turn, clock 40,343 | 221.3 ms | 4,985 | 23 instructions for each ms |
| Presentation turn, clock 40,742 | 842.0 ms | 659,584 | `score()` again |

No one-second record has a time between 33.2 s and 41.1 s; the next record has 11,292 ms of
process CPU. From 42 s to the end of the run: 7 to 15 presentation turns each second, one for
each render call; 47 to 72 ms for each turn; engine call 18 to 229 ms; wait for a drawable 0 ms;
3 to 13 frames per second; process CPU 1,618 to 1,938 ms for each second. The owner heard the
sound.

Causes. Parts 1 to 3 are from the source of b19abec2a; a run on Linux that counts the layouts
of each turn is in work (branch `wip/css-compositor`). Part 4 is from the app bundle.

1. **A running sound context asks for a turn each 25 ms.** `WebScripts.lean`, the `nextWake`
   field of a turn answer: `if WebAudio.Api.needsTurns s.host.web.audio then some (loop.clock +
   audioTurnMs)`, with `audioTurnMs = 25`. `needsTurns` (`WebAudio/Api.lean`) is true while a
   real-time context is `running`. The host runs a presentation turn when its clock reaches
   `nextWake`. A frame takes longer than 25 ms, so each frame has a turn.
2. **Each presentation turn computes a layout.** `presentationHost` (`WebScripts.lean`) calls
   `host.catchUp` when the compositor is on and then `host.measured`. `catchUp` moves the
   animation time, so the kept layout is not at that time and `measured` computes a new one,
   although no script ran and the document did not change. The render call computes the
   animated values itself from `timelineMs`, so it does not use this layout. In the first play
   there is no turn after 2 s, so this cost did not show.
3. **A pointer event costs 8 layouts.** After the story (20 s) the page's `pointermove` handler
   calls `gaze()`: for each of the 8 `.track` elements it reads `getBoundingClientRect()` and
   then writes `style.transform`. Each read after a write computes a full layout. The host sends
   a pointer move with each touch phase. 1.6 to 2.0 s for each touch event; the four events of
   the second touch are the 8 s with no record.
4. **Sound did not start at load.** The answer of the first touch has `nextWake: null`: no
   sound context was running before the tap. The app bundle held a page file from a temporary
   folder of the Mac, older than `tools/ios/pages/foafnaut-ident-sound-noconv.html`, with no
   `play(false)` call at load. The host sent `dangerouslyPermitAudio` and printed its warning.

The engine call of a frame is also slower after the tap (18 to 229 ms; 11.6 ms before). The
host sends `"full": true` in each presentation request and replaces its `commands` and
`animated` values with each answer; whether that makes the render call a layout call is part of
the Linux run.

Changes that follow:

1. Engine (`wip/css-compositor`): a presentation turn with the compositor on computes no layout
   when the document did not change since the kept layout. A budget in `tools/frame-budget.py`:
   0 layouts for each presentation turn while a real-time sound context runs.
2. Engine (with the opacity slot of section 9.11): a script write of an inline `transform` or
   `opacity` is a paint change, and `getBoundingClientRect()` after it computes no layout.
   Budget: at most 1 layout for each pointer event with the `gaze()` pattern.
3. Host (`wip/ios-frame-loop`): the app bundle takes the page from `tools/ios/pages/` and the
   host prints the page's SHA-256; `full` only in the first turn; the sound counters and the
   layouts of a touch in the record.
4. Later: `needsTurns` asks for a turn only when the rendering side has an event for the page.
   A turn that costs no layout comes first, because timers of other pages give the same load.

The next phone build has the page of the repository, so its first play has sound. Without
change 1 that first play would run at the 3 to 13 frames per second measured here.

**Check of causes 1, 2 and 4 on the phone (same day).** The app of build 4 with one change: the
page file of the repository (SHA-256 23309a0c…, with `play(false)` at load), no touch, one run of
40 s at scale 3. The engine started the score at load with no tap: a presentation turn at clock
95 with 652,513 instructions (465 ms). From the first second to the last, each render call has a
presentation turn (turns = renders in all 37 one-second records). Presentation 33 to 59 ms for
each turn. Median 12.8 frames per second (36.2 with no sound context); lowest seconds 3.9 to
6.0, highest 20.6. Process CPU 1,178 to 1,700 ms for each second (486 with no sound context).
Thermal state `nominal` for the 40 s. Not known from this run: whether the sound was heard from
the start (the record has no sink counters yet), and its sync with the picture.

### 9.13 Builds 5 and 6 on the phone: a turn that changes nothing makes no layout; 55 to 60 frames per second with sound at scale 2 (measured 2026-12-03)

Build 5 is the engine of integration commit 1f1d67491: build 4, the engine fix A2 (1fc3937bb) and
the host of 88ab1f561. Build 6 is d482f472: build 5 and the engine fix A3 (39ef03fce). The only
source difference between the two is `formal/lean4/L4Factoidal/WasmVM/Hosts/Page.lean`.

The host of both builds: the page of the repository (SHA-256 23309a0c…, sound at load);
`"full": true` only in the first turn; animation scale 2 while values animate
(`kDefaultAnimationScale`), the screen's scale 3 when they do not; frame latency 2; the record
fields `footprintMb`, `footprintPeakMb`, `threads` and the sound counters.

**The two engine fixes.**

- A2 (`labs/demos/foafnaut/WebScripts.lean`, `presentationKeeps`): a presentation turn in which
  no script ran and the document did not change does not call `catchUp` and `measured`. This is
  change 1 of section 9.12.
- A3 (`Page.lean`, `Host.unheard`): each iteration of an infinite CSS animation of the page
  (`nict`, `idlehop`, `boil`) queued an `animationiteration` event. `Animation.compositorEligible`
  is false while an event waits, so the compositor was off for two turns, about 6 times a second,
  although no script of the page listens for the event. With A3 an event that no listener hears
  does not count for eligibility and is dropped at catch-up. Theorems `Host.unheard_block`,
  `Host.unheard_events`, `Host.catchUp_events`. A page that listens (`compositorBlock`) keeps the
  old path.

**Runs.** Four cold starts, 16:30 to 16:34 UTC, no touch, sound from load, `displayHz` 120.
Medians of the one-second records.

| Run | Build | Option | Records | Frames per second | Presentation turn | Engine call | Process CPU for each second | Footprint, first to last (highest) |
|---|---|---|---|---|---|---|---|---|
| `b7-default` | 5 | none | 55 | 16.3 | 32.9 ms | 16.4 ms | 1,262 ms | 410 to 600 MB (654) |
| `b8-default` | 6 | none | 57 | 55.7 | 0.9 ms | 4.5 ms | 728 ms | 407 to 386 MB (472) |
| `b8-stats` | 6 | `-BubblePopFrameStats 1` | 47 | 48.3 | | | | |
| `b8-scale3` | 6 | `-BubblePopAnimationScale 0` (scale 3 during motion) | 46 | 25.1 | | 13.9 ms | 1,085 ms | 406 to 615 MB (629) |

Frames per second by time of the run (medians):

| Run | 0 to 5 s | 5 to 20 s | 20 to 40 s | 40 s to the end |
|---|---|---|---|---|
| `b7-default` (build 5) | 4.8 | 13.2 | 18.4 | 17.3 |
| `b8-default` (build 6) | 4.3 | 27.6 | 56.0 | 56.0 |
| `b8-stats` (build 6) | | | 54.4 | 60.0 |
| `b8-scale3` (build 6) | | | 26.6 | 29.2 |

Build 5 made 769 presentation turns for 874 render calls. Build 6 made 1,357 turns for 2,557
render calls (0.53 turns for each render call: the sound context asks for a turn each 25 ms).

**Build 6 from 25 s to the end (the page's idle motion, with sound):** 55 to 60 frames per
second in each second; presentation turn 0.8 to 0.9 ms; engine call 4.3 to 4.5 ms; process CPU
about 700 ms for each second; longest frame of a second 29 ms (one frame of two display
intervals in most seconds); footprint flat at 386 MB from 23 s; 13 to 25 threads. The GPU pass
sample is 19.6 ms at scale 2 (build 5: 12.7 ms). That sample is longer than one 60 Hz interval
while the rate is 55 to 60; the reason is not known (one sample each 500 ms; three drawables).

**Build 6, the slow parts.**

1. Start: the seconds at 0.0, 2.3 and 3.4 s have 2.3 to 4.3 frames per second and an engine call
   of 115 to 186 ms. No split of these seconds exists yet.
2. Story part (5 to 25 s): median 27.6 frames per second, with frames of about 250 ms; the
   seconds at 18.1 and 19.2 s have 4.6 frames per second and an engine call of 145 to 162 ms.
   Cause, from a Linux run of the same engine commit (page `ident-sound`, 640 frames of 34 ms,
   page writes counted with a `MutationObserver`): after the load the scripts of the page write
   nothing to the document (2 mutation records in the run). The layouts of 2 to 20 s (186; 405
   with A2 only) come in groups of 3 turns at the end of a CSS animation, 62 groups. A story turn
   with a layout costs 184 ms of CPU on Linux, one without 4.5 ms. Mechanism, read from the code
   and not yet traced: at the end of an animation `Player.updateFinished` adds a `notify` act;
   while an act waits the page is not eligible for the compositor; the hold time that is set at
   the end changes `Compositor.key`, which makes one layout by itself. So the opacity paint slot
   of section 9.11 does not remove these layouts. The assumption of section 9.11 and of the
   report of that day ("animated opacity and script writes go through layout" as the cause of
   the story part) was wrong for the script writes.
3. Full resolution during motion (`b8-scale3`): 25 to 29 frames per second, steady. The wait for
   a drawable is 19 to 23 ms: the GPU limits the rate, as in section 9.10.

Linux numbers of the same two engine commits (`tools/frame-budget.py measure`, page
`ident-sound`): layouts in quiet presentation turns 344 with A2, 161 with A2 and A3 (559 quiet
turns; the budget is 0); CPU median of a quiet turn 79.9 ms, then 6.6 ms; layouts after the
story (20 to 32 s) 179, then 3.

**Sound.** The record now has the sink counters.

| Run | Sound played | Sink underruns | Notes |
|---|---|---|---|
| `b7-default` | 57.7 s of 58.0 s | 11 | 6,016 silent frames |
| `b8-default` | 58.3 s of 58.7 s | 25 | all before 21 s |
| `b8-stats` | 37.8 s of 48.8 s | 39 | the sound started about 11 s late |
| `b8-scale3` | 45.0 s of 48.6 s | 638 | 160,768 silent frames; about 15 more underruns in each second, to the end of the run |

In `b8-scale3` the underruns continue in the quiet part, where the page scripts do almost
nothing and the main thread waits for drawables. What the audio render task waits for is not
known. A cost of the render plan that grows too fast with the graph was found on Linux the same
day (https://github.com/danbri/factoidal-core/issues/1384, branch `wip/1384-audio-plan-cost`:
`Plan.of` of a graph of 205 nodes with one feedback delay 44 ms, then 1.4 ms); whether the page
reaches such a graph is not yet measured.

**Memory and threads.** First numbers on the phone: footprint 386 to 472 MB at animation scale
2, up to 654 MB in build 5 (with changes of about 100 MB between seconds), 615 MB at scale 3,
with a step of 218 MB at 5.5 s of that run. Peak field 500 MB (build 6), 696 MB (build 5).
12 to 25 threads.

Cause of about 300 MB of it, measured on Linux the same day
(https://github.com/danbri/factoidal-core/issues/1387, audio buffer copies): each
`AudioBufferSourceNode` gets its own copy of the samples of its `AudioBuffer` (op 184 of
`WebAudio/Api.lean`, at each `start()`), and the page starts some hundreds of noise bursts from
one buffer of 2 s. Anonymous resident memory of the replay process (engine of 39ef03fce, 24
frames, `RssAnon`): 379 MB with sound at scale 3, 380 MB at scale 2, 357 MB at scale 1; 83 MB
with no sound; 161 MB with sound when the page's noise buffer is 0.2 s long. In a run of 1,800
frames the level is 386 MB at frame 12 and 425 MB at frame 1,123 (a growth of about 40 MB that is
not explained). The phone's 386 MB agrees with the Linux number. The step of 218 MB in the scale
3 run and the changes of about 100 MB between seconds in build 5 are not explained.

**Defects found by these runs and by the Linux work of the same hours.**

- With `-BubblePopFrameStats 1` no record has a `frameClass` field (run `b8-stats`).
- On a page that the compositor runs, a script write of a property that a delayed animation
  animates starts a wrong transition (2 animations where 1 is correct). In builds 3 to 6. Fix:
  `Host.noteNow`, commit 460b7076b on `wip/css-compositor`; test
  `tools/ios/test_delayed_animation_write.py`.

**Not known:** what the owner saw and heard in the four runs, and so whether the picture of A3
was correct on the phone (A3 had its first run on any machine in `b8-default`; a Linux run after
it found no tick whose values differ from the last drawn frame); why the GPU pass sample differs
between builds 5 and 6; the cause of the underruns at scale 3; what holds the 83 MB of the page
with no sound.

**The first 5 s have the cause of the story part** (Linux, same run, split by second): 39 CSS
animations end between 1.3 and 3.7 s (30 `fall`, 4 `rip`, 2 `landfall`, 2 `absorb`, `hint`).
Turn layouts: 7, 19, 35, 21, 0 in the seconds 0 to 5. Layout-class render calls: 2, 41, 59, 18,
0, at a CPU median of about 600 ms each on Linux; 57 of them have no turn layout in the same
frame (the frame is not composited while an end waits, so the render call computes the layout).
The render calls cost about 69 s of CPU in 1 to 4 s, the turns about 14 s. In 4 to 5 s there is
no layout and 50 paint-class render calls (median 21 ms).

**Order of the open speed work after these runs** (by expected gain on the phone):

1. The layouts at the end of CSS animations (story part): drop the acts of animations that no
   script holds, then make the end of an animation of paint values only a segment of the
   keyframe program, so that the key does not change. Branch `wip/css-compositor`.
2. Sound: the plan cost fix on the phone (build 7), counters that name what the render task
   waits for, then the fix. Branch `wip/1384-audio-plan-cost`.
3. Full resolution at 60 frames per second: GPU layers
   (`docs/designissues/2026-12-03-gpu-compositor-layers.md`). The first raster rules of stage 0
   do not pay on this page (about 0.5 GB of rasters for a frame, 1.9 times the pixels of a full
   frame drawn again); new region and scale rules are evaluated on a per-layer dump before more
   host work. Branch `wip/layers-stage0`.
   Second route for the same item, with no raster kept: one walk of the item list for a pixel
   whose four samples agree (section 9.14,
   https://github.com/danbri/factoidal-core/issues/1388); its count comes first.
4. The first 5 s: a split by turn of the Linux run, then a fix.
5. Touch: inline `transform` and `opacity` writes as paint changes (change 2 of section 9.12).
6. Memory: one copy for each audio buffer content
   (https://github.com/danbri/factoidal-core/issues/1387); a memory budget for page
   `ident-sound` in `tools/frame-budget/pages.json`. This goes with item 2 (the same agent, and
   the same load turn sends the copies).

### 9.14 Full resolution: one walk of the item list for a pixel whose four samples agree (design, 2026-12-03; the gain is an estimate, not measured on the engine)

**Purpose.** Item 3 of the order of section 9.13: 60 frames per second at the screen's own
scale (1206 by 2622). Section 9.8 gave the GPU pass at that scale: at most 33.4 ms with 4
samples for each pixel, at most 16.7 ms with one. Build 6 at that scale gave 25 to 29 frames
per second with the GPU as the limit (section 9.13).

**Related work, searched first.** Section 7, item 6 ("one sample in a tile that no edge
crosses"; "drop items that an opaque item covers in a whole tile"). Section 9.8, point 4 ("a
shader that walks the item list one time for each pixel and tests the 4 samples inside the
walk"). GPU layers: `docs/designissues/2026-12-03-gpu-compositor-layers.md`,
https://github.com/danbri/factoidal-core/issues/1383 (GPU compositor layers). This section makes
the two candidates of sections 7 and 9.8 one specified step. Tracking:
https://github.com/danbri/factoidal-core/issues/1388 (scene shader: one walk for a pixel whose
four samples agree).

**What the shader does today** (`sceneShader`, `labs/demos/foafnaut/SVG.lean`; constants in
`Graphics.lean`). `fragment` calls `samplePixel` at 4 positions in the pixel
(`pixelSampleFirstOffsets`), and at 12 more (`pixelSampleRestOffsets`) when two of the four
values differ by more than 1/64 in a channel. Each call walks the list of the pixel's tile.
For each item it reads the record, then runs the clip tests, the fill test (for a path:
`pathWinding`, a loop over the edges of the sample's row band), the stroke pieces of the
sample's cell, the paint and the group stack. The position of the sample enters a call in two
ways only: (a) Boolean tests (clip, fill, stroke piece); (b) `paintSample` for a gradient or an
image (`row.w<0`). A flat paint does not read the position.

**The rule.** A new function walks the list one time for the pixel. For each item it runs each
Boolean test for the 4 positions (in the winding loop each edge is read one time and compared
with 4 points). The pixel is *in agreement* when, for each item, each test gives the same
result at the 4 positions and each paint that is used is flat. For a pixel in agreement the
function returns `(s+s+s+s)/4`, where `s` is the value of the walk, computed with the same
operations in the same order as `samplePixel`. For a pixel not in agreement the shader runs
the present code with no change (4 calls, then 12 more by the present test).

**Why the picture does not change.** For a pixel in agreement, the 4 calls of today do the same
operations on the same values: each branch is taken the same way, and each paint is a constant.
So the 4 values are equal to `s`, their spread is 0, the 12 more samples are not taken, and
today's result is `(s+s+s+s)/4` in binary32. The new path returns the same expression. The
result is equal bit for bit, not only inside a tolerance. An edge of an item that an opaque
item covers makes the pixel "not in agreement"; that lowers the gain, not the correctness.

**Theorem proposals** (over the CPU statement, `adaptiveSampleAt` and the fold of
`Scene.sampleAt`). (1) If `at_` gives one colour `c` at the four first offsets, then
`adaptiveSampleAt at_ rows px py` is `(c+c+c+c)/4` with the operations of the definition.
(2) If each test of each listed item gives the same result at two positions, and each paint
used is flat, the fold gives the same colour at the two positions. Says: the fast path gives
the pixel that the present shader gives. Does not say: anything about GPU time, or that the
WGSL text is the CPU statement (the pixel compare below checks that).

**Estimate of the gain.** Pictures of the page from Chromium at 1206 by 2334, at 1.5, 3, 8, 15,
24 and 32 s (`tools/frame-budget/edge-shots.js`, then `tools/frame-budget/edge-share.py`):
0.7 to 1.4% of the pixels are next to a colour change. This is not an engine measurement, and
it sees visible edges only. With `e` the share of pixels not in agreement and
`w` the cost of the walk with 4 positions (one sample = 1): today 4 + 12e walks for each
pixel, with the rule w + 16e (the walk, then the 16 samples of today for a pixel not in
agreement). For e = 0.014: 2.7 times less GPU work at w = 1.3, 3.4 times at w = 1, 1.9 times
at w = 2. `w` is not known; the GPU reads the records
and the edges one time in the walk, and that read is expected to be the larger part of a
sample on a phone GPU.

**A second mechanism, not chosen for the first step.** A flag for each cell of 8 by 8 pixels
from the tile listing ("no edge, piece or clip boundary of a listed item meets the cell"). It
needs edge-against-cell tests on the CPU in each listing (the listing is made again in each
paint-class render call: 2,477 calls in the sound run of section 9.13), new words in the tile
buffer, and it decides for 64 pixels at a time (2.7 to 4.6% of the cells hold a visible edge
against 0.7 to 1.4% of the pixels). The same test is needed later for "drop items that an
opaque item covers in a whole tile", which lowers the cost of each walk; that is a separate
step with its own count.

**Count first** (rule of `skills/subagent-prompting`: a count before the fix is ordered). For
the page at 1206 by 2622, at 1.5, 3, 8, 15, 24 and 32 s, from the engine's own scene:

1. the share of pixels in agreement, hidden items included;
2. the share of pixels where a gradient or image paint is used;
3. the mean number of items walked for a sample, and the mean number of edges tested;
4. on lavapipe, the time of the pass today against the `one-sample` variant (this ratio is the
   upper limit of the gain on that driver; a phone GPU can differ).

The count is a variant of the shader that writes these as the colour of the pixel; the walk
with 4 positions is the code that the fast path needs. Decision: continue when number 1 is at
least 90% at each of the six times; else stop and report.

**Checks of the fast path.** Pixel compare with tolerance 0 against the present shader on
lavapipe, for the six times and for the scenes of `group_depth_gpu_test.ts`; the WGSL of each
depth step compiles (naga); the first frame time does not rise (the shader text is longer:
`firstFrameMs` before and after); a number for `tools/frame-budget.py` (share of pixels on the
fast path for page `ident-sound`). On the phone: a GPU loop run (`-BubblePopGpuLoop`) at scale 3
in the next phone build; target: pass at most 16.7 ms.

**Relation to layers.** Layers lower the work for pixels that do not change; this rule lowers
the work of each pixel that is drawn. The gains multiply. This rule keeps no raster (no memory
cost) and has no rule for which layer is drawn again. If decision number (b) of layers stage 0
fails (new pixels for each frame above 0.2 of a full frame), this rule is the main route for
item 3.

### 9.15 A steady frame: the engine makes the whole scene again when 2 to 5 transforms change (measured 2026-12-03)

Owner, 2026-12-03, verbatim: "We discussed buffering animation data on gpu for rapid access.
Happening?"

**State.** Built and on `main` (a5c743f64): the engine computes the values of CSS transform and
opacity animations from the frame time, with no script turn. Not built: data kept between
frames, in the engine or on the GPU, for the two Rust hosts (iPhone and desktop). The iPhone
host sends no `layers` and no `have` field (section 8.2), so the engine answers through
`plainArtifact`: it makes the whole scene again, and the host uploads the whole scene again
(data 67 to 68 KB and tile lists 137 to 156 KB at scale 2; 78.8 KB and 250 to 284 KB at scale
3). Step 4 of section 6 (a value table on the GPU) had no issue, no stage in the layers plan
and no agent until the owner asked.

**Method.** Engine library of commit 87d489d05 (the head of `wip/css-compositor` that is on
`main`). Page `ident-sound` with no sound permission, 402 by 778 points, `--compositor yes
--host-rule every`, step 100 ms. Callgrind on 8 render calls from frame 252 (25.2 to 26.0 s:
the steady part, all frames paint-class, 2 to 5 transforms change in a frame):
`tools/ios/perf/callgrind-render.sh LIB REC 249 260 8 OUT`, then
`python3 tools/ios/perf/render-phases.py OUT/callgrind.out.1 8`. The phases are inclusive
costs of disjoint engine functions; the rows add up to the total. Instruction counts do not
depend on the load of the machine.

| Phase | Scale 2 | Scale 3 |
|---|---|---|
| Engine instructions for each call | 72.7 M | 100.9 M |
| Tile lists on worker tasks (`tileListing`; `edgeBands` 13.3 M and 28.3 M) | 19.55 M (26.9%) | 37.72 M (37.4%) |
| Tile table (`tilesOf`) | 4.78 M (6.6%) | 8.71 M (8.6%) |
| Animation values (`Compositor.valuesAt`) | 12.05 M (16.6%) | 12.04 M (11.9%) |
| Values put into the display tree (rest of `compositedFrame`) | 6.20 M (8.5%) | 6.20 M (6.1%) |
| Scene from the display tree (`toScene`: compile, flatten 4.8 M and 6.1 M) | 8.77 M (12.1%) | 10.00 M (9.9%) |
| Scene write (`Scene.artifactWith` less `tilesOf`) | 9.38 M (12.9%) | 14.06 M (13.9%) |
| Rest of `plainArtifact` (cull and other) | 4.24 M (5.8%) | 4.33 M (4.3%) |
| Request and reply outside these (parse of the request 6.3 M and 6.4 M) | 7.74 M (10.6%) | 7.87 M (7.8%) |

Main thread 53.1 M and 63.2 M; worker tasks 19.6 M and 37.7 M. Under `valuesAt`:
`Timing.progress` 9.1 M, `Fix.mul` 7.8 M and `Fix.roundDiv` 6.7 M for each call (inclusive),
with the big-number functions of the runtime below them (4.41 M of self cost for each call).
The host sends the list of animated nodes back as text in each request; the parse of the
request is 6.3 M. Linux CPU time of a paint-class call at this step: median 8.9 ms at scale 2,
13.2 ms at scale 3. On the phone (build 6, scale 2) the engine call is 4.3 to 4.5 ms of each
frame, about 250 ms of the 700 ms of CPU for each second.

**What it shows.**

1. When 2 to 5 transforms change, the engine does the work for all primitives again. The tile
   lists and the tile table are 33.5% of the call at scale 2 and 46.0% at scale 3; the scene
   from the display tree and the scene write are 25.0% and 23.8%.
2. The values are 1/6 of the call at scale 2. The sentence of section 6 that said the
   evaluation is not a cost is corrected there.
3. The values use the big-number path of `Fix`. Not known: how many animations `valuesAt`
   evaluates in a frame (ended ones included).

**Stages** (tracking https://github.com/danbri/factoidal-core/issues/1389; each reports
instructions for each call on Linux, and the engine call and CPU for each second on the phone):

- K1. Kept compile and kept tile lists. A primitive whose shape, transform and clips are equal
  to the last frame's keeps its compiled record and its tile lists (plan item 5 of section 7;
  the `layers:true` path does a part of this for the Deno host,
  https://github.com/danbri/factoidal-core/issues/1124).
- K2. Values. An animation that ended costs nothing in a frame (with the change for the ends
  of CSS animations, section 9.13); no big-number path in `Fix.mul` and `Fix.roundDiv`; the
  host does not send the animated list back as text.
- K3. Patches. The host says what it has; the reply holds only the rows and tile lists that
  changed; the scene buffers stay on the GPU and the host writes ranges
  (https://github.com/danbri/factoidal-core/issues/398, the `have` contract of issue 1124).
- K4. Value table for a time window on the GPU. For a window with no event due (it ends at
  `compositorNextMs`), the engine computes the rows of each animated record for each display
  tick and sends them one time; a frame then sends one number. With compositor layers the
  composite pass has no tile list, so K4 fits there. With the present shader it needs lists for
  the box that each moving primitive sweeps in the window: count the added items for each tile
  first.

**Gain.** Heat and energy, and room for 90 to 120 Hz. It does not raise the frame rate at scale
2 (55 to 60 now, section 9.13). Estimate from the table, not measured: K1 to K3 remove about
80% of the call.

**Order (owner, 2026-12-03, verbatim, after this answer was started: "Just ship layers").**
Compositor layers stage 1 goes to the phone first
(https://github.com/danbri/factoidal-core/issues/1383). K1 and K2 follow the work on the ends of
CSS animations, with the same agent. K3 and K4 are decided after the phone result of layers:
with layers in use, the kept data is the layer textures, and K4 is a table for the composite
ops.

### 9.16 Build 7 on the phone: the sound breaks at full resolution fall from 638 to 21 (measured 2026-12-03)

Build 7 is build 6 with three sound commits: c5fecf5d0 (one plan for each batch, plan time in
the run record), 4d85200dc (the render task keeps two output reads ahead: 2,048 frames; window
counters) and c8f7aaa72 (the one-second record prints the run measures). Integration commit
6881f8728 on `wip/ios-next-build-7`. Three runs, as for build 6: `b9-default` (60 s, 57
records), `b9-stats` (`-BubblePopFrameStats 1`, 47 records), `b9-scale3`
(`-BubblePopAnimationScale 0`, 45 records). Thermal state nominal in all. Summary tool:
`/private/tmp/next-build/rec7.py` on the Mac (not in the repository yet).

| Run | Sink underruns, build 6 | Build 7 | When (build 7) | Silent frames |
|---|---|---|---|---|
| default (scale 2 during motion) | 25 | 6 | all in the first second | 6,144 |
| stats | 39 | 31 | 4 at the start, 27 between 24 and 30 s | 14,592 |
| scale 3 | 638 | 21 | 12 in the first 2 s, 18 at 10 s, 19 at 40 s | 14,592 (build 6: 160,768) |

Sound start: first sound at 845, 896 and 1,877 ms. The load turn sends one batch of 3,873
messages; the render task applies it in 158.8, 122.1 and 275.9 ms before its first quantum.
One plan in each run (770 nodes, 752 edges): 22.9, 20.4 and 47.5 ms.

Time of one render quantum (128 frames, 2.67 ms of sound), median of each one-second window:

| Time of the run | Default scale | Scale 3 |
|---|---|---|
| 1 to 5 s | 0.42 to 0.82 ms | 0.85 to 0.88 ms |
| 8 to 20 s | 0.57 to 1.08 ms | 1.65 to 1.87 ms |
| 25 s to the end | 0.78 to 1.17 ms | 1.84 to 2.27 ms |

The frames ahead of the output did not go below 1,024 in 56 of 57, 43 of 47 and 40 of 45
windows. The longest loop period of a window was 171 ms, 135 ms and 287 ms (the start); the
writer thread has QoS class 21 (default).

Frames (frames divided by seconds for each part; not the medians of section 9.13):

| Run | 0 to 5 s | 5 to 20 s | 20 to 25 s | 25 s to the end | Engine call, 25 s on | CPU for each second, 25 s on |
|---|---|---|---|---|---|---|
| default | 16.0 | 31.7 | 46.1 | 59.0 | 5.4 ms | 844 ms |
| stats | 16.4 | 30.4 | 35.4 | 56.5 | 6.0 ms | 940 ms |
| scale 3 | 4.4 | 12.9 | 16.0 | 27.2 | 14.4 ms | 1,411 ms |

Footprint at the end: 392, 392 and 408 MB (highest 493, 475 and 462 MB). At scale 3 build 6
ended at 615 MB; the reason for the difference is not known.

**What it shows.**

1. Two output reads ahead remove the underruns that continued to the end of the run at scale
   3. The cause read from the code (section 9.13: the output reads 1,024 frames at a time and
   the target was 1,024) agrees with the count.
2. The underruns that stay are at the start (the batch of 3,873 messages) and in single long
   delays of the render loop.
3. At scale 3 a quantum costs 2 times its cost at the default scale, with the same graph, and
   reaches 85% of real time. The render task has the default QoS class and shares the cores
   with the tile-list worker tasks. Next step: the render task at the user-interactive class
   (or in the audio work group of the output), then the same run.
4. The quantum cost grows in the run at the default scale too (0.42 ms to 1.17 ms). On Linux
   gdb samples give the biquad filter share 28% early and 38% late (weak evidence, 40 samples
   each); tracking https://github.com/danbri/factoidal-core/issues/1384.
5. The frame rates are those of build 6. The engine call of a steady frame is 5.4 ms (build 6:
   4.3 to 4.5 ms) and the CPU 844 ms for each second (build 6: about 700). Not explained; an
   instruction count of the render call of the two libraries on Linux decides if the code or
   the phone's load is the cause.

Not in this build: compositor layers (build 8, `wip/ios-next-build-8`), the change for the ends
of CSS animations (the first 20 s), the audio buffer change of issue 1387.

### 9.17 Build 8 on the phone: compositor layers stage 1 runs; full resolution at the speed of the default path (measured 2026-12-03)

Build 8 is build 7 with compositor layers stage 1 (engine and host,
[layers record](2026-12-03-gpu-compositor-layers.md)) behind the launch option
`-BubblePopLayers 1`, on branch `wip/ios-next-build-8`. Tracking:
https://github.com/danbri/factoidal-core/issues/1383 (compositor layers on the GPU). Thermal
state nominal in all runs. Summary tool: `tools/ios/perf/phone-records.py`.

**Two defects stopped layers before the first composite frame.**

1. Library 80eef816f (Linux only, not on the phone): 0 composite frames of 1,281. The engine
   refused each moving raster that covers the viewport (31 to 53 MB with its margin and scale
   step) at the 16 MiB layer cap. Fix b504e2869: a raster takes the first size that fits.
2. Commit a148c7b08 on the phone (runs `b10-*`): the host refused the first composite frame with
   `raster texture refused: page-budget` and turned layers off for the session. The host's cap
   for all textures was 64 MiB (`PAGE_BUDGET_BYTES`, `native-desktop/src/layers.rs`); the
   engine's cap is 256 MiB (`WebLayers.pageCap`). The three runs measured the plain path. Fix
   7ce7e5d4b: the host cap is 256 MiB, and the unit test `caps_are_equal_to_the_engine_caps`
   reads both caps. The first defect hid the second on Linux: the engine fell back on each
   frame, so the host cache was never asked.

**Runs with 7ce7e5d4b.** `b11-layers-s3` (`-BubblePopLayers 1 -BubblePopAnimationScale 0`, 60 s),
`b11-layers-s2` (`-BubblePopLayers 1`, 50 s), `b11-default` (45 s), `b12-plain-s3`
(`-BubblePopAnimationScale 0`, 45 s), `b12-layers-s3` (as `b11-layers-s3`). `b10-layers-s3` of
a148c7b08 is a second plain run at scale 3 (layers were off after the first frame). A touch on
the screen is in three runs: `b11-layers-s3` at 25 s (a drag of 10 events), `b12-layers-s3` at
10 s (a tap; the page played again from its start), `b12-plain-s3` at 38 s. Only the parts
before a touch are in the first table.

Frames served for each second. For a layers run this is frames plus the ticks that the engine
answered with `compositeSame` (nothing changed, nothing is presented); the plain path presents
a picture on each tick, changed or not.

| Run | 0 to 5 s | 5 to 20 s | 20 to 25 s | 25 s to the end |
|---|---|---|---|---|
| plain, scale 3 (`b10-layers-s3`, `b12-plain-s3`) | 12.1, 14.4 | 25.3, 23.9 | 27.0, 28.1 | 36.7, 31.6 (touch at 38 s) |
| layers, scale 3 (`b11-layers-s3`) | 18.0 | 32.2 | 45.7 | touch; see below |
| plain, default: scale 2 during motion (`b11-default`, `b10-default`) | 13.2, 14.3 | 30.1, 27.6 | 44.2, 39.4 | 55.6, 56.8 |
| layers, scale 2 during motion (`b11-layers-s2`) | 14.1 | 31.4 | 46.2 | 58.2 |

After 25 s at scale 3 with layers there is no run without a touch. In `b12-layers-s3` the page
played again from 10 s; from 27 s of that second play to the end of the run (22 seconds), 19
seconds have 60 or 61 ticks served and 3 have 48 to 52 (one fallback frame in each, and about
43 rasters in two of the three).

Layers counts, `b11-layers-s3` (scale 3) and `b11-layers-s2` (scale 2):

| Part | Composite frames of all frames | Fallback frames | Rasters made (megapixels) | Texture bytes, highest |
|---|---|---|---|---|
| 0 to 5 s, scale 3 | 81 of 94 | 13 | 92 (110) | 102 MB |
| 5 to 20 s, scale 3 | 442 of 467 | 25 | 608 (871) | 210 MB |
| 20 to 25 s, scale 3 | 120 of 124 | 4 | 174 (142) | 92 MB |
| 0 to 5 s, scale 2 | 60 of 75 | 15 | 84 (82) | 95 MB |
| 5 to 20 s, scale 2 | 431 of 459 | 28 | 428 (357) | 183 MB |
| 20 to 25 s, scale 2 | 128 of 132 | 4 | 203 (113) | 80 MB |
| 25 s on, scale 2 | 834 of 838, and 564 ticks with no change | 4 | 213 (276) | 80 MB |

Each fallback has the reason `non-slot-value-changed` (an animated `opacity`, section 9.11). 0
composite errors. GPU time: raster pass median 8.4 to 9.8 ms; composite pass 11.0 ms (one
sample), 21 to 40 ops.

Footprint: plain 383 to 475 MB (scale 2) and 345 to 439 MB (scale 3). Layers at scale 2: 484 to
611 MB. Layers at scale 3: 518 to 641 MB in `b11-layers-s3` before the touch, 468 to 860 MB in
`b12-layers-s3` (with the second play), highest 1,005 MB after the drag of `b11-layers-s3`.

Touch records (`bubblepopTouch`): with layers a drag gave touch down 1,687 ms with 9 layouts,
8 moves of 1,388 to 1,599 ms with 7 or 8 layouts each, touch up 1,406 ms with 7 layouts; one
record of the run covers 14.3 s with 2 frames. A tap with layers: down 229 ms with 1 layout, up 26 ms. A touch
down on the plain path at scale 3: 2,350 ms with 9 layouts.

**What it shows.**

1. Layers stage 1 runs on the phone: 80 to 99% of the frames of each part are composite frames,
   with no error.
2. At full resolution layers serve 1.3 to 1.7 times the frames of the plain path in the first
   25 s (same build, same options), and 60 ticks for each second in most seconds after that
   against 32 to 37.
3. Layers at full resolution serve as many frames in each part as the default path, which
   draws at scale 2 during motion (18.0, 32.2, 45.7 against 13 to 14, 28 to 30, 39 to 44).
4. With the default animation scale, layers and the plain path are equal (inside the
   difference between two plain runs).
5. The slowest seconds are the same on both paths: the seconds with layout frames for an
   animated `opacity` (4 to 7 frames per second near 3 to 5 s and 19 to 21 s). With layers the
   engine call has a mean of 150 to 190 ms in the seconds that have only such frames (the plain
   runs: a median of 96 to 108 ms in 0 to 5 s), and after such a frame the engine makes all 40
   rasters again, because a raster is keyed by the layout serial.
6. In motion the engine makes about one raster for each frame (5 to 20 s: 608 rasters in 467
   frames at scale 3).
7. The footprint with layers is 100 to 420 MB above the plain path. The textures are at most
   212 MB of that. The rest is not explained.
8. A touch costs 0.2 to 2.3 s for one event, on both paths (section 9.12, change 2: not done).

**Not known.**

- If the composed picture is correct. The compare of the composed picture with the plain
  picture on Linux did not run before the phone runs: the Linux build of the library was more
  than 30 minutes from its end, and a phone run is 3 minutes. The phone runs found defect 2
  above. The app default does not change before the compare passes.
- Why the plain path at scale 3 is 2 times faster here than in the build 7 run of section 9.16
  (4.4, 12.9, 16.0, 27.2) with the same launch options: in that run the engine call was 41.8 ms
  (here 16.5) in 5 to 20 s and the GPU pass 45.5 ms (here 15.7) after 25 s. The build 7 run at
  scale 3 is not a base for a comparison.
- The frame rate after 25 s at scale 3 with layers in a run with no touch.

**Next, in the order of expected gain on the phone.**

1. Animated `opacity` as a paint value and as a value of the composite reply (one contract for
   both paths): removes the layout frames of point 5 and the fallback frames.
   https://github.com/danbri/factoidal-core/issues/1381 (frame path).
2. Layers: a raster keyed by its content, so that a new layout serial keeps it; the footprint
   above the texture bytes; the picture compare on Linux; the rasters of point 6 by reason; a
   refused raster makes one fallback frame and does not turn layers off for the session, and the
   host gives its budget in the request. https://github.com/danbri/factoidal-core/issues/1383.
3. Touch: inline `transform` and `opacity` writes as paint changes (section 9.12, change 2).

### 9.18 Build 8: a scripted tap and the window picture from the phone (measured 2026-12-03)

Reason: the owner asked if the debugging tools help with timings
(https://github.com/danbri/factoidal-core/issues/1386, remote debugging and automation). Until
this point no part of that work had been used on the phone. Two parts of build 8 needed no new
build: the launch option `-BubblePopTaps` and the picture that the app writes of its window.

**Runs** (commit 7ce7e5d4b, the app of section 9.17): `b13-plain-s3-tap` with
`-BubblePopAnimationScale 0 -BubblePopTaps "200,400@30000"` for 45 s, and `b13-layers-s3-tap`
with the same and `-BubblePopLayers 1` for 60 s. After each run the picture was copied with
`tools/ios/perf/pull-window.sh`.

**The scripted tap works.** Console line
`{"bubblepopTaps":{"lastMs":30080,"taps":1,"events":2,"drags":0}}`; the two touch records have
`"scripted":true`. The layers run had no other touch. The plain run had three finger touches
from 29 s (records with no `scripted` field), so its parts after 29 s are not used.

| Run | Event | Script turn (ms) | Layouts |
|---|---|---|---|
| layers, scale 3 | scripted down | 1,736 | 9 |
| layers, scale 3 | scripted up | 37 | 0 |
| plain, scale 3 | scripted down | 1,714 | 7 |
| plain, scale 3 | scripted up (finger touches near it) | 1,996 | 9 |

A touch down costs 1.7 s on the two paths: the cost is in the script turn (7 to 9 layouts for
one event), not in the frame path. It is item 3 of the list of section 9.17.

**The first layers run at full resolution with no touch for 30 s.** Frames served for each
second (frames plus `compositeSame` ticks): 0 to 5 s 16.0; 5 to 20 s 30.8; 20 to 25 s 43.0;
the seconds 26 to 30: 60, 60, 55, 60, 60. This answers the open point of section 9.17 (the
rate after 25 s at scale 3 with no touch). The plain run in 0 to 25 s: 15.9, 23.9, 30.3.

**Footprint moves with raster batches.** In the seconds 26 to 30 the footprint is 613, 527,
525, 615, 525 MB and the rasters made are 44, 4, 4, 44, 4; the texture bytes stay at 89 to
92 MB. About 90 MB goes with a batch of 44 rasters (37 MPx) and comes back. So a part of the
footprint above the texture bytes is memory of the raster batch, not kept textures. After the
tap (the page plays again, 2 plans) the footprint is 729 to 834 MB.

**The window pictures** (1206 x 2622, 3 s after start). The picture of the layers run has the
page background, the bars, the ellipse and the two labels ("SOUND: ON", "TAP TO PLAY WITH
SOUND") with no black or missing region, as the picture of the plain run has. The bars are
310 to 395 px higher in the layers picture, and one small ellipse of the plain picture is not
in it: the two pictures are at different animation times. This check finds a gross error at
3 s only. It is not the compare at equal animation times (the Linux `layers_run` test).

**Not known.** Why the two pictures, each made 3 s of wall time after start, are at different
animation times (candidates: the page clock is behind wall time when frames are slow; the
snapshot reads a frame that is not the last one). A record for each frame with the page clock
and the wall time gives the answer (stage 0 of the remote debugging record,
`docs/designissues/2026-12-03-remote-debugging-for-bubblepopview.md`).

**What the tools gave, and what they do not give yet.**

1. In use from this section on: scripted taps (a touch cost that can be repeated, and a run
   that needs no finger), the window picture, and `phone-records.py`, which now prints one row
   for each touch with `scripted` or `finger`.
2. Not built: a record for each frame (no timeline in Perfetto for a phone run), a picture at
   chosen times, a `takeScreenshot` command. Not used on the phone: the WebDriver endpoint
   over Wi-Fi.
3. All frame times, layer counts and sound counts of sections 9.12 to 9.17 came from the app's
   own one-second records, and on Linux from `tools/frame-budget.py`, callgrind
   (`tools/ios/perf/render-phases.py`) and the layers replay.

### 9.19 Audio buffers sent once: memory and checks on Linux (measured 2026-12-03)

**Change.** https://github.com/danbri/factoidal-core/issues/1387 (each `AudioBufferSourceNode`
kept its own copy of its `AudioBuffer`). The script side sends the samples of an `AudioBuffer`
one time for each content version (op 184, mode "1"). After that, a source node acquires the
content by id (mode "3"). The engine keeps each version one time in a bounded table
(`Context.BufferTable`: 64 entries, 2^24 samples).

**Build that was measured.** Commit da9c76da1 of `wip/ios-build-10` (the build 9 candidate plus
the fix), lab build on Linux, `-p 2`. Cache settings: shared Lake cache, `LAB_SKIP=1`,
`LAB_CCACHE=1`. ccache had 105 hits of 711 compiles. Times: formal build 257 s, precheck
about 18 min, lab build about 71 min. The engine without the fix is the library of
7f0cbd270 (the build 9 candidate).

**Memory gate.** Page `ident-sound-memory` in `tools/frame-budget/pages.json`
(`tools/ios/pages/foafnaut-ident-sound-noconv.html`, 402x778 points, scale 3, 24 frames of
17 ms). The tool runs the page two times, as two child processes, with
`FOAFNAUT_AUDIO_SINK=null`: one time with sound and one time with no sound. `audioAnonMb` is
the peak `RssAnon` with sound minus the peak with no sound.

| | Without the fix (7f0cbd270) | With the fix (da9c76da1) |
|---|---|---|
| Peak `RssAnon`, sound | 344.2 MB | 129.9 MB |
| Peak `RssAnon`, no sound | 89.5 MB | 86.6 MB |
| `audioAnonMb` (budget max 60) | 254.8 MB, FAIL | 43.3 MB, PASS |
| `audioSampleBytesSent` (budget max 384,000) | NOT RUN (no `sampleBytes` field before 1387) | 384,000, PASS |
| Acquires by id (`byIdMsgs`) | none | 99 |
| Underruns in the run | 178 | 75 |

The load average was about 5.5 during these runs, so the underrun counts are weak evidence.
An earlier run by the coordinator gave 271.1 MB before the fix, and 48.3 MB and 44.7 MB after.
The sample bytes are equal to the budget: the page sends its noise buffer of 96,000 samples
one time (384,000 bytes of binary32). A second send of the same content makes the gate fail.

**Output equality.** `tools/ios/test_audio_buffer_share_output.py` renders two pages in child
processes and compares the binary32 output exactly. With `--reference-lib` it compares against
the engine without the fix. Otherwise it compares sha256 values against the values stored in
`tools/ios/audio_buffer_share_expected.json`.

- Page "many": 24 sources and one late source from one stereo buffer, with writes between the
  starts. 12,000 samples.
- Page "bursts": 40 bursts from one mono buffer. 8,000 samples (7,457 of them are not zero).
- Result on da9c76da1: 6 pass, 0 fail (out of 6). 20,000 samples compared.

**Theorems.** `formal/lean4/L4Factoidal/WebAudio/BufferTableTheorems.lean`: 12 theorems
and 2 definitions (`LastOnly`, `Wf`), 0 open. They show that the table keeps its well-formedness under `put`, `erase` and `trim`,
that `get?` after `put` gives the value that was put, and that an acquire by id equals an
acquire with the same samples (`acquireById_eq_acquire`, `withSamples_eq_acquire`).
`#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`. These theorems were
checked with `lake env lean` on the module only. The lab build does not build the WebAudio
root.

**Other checks on da9c76da1.**

- `tools/test_frame_budget.py`: 29 pass, 0 fail (out of 29).
- WPT `webaudio/` subset (310 files) on the library with the fix: 2,997 subtests pass (out of
  3,491 reported). The library without the fix: 2,997 pass (out of 3,490 reported). No file
  changes its pass count.
- `tools/lean-hygiene-audit.py`: clean, `partial def` 163 (baseline 163).
- `tests/audio/run.sh`: not run. It tests the ring, the sink and automation, which this change
  does not touch.

**Not built yet.** `wip/ios-build-10` was then merged with `main` (217a1d7ba),
`wip/ios-host-audio-url`, `wip/ios-host-next` (raster origin, `snapRegion`) and
`wip/opacity-slot` (CSS opacity as a paint slot). No lab build has run on that merged tree.
So the numbers above are for da9c76da1 only. The checks on the merged library are, in this
order: the picture gate at scale 2 and 3 on both ident pages, the 14-page layers set, the
opacity replay, the sound gate, the output equality test, `tools/frame-budget.py` on all pages,
the tool tests, and `lab-precheck --hygiene`.

### 9.20 Build 10 on the phone: layers at full resolution serve 55 to 59 frames each second; a frame with a new layout takes about 200 ms on both paths (measured 2026-12-04)

(Section 9.19, the sound buffer fix, is on branch `wip/ios-build-10` and comes to `main` with it.)

Build: commit 39654b52a (branch `wip/ios-build-10`) = `main` 217a1d7ba + the sound buffer fix
(https://github.com/danbri/factoidal-core/issues/1387, extra copies of the sample data) + the
host work + the raster origin on whole pixels (stage A,
https://github.com/danbri/factoidal-core/issues/1383) + the opacity slot (os1). The Mac built
it from the reviewed commit id, file by file with `git show` (70 files, no checkout), with no
person present. Lean source build: 14.5 minutes (two modules of the formal tree changed, so
all lab modules were compiled again). Device build: 80 of 711 engine C files. Installed at
01:08 UTC. Phone state in all runs: thermal `nominal`, Low Power Mode off, display 120 Hz,
60 ticks for each second.

Known limits of this build:

- os1 has a regression: one more layout after each script turn that changes the page (the
  picture is correct). The fix is os2 (branch `wip/opacity-slot`).
- Linux picture gate (`layers_run`) on this library and the page of the app: all samples at
  rest pass the exact rule at scale 2 and 3. It has 22 fallback frames of 1,281 with reason
  `isolation` (stage A alone: 0).

Runs, each on the bundled page with sound and no touch: `b10-default` (60 s; layers, scale 3
at all times, `-BubblePopMemoryOwners 1`), `b10-pool16` (60 s; the same with
`-BubblePopTexturePoolMiB 16 -BubblePopFrameStats 1`), `b10-plain` (60 s;
`-BubblePopLayers 0 -BubblePopMemoryOwners 1`: scale 2 during motion, 804 × 1556), and two
runs of 10 s for the window picture at 3 s.

Frames served for each second (frames plus the ticks that the engine answers with "no
change") and footprint:

| Part | Layers, scale 3 | Layers, pool 16 MiB | Plain, scale 2 | Footprint layers | Footprint pool 16 | Footprint plain |
|---|---|---|---|---|---|---|
| 0 to 5 s | 33.7 | 32.2 | 33.2 | 281 to 326 MB | 295 to 325 MB | 189 to 250 MB |
| 5 to 20 s | 55.0 | 54.8 | 53.0 | 255 to 515 MB | 269 to 420 MB | 187 to 190 MB |
| 20 to 25 s | 48.7 | 48.1 | 47.2 | 250 to 255 MB | 263 to 268 MB | 187 to 189 MB |
| 25 s on | 58.7 | 58.9 | 58.7 | 248 to 250 MB | 261 to 262 MB | 187 to 189 MB |

What the runs show:

1. Layers at full resolution (1206 × 2334) serve as many frames as the plain path at scale 2
   in each part. In a steady second the engine call has a mean of 2.2 ms with layers and
   4.7 ms on the plain path; the frame time median is 2.5 to 5 ms.
2. Footprint. The plain path is at 187 to 250 MB; in build 8 it was 383 to 475 MB (section
   9.17). The sound buffer fix is the change between the two that touches memory. Layers in
   the steady part: 248 MB, 60 MB above the plain path, with 34 MB of textures. Highest value
   with layers: 515 MB in one second (13 s), with 206 MB of textures and 385 MB that has no
   mapping in the process. With the 16 MiB pool the highest value is 420 MB (96 MB lower), the
   steady value is 13 MB higher (the pool holds 13.6 MB), and the frames served are equal.
3. Long frames. Each run has one frame of 167 to 238 ms in 11 to 13 of its seconds, at the
   same animation times on both paths (layers: seconds 1, 2, 9, 15, 19, 22, 23, 24, 27, 31,
   36; plain: 1, 2, 8, 14, 18, 19, 21, 22, 23, 24, 27, 31, 36). The app logs no slow script
   turn at those times. The engine call is the long part: its mean for the second goes from
   2 to 9 ms up to 9 to 55 ms. The phone record does not give the reason of a frame. The
   Linux replay of the same library gives 67 frames with a new layout on this page: 51 for the
   fade of the HTML element `p.hint` (in the first 2 s), 14 at the start of a transform
   animation that has a delay (`valueStart:transform`), 1 first frame, 1 SVG opacity. So the
   long frames are the frames with a new layout (inference from the times; not read from the
   phone). This agrees with section 9.17: a tap gave 229 ms with 1 layout. After 37 s no
   animation starts and no long frame occurs.
4. Fallback frames: 23 in one second (14 s), reason `isolation` (opacity of a group whose
   parts are layers). In that second the frame time median is 17.0 ms and the highest is
   33 ms.
5. Window picture at 3 s: with layers the text of the two HTML chips is sharp at scale 3.
   The plain picture is the scale 2 picture, with softer edges on all shapes. The soft chip
   text that the Linux gate found on the build 9 library does not occur.
6. Start. First frame: 284 ms (layers), 389 ms (plain). The first script turn takes 404 to
   463 ms for 630,276 instructions. A second turn at 413 to 507 ms of page time takes 154 to
   185 ms for 1,247 instructions (7 to 8 instructions for each millisecond): the time is in a
   host call, not in the interpreter. Cause: not known.
7. CPU. The process uses 740 to 880 ms of CPU for each second in the steady part on both
   paths, while 60 engine calls of 2.2 ms are 132 ms. The frame path is not the larger part.
   The sound engine is the candidate (https://github.com/danbri/factoidal-core/issues/1384);
   this record does not split it.
8. Sound: `audioState` is `running` in every record; 1 underrun in each run, at the start.
9. `memoryOwners` has no `leanHeap` group; `other` holds 102 to 120 MB. So the tag for
   mimalloc's regions did not take effect on the phone. Without it the Lean heap cannot be
   separated from the libraries' data.

Order of the open speed wins after this build:

1. os2: the layout key holds the rest values before an animation start and only what the
   layout reads of an HTML opacity. Expected on this page: 67 layouts go to 2 or 3, so the
   long frames of point 3 go on both paths. Next phone build.
2. The cost of one frame with a new layout, about 200 ms on the phone
   (https://github.com/danbri/factoidal-core/issues/1395). It is paid by all content: a tap,
   a timer or a script that changes the page gives one.
3. Group opacity with layers (https://github.com/danbri/factoidal-core/issues/1385): removes
   the fallback frames of point 4.
4. Memory with layers: the 16 MiB pool as the default, and the 385 MB with no mapping at the
   peak (https://github.com/danbri/factoidal-core/issues/1383).
5. CPU outside the frame path (point 7) and the host call of 154 to 185 ms at the start
   (point 6).

Build chain faults of this build, with their rules, are in `skills/foafnaut-ios/SKILL.md`
(compile check without the define of the app build; fixed list of host headers).

### 9.21 One frame with a new layout, split by phase (measured on Linux with callgrind, 2026-12-04)

Step 1 of https://github.com/danbri/factoidal-core/issues/1395 (cost of a frame with a new
layout). No engine code is changed by this section.

Method. Library: commit e740513f8 (`wip/ios-host-next` with stage B; the build 12 candidate
675643e26 has the same `importantOverAnimation`, `ElemKeys.of`, `ancSet` and `layoutJSON`, and
calls `importantOverAnimation` a second time, for `opacity`). Each page is replayed with
`tools/ios/replay-frame-loop.py --scale 3 --step 16 --compositor yes --full first --stats
--frame-work --record` (with `dangerouslyPermitAudio`, as the app). The recording is then sent
again under `valgrind --tool=callgrind --collect-atstart=no
--toggle-collect=web_document_compile*`: the counters are zeroed before the measured call and
dumped after it, so a dump has the instructions of one engine call on the calling thread and
nothing of the sound thread. Tile listing on the worker tasks is not in these dumps; it comes from
an earlier run with `--separate-threads=yes` (status page 135 M, long page 99 M, sound page 13 M).
The phases are inclusive costs of named functions (rows do not overlap; the last row is the rest).
Scripts: `l1395/` of the session scratchpad (`frame-cg.py`, `frame-cgt.sh`, `phases.py`); not
committed. Times are from the replay without valgrind, load average 6 to 7 on 4 cores, so they are
high; instruction counts do not depend on the load.

Pages and the measured calls:

- Sound page (`tools/ios/pages/foafnaut-ident-sound-noconv.html`, 305 elements): turn 83 (1,328
  ms, script 4,398 instructions, `layouts` 1, `partStyles` 1) and its render call; turn 87 (1,392
  ms, `layouts` 2, `reads` 1) and its render call (`layoutWhy` `documentChanged`); render call 158
  (2,528 ms, `layoutWhy` `nonSlotValue:opacity`). In this library the opacity layout is at 2,528
  ms; the layout at 1,216 ms that the coordinator named is in the build 12 library.
- Status page (`web-render/fixtures/status.html`, 47 elements, 631 words) with one class change
  at 600 ms (`<p>` number 4 gets a class whose rule sets `color`): turn 38 and render 38.
- Long text page (`tools/ios/fixtures/long-text.html`, 301 elements, 16,703 words) with the same
  class change: turn 38 and render 38.

Instructions of each call (M = million; share of the call on the main thread):

| Call | Total | Largest phases |
| --- | --- | --- |
| sound turn 83 | 909.5 M | cascade in the measure (`CSS.restyleWith`) 343.4 M (37.8%); animated values in the measure (`Animation.overrides`) 336.3 M (37.0%); layout of boxes and the rest of the measure 3.0 M (0.3%); script 14.3 M |
| sound render 83 (first after turn 83) | 374.1 M | compositor frame 343.9 M (91.9%), of which keyframes of each property (`Effect.propertyKeyframes`) 282.7 M; scene and tiles 18.3 M |
| sound turn 84 | 723.2 M | cascade 344.1 M (47.6%); animated values 339.2 M (46.9%); script 14.9 M |
| sound turn 87 | 2,289.0 M | two measures 2,155.8 M (94.2%), of which CSS value grammar (`CssValues.matchAll`) 1,170.5 M (51.1% of the call) and keyframes 281.6 M |
| sound render 87 (`documentChanged`) | 2,678.1 M | `WebDocument.importantOverAnimation` 2,491.8 M (93.0%); style 26.7 M (1.0%); box layout (`Layout.layoutRoot`) 44.7 M (1.7%); scene, tiles and paint 19.9 M (0.7%) |
| sound render 158 (`nonSlotValue:opacity`) | 2,675.4 M | `importantOverAnimation` 2,501.4 M (93.5%); box layout 44.7 M; style 26.8 M |
| status turn 38 | 11.7 M | cascade 4.1 M; rest of the call 6.8 M |
| status render 38 | 586.9 M + 135 M on workers | scene from the display tree (`WebRenderSVG.toScene`) 195.3 M (33.3%); scene write 122.9 M (20.9%); paint list cull and rest 87.0 M (14.8%); layout as JSON text (`WebRender.layoutJSON`) 54.7 M (9.3%); box layout 47.5 M (8.1%); tile table 46.3 M (7.9%); style 4.7 M (0.8%) |
| long turn 38 | 86.9 M | measure 44.6 M (whole-document style, `wholeWhy` `big`) |
| long render 38 | 2,795.0 M + 99 M on workers | layout as JSON text 1,345.5 M (48.1%); box layout 1,021.0 M (36.5%); scene, tiles and paint 336.0 M (12.0%); style 20.8 M (0.7%) |

Times of the same calls without valgrind (load 6 to 7): sound turn 83 108 ms, turn 84 76 ms,
render 87 392 ms, render 158 284 ms (the render after it: 675 ms, the second frame of the opacity
change); status render 38 90 ms; long render 38 531 ms. A kept frame of the same pages: 5 to 15 ms.

Work that is repeated with no change in its inputs:

- Sound render 87 and 158: `ElemKeys.of dom` (the ancestor keys of every element of the
  document) is computed 120 times in one call, once for each candidate element of
  `importantOverAnimation`, though the document is the same for all 120. Within it, `CSS.ancSet`
  is called 1,583,890 times and makes 908,710 big-number remainders (`lean_nat_big_mod`, 821.7 M
  instructions, 30.7% of the call): the key `b` in `b % ancSlots` is a hash above 2^63.
- Status render 38: one element changed its `color`, which changes no box geometry. The render
  lays out all 47 elements and makes the scene again from all of them: 14,693 primitives compiled
  (`compilePrimitive`), the whole tile table and every tile list on the workers.
- Long render 38: the same class change lays out all 603 inline formatting contexts and 16,701
  text runs, then writes each run and box as JSON text: 360,545 numbers through
  `lean_float_to_string` (`snprintf`), 963.8 M instructions.
- Sound turns 83 and 84: each runs the cascade of the written elements and the animated values of
  the page again; inside both, the CSS value grammar reads declared and keyframe value text again
  (`CssValues.matchAll` 356 to 358 M of each turn). The first render after each turn computes the
  keyframes of each property again (282 M) for the new compositor snapshot.
- Sound frame 87: the turn makes two measures (2.2 G) and the render then lays the same document
  out again (2.6 G): the render does not use the layout of the turn.

The three largest avoidable costs, with the evidence for each:

1. `importantOverAnimation` computes `ElemKeys.of` once for each candidate (120 times for one
   document), with big-number arithmetic in `ancSet`: 2.49 to 2.50 G instructions, 93% of the
   render calls with a new layout on the sound page. Evidence: callgrind call count of
   `ElemKeys.of` from `importantOverAnimation` (120 calls, 2,437.7 M), `lean_nat_big_mod` callers
   (`ancSet`, 908,710 calls). The source binds `keys := ElemKeys.of dom` before `fun id => ...`
   (`labs/demos/foafnaut/WebDocument.lean`, `importantOverAnimation`); the compiled code computes
   it inside the closure. With one computation the call would be about 2,678 - 2,437 + 20 = 261 M.
   In the build 12 library the function is called twice (transform and opacity), so the cost can
   be two times as large there; not measured.
2. The layout is written as decimal JSON text in every render call with a new layout
   (`WebRender.layoutJSON`): 1,345.5 M of 2,795.0 M on the long page (48.1%), 54.7 M on the
   status page (9.3%); 360,545 numbers go through `snprintf` on the long page. Evidence:
   `lean_float_to_string` callers (`runJSON` 217,440 calls, `boxesJSON` 126,404 calls).
3. A change that moves no box makes a whole layout and a whole scene: on the status page the
   scene, tile table, cull and tile lists are about 450 M on the main thread and 135 M on the
   workers, and the box layout 47.5 M, for one `color` change; on the long page the box layout of
   all 16,701 runs is 1,021.0 M. Evidence: `frameWork` gives `layouts` 1 and `paintOnly` 0 for
   this frame; the call counts above. This joins
   https://github.com/danbri/factoidal-core/issues/1124 (kept display list) and
   https://github.com/danbri/factoidal-core/issues/1389 (data kept between frames).

Next in size: the CSS value grammar in the turn measure of the sound page (356 M of each turn, 1.17
G in turn 87), and the second layout of the same document in the render after a turn that measured
it.

Not measured: the build 12 library (its opacity layout at 1,216 ms, and the second
`importantOverAnimation` call); the phone (instruction counts on arm64 differ; the share of each
phase should be near); the cost of the worker tile lists in the toggle-collect runs.

### 9.22 Build 11 on the phone: no long frame after the first 2 seconds; 58 to 60 frames served each second; 63 MB more at rest with layers (measured 2026-12-04)

Build: commit c7fda9255 (branch `wip/ios-build-11`) = build 10 + os2 (the layout key holds the
rest values before an animation start, and only what the layout reads of an HTML opacity;
https://github.com/danbri/factoidal-core/issues/1391) + `main`. The Mac built it from the
reviewed commit id with no person present; installed at 02:23 UTC. The phone was locked from
02:23 to about 04:08 UTC, so the runs went from 04:08 to 04:12 UTC. Phone state in all runs:
thermal `nominal`, Low Power Mode off, display 120 Hz, 60 ticks for each second.

Runs: the five runs of build 10 (section 9.20) with the same options: `b11-default`,
`b11-pool16`, `b11-plain`, and two runs of 10 s for the window picture at 3 s.

Frames served for each second and footprint (build 10 values of the layers path: 33.7, 55.0,
48.7, 58.7):

| Part | Layers, scale 3 | Layers, pool 16 MiB | Plain, scale 2 | Footprint layers | Footprint pool 16 | Footprint plain |
|---|---|---|---|---|---|---|
| 0 to 5 s | 41.8 | 41.8 | 40.2 | 234 to 290 MB | 233 to 300 MB | 198 to 218 MB |
| 5 to 20 s | 58.3 | 58.5 | 56.9 | 247 to 477 MB | 259 to 460 MB | 187 to 189 MB |
| 20 to 25 s | 60.0 | 60.0 | 60.0 | 314 to 322 MB | 329 to 334 MB | 188 MB |
| 25 s on | 60.0 | 60.0 | 59.8 | 310 to 314 MB | 325 to 329 MB | 188 to 189 MB |

What the runs show:

1. Long frames. After the first 2 seconds the longest frame is 33.4 ms with layers (seconds
   13 and 14: two display intervals at 60 ticks for each second) and 29.4 ms on the plain
   path (seconds 11 to 14). Build 10 had 8 frames of 183 to 209 ms after second 2 with layers
   (seconds 9, 15, 19, 22, 23, 24, 31, 36) and 11 frames of 180 to 228 ms on the plain path.
   The Linux replay of the two libraries gives 67 frames with a new layout on this page for
   build 10 and 3 for build 11 (at 0 ms, 16 ms and 1,216 ms). The long frames went away
   together with the layouts. So the inference of section 9.20 point 3 holds: a long frame
   after the start was a frame with a new layout.
2. Frames served. Layers at scale 3: 58.3 for each second from 5 to 20 s (build 10: 55.0)
   and 60.0 of 60 ticks after 20 s (build 10: 48.7 and 58.7). The plain path at scale 2
   serves 56.9, 60.0 and 59.8. The two seconds that have a frame of 33 ms with layers
   (13 and 14) are the seconds with 48 and 34 new rasters and with the 23 fallback frames.
3. Footprint with layers at rest: 310.5 MB (build 10: 247.6 MB), 63 MB more. Textures at
   rest: 100.8 MB (build 10: 33.9 MB), 67 MB more. The Linux model of the engine's raster
   list (`tools/ios/perf/raster-seconds.py`) gives the same held bytes at rest for this
   engine (100,821,736; the phone gives 100,816,904). So the cause is in the layer list that
   the engine makes after os2, not in the host. Which layers hold the bytes: not known.
   Highest footprint: 476.9 MB (build 10: 515.4 MB). With the 16 MiB pool: highest 460 MB, at
   rest 325 to 329 MB. Plain path: 187 to 189 MB after the start (no change).
4. Fallback frames: 23 in second 14, reason `isolation` (no change).
5. Window picture at 3 s: the text of the two HTML chips is sharp with layers at scale 3 (as
   in build 10).
6. Start. First frame: 298 ms (layers), 380 ms (plain). Second 1 has a frame of 209 ms
   (layers) and 253 ms (plain); the layout at 1,216 ms of the replay
   (`nonSlotValue:opacity:html`) is in that second (inference from the time; the phone record
   does not give the reason of a frame). The first script turn takes 376 to 456 ms for
   630,276 instructions; the second, at 415 to 492 ms of page time, takes 154 to 191 ms for
   1,247 instructions. These are the values of build 10. Cause: not known. Frames served from
   0 to 5 s: 41.8 (build 10: 33.7).
7. CPU of the process for each second at rest: 720 to 760 ms with layers, 860 to 890 ms on
   the plain path (build 10: 740 to 880 ms). With layers the engine call has a mean of 2.3 ms,
   so 60 calls are 138 ms. The larger part is outside the frame path. Build 12 has a record
   by thread group (`-BubblePopThreadCpu 1`) that splits it; build 12 is not on the phone yet.
8. Sound: `audioState` is `running` in every record; 1 underrun in each run, at the start.

Not tested: more than 60 ticks for each second. The display runs at 120 Hz and the host asks
for 60 ticks. The frame time median with layers is 4.5 ms, less than one interval at 120 Hz
(8.3 ms); the CPU of point 7 and the heat at a higher tick rate are not measured.

Order of the open speed wins after this build:

1. Memory at rest with layers, 63 MB above build 10
   (https://github.com/danbri/factoidal-core/issues/1383).
2. The cost of a frame with a new layout (https://github.com/danbri/factoidal-core/issues/1395;
   three fixes are on branch `wip/ios-host-next`), which the frame of 209 ms in second 1 and
   each tap still pay; then a style change that moves no box makes no layout
   (https://github.com/danbri/factoidal-core/issues/1397).
3. The start: the first frame and the two slow script turns of point 6.
4. Group opacity with layers (https://github.com/danbri/factoidal-core/issues/1385): the 23
   fallback frames, and the raster work of seconds 13 to 16.
5. CPU outside the frame path (point 7): needs build 12 on the phone.
6. A tick rate above 60 for each second on the 120 Hz display.

### 9.23 One frame with a new layout after the repairs of step 2 (measured on Linux with callgrind, 2026-12-04)

Step 2 of https://github.com/danbri/factoidal-core/issues/1395 (cost of a frame with a new
layout): the repairs of costs 1 and 2 of section 9.21. Costs 2 and 3 of the list in 9.21 that are
not in this step: a change that moves no box (cost 3) is the coordinator's design; the turn work
of the sound page is not changed.

The phone result before these repairs is in section 9.22: build 11 on the phone has a frame of 209 ms (layers) and 253 ms (plain) in second 1, at the layout of 1,216 ms; the three commits of this section are not on the phone yet.

Commits on `wip/ios-host-next`:

1. 0c7b14905, `importantOverAnimation` and `svgAnimatedCascade`
   (`labs/demos/foafnaut/WebDocument.lean`). With no important declaration of the property in the
   rules, only the two tests that need no selector match are made. Otherwise the rule index and the
   key table are arguments of a `@[noinline]` function, so they are made once for each call. Five
   `#guard` cases (`importantFixture`) for an `!important` transform or opacity on an animated
   element.
2. fb4338f10, `ancBit` (`formal/lean4/L4Factoidal/Rendering/Style.lean`): the key is
   `(String.hash s % ancSlots.toUInt64).toNat`, below 540, so `b % ancSlots` is a scalar operation.
   No theorem changed: none unfolds `ancBit`.
3. 617c5ac97, the plain path (a request with no `shell`) gives the layout as sections when the
   request has `layoutSections: true`, kept with the layout (`layoutKept`). The iOS host
   (`tools/ios/BubblePopView.m`), `tools/ios/replay-frame-loop.py` and `tools/frame_budget_lib.py`
   send the field.
4. 896cec03e, the gate: `instructionsLayoutRender` and `calls.NAME` in `tools/frame-budget.py`
   (budgets fitted on each page, `tools/frame-budget/budgets.json`), `tools/ios/test_answer_bytes.py`,
   the skill traps.

Method. Libraries: lab builds (`LAB_SKIP=1 LAB_CCACHE=1`) of each commit, and one more,
"without 1": commit 3 with the change of commit 1 taken out (`git apply -R` of its diff on
`WebDocument.lean`), to measure commit 1 alone. Table A replays the recordings of section 9.21
(made with library e740513f8, so the requests have no `layoutSections`) and measures the same calls
(`l1395/measure3.sh` of the session scratchpad). Table B is the gate itself:
`tools/frame-budget.py measure --instructions` on the three `layoutRender` pages; it measures the
first render call with a new layout at or after `fromMs` with the request of the app
(`layoutSections` included). Callgrind counts the calling thread only
(`--toggle-collect=web_document_compile*`); tile lists on worker tasks are not in these numbers.
Load average 5 to 8 on 4 cores during the runs; instruction counts do not depend on the load.

Table A, the calls of section 9.21 (M = million instructions; requests without `layoutSections`):

| Call | 9.21 (e740513f8) | after commit 1 | after commit 2 |
| --- | --- | --- | --- |
| sound render 87 (`documentChanged`) | 2,678.1 M | 184.7 M | 177.5 M |
| sound turn 87 | 2,289.0 M | 2,281.1 M | 2,258.9 M |
| status render 38 | 586.9 M | 585.0 M | 584.5 M |
| status turn 38 | 11.7 M | 11.7 M | 11.7 M |
| long render 38 | 2,795.0 M | 2,793.5 M | 2,795.8 M |
| long turn 38 | 86.9 M | 86.9 M | 83.0 M |

Call counts in the same calls:

| Call | `ElemKeys.of` | `RuleIndex.build` | `lean_nat_big_mod` | `lean_float_to_string` |
| --- | --- | --- | --- | --- |
| sound render 87, 9.21 | 120 | 121 | 909,407 | 1,037 |
| sound render 87, commit 1 | 0 | 1 | 7,822 | 1,072 |
| sound render 87, commit 2 | 0 | 1 | 0 | 1,072 |
| sound turn 87, commit 1 / 2 | 2 / 2 | 3 / 3 | 23,142 / 5 | 40 / 40 |
| status render 38, commit 1 / 2 | 0 / 0 | 1 / 1 | 482 / 0 | 14,771 / 14,771 |
| long render 38, commit 1 / 2 | 0 / 0 | 1 / 1 | 2,462 / 0 | 360,545 / 360,545 |

`ElemKeys.of` 0 in a render call: the early exit of commit 1 (the page has no important declaration
of `transform` or `opacity`), so no index and no key table are made for it. The one
`RuleIndex.build` is the one of the cascade.

Table B, the gate pages (one render call with a new layout; request of the app with
`layoutSections: true`):

| Page | Metric | without 1 | commit 1 | commit 2 | commit 3 |
| --- | --- | --- | --- | --- | --- |
| app page, `documentChanged` at 176 ms | instructions | 2110.0 M | 185.0 M | 177.9 M | 177.4 M |
| app page, `documentChanged` at 176 ms | `lean_nat_big_mod` | 0 | 7,822 | 0 | 0 |
| app page, `documentChanged` at 176 ms | `lean_float_to_string` | 915 | 1,072 | 1,072 | 915 |
| status.html, class change, 608 ms | instructions | 535.9 M | 585.1 M | 584.6 M | 535.9 M |
| status.html, class change, 608 ms | `lean_nat_big_mod` | 0 | 482 | 0 | 0 |
| status.html, class change, 608 ms | `lean_float_to_string` | 0 | 14,771 | 14,771 | 0 |
| long-text.html, class change, 608 ms | instructions | 1525.2 M | 2794.8 M | 2793.0 M | 1524.8 M |
| long-text.html, class change, 608 ms | `lean_nat_big_mod` | 0 | 2,462 | 0 | 0 |
| long-text.html, class change, 608 ms | `lean_float_to_string` | 0 | 360,545 | 360,545 | 0 |

In every column the measured call is the same: `documentChanged` at 176 ms on the app page and at 608 ms on the two other pages. "Without 1" has commits 2 and 3, so on the app page commit 1 alone saves 1,932.6 M (2,110.0 to 177.4 M) after the big-number repair. Commit 3 gives the layout as sections: status 584.6 to 535.9 M, long text 2,793.0 to 1,524.8 M (1,268 M less, 360,545 calls of `lean_float_to_string` to 0). A full lab build of 3ac251a4b, the parent of commit 1, was not made; the four libraries give the same answer bytes on the app page (see the checks below).

Remaining calls of `lean_nat_big_mod`, `lean_nat_big_div` and `lean_nat_big_mul` after commit 2:
0, 0 and 0 in each render call with a new layout of the three pages; 5, 0 and 0 in each script
turn of the three pages, all 5 from `JS.Compile.globalSite` (callgrind caller tree), 175 to 250
instructions in all. There is no fifth caller to list.

Checks of behaviour:

- The answer bytes of commit 1 are the same as without commit 1: 150 frames of 16 ms of the app's
  page (session start fields of the app, `FOAFNAUT_AUDIO_SINK=null`), 150 of 150 packets the same,
  with and without `layoutSections`. Two runs of one library give the same bytes, so the comparison
  can see a difference. (Against the 9.21 library e740513f8, 140 of 150 packets are the same; the
  10 that differ come from the commits between e740513f8 and 3ac251a4b, the opacity slot work among
  them: the library without commit 1 gives the same 10.)
- `tools/ios/test_answer_bytes.py` (condition 1 of the coordinator for commit 3): status.html and
  long-text.html with the class change, 45 frames each, a request without the field gets the same
  bytes from the library of commit 2 and the library of commit 3: 7 pass, 0 fail (out of 7, one a
  mutation check).
- Kept sections (condition 2): over the same 45 frames with the field, `WebRender.layoutSections`
  is called 2 times on each page (the first frame and the class change), and
  `lean_float_to_string` 0 times in all render calls.
- `labs/demos/foafnaut/layout_sections_test.ts` (condition 3) with Deno 2.1.4 from the npm
  registry (no Deno is installed in this container; `--no-check`, because its TypeScript 5.6 does
  not read `Uint8Array<ArrayBuffer>`): 1 pass, 2 fail (out of 3) on the libraries of commits 2 and 3
  alike. Both failures are the resource sanitizer of Deno ("A dynamic library was loaded during the
  test, but not unloaded"), after the assertions of the test passed. The test reads the
  layers path, which commit 3 does not change. Not run with the Deno of the Mac.
- `tools/ios/test_layer_count.py` 22 pass, 1 fail (out of 23) and `tools/ios/test_turn_full.py` 2
  pass, 1 fail (out of 3), the same on the libraries of commits 1, 2, 3 and "without 1". So these
  failures come from the base 3ac251a4b, not from step 2 (the layer count is 3 to 3 where the test
  expects 2 to 3; a render call with a new layout after a turn that changed nothing, ticks 4 and 8).
  With library e740513f8: 16 pass, 7 fail and 3 pass, 0 fail.
- Picture gate on the app's page at scale 3 (`cargo test layers_run`, lavapipe, library of commit
  3): 2 pass, 0 fail (out of 2); 6 samples pass, 0 fail.
- `L4Factoidal.Rendering.CascadeTests` (231 `#guard`) and the theorems of `Style.lean` built in the
  lab build of commit 2 (exit 0).
- `tools/test_frame_budget.py` 31 pass, 0 fail; `tools/ios/test_render_request.py` 15 pass, 0 fail;
  `tools/ios/test_frame_record.py` 75 pass, 0 fail; `tools/ios/test_start_request.py` 6 pass, 0 fail
  (the Objective-C part needs a Mac); `tools/ios/test_gate_pages.py` 62 pass, 0 fail.

Not measured: the phone (instruction counts on arm64 differ); a wasm32 build, where the scalar
limit of a `Nat` is 2^31 and a 60-bit filter word is still a big number; the build 12 library
(`importantOverAnimation` called twice there); the worker tasks; times without valgrind. The sound
page's turn work (2.26 G in turn 87, cost "next in size" of 9.21) is not changed by this step.

### 9.24 Frame time from the display link's targetTimestamp; steps of the animation time in the record (host only, 2026-12-04)

Status: written and tested on Linux (the C rule and the record readers). Not yet compiled on the
Mac or run on the phone. Goes into the phone build after build 13.

**Problem.** Up to build 13 the animation time of a frame (`animationTime`, and `timelineMs` =
that time plus the script start clock) is `bpk_view_elapsed`: whole milliseconds (truncated) from
the first presented frame to the moment when the display link callback runs. Main-thread work
before the callback (a script turn, a touch, the record print) makes the callback late by a time
that changes from tick to tick. So the steps of the animation time are not equal, while the display
shows the frames at equal intervals. On the app page a falling drop (`path.drop`, animation
`fall`) moves about 54 px for each frame at 60 Hz: 1 ms of time error is about 3 px.

**Measure (always on).** Each one-second record has, after `preferredHz`:

- `tickIntervalMs`: targetTimestamp minus timestamp of the last tick (16.7, 11.1 or 8.3);
- `callbackLateMsMax`: largest (start of the callback minus the tick's `timestamp`) in the period;
- `timeStepMsMin`, `timeStepMsMax`, `timeSteps`: smallest and largest step of the animation time
  between two consecutive frames that the engine made (render result 1; compositeSame and skipped
  ticks do not count), and the number of steps;
- `frameTime`: the rule in use, `target` or `callback`.

`tools/ios/frame-record.py` prints a line `steps:` (seconds with at least two steps whose
max - min step is above 2 ms, their share, the largest spread, the largest callback delay);
`tools/ios/perf/phone-records.py` prints the same for each part of the run. Expected on the phone:
with `callback`, uneven seconds where turns run (0-5 s, 20-25 s); with `target`, none at a steady
display rate.

**Fix.** The rule is in `tools/ios/BubblePopFrameTime.h` (plain C, tested on Linux by
`tools/ios/test_start_request.py`):

- `target` (default): the time is the display link's `targetTimestamp` (the time at which the
  frame is shown), rounded to the nearest millisecond. A frame not drawn from a tick
  (`layoutSubviews`) whose last target is in the past takes the time of now, rounded.
- `callback` (launch argument `-BubblePopFrameTime callback`): the rule of build 13 (now,
  truncated), for the comparison run.
- In both modes the time never goes back (the last time is a floor).

One origin: `_frameOrigin = CACurrentMediaTime()`, taken once, right after the first
`bpk_view_presented` (the place where the view host's `Instant` was taken; both are
`mach_absolute_time`, a few microseconds apart). The frame time, the script turn time and the GPU
loop start are all elapsed ms from this origin; the view no longer reads `bpk_view_elapsed` (the
Rust function stays, unused by the frame path). Before the first presented frame every time is 0,
as before.

Script turns keep the callback rule (now, truncated) in both modes. Reason: the sound run stamps
the page's audio reports with the script loop clock (`WebAudioRun.lean`, `withHost ... let now :=
Float.ofNat h.loop.clock`), and timers and `requestAnimationFrame` slots run on that clock. The
frame time minus the turn time of the same tick is targetTimestamp minus the callback time, which
is between 0 and one tick interval (plus at most 1 ms of rounding). So no clock jumps, and the
CSS animation is drawn at most one tick ahead of the script clock, for the time at which it is
shown (step 5 of `docs/designissues/2026-12-02-audio-animation-clock.md`). Sound: the place where
the sound clock meets the page clock is that audio report stamp; it does not move. The picture
moves by less than one tick against the sound, toward the time when it is on the display. In
callback mode both times are read before the turn and are equal, as in build 13.

**Engine side, note only (no change now): fractional milliseconds.** At 120 Hz a whole-ms time
gives steps of 8, 8, 9 ms (the Linux test of the header checks 8 or 9). The places that would read
a fraction:

- `timelineMs` (CSS compositor): `compositedFrame`, `withNextZoomUnit` (`now`) and
  `compositorTransformMoving` in `labs/demos/foafnaut/WebDocument.lean` read it with `n.toInt?`
  and give `Fix.ofInt t` to `Compositor.stackAt`. The compositor time type is already
  `Rendering.Animation.Fix` (an `Int` of 10⁻⁹ units), so only the read changes: a JSON decimal to
  Fix units (one helper, three call sites; small).
- `animationTime` (SMIL and paint slots): `natField request "animationTime"` in
  `WebDocument.lean` gives a `Nat` of ms to `WebPaint.state`, `WebPaint.transformMoving` and
  `layerCountAnswer`; the click path reads it at line 1719. A fraction there changes the type of
  `now` in WebPaint and its callers (medium: one module and its theorems on `now`).
- Script clock (`EventLoop`, `Nat` ms, `frameInterval := 16`): stays whole ms; it is
  https://github.com/danbri/factoidal-core/issues/495 (animation frames fixed at 16 ms).

The host would then send `animationTime` and `timelineMs` with a fraction only after the engine
reads it; today it sends whole ms.

### 9.25 The start of the app page, split by phase (measured on Linux with callgrind, 2026-12-04)

Issue https://github.com/danbri/factoidal-core/issues/1398 (the first second of a page serves 1
frame). Step 1: measure and name; no repair.

**Method.** Library: the build 13 candidate engine (commit 6fc66e73b, with the repairs of issue
1395), `-O3`, Linux x86-64. Page: `tools/ios/pages/foafnaut-ident-sound-noconv.html` at 402 x 778
points. The start request of the iOS host (`instructionsPerMs` 7000, `dangerouslyPermitAudio`
true), `FOAFNAUT_AUDIO_SINK=null`. Recordings: `replay-frame-loop.py --record`, plain path at scale 2
and layers at scale 3. A driver replays a recording under `valgrind --tool=callgrind
--separate-threads=yes` and zeroes and dumps the counters around each measured call (the gate of
section 9.21), so each number is the instructions of that one call, for each thread.
`web_session_new`, the start query, and the turn and the render call of chosen requests are
measured.

Instruction counts do not depend on the machine load. Phone times in this section are
**estimates**: instructions x 42 to 51 ms for each 10⁹ instructions, the ratio of the first script
turn (8.86 x 10⁹ on Linux, 376 to 456 ms on the phone, builds 10 and 11, the same 630,276
interpreter instructions). The ratio of other code can differ.

Under callgrind the program runs about 100 times slower, while the audio task renders in real time.
So the page's `resume()` promise is resolved at the first presentation turn (page clock 91, as on
the phone), not at the second as in a run at full speed. The JavaScript work of each turn is the
same; the turn in which it runs is not.

**A. Before the first frame request (main thread).**

| Call | Main thread | Other threads | Phone estimate | Phase of the start line |
|---|---|---|---|---|
| `web_session_new`: library initialisers (`start_once`) | 1,608 M | 0 | 68 to 82 ms | `engineStart` |
| of it: shader texts quoted as JSON (`NativeSVG.quote`; `groupedShaderJSONs` 520 M) | 772 M | | 32 to 39 ms | |
| of it: decoder kernel table (`WebAudio.Decode.kernelTable`) | 404 M | | 17 to 21 ms | |
| of it: `SfntProfile` 86 M, `WebAudio.Render` tables 65 M, the rest 281 M | 432 M | | | |
| start query (`scriptSession` `start`) | 1,148 M | 2.1 M (audio task start) | 48 to 59 ms | `sessionStart` |
| of it: JavaScript realm snapshot decode (`JS.Snapshot.decode`) | 733 M | | 31 to 37 ms | |
| of it: HTML parse (`DOM.parseHtmlDocument`) | 155 M | | | |
| of it: page script (`startScript`: `new AudioContext()`, `resume()`, listeners) | 164 M | | | |
| of it: script compile (`JS.Compile.compile`) | 2.1 M | | | |

The start query starts the audio task (one dedicated thread) and asks once whether Lean's task
manager runs (`WebAudioRun.taskManagerRuns`: one thread start and one wait for its id). These are
the only thread starts and waits on the main thread in the measured calls.

**B. The first frame request (render call 0).** Plain path, scale 2:

| Phase | Main thread |
|---|---|
| box layout (`WebDocument.layOut` less style) | 200.2 M |
| style (`CSS.styleOfNode` in the layout) | 22.6 M |
| scene, scene write, tile table, cull | 13.0 M |
| request parse, answer encode, other | 48.9 M |
| total | 287.5 M (12 to 15 ms) |
| tile listing on a Lean worker | 7.7 M |

Layers path, scale 3 (composite answer, rasters made): main thread 306.0 M (13 to 16 ms): box
layout 201.5 M, style 22.6 M, and 79.7 M outside the layout: layer frame (`WebLayers.frameOf`)
30.5 M, tile listing 12.2 M, request parse, answer encode and other 37.0 M. The Lean workers did no significant work.
The layers renders of requests 11 and 12 are not used: the driver did not keep the raster ids,
so it made the rasters again.

Not measured on Linux: the GPU work of the first render call on the phone (`Gpu::from_surface`:
instance, surface, adapter and device; pipeline and shader creation, which `plan` times). The
phone gives 298 ms (layers) and 380 ms (plain) for the first frame; the engine part above is about
15 ms. So most of the first frame is outside the engine, or in work not measured here. The build 13
start line splits it: `renderCall`, `firstRender.plan` and, from commit 1bc227a49,
`firstRender.outsideStages` (render call less its stages, which holds `from_surface`).

**C. The first script turn with the page's sound (`resume()` resolved; page clock 91; 630,287
interpreter instructions).** Main thread 8,864 M (the phone's 376 to 456 ms):

| Part | Main thread | Share | Calls |
|---|---|---|---|
| the promise job: `go()` and `score()` (`LeanJS.Session.drainJobs`) | 7,803 M | 88.0% | 1 job |
| of it: JavaScript `for` loops (`JS.forLoop`, tree evaluator under `JS.coreRun`) | 6,547 M | 73.9% | |
| of it: Web Audio host calls (`WebAudio.Api.op`: nodes, params, buffers) | 768 M | 8.7% | 3,887 |
| of it: `s.buffer = nbuf` (`Api.setBufferOp`): a silent 96,000-sample buffer made for each | 354 M | 4.0% | 99 |
| of it: the `%` operator (`JS.jsMod`, through big integers) | 335 M | 3.8% | 240,116 |
| style and layout of the turn (`Page.Host.measureNow`) | 1,055 M | 11.9% | 1 |
| of it: CSS value grammar (`CssValues.matchAll`) | 456 M | 5.1% | 2,664 |
| of it: animation values (`Animation.overrides`) | 380 M | 4.3% | |
| of it: cascade (`CSS.restyleWith`) | 347 M | 3.9% | |
| script compile (`JS.Compile.compile`) | 2.7 M | 0.03% | |
| audio steps around the turn (`WebAudioRun.before`, `after`) | 1.3 M | 0.01% | |
| file reads, thread starts, waits | 0 | | 0 |

Other threads in the same call: the audio task (`WebAudioRun.serve`) 327 M and the null sink's
consumer 12.6 M. Their work grows with the wall time of the call (they run at the audio rate), so
under callgrind it is not the work of the phone.

The two buffer fills of `score()` (2 s of noise, 96,000 samples; a 1.5 s stereo impulse response,
2 x 72,000 samples) are 480,003 of the 630,287 interpreter instructions. Measured at full speed on
Linux (thread CPU of the turn, same library, a copy of the page with the loops removed): 775 ms with
both fills, 610 ms without the noise fill, 331 ms without both (one run each, load 3.5 to 4.6 on
4 cores). So the fills are 57% of the turn
(phone estimate 215 to 260 ms). In the profile they run in the tree evaluator (`JS.evalStmt`,
`JS.forLoop`, `JS.lookup`, `JS.binop`), not in the register machine: about 21,000 machine
instructions for each loop iteration (57% of 8.86 x 10⁹ over 240,000 iterations).

**D. The second script turn (`restart()`: class `''`, `getBoundingClientRect()`, class `play`).**
In the replay it is the turn at page clock 193 (request 11; on the phone it comes at 415 to 492 ms,
after the long first turn). 10,903 interpreter instructions here; the phone's turn had 1,247. Why the counts differ is not
known (the replay's turn runs 2 tasks). Main thread 2,621 M (phone estimate
110 to 134 ms; the phone gives 154 to 191 ms):

| Part | Main thread | Share | Calls |
|---|---|---|---|
| style and layout (`Page.Host.measureNow`), two times | 2,343 M | 89.4% | 2 |
| of it: the layout read of `getBoundingClientRect()` (inside `LeanJS.hostCall`, `readOps` 17:1) | 943 M | 36.0% | 1 |
| of it: the turn's own layout after class `play` (in `presentationHost`) | about 1,400 M | 53% | 1 |
| of it: CSS value grammar (`CssValues.matchAll`) | 1,290 M | 49.2% | 5,863 |
| of it: cascade (`CSS.restyleWith`) | 395 M | 15.1% | |
| of it: animation values (`Animation.overrides`) | 323 M | 12.3% | |
| of it: keyframes of the new animations (`Animation.Effect.propertyKeyframes`) | 283 M | 10.8% | 141 |
| other (interpreter, answer) | 278 M | 10.6% | |

So the "host call" of the second turn is a layout read: `getBoundingClientRect()` makes the
whole style and layout of the document, and the turn makes them again after the class change.
About half of both is the CSS value grammar. No audio call, file read, thread start or wait is in
the turn. Each later turn that changes the document (requests 1, 6 and 12 of the replay) costs
780 to 803 M, of which 684 M is one style and layout and 356 M of that is the CSS value grammar.

The render call after the restart turn (request 11, plain): 173 M on the main thread, of which box
layout 85 M and style 23 M (the layout of section 9.23).

**E. What runs on the calling thread on the iPhone, and which field shows it.** The engine calls of
turns 1 and 2 have no host function of the iPhone that can block: the iOS-only C code of the page's
audio (`ffi/audio_sink.c`) runs on the audio task's thread. The table lists each place where the
phone's own code runs in the first second.

| Work | Thread | Can it block? | Field that shows it |
|---|---|---|---|
| `AVAudioSession` category and `setActive:YES` (`prepareAudio`) | main, before the engine | yes: activation asks the audio server (IPC); not measured | start line `audioSession` (build 13) |
| library initialisers (`web_session_new` in `bpk_view_create`) | main | no (CPU, table A) | start line `engineStart` |
| start query: HTML, realm, page script; audio task start; task manager probe | main | short: one thread start and one join | start line `sessionStart` |
| sink open: `AudioComponentFindNext`, `AudioComponentInstanceNew`, `AudioUnitInitialize` (RemoteIO) | audio task | yes, but not the main thread; delays `resume()` in page time | `sinkRun.firstWriteNs` (task start to first write) |
| `AudioOutputUnitStart` (at the first write; after `resume()`) | audio task | as above | `sinkRun.firstSoundNs` |
| first render call: `Gpu::from_surface` (adapter, device) | main | yes: device creation | start line `firstRender.outsideStages` (new) |
| first render call: pipelines and shaders | main | yes: Metal shader compile | start line `firstRender.plan` |
| turn 1: `score()`, layout | main | no (CPU, table C) | slow-turn line: `ns` near `ms`, `jobs` 1, `layouts` 1 |
| turn 2: two layouts | main | no (CPU, table D) | slow-turn line: `ns` near `ms`, `layouts` 2, `reads` 1, `readOps` "17:1" |
| JSON of each turn's answer (`query:`) | main | no | `ms` minus `ns` of the slow-turn line |
| font files, decoder modules | none on this page | | |

What the build 12 slow-turn line will show, if the Linux split holds on the phone: for both turns
`ns` within a few milliseconds of `ms` (the time is in the engine); turn 2 with `layouts` 2,
`reads` 1, `readOps` "17:1". If `ms` minus `ns` is large, the time is in the host around the call
(JSON), which this section did not measure.

**Not measured in this step:** the frame of 209 ms (layers) and 253 ms (plain) in second 1, at the
layout of 1,216 ms (`nonSlotValue:opacity:html`; outside the measured requests); the GPU work and
the audio session on the phone; the time of the answer JSON on the phone; the phone's ratio of
instructions to time for code other than turn 1.

**F. Repairs, in order of expected gain on the phone.** Each holds for all pages (no page names,
no constants fitted to this page).

1. **The CSS value grammar result kept for each declaration text.** `CssValues.matchAll` parses the
   same declaration texts again in each style pass: 5,863 calls in turn 2, 2,664 in turn 1, about
   2,600 in each later turn that changes the document. Expected gain: up to 1.29 x 10⁹ in turn 2
   (54 to 66 ms), 0.46 x 10⁹ in turn 1 (19 to 23 ms), 0.36 x 10⁹ in each later document change
   (15 to 18 ms each). To check first: the number of distinct (property, text) pairs in those calls
   (the gain is that share). Measure: the gates C and D (instructions of `matchAll`, of the turn),
   the phone's turn 2 time. Risk: low if the grammar result depends only on the property and the
   text (to check: no context such as `em` or variables in the match); memory of the kept results.
2. **Loops of a function with captured variables in the register machine.** The fill loops of
   `score()` run in the tree evaluator: 57% of turn 1 (215 to 260 ms on the phone). This is the
   BubblePopJS stage "compile functions with captured variables"
   (`docs/designissues/2026-11-09-bubblepopjs-plan.md`). Measure: turn 1 instructions (gate C) and
   the phone's first turn. Risk: medium to high (interpreter semantics; the mode parameter of
   issue 471 gives the proof frame).
3. **`%` of two integral numbers without big integers.** `JS.jsMod` is 1,395 instructions for each
   call (240,116 calls, 335 M, 14 to 17 ms in turn 1). A path for finite integral values below
   2⁵³ with a theorem against the present definition. Measure: gate C, `jsMod`. Risk: low.
4. **A buffer that the page names (`s.buffer = b`) without new samples.** Each of the 99
   assignments makes a silent 96,000-sample buffer on the main thread (`AudioBuffer.create`; 354 M,
   15 to 18 ms in turn 1). The placeholder needs the dimensions only (the samples come at
   `start()`, or by id, section 9.19). Measure: gate C, `setBufferOp`. Risk: low (the theorem
   `acquireById_eq_withSamples` names the state to keep).
5. **Start: constant tables made at build time or on first use.** 1.18 x 10⁹ of the 1.61 x 10⁹ of
   `web_session_new` are shader texts quoted as JSON and the decoder kernel table, made at library
   load (50 to 60 ms in `engineStart`). Before the first frame, not in the first second after it.
   Measure: gate A, start line `engineStart`. Risk: low.
6. **Start: the JavaScript realm snapshot decoded once for each process.** 0.73 x 10⁹ (31 to 37 ms)
   in each session start. Measure: gate A, start line `sessionStart`. Risk: medium (sessions must
   not share mutable state).

The four candidates of the issue, with the numbers:

- *Audio start off the main thread*: rejected as a cause. The sink open and the unit start already
  run on the audio task's thread; the main thread's audio steps in turns 1 and 2 are 1.3 M
  instructions, with no wait. Open: the `AVAudioSession` activation before the engine (start line
  `audioSession`, build 13) and the Web Audio graph build in turn 1 (768 M; repair 4 is part of it).
- *The script compile cached or made cheaper*: rejected. Compile is 2.7 M instructions in turn 1
  and 2.1 M at the session start. The cost of the script is its run in the tree evaluator
  (repair 2) and, at the session start, the realm snapshot decode (repair 6).
- *Work of the first turn moved after the first frame*: not applicable. Time 0 of the phone record
  is the first presentation; turn 1 runs at page clock 91, after the first frame. Moving it does
  not change the frames of the first second. Frames during a long turn need the turn off the main
  thread (the engine session on its own task, section 10), a larger change.
- *Layout made once for the first frame and the first turn*: confirmed in part. After the layout of
  turn 1 (1,055 M) the first render call makes the box layout again (200 M of its 287 M; 8 to
  10 ms). In turn 2 the two layouts are both needed (the class changes between them); the cost to
  remove there is the CSS value grammar (repair 1).

Files (scratchpad, not in git): the driver `drive.py`, the gate script `cg.sh`, the readers
`top.py` and `calls.py`.

### 9.26 The start of the app page after the repairs of step 2 (measured on Linux with callgrind, 2026-12-04)

Issue https://github.com/danbri/factoidal-core/issues/1398 (the first second of a page serves 1
frame), step 2. Same driver and recording as section 9.25 (`tools/ios/perf/callgrind-gates.sh`,
thread 1 of each dump; thread 3 is the sound thread and is left out). Instructions, Linux,
load 4 to 12 (instruction counts do not depend on the load). Branch `wip/ios-host-next`.

| step | commit | session new | session start | turn 1 | turn 2 |
|---|---|---|---|---|---|
| build 13 library | 6fc66e73b | 1,605 M | 1,145 M | 8,864 M | 2,621 M |
| `%` and the CSS lower case (repair 3, part of 1) | fd9fb3953 | | | 8,402 M | 2,223 M |
| grammar result kept per declaration (`ExpandMemo`, repair 1) | 3f8148857 | | | 8,388 M | 1,725 M |
| typed array `length` read without the getter call | d1ce72292 | | | 8,166 M | 1,725 M |
| placeholder buffers share one silent channel (repair 4) | 17ced60bb | | | 7,820 M | 1,730 M |
| constant tables at process start (repair 5) | d450f8522 | 837 M | 1,145 M | 7,827 M | 1,730 M |

Empty cells: no change from the row above. Turn 2 CPU time with `ExpandMemo` (7 interleaved runs,
load 6.3 to 7.2): median 259 to 189 ms, least 225 to 183 ms. `ExpandMemo` makes 59 more values
shared in turn 2 (`lean_mark_mt` 2,317 to 2,376 calls; trap 24 of `skills/rendering-performance`);
the gain in CPU time is larger than that cost, so the commit stays.

Gates (`tools/frame-budget.py`, budgets fitted on these pages): `firstTurnCalls.lean_int_big_mod`
(max 100, target 0; build 13: 240,102), `instructionsFirstTurn`, `firstTurnCalls.lean_mark_mt` and
`calls.lean_mark_mt` (measured + 2%, target 0), `lean_dec_ref_cold` (shown, +25%: it counts the
frees of unshared objects too).

**Repair 6, not done: the realm snapshot decoded once for each process.** `LeanJS.prepare` decodes
the snapshot of the prelude's realm in each script session start (733 M of the 1,145 M). A
top-level constant in `WebScripts` would be made once for each process: values made when a module
is initialized are persistent, so no reference count of them changes, and each session copies the
heap arrays once at its first write instead of decoding. It saves the decode for the second and
later sessions of one process only (tabs in one library, `--engine-mode sessions` or `tasks`). On
the phone there is one session for each launch, so it moves the 733 M to process start and removes
nothing before the first frame. Left for the tabs work (issue
https://github.com/danbri/factoidal-core/issues/1031, tabs and processes).

**Where the decode's 733 M go** (session start, library d450f8522; self and inclusive costs):

- Reading numbers: 332 M inclusive in `getNat` (45%), 1,909,508 calls. 528,112 of them have more
  than one digit and call `natEnd` (70 M) and `natVal` (85 M). The rest, 143.6 M, is `getNat`'s own
  code, about 75 instructions a call: each call returns an `EStateM` result and so allocates one
  object (`lean_alloc_ctor` of two fields, read in the generated C), which the caller frees.
  `mi_malloc_small` (58 M) and `mi_free` (87 M) of the session start include these 1.9 million
  results and the decoded values; the dump does not split them.
- Strings: `getStr` 158 M inclusive, 368,293 calls (a table lookup after `getNat`; no string copy).
- Values: `dValue` 243,539 calls; objects: `dObj` 47,140 calls (397 M inclusive, with their
  properties); function bodies: `dFunCore`, `dStmts`, `dExpr` (198 M inclusive).
- `lean_dec_ref_cold`: 950,499 calls (70 M inclusive). `lean_mark_mt`: 129 calls.
- No big number arithmetic: `lean_nat_big_mul`, `lean_nat_big_add` and `lean_nat_overflow_mul`
  together have 5 calls. Floats are read as 64-bit words (`readU64`, issue 471).

The one cause above a third is the cost of reading a number, and most of that is the result object
of the decoder's state monad, not the arithmetic. A repair keeps the snapshot format: the decoder
reads with the position passed and returned as a plain value (or several numbers in one call), so
that a number costs no allocation. This changes every reading function of `JS/Snapshot.lean`.
Expected gain: about 150 to 250 M instructions of each session start (8 to 12 ms on the phone, once
for each launch). Coordinator's decision, 2026-12-04: not now (turns 1 and 2 are larger); left as
an item for later. The guard for it exists: `WasmVM/Tests/LeanJSRealm.lean` compares a decoded realm
with the prelude's.

Command of the split: `tools/ios/perf/callgrind-gates.sh LIB RECORDING 0 OUT` (dump 2 of `OUT` is
the session start, thread 1: `callgrind.out.2-01`), then `callgrind_annotate --inclusive=yes` on
that file for the inclusive costs, and the call counts with `frame_budget_lib.call_counts`.

### 9.27 Build 13 on the phone: 120 frames served each second at 120 ticks; CPU at rest by thread; the start split (measured 2026-12-04)

**Version.** Commit `af8dd79c89a322c6f3bc86e6fde53c353d016f9e` = the frozen candidate 073ae2d6c (all Linux
gates passed) + one host fix. On `main` as merge 97f650594; head of branch `wip/ios-build-13`. Owner,
2026-12-04, on the first run (the default launch), verbatim: "wow that one was great"; on the second run
(the plain path): "run 2 good also:)"; then: "make sure we know which version made it! and tagged and
merged to main". The tag `foafnaut-ios-build-13` is not on GitHub: the cloud session cannot write tags
(`git push` of a tag: HTTP 403; the REST API: "Write access to this GitHub API path is not permitted through
this proxy"). The owner makes it with their own credentials.

**The build.** The first start stopped in the Mac precheck after 23 s: `BubblePopThreads.h` called
`pthread_main_thread_np`, which the public iOS SDK does not declare (skill `foafnaut-ios`, trap 16). After
the fix (af8dd79c8) the chain took 10 min 27 s from start to "installed" (07:50:35 to 08:01:02 UTC): apply
3 s, precheck 8 s, Lean source step 6 min 34 s, device build 3 min 20 s, app 6 s, install 16 s. The estimate
from build 11 was 35 minutes; the difference is the build caches of
https://github.com/danbri/factoidal-core/issues/1390 (lab build compiles all lab modules each build).

**Runs** (08:01 to 08:05 UTC, phone on a table, no touch record in any run; thermal state `nominal` in run
1, `fair` from run 3):

| Run | Launch arguments | Seconds |
|---|---|---|
| `b13-default` | `-BubblePopMemoryOwners 1 -BubblePopThreadCpu 1` (layers, scale 3, 60 ticks, frame time from the target time) | 60 |
| `b13-plain` | `-BubblePopLayers 0 -BubblePopMemoryOwners 1 -BubblePopThreadCpu 1` | 60 |
| `b13-hz90` | `-BubblePopDisplayHz 90 -BubblePopThreadCpu 1` | 60 |
| `b13-hz120` | `-BubblePopDisplayHz 120 -BubblePopThreadCpu 1` | 60 |
| `b13-callback` | `-BubblePopFrameTime callback` | 30 |
| `b13-window-layers`, `b13-window-plain` | `-BubblePopLayers 1` / `0`, window picture at 3 s | 10 each |

**Frames** (`tools/ios/perf/phone-records.py`; served = new pictures plus ticks that the engine answers with
"same"; the plain path draws at scale 2 during motion):

| Run | Part | Served each second | Ticks each second | Longest frame (ms) | Engine call (ms, mean) | CPU of the process (ms each second) |
|---|---|---|---|---|---|---|
| default | 0-5 s | 42.9 | 42.7 | 474.4 | 4.33 | 675 |
| default | 5-20 s | 58.4 | 58.4 | 33.3 | 3.51 | 764 |
| default | 20-25 s | 59.4 | 59.4 | 9.1 | 2.44 | 764 |
| default | 25 s on | 60.0 | 60.0 | 9.5 | 2.49 | 695 |
| plain | 5-20 s | 55.9 | 55.9 | 29.6 | 5.17 | 827 |
| plain | 25 s on | 47.3 | 47.3 | 39.2 | 4.88 | 786 |
| hz90 | 5-20 s | 114.8 | 114.8 | 42.0 | 3.15 | 914 |
| hz90 | 25 s on | 120.0 | 120.0 | 9.8 | 2.38 | 842 |
| hz120 | 0-5 s | 92.7 | 92.9 | 173.9 | 3.62 | 897 |
| hz120 | 5-20 s | 115.1 | 115.1 | 33.8 | 3.19 | 927 |
| hz120 | 20-25 s | 120.2 | 120.2 | 9.2 | 2.34 | 880 |
| hz120 | 25 s on | 120.0 | 120.0 | 10.2 | 2.39 | 846 |
| callback | 5-20 s | 59.1 | 59.1 | 34.6 | 3.52 | 762 |

- **Tick rate above 60 (first test).** With 120 ticks the engine serves 120.0 of 120 after 20 s and 115.1 from
  5 to 20 s. From second 1 to second 4 of that run the records have 119, 120, 114 and 108 frames. The
  setting 90 gave 115 to 120 ticks: the display chose 120. The engine call is 2.3 to 3.2 ms at both rates.
  Cost of 120 against 60 at rest: 846 against 695 ms of CPU each second.
- Against build 11 (section 9.22) at 60 ticks: served 5 to 20 s 58.3 → 58.4; after 20 s 60.0 → 60.0; longest
  frame from 5 to 20 s 33.4 → 33.3 ms. Layers are better than the plain path of the same build in each part.
- Fallback frames: 21 to 24 in each layers run, all `isolation`, near 14 s (rule B of
  https://github.com/danbri/factoidal-core/issues/1385, group opacity; not built).

**CPU by thread at rest** (`-BubblePopThreadCpu 1`; ms of CPU each second; the sum equals the process time
of the same record):

| Run, part | main | unnamed | sound | gpu | named | sum |
|---|---|---|---|---|---|---|
| default, 5-20 s | 326 | 411 | 2 | 0 | 0 | 738 |
| default, 25 s on | 248 | 445 | 2 | 0 | 0 | 695 |
| plain, 25 s on | 274 | 527 | 2 | 0 | 0 | 803 |
| hz120, 5-20 s | 490 | 421 | 2 | 0 | 0 | 913 |
| hz120, 25 s on | 395 | 448 | 2 | 0 | 0 | 846 |

- `unnamed` is the Lean runtime's task threads (they have no name). The sound render task is the only Lean
  task that runs in each second, and its own record agrees: 344 quanta each second at a median of 1.245 ms
  = 428 ms each second after 25 s. So the sound engine is 64% of the CPU at rest (445 of 695 ms), with no
  sound to make. The repair is measured on Linux (kernels at rest 322 → 0,
  https://github.com/danbri/factoidal-core/issues/1384) and is not in this build.
- `main` at rest is 248 ms each second at 60 ticks (4.1 ms for each tick) and 395 ms at 120 ticks (3.3 ms
  for each tick): the engine call (2.4 to 2.5 ms, most of them answer "same") and the presentation work
  (0.7 to 1.2 ms). This is the steady frame of https://github.com/danbri/factoidal-core/issues/1389.
- `sound` (Core Audio's thread) is 2 ms; no thread with a GPU name used CPU (the GPU encode is on the main
  thread in this host). The thread walk costs 49 to 139 µs for each record (one outlier of 348 µs).
- Estimate, not measured: with the sound repair the process uses about 250 ms of CPU each second at rest at
  60 ticks. The owner's rule is no work when nothing changes, so the target is far below that.

**Start** (the new line `bubblepopStart`; ms from process start to the first picture on the display):

| Run | Total | beforeMain | mainToPageRead | engineStart | sessionStart | firstTurn | renderCall | Others |
|---|---|---|---|---|---|---|---|---|
| default | 438.5 | 11.9 | 132.1 | 95.3 | 68.4 | 75.7 | 29.8 | 25.3 |
| plain | 418.3 | 12.0 | 117.9 | 93.7 | 68.4 | 70.5 | 29.3 | 26.5 |
| hz90 | 442.6 | 11.4 | 135.1 | 101.3 | 67.7 | 71.1 | 28.9 | 27.1 |
| hz120 | 699.8 | 47.3 | 320.0 | 108.3 | 70.4 | 76.8 | 38.5 | 38.5 |
| callback | 495.6 | 10.3 | 132.5 | 120.2 | 78.7 | 88.4 | 35.2 | 30.3 |
| window-layers | 415.0 | 19.6 | 128.2 | 89.7 | 61.0 | 63.3 | 28.1 | 25.1 |
| window-plain | 538.5 | 23.7 | 137.7 | 148.9 | 80.1 | 81.1 | 40.3 | 26.7 |

- Four of seven runs: 415 to 443 ms. The largest part is before the engine: `mainToPageRead`, 118 to 138 ms
  (from `main` to the read of the page: the start of UIKit; not split). Then `engineStart`, 90 to 149 ms
  (the view host: Lean runtime and module start, GPU device; not split). The first render call is 28 to
  40 ms, of which the engine is 16 to 22 ms.
- After the first picture there is a long frame in the first 2 s: 168 to 202 ms in the three runs with no
  memory option, 414 to 474 ms in the two runs with `-BubblePopMemoryOwners 1`, which are also the first two
  runs after the install. The cause of the difference is not known. In `b13-default` second 1 has 12
  frames and 1,034 ms of CPU; the sound starts at 1,708 ms (608 to 778 ms in the other runs).
- So the engine work of the start that the Linux repairs lower (session start, first turn; build 14) is
  about 140 ms of the 415 to 443 ms; 250 ms or more is host and system start, with no split yet.

**Memory** (MB): footprint at the end 241.4 (default), 247.8 (hz90), 248.4 (hz120), 246.8 (callback); plain
191.6. Build 11 had 310.5 at rest with layers. Textures at rest 32.3 (build 11: 100.8); texture peak 148.5 to
156.9. Owners at the end of `b13-default`: Lean heap 111.0, malloc 16.8, all mapped regions 132.8; not in
mapped regions 108.6. ⚠️ The peak during motion is open: `footprintPeakMb` 481.0 to 577.7 with layers
(268.0 plain); the largest one-second value is 400.6 at 14 s (default) and 502.1 at 13 s (hz120), while the
Lean heap at that second is 103.6. The peak is about 160 to 260 MB above rest and the texture peak explains
at most 120 MB of it.

**Frame time rule.** With the time from the display's target (default) the animation time steps are uneven in
13 of 15 seconds from 5 to 20 s (largest spread 218 ms); with the callback time, 12 of 15 (234 ms). The
measure counts the gap across ticks that answer "same" as one step, so it does not decide between the two
rules. The callback came up to 13.8 ms late at 60 ticks. A measure that counts only steps between ticks
with a change is needed before this comparison is used.

**Sound.** 1 or 2 underruns in each run, all in second 1; 1,024 to 2,048 silent frames. One plan of 770 nodes.

**Picture.** The window pictures at 3 s were copied from the phone for both paths. The layers picture has
sharp chip text ("Sound: on", "Tap to play with sound").

**Not tested:** a tap during a run; the page from 60 s on; Low Power Mode; a second page; the WebDriver
endpoint. No run passed a `-BubblePopDangerously` option.

**Tools.** `/private/tmp/next-build/b13.sh` (the chain), `tc.py` (CPU by thread group by part) and `rows13.py`
(rows by second) on the Mac; they are not in the repository yet
(https://github.com/danbri/factoidal-core/issues/1337, iOS host and BubblePopView: scripts in `tools/ios`).

### 9.28 Steady frame after build 13: no engine call while the picture cannot change; the cost of a tick with motion; the audio turns; the memory peak (design, 2026-12-04)

Request (coordinator, 2026-12-04, after the build 13 numbers of section 9.27), in order of expected gain on
the phone: (1) no engine call on a tick where nothing can change; (2) what a tick with motion computes again;
(3) what starts the 31 presentation turns each second; (4) what the engine allocates at the memory peak near
13 to 14 s. Tracking: https://github.com/danbri/factoidal-core/issues/1389 (steady frame).

**Method.** Linux. Engine library of commit 26746c536 (`wip/opacity-slot`, accepted for phone build 14),
except where a row names 43f991d10 (the commit before it on that branch). Page
`tools/ios/pages/foafnaut-ident-sound-noconv.html`, 402 by 778 points at scale 3, one tick each 16 ms, the
composite path of `tools/ios/replay-frame-loop.py --composite` (`compositeLayers: 1`, the rasters held from
frame to frame), the start fields of the app (`instructionsPerMs` 7000, `dangerouslyPermitAudio: true`, run
with `FOAFNAUT_AUDIO_SINK=null`), no tap. The probes are scratch scripts over the same calls (one JSON line
for each engine call: kind, thread CPU, values against the last drawn frame, rasters, RSS); they are not in
the repository. Stage S1 below puts the count that decides into `replay-frame-loop.py`. Instruction counts
are callgrind on one call each (`--toggle-collect='web_document_compile*'`, a dump after the call); they do
not depend on the load of the machine.

#### 9.28.1 Ticks where nothing can change

Each tick, op `compositorValues` gives the values that a frame at that tick shows; the probe compares them
with the values of the last drawn frame. 1,937 render calls from 5 to 36 s:

| Kind of render call | Calls, 5 to 36 s | Each second, at 25 s |
|---|---|---|
| composite, values changed | 1,119, and 184 more with a new raster | 16 |
| same, values changed | 135 | 9 |
| same, values not changed | 464 | 37 |
| fallback (`isolation`) | 34 | 0 |
| composite, values not changed | 1 | 0 |

- All 1,937 replies have `nativeAnimation: true`. No reply has `compositorNextMs` after 0 s:
  `Compositor.motion` gives a time only when every moving animation is before its start, and the page has
  animations that run with no end.
- So the host calls the engine at each tick. At 25 s, 37 of 62 calls each second answer "same" for values
  that did not change. On the phone this is most of the 248 ms each second of the main thread at rest
  (section 9.27; 2.4 to 2.5 ms for each engine call). On Linux a render call at rest is 2.6 to 3.3 ms of
  thread CPU (median of each of 5 runs, 20 to 25.6 s, load 1.4 to 2.8).
- Between their changes, the animations that run with no end hold a value. `boil` (0.72 s, `step-end`,
  keyframes at 0, 33.3 and 66.6%): one value for 240 ms, then a step. `idlehop` (11, 13, 17 and 19 s,
  linear, delays 23 to 36 s): motion in 0 to 6% of each iteration, then two keyframes with equal values to
  100%. `nict` (5.3 to 8.9 s, linear): motion in 0 to 4.4%, then equal values to 100%.

**Contract change (additive).** A new field of the render reply, `stillUntilMs`: a time on the script clock
(the clock of `timelineMs`), whole ms. Meaning: a request that is equal to this request in all fields but
`timelineMs`, with `timelineMs` at or after this request's and before `stillUntilMs`, gives the same
picture, if no presentation turn changed what a render reads, no input came, the size, scale and zoom unit
did not change, and the host still holds every raster of this frame. Absent: no claim; the host calls at
each tick, as now. A host that does not read the field does not change.

A new field of the presentation turn reply, `stillKept: true`: the turn changed nothing that a render reads
(no DOM change, no GPU or canvas command, and the compositor snapshot of the last layout is kept:
`presentationKeeps`). Then the `stillUntilMs` of the last render reply still holds. Absent: the host calls
the engine at the next tick. Without this field, each audio turn (31 each second, section 9.28.3) would
force a render call and remove most of the gain.

**Engine rule** (`Compositor.stackStill` in `Rendering/Animation/Engine.lean`, beside `Compositor.motion`;
the design named it `stillUntil`; as built, section 9.28.6).
The engine gives the field only on a composited frame (`timelineMs` in the request and a compositor
snapshot), only when the paint path has no running SMIL value (`WebPaint.state` gives `running` false), and
never with the start splash. The value is the minimum, over the parts of the snapshot, of a bound for each
part:

- a part that does not move (`Part.moving` false: settled, held, idle, or past its end): no bound;
- a moving part before its active phase at rate 1: its start (`startTime + beforeActive`, as `motion`);
- a moving part in its active phase, at rate 1, with no hold, effect easing `linear`, direction `normal` and
  a finite iteration duration above 0: the end of the constant piece of each of its properties at its
  progress now. A constant piece is (a) a keyframe interval whose two resolved values are equal
  (`Value.interpolate` gives `a` for every progress when `a == b`), or (b) a keyframe interval whose easing
  is `steps(...)`, until the next step. The end is mapped to timeline time in the same iteration (start time
  + delay + (iteration + piece end − iteration start) × iteration duration) and is capped at the end of the
  active phase;
- any other moving part (in motion now, a rate that is not 1, `alternate`, an effect easing that is not
  linear): no claim, so no field.

The time is rounded down to a whole ms. Check before the field is given: at the last whole ms of the window
each such part has the same iteration and the same piece as now. In one iteration at rate 1 with linear
effect easing the progress does not go down as the time goes up (`Fix.div` by one positive duration), so
each whole ms of the window gives the values of now. A window shorter than 2 ms gives no field. The window
never crosses a change of `nativeAnimation` (every moving part stays moving in it), so `nextZoomUnit` does
not change in it.

**Host rule.** No render call before `stillUntilMs` unless: an input, a presentation turn whose reply has no
`stillKept`, a change of size, scale or zoom unit, a lost texture, or the first frame. The display link may
stop, and start again at `stillUntilMs` or at `nextWake` when that is earlier.

**Check that no frame is lost.**
- Linux gate (stage S1): `replay-frame-loop.py --host-rule phone` takes the rule. At each tick that it skips
  it asks `compositorValues`; the count "ticks whose values differ from the last drawn frame" must be 0 (exit
  code 1 otherwise; this check is in the tool already). Pages: the app page, the cut-paper page and the pages
  of `tools/ios/layers-gate-pages.json`, with and without `--composite`.
- Phone: a debug launch option (proposal: `-BubblePopStillCheck 1`) makes the host call the engine at the
  ticks that the rule skips, compare the reply with "same", and write `skippedTicks` and `stillViolations` in
  each one-second record. The host agent adds it (`BubblePopView.m` is not in this work); the first phone
  build with S1 runs it once and the record gives the count.
- `tools/frame-budget.py` gets a metric, engine calls each second at rest, with a budget.

**Expected gain** (estimate from the counts above, not measured): 464 of 1,937 calls from 5 to 36 s are not
made (24%); at 25 s, 37 of 62 each second. On the phone at rest at 60 ticks: 37 × 2.45 ms = about 90 ms each
second less on the main thread (248 now), and the host work of a tick that is not made goes too when the
link stops. A tick with motion does not change.

**Limits.** No field while an animation on the page is in continuous motion. Rates other than 1,
`alternate` and effect easing: later, each with a test. The 9 calls each second whose values change and
whose picture does not are not changed by this rule.

#### 9.28.2 A tick with motion: what is computed again

Split of one render call (callgrind, library 43f991d10, inclusive costs of disjoint functions):

| Part of the call | Composite at 10.0 s | Same at 25.0 s |
|---|---|---|
| Whole call | 35.57 M | 25.29 M |
| Parse of the request (the `animated` list sent back as text, 6,450 bytes) | 3.20 M | 3.27 M |
| Values (`Compositor.stackAt`) | 12.27 M | 2.70 M |
| Snapshot checks | 2.16 M | 2.94 M |
| Rest of `compositedFrame` (the `keyed` list with a text for each value) | 4.50 M | 2.09 M |
| Ops of the frame (`frameOf` loop: `sliceBounds` 5.1, `leafBounds` 5.0, `Bounds.through` 4.9, inclusive and nested) | 6.84 M | 8.84 M |
| Other (paint 1.9, `paintKey` 1.9, `float_to_string` 1.6) | 6.57 M | 5.30 M |

At 10 s `stackAt` has 126 parts with a progress: 93 `progressAt` calls (2.31 M, 24.8 k each, through the
big-number path of `Fix`) and 140 `valueOfPks` calls (9.59 M, about 68 k each). 33 of the parts are settled
(no `progressAt`) and still interpolate each frame (about 2.2 M).

Order of repairs, by instructions saved on a tick with motion (estimates from the split, not measured):

1. Values (up to about 11 M). Keep the value of each (part, property) with its piece: a settled part, or a
   part in a constant piece (9.28.1), gives the value of the last frame with no `valueOfPks` (at least the
   2.2 M of the settled parts; most parts of this page hold a value most of the time). A time path with no
   big number for `progressAt` (24.8 k each now). This is K2 of section 9.15.
2. Ops (about 5 M). The local bounds of a slice depend on the layout serial only: keep them by serial and
   apply only the matrices that changed.
3. Paint key (about 3.5 M). A key of numbers, not of text with printed floats.
4. The `keyed` list (about 2.8 M). Slot values as numbers; the JSON list kept by snapshot.
5. Parse (about 2.8 M). The host sends the serial of the `animated` list, not the list (K2 of 9.15).
6. Snapshot checks (about 2 M). A flag set by the turn that changes the key, not a check in each call.

Together about 27 of 35.6 M. The answer "same" of a call whose values changed (9 each second at 25 s) costs
25 M now; repairs 2 to 6 also lower it.

#### 9.28.3 The 31 presentation turns each second

Linux replay: 31 or 32 turns each second for the whole run (0 to 25 s). Callgrind of one turn: 20.2 M at
10.0 s; 25.18 M, 25.15 M and 25.19 M at 25.0, 25.1 and 35.0 s. Thread CPU of a turn from 20 to 25.6 s:
median 2.15 to 2.36 ms in 5 runs, so about 70 ms each second on Linux.

Inclusive, turn at 25.0 s: `presentationHost` 24.96 M; under it `Page.Host.catchUp` 22.89 M; under that
`Animation.tick` 22.13 M, of which `phaseEvents` 19.61 M (the event phases of CSS Animations 2 §4.1 for
every animation, at each turn: `Timing.currentIteration`, `phase`, `activeDuration`, `endTime` through
`Fix.mul` and `Fix.roundDiv` and the big numbers of the runtime). `compositorEligible` 1.82 M,
`presentationKeeps` 1.46 M, `wantsFrameOf` 0.73 M. The merge of the audio report and the answer: about
0.2 M.

What starts them:

- `WebScripts.turnAnswerOf` puts `clock + audioTurnMs` (25 ms) into `nextWake` while
  `WebAudio.Api.needsTurns` is true.
- `needsTurns` is true while a real-time context runs or starts, has a call with no answer (other than a
  pending `resume`), or has a decode job with no result.
- The page schedules the whole score at load (the last source ends at about 19.3 s), has no `onended`
  listener, and does not suspend or close its context. So the context stays `running`, and the engine asks
  for a turn each 25 ms for the life of the page.

Are they necessary when no script reads the audio clock? A read of `currentTime` does not need them:
`WebAudioRun.before` merges the render side's report before each script call. They deliver the events of
the render side: the end of a scheduled source (event kind 1), a state change (kind 2) and the answers to
calls (kinds 3 and 4). After the last source ends, none of these comes without a script call or a change
of the device.

Rule (stage S2, engine only, additive):

- turns each 25 ms only while a started source has not been reported ended, or a call, a start or a
  decode job waits;
- else a slow turn each 1,000 ms (a change of the device, for example an interruption);
- later: the engine knows the end of each source on the control side (`Buffer.SourceState.stopFrame` and
  `startFrame` + duration; `stopFrame` of an oscillator or a constant source), so during the score it can
  ask for a turn at the next end, not each 25 ms. The `Realtime` record does not yet hold which sources were
  reported ended; S2 adds it.
- `needsTurns` stays as it is (the guards near line 1809 of `WebAudio/Api.lean` test it); S2 adds a new
  function for the wake time.

Effect at rest on this page after 19.3 s: 31 turns each second to 1; on Linux about 30 × 25.2 M = 756 M
instructions each second less, about 65 to 70 ms of CPU. On the phone it is the presentation part of a tick
in section 9.27 (0.7 to 1.2 ms of each tick at 60 ticks).

Stage S3 (engine): `phaseEvents` for each animation only at its next boundary (the next change of its phase
or of its current iteration, from `beforeActive`, `activeAfter` and the iteration duration); the tick skips
the animations whose boundary is not due. It lowers every turn of a page with CSS animations, also turns for
timers and animation frames. Estimate: `Animation.tick` from 22.1 M to about 3 M.

#### 9.28.4 The memory peak near 13 to 14 s

Measured on Linux (replay with the composite host; process RSS of the replay with the engine; scale 3; to
20 s; load 4.7):

- Process RSS 179 to 185 MB; peak 192.3 MB in second 13. It is 12.6 to 13.4 MB higher only during the 34
  `isolation` fallback frames (13.601 to 14.129 s: a plain frame at scale 3). glibc malloc stays at 3.6 MB
  (the engine allocates with mimalloc in the library; so RSS is the measure).
- Raster textures that the replay host holds: 124.7 MB, then 163.1 MB at 13.281 s.
- New rasters in second 13: 76, with 217.8 M pixels (about 871 MB of RGBA made and dropped in one second);
  in second 3: 148.9 M pixels.
- From 13.201 to 13.585 s, before the first fallback frame, each composite frame makes 1 to 8 rasters
  with reason `region`, 3.4 to 32.2 M pixels for each frame. Largest (op `layerCount`, 13.0 to 13.62 s):
  slice 90 of layer 0, 1508 × 3479 pixels, made 39 times, 204.6 M pixels; slices 51 to 58 made at three
  scales (2880 × 2880, 1440 × 1440, 720 × 720; for example 6 rasters of 2880 × 2880 at 13.216 s); slice 51
  up to 3285 × 5462.

So the peak is the rasters of the `camB` zoom-out (13.0 to 14.3 s; section 13.3 of
`docs/designissues/2026-12-03-gpu-compositor-layers.md`), which the host allocates. Rule B of
https://github.com/danbri/factoidal-core/issues/1385 (group opacity; an offscreen isolation pass) removes the
34 plain fallback frames (the 13 MB of the engine) and the 9 rasters made again at 14.145 s. It does not
remove the `region` and `scale` rasters of 13.0 to 13.6 s, which come before the isolation and are the
largest allocation. The repairs for those are items 2 and 3 of section 13.7 of the layers record (reuse of
the dropped texture; a lower raster scale in a scale motion), tracking
https://github.com/danbri/factoidal-core/issues/1383 (compositor layers on the GPU).

Rule B case at 13,600 ms (frame 850 of the layer dump): layer 78 (`^paint223`, `g.f3fade`, pass-through,
opacity slot) carries opacity 0.594 to 3 ops: layer 80 (the blob: bounds −248 to 254, scale 0.15 at
517.9, 1119.0; raster 95 × 94) and layers 82 and 84 (the eyes: bounds ±53, scale 0.151, at 508.1, 1115.2
and 533.7, 1115.2). The eyes are inside the bounds of the blob, so the ops overlap, and opacity on each op
is not the opacity of the group. This case needs the group pass.

#### 9.28.5 Stages and order

| Stage | Change | Contract | Expected gain on the phone (estimate) |
|---|---|---|---|
| S1 | `stillUntilMs` and `stillKept`; the replay rule and its count | additive | about 90 ms each second less at rest at 60 ticks |
| S2 | audio turns only while a source or a call waits | none (engine) | turns 31 to 1 each second at rest; 0.7 to 1.2 ms of each tick |
| S3 | `phaseEvents` at the next boundary only | none (engine) | each remaining turn about 25 to 6 M instructions |
| S4 | values kept by piece; time path with no big number (K2) | none | about 11 of 35.6 M of a tick with motion |
| S5 | slice bounds kept by layout serial | none | about 5 M |
| S6 | paint key and `keyed` list as numbers; serial of `animated` (K2); snapshot flag | additive (serial) | about 9 M |
| Memory | items 2 and 3 of layers record 13.7; rule B of issue 1385 | host and engine | the peak of 13 to 14 s; 13 MB of fallback frames |

Order: S1, S2, S3, then S4 to S6. S1 and S2 are separate, and each one alone gives part of the gain at
rest: with both, at rest on this page after 19.3 s, the host makes about 25 engine calls and 1 turn each
second (now 62 and 31).

#### 9.28.6 Stage S1 as built (2026-12-04; branch `wip/1389-steady-frame`; not yet measured)

Branch `wip/1389-steady-frame` (commits da8120cb8, 21ee09126, 6cbdf370f) on `wip/ios-build-14` 653062724.
Phone build 14 does not have S1. S1 was put on hold at 09:05 UTC on 2026-12-04 for the `many-svg` gate
failure of build 14 stage 2; its lab build was stopped before the native step, so no number below is
measured yet.

**Request field.** The engine gives `stillUntilMs` and `stillKept` only when the request asks:
`"stillWindow": true` on a render request and on a `presentation` turn. A render without the field takes
the path of before (`Compositor.stackAt` and `Compositor.motion`), so its reply bytes and its cost do not
change. A host that does not send the field behaves as today.

**Engine, render side.**

- `Compositor.stackStill snap now rests` (`Rendering/Animation/Engine.lean`): the loop of `stackAt` and of
  `motion` in one pass, and the bound of 9.28.1. For each part with a value it finds the constant piece of
  each property at its progress (`pieceOf`, `pieceEnd`: equal resolved values, or a `steps` easing to the
  next step), maps the end of the piece to timeline time (`Part.reachAt`: rate 1, no hold, linear effect
  easing, direction `normal`, finite iteration duration above 0, active phase), and checks at the last whole
  ms of the window that the part has the same iteration, phase and piece (`Part.iterationAt`). Any other
  moving part gives no claim. A window that ends at or before the next whole ms gives no field.
- Guards beside it compare `stackStill` with `stackAt` and `motion` at the same time, and check each whole
  ms of each window: a fade (window to 500 ms), a `step-end` boil of 720 ms (windows to 239, 479 and
  720 ms; the values at 100 and 238 ms are equal and those at 241 ms differ), a hold, a slide in motion (no
  field), a paused slide (no field), and two animations (the window ends at the start of the second).
- `WebDocument.compositedFrame`: no field when the page has child frames (`held.leanFrames`), or when a
  script wake (`WebScripts.scriptWake`: a task due, the first timer, the next animation frame, a pending
  pointer move) is at or before the next whole ms; else the minimum of the bound and the script wake.
- `WebDocument.render`: no field while a SMIL value runs (`animating`), with the start splash, with a
  scroll command (`nativeScrollCommand`) or wheel motion. `withStillUntil` adds `"stillUntilMs":u` to the
  composite, layers and plain replies.

**Engine, turn side: what `stillKept` compares** (`WebScripts.stillKeptOf`, against the state before the
turn, `Before`):

1. no JavaScript step ran in the turn (`steps` equal). Every state that a script writes (DOM, style,
   canvas, focus, scroll by script, storage, timers, animations) needs a step;
2. the DOM change count is equal (`host.dom.changes`);
3. no GPU output, no canvas host command, no resource load answered, no child frame, no navigation;
4. the compositor is on, and its version, epoch and key are those of before and still valid for the reads
   version, the animation epoch and the animation state (`CompositorKept.validFor`): no animation started,
   cancelled, paused, played or removed, no style write.

Not compared: the audio state that has no picture (the merge of the render side's report), the clock (the
render's input). Only a `presentation` turn that asked can give the field; every other action never gives
it. Default for new state: state that a script writes is covered by item 1. A new host step of a
presentation turn that changes what a render reads must add its check to `stillKeptOf` in the same
change; its doc comment says so, and a review of a change to `presentationHost` checks this list.

**Host contract (for the host agent; `BubblePopView.m` is not changed by this stage).**

- Send `"stillWindow": true` on render requests and on presentation turns.
- Render reply `stillUntilMs`: an integer, ms on the script clock (the clock of `timelineMs` and
  `animationTime`); the window ends before it (exclusive). Presentation reply `stillKept: true`.
- No render call while `timelineMs < stillUntilMs`, until one of: a presentation turn reply without
  `stillKept`; any other engine action (input, network or resource answer, image or font load, resize,
  navigation, script start); a change of any request field other than `timelineMs` and `animationTime`
  (size, scale, zoom unit, layers, scroll); a rescale (`nextZoomUnit`); a lost texture or a return from
  the background; the first frame of a page.
- The display link may stop until the smaller of `stillUntilMs` and the turn reply's `nextWake`.
- Debug: launch option `-BubblePopStillCheck 1`: the host also makes the render call at each tick that it
  skips and compares the reply with the last drawn frame; the one-second records get `stillSkipped` and
  `stillViolations` (calls whose picture differs; the expected count is 0).

**What ends a window, case by case (coordinator rule 3).**

| Case | Code path that decides | Test |
|---|---|---|
| `requestAnimationFrame` | `scriptWake` (`nextFrame`): the window ends at the next frame slot; the callback runs JavaScript, so that turn has no `stillKept` | `test_still_window.py` case `raf` |
| script timer | `scriptWake` (first timer `due`); the timer turn runs JavaScript | case `timer` |
| transition started by a script | the script turn ran JavaScript (no `stillKept`); the new part interpolates two values, so `stackStill` gives no claim | case `transition` |
| `:hover` change | an input is not a presentation turn (no `stillKept`); host contract: an input ends the window | case `hover` (pointer move at 700 ms) |
| caret blink | the engine has no caret blink (no timer, no animation), so nothing changes | case `caret` (pixel check) |
| scroll | `render`: no field with `nativeScrollCommand` or wheel motion; host contract | direct cases of `test_still_window.py` |
| image or font that arrives late | it reaches the engine as a field of the render request (`images`, `heldImages`, `fontData`, `resources`: `WebDocument.layoutFields`), so the request is not that of the window; host contract: a change of a request field ends the window. `replay-frame-loop.py` follows the rule for every field (`still_same_request`) | `test_still_window.py` checks `late load` (the host rule of the replay; a host test of `BubblePopView` is the host agent's) |
| media element | the engine draws the poster only (`WebRender.htmlImageRequests`); no frame of video changes | case `media` |
| canvas | the drawing script runs JavaScript and gives host commands | covered by items 1 and 3 |
| SMIL | `render`: no field while a SMIL value runs (`animating`) | case `smil` |
| child frames | `compositedFrame`: no field while the page has a child frame (`leanFrames`) | case `iframe` |

**Checks to run when the hold ends:** `tools/ios/test_still_window.py --lib LIB`; the replay of the app page
and of each page with an animation, a transition or a script timer of `tools/ios/layers-gate-pages.json`
and `tools/frame-budget/pages.json` with `--host-rule phone --still-until --still-pixels 20` (count of
ticks in a window whose values or pixels differ: 0 is the gate); the same app page run without
`--still-until`, for the render calls saved; `tools/frame-budget.py` measure and gate; the layers picture
gate on the app page at scales 2 and 3.

## 10. Threads and memory of the iPhone host (2026-12-03; read from the source; first memory numbers in section 9.13)

Owner question, 2026-12-03: "are we using lean parallel/thread/process support appropriately? (and
not chewing up ram)".

Answer: the sound uses a Lean thread of its own. All other work of the page runs on the main
thread of the app, in the display callback. The engine has a mode that runs a page session on its
own Lean thread, and the iPhone host does not use it. Memory on the phone was not measured before
build 5.

### 10.1 Where each kind of work runs today

Verified by a search of `tools/ios/BubblePopView.m` and `tools/ios/view-host/src/lib.rs` (commit
1f1d67491) for `dispatch_async`, `dispatch_queue`, `NSThread`, `pthread_create`, `thread::spawn`
and `web_session_task`: no match.

1. **Main thread.** The `CADisplayLink` callback (`displayFrame:`) makes each call in sequence: the
   script turn (`web_session_call`), the render call (`web_session_call_bin`), then the Rust view
   host (`bpk_view_render`: decode of the packet, GPU buffers, the wait for the drawable, submit).
   Touch events arrive on the same thread. While one of these calls runs, the app presents no
   frame and reads no touch.
2. **Sound.** One dedicated Lean task for each real-time `AudioContext`
   (`labs/demos/foafnaut/WebAudioRun.lean`, `Task.Priority.dedicated`: a thread of its own,
   outside the task pool). A decode job is a Lean task of default priority. The output is a
   RemoteIO audio unit; its render callback (`ca_render` in `formal/lean4/ffi/audio_sink.c`) runs
   on the audio thread of the operating system and reads the samples that the Lean task wrote.
3. **GPU.** The threads that Metal makes for wgpu. The host makes none.

The Lean runtime on the device is built with `-DLEAN_MULTI_THREAD` and mimalloc
(`tools/ios/build_device_lib.py`). The host sets the stack size of new Lean threads to 64 MB
(`lean_internal_set_thread_stack_size`), because iOS refuses the default of 1 GB.

### 10.2 What the engine has and the iPhone host does not use

`labs/demos/foafnaut/WebSession.lean` exports `web_session_task_start`, `web_session_task_call`,
`web_session_task_call_bin`, `web_session_task_close` and `web_session_task_cancel`. With them the
state of one page session stays in one dedicated Lean task. A caller on another thread puts a call
in the session's inbox and waits on a promise. The desktop host uses this in
`--engine-mode tasks` (`docs/designissues/2026-11-26-foafnaut-engine-sessions.md`).

The iPhone host calls `web_session_call` on the main thread. Result: a slow call stops the
picture. Measured cases of 2026-12-03: 1.6 to 2.0 s for one pointer event (8 layouts, section
9.12), 33 to 59 ms for each presentation turn with a sound context (section 9.12).

Change to make (item for https://github.com/danbri/factoidal-core/issues/1381): the iPhone host
starts the page session with `web_session_task_start` and makes its calls with
`web_session_task_call`. The main thread then does only three things in a display callback: it
takes an answer that is ready, it gives the view host the newest packet, and it presents. When no
new packet is ready, it presents the last scene again from the GPU buffers (`bpk_view_redraw`,
which the GPU loop test of section 9.8 already uses). With GPU layers
(`docs/designissues/2026-12-03-gpu-compositor-layers.md`) the same callback can move and fade the
kept layers from the animation values, with no engine call.

Measurements for that change, before and after: frames presented while a script turn of more than
100 ms runs (0 today); the time from a touch to the first frame that shows its effect; process CPU
for each second; the number of threads; the footprint.

This change does not make a turn shorter. The fixes with a measured cause come first (section
9.12, changes 1 and 2).

### 10.3 Memory

Not measured on the phone before build 5. The frame path record said "Not tested: memory growth".

First numbers (builds 5 and 6, section 9.13): footprint 386 to 654 MB for the ident page, 12 to
25 threads. About 300 MB of it are copies of one audio buffer
(https://github.com/danbri/factoidal-core/issues/1387); the page with no sound holds 83 MB on
Linux.

From build 5 (host commit 88ab1f561) the one-second record has `footprintMb` (`phys_footprint` of
`task_info`, the number that iOS compares with the app's memory limit), `footprintPeakMb` when the
SDK and the kernel supply it, and `threads` (`task_threads`).

What holds memory, from the source: the Lean objects of the page session (DOM, styles, the kept
layout, the script heap), the GPU buffers of one scene, the sound buffers of each context. GPU
layers add one texture for each layer; the layers record sets a budget of 64 MB for a page and
16 MB for one layer.

Numbers from another host, for comparison only: on Linux the desktop browser used 23 MB for each
extra tab with sessions on Lean tasks, and 109 MB with one library copy for each tab
(`docs/designissues/2026-11-26-foafnaut-engine-sessions.md`).

After the first phone numbers: a footprint budget for the ident page goes into
`tools/frame-budget/pages.json`, and a run of the page for 10 minutes gives the growth for each
minute.
