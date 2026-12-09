# Compositor layers on the GPU: animated subtrees as textures (2026-12-03)

Status: design, not built. Stage 0 (a count tool, Linux only) is the first work item.
Tracking: https://github.com/danbri/factoidal-core/issues/1383 (compositor layers on the GPU).
Parent: https://github.com/danbri/factoidal-core/issues/398 (scene state kept on the GPU; its
item 2 is cached layer textures, its item 5 is true group opacity).
Related: https://github.com/danbri/factoidal-core/issues/1381 (frame path, frame budget gate),
https://github.com/danbri/factoidal-core/issues/1363 (group opacity in the Lean-planned GPU
compositor), https://github.com/danbri/factoidal-core/issues/1124 (kept display list, `have`
and byte patches), https://github.com/danbri/factoidal-core/issues/495 (animation frames fixed
at 16 ms), https://github.com/danbri/factoidal-core/issues/1309 (native host frame parity).

Provenance: the code survey and the first draft of the stages are from a planning subagent of
the session of 2026-12-03 (read of `main` 74e612419 and of branch `wip/css-compositor`; no
engine was run). The choices marked "proposed" are Claude proposals, not owner decisions.

## 1. Why

Owner, 2026-12-03, verbatim, after the phone build that cut the engine's CPU work: "Do we have
any more tricks left to try? It is still much less smooth than the original svg in mainstream
browsers".

Measured on the iPhone the same day (`2026-12-03-bubblepopview-frame-path.md`, section 9.6),
the ident page (a cut-paper CSS and SVG animation, 140 to 152 animated values, `transform`
and `opacity` only):

- Scale 3, the screen's own (1206 by 2334 pixels): 7.3 frames per second, frame 126 ms. The
  GPU limits the frame: wait for the drawable 45 ms.
- Scale 2: 13.3 frames per second, no wait; the script turn (50 ms) limits the frame.
- The GPU cost fits about 44 ns for each pixel and does not depend on the scene content.

Cause: one fragment shader draws the whole scene in every frame. For each of 4 samples of each
pixel (16 on edge pixels) it walks the items listed in the sample's tile (`sceneShader`,
`labs/demos/foafnaut/SVG.lean`, about lines 4133 to 4264). A mainstream browser draws each
moving piece one time into a texture, and for each frame it draws the textures again with a
new matrix and opacity. This record is the design for that method in our engine.

It replaces steps 2 and 3 of section 6 of the frame path record (per-record affine in the
present shader): those steps keep the cost for each pixel, which is the measured limit.

## 2. Findings in today's code that decide the design

1. **A subtree with its own transform already reaches the scene.** `Rendering.Node` has the
   forms `.group id transform children`, `.clipped id contentTransform clip children` and
   `.paint` (`formal/lean4/L4Factoidal/Rendering/Scene.lean`, lines 349 to 352).
   `WebPaint.prepare` gives every animated `g` or `text` target a scene group id
   (`labs/demos/foafnaut/WebPaint.lean`, lines 180 to 227; `Target`, lines 44 to 53). The cut is
   `Laid.scene.tree` after layout and before `WebPaint.cull` and `WebRenderSVG.toScene`;
   `Laid.paint.targets` is the set of candidate layers.
2. **Where animated values enter.** `WebPaint.slotKey` (lines 433 to 451) takes CSS
   `transform` values of SVG slots out of the layout key; `WebPaint.state` (lines 236 to 268)
   computes them; `Engine.paint` and `WebPaint.patch` write them on the kept tree
   (`WebDocument.lean`, lines 4513 to 4522 and 5121 to 5149). On `wip/css-compositor`,
   `compositedFrame` gives the matrices from `Compositor.valuesAt snap timelineMs` with no
   script turn. CSS `opacity` is still a layout input on both branches.
3. **Group opacity.** A static `g opacity` becomes an `OpacityScope` on every leaf
   (`SVG.lean`, lines 1869 to 1878). The GPU shader keeps a group stack of 64 entries for each
   sample (lines 4076, 4120 to 4124). `WebPaint.patch` fades each primitive for an animated
   group opacity, which is wrong where children overlap (its comment, lines 300 to 303). The
   CPU raster does true group opacity on a transparent premultiplied backdrop (`scopedPaint`,
   `paintScopes`, `SVGRaster.lean`, lines 500 to 530): that is the base of the CPU reference.
4. **The present shader cannot draw a layer.** `samplePixel` starts from white and gives
   opaque white outside the viewport (`SVG.lean`, lines 4194 to 4196). A layer raster needs a
   form that starts transparent and writes premultiplied colour.
5. **The existing "layers" are a different thing.** The request field `layers:true` gives two
   fixed surfaces, a chrome layer and a page band (`pageLayer`, `WebDocument.lean`, line 1873;
   `docs/web/hub/foafnaut/layers.mjs`), composed by an integer offset for scrolling. The two
   stay apart; this design does not reuse those field names.
6. **Lean already decides GPU plans.** `NativeRenderPlan.plan`
   (`labs/demos/foafnaut/RenderPlan.lean`, line 166) is executed and checked field by field by
   `gpu.rs` `present`. The new passes are new modes there. Today's descriptors have no blend
   state; that is added.
7. **Hit testing, selection and links read the patched scene, not the compile** (`nodeAt`,
   `WebDocument.lean`, lines 5175 to 5179; `WebSelection.cells`; `plainLinkRegions`). A split
   that leaves `Laid.scene` and `Engine.paint` as they are does not change them.
8. **The kept compile keeps a moved leaf only under the same linear part**
   (`LeafKey.movedOf`, `WebPaint.lean`, lines 837 to 850). It cannot help a scale, a rotation
   or a zoom. A texture can, inside a stated tolerance.
9. **The ident page needs a layer tree, not leaf layers.** Its animated groups nest to 6
   levels (`shake > stageA > camA > hopA > f1disc > boil`); `shake` holds the whole picture.
   About 130 elements are animated. `camA` zooms to `scale(40)`, `camB` from `scale(30)`.
   Groups with opacity that hold other animated groups: `stageA`, `stageB`, `baseC` (steps),
   `f3fade` (0.55 s), `wx`. The HTML `.hint` animates `opacity` and is not a paint slot
   (`paintable` accepts SVG only, `WebPaint.lean`, line 121).

Earlier designs found: issue 398; issue 1363; issue 1124;
`docs/designissues/2026-11-01-svg-scene-compositor.md` (isolated groups; do not distribute
group opacity to the children; "logical groups must not force an offscreen texture each");
the frame path record, section 6; the record of branch `wip/css-compositor`, "Next:
evaluation on the GPU".

## 3. Design

Rule: the engine (Lean) decides everything; a host keeps textures by id, executes the passes
that the engine orders, and reports the textures that it holds.

### 3.1 Layer tree (Lean, new pure module `formal/lean4/L4Factoidal/Rendering/Layers.lean`)

`split (isLayer : Node → Option LayerId) (tree : List Node) : LayerTree`, with a work stack,
total (as `lowerLoop`, `Scene.lean`, line 476). A layer is a `.group (some g)` or a `.paint`
whose target is in `Laid.paint.targets` and has an animated `transform` or `opacity`. For
each layer the tree keeps: its parent layer; `between` (the static transforms, clips and
opacity scopes from the parent layer down to it); its own base transform; its `slices` (the
runs of static nodes between child layers, in paint order; an empty slice is dropped). A
layer with no slice is a pass-through and has no texture; the wrappers of the ident page are
expected to be pass-throughs. The tree is kept for each `Laid.serial`.

### 3.2 One frame (pure)

`frame (lt) (values) (viewport) : CompositePlan` composes `screen(L) = screen(parent) ·
between · m_L` and the opacity product. Opacity 0 removes the subtree. An opacity inside
(0, 1) on a layer with child layers, or a static scope around a child layer, gives an
isolation group (a temporary texture), so that group opacity is exact. A clip that crosses a
layer boundary is a scissor when it is axis-aligned in screen space, else a clip in the
composite shader.

### 3.3 When a texture stays valid

The raster key is `(serial, layer, slice, scaleStep, region)`. The scale step is
`s_r = 2^k × deviceScale`. A texture is valid while the largest singular value of the frame's
linear part is in `[s_r/2, s_r·√2]` and the inverse viewport is inside the rastered region. A
translation or an opacity change never makes a texture invalid.

### 3.4 Contract (render op)

Request fields: `compositeLayers: 1` (the version; absent gives today's path);
`timelineMs` (from `wip/css-compositor`); `compositeHave: [[rasterId, serial], …]` (the
textures that the host holds); `compositeShaders: n`; `layerLimits: {textureDimension}`. The
host sends them with every op of the session, `nodeAt` included, so that the layout key does
not change between ops.

Reply, JSON head: `compositeAbi: "lean-composite-v1"` (absent: the packet is today's scene and
the host draws it as today, so an old engine works with a new host);
`rasters: [{id, serial, width, height, dataSection, tilesSection, shader}]` (only those that
the host lacks; each is today's scene sections for a sub-scene); `release: [id…]`;
`passes: [{target, width, height, clear, first, count}]` (isolation groups first, innermost
first, then the surface pass); `compositeSection`; `clipSection`; `shaders` (only when the
host's serial is old); `nativeAnimation` and `compositorNextMs` (as on the branch);
`compositeSame: true` when the list equals the last one (the host then makes no GPU submit).

Composite section: 16 little-endian words for each op, in paint order: kind (quad, or
temporary texture as quad); `rasterId`; `serial`; `clipIndex`; the affine `a b c d e f`
(texture pixel to target pixel); opacity; source rectangle (4 words); 1 word reserved. 200
ops are 12.8 KB.

Pipelines: new `RenderPlan` modes `svg-layer` (offscreen, transparent clear, premultiplied,
`rgba8unorm`) and `composite-window` (blend one, one-minus-source-alpha; one draw for each
op).

### 3.5 Texture budget (proposed)

Bytes of a raster = width × height × 4. Cap for a page 64 MB; cap for a layer 16 MB, and never
above the device's texture dimension. Above a cap the engine chooses: first a lower scale
step while the layer moves; then the largest layers are drawn direct (the present shader into
the frame, over the layer's bounds). The earlier estimate for the ident page at scale 3 (25 to
40 MB) was wrong: stage 0 measured 0.50 to 0.56 GB for all rasters of a frame and 78.0 MB for
the root (section 8). The root layer gets no margin.

### 3.6 Zoom (proposed)

On a new raster, the scale step covers the largest scale in the next 300 ms (the engine can
compute it: the timeline is deterministic). The region is the layer bounds inside the inverse
viewport with a 25% margin, over that time. With hysteresis a zoom from 1 to 40 costs about 6
rasters, not one for each frame. A raster of 1.5 viewports at the measured 44 ns for each pixel
is up to 185 ms of GPU time: a visible stop, until the shader cost for each pixel falls (the
shader test of the frame path record, section 9.6).

### 3.7 No work when nothing changes

`compositeSame` gives no submit. `nativeAnimation: false` gives no render call. Check on the
phone: `bubblepopIdle` and CPU time near 0 (Checklist 3 of `skills/rendering-performance`).

## 4. Correctness

- CPU reference in Lean: `Scene.rgbaLayer` (premultiplied, transparent, from `paintScopes`,
  with no final white) and `Layers.cpuComposite` (bilinear, premultiplied over, start from
  white, the same arithmetic as the WGSL).
- Differential test on Linux: `tools/ios/replay-frame-loop.py --layers` with `cpu:true` gives
  the composed pixels next to the plain pixels for each frame of the ident page; `--compare`
  reports the differences.
- Tolerance (proposed, fixed after stage 0): interior pixels at most 2/255 for each channel;
  edge pixels at most 64/255; at most 1% of edge pixels above 8/255.
- Theorems (each with "Says:" and "Does not say:"): `split_reassemble` (the split tree with
  the base transforms gives the same tree); `frame_order` (the op order follows the leaf
  order of `lowerList`); `frame_opacity_zero` (a layer of opacity 0 gives no op); balanced
  isolation groups, each temporary texture written before it is read; the budget assignment
  stays inside the budget; a translation keeps a texture valid.
- Rest on tests, not on proofs: pixel equality (the average of samples does not commute with
  `over` at shared edges) and Float association. `frame_order` must say "Does not say: the
  composed matrices are bitwise equal to those of `patch`".

## 5. Stages

Before stage 1: `wip/css-compositor` and `wip/cull-invisible` are on `main` and recorded on
the phone (rule 6 of `skills/rendering-performance/SKILL.md`). Without the compositor branch
the script turn of 50 to 62 ms hides a GPU gain.

- **Stage 0: count tool and reference pieces (Linux only, no GPU code).** `Layers.split`,
  `Layers.frame`, their theorems and `#guard`s. A new engine op `layerCount` gives for each
  frame: layers, pass-throughs, slices, isolation groups needed, crossing clips (axis-aligned
  or not), bytes for each raster and in total, largest dimension, animated values that are not
  slots, new rasters in this frame against a simulated `have` set, and the reasons for a
  fallback. `tools/ios/replay-frame-loop.py --layer-count` prints one JSON line for each frame
  and a summary. Result: the counts for the 240 frames of the ident page; they fix the budget
  and the scope of stage 2.
- **Stage 1: the smallest visible result on the phone.** Under `compositeLayers:1`:
  `opacity` of SVG targets painted alone also leaves the layout key; a new
  `labs/demos/foafnaut/WebLayers.lean` keeps the layer tree and the rasters sent, builds each
  raster as a sub-scene through `WebPaint.cull` and `artifactWith`, and writes the composite
  section; `sceneShader` gets a transparent form; `RenderPlan` gets the two modes. The whole
  frame goes to today's packet when an isolation group is needed, a clip is not axis-aligned,
  an animated value that is not a slot changed, a raster is above the cap (the zoom), or
  marks, a selection or a link frame are present. Hosts: `gpu.rs` (texture cache, layer
  raster, composite, a pass timer on each), `tools/ios/view-host/src/lib.rs` (decode, `have`
  list), `BubblePopView.m` (launch option `-BubblePopLayers 1`). New record fields:
  `compositeFrames`, `fallbackFrames`, `rastersMade`, `rasterPx`, `textureBytes`,
  `compositeOps`, `gpuRasterMs`, `gpuCompositeMs`. Left out: zoom frames, the `f3fade` and
  `wx` fades, `.hint`, a new raster after a layout change, every host but the phone.
- **Stage 2: isolation groups and clips.** Temporary-texture passes for group opacity, a
  rectangle clip in the composite shader, static scopes around child layers.
- **Stage 3: zoom.** Scale step with look-ahead, region, hysteresis, a sharp raster at rest,
  the budget assignment with direct drawing of the largest layers.
- **Stage 4: reuse across layout changes.** Slices keyed by their leaves, the WGSL sent one
  time, `have` after a memory warning.
- **Stage 5: other hosts and other content.** The Rust desktop host (it shares `gpu.rs`);
  the Deno host and the Hub; HTML boxes as layers; script-driven `transform` slots; 120 Hz.

Each stage lands on `main` behind the request field, with a measurement before and after.
Phone fields that show a stage's effect at scale 3: `acquireMsMean` (45 ms today),
`engineMsMean`, `presentationMsMean`, `gpuCompositeMs`, CPU time each second, thermal state.

## 6. Open decisions

Each has a proposed choice. None is an owner decision yet.

1. Texture format: `rgba8unorm`, premultiplied. `rgba16float` doubles the memory; use it only
   if the tolerance fails.
2. Group opacity: exact, with an isolation group (stage 2). The record of 2026-11-01 forbids
   the distribution of group opacity to the children.
3. Who knows what the host holds: the host reports it (`compositeHave`). A host can lose
   textures.
4. Zoom quality: scale steps of 2; while a layer moves, an enlargement of at most √2 is
   accepted; a sharp raster follows at rest. This is a quality decision for the owner.
5. Budget: 64 MB for a page, 16 MB for a layer, revised after stage 0.

## 7. Not verified

- The layer, slice, byte and raster numbers of the ident page are measured on Linux (section
  8); the cause of the 5 new rasters for each frame is not measured yet.
- The GPU cost of a composite pass on the phone, and the cost for each pixel of a layer raster
  with the shader that has no group stack.
- Whether the SVG viewport puts a `.clipped` node around all layers of the ident page.
- The phone's largest texture dimension.
- The cost of `valuesAt` on the phone.
- That `nodeAt` gets `timelineMs` from the host.
- The first frame rasters every layer: an estimate of 300 to 450 ms of GPU time at 44 ns for
  each pixel. Not measured; a later stage can spread the rasters over frames.

## 8. Stage 0 result (measured 2026-12-03, Linux, engine of commit 11d47a7e4)

All numbers in this section are measured, except where a line says "estimate". Engine:
`build-web-render.sh --native` of commit 11d47a7e4 (the layer counter with a 25% margin on
every raster, the root included).

Ident page. Command:
`python3 tools/ios/replay-frame-loop.py --lib labs/demos/foafnaut/.build/web-render/engines/libweb-render.so
--html tools/ios/pages/foafnaut-ident-sound-noconv.html --points 402x778 --scale 3 --step 16
--frames 4100 --host-rule phone --compositor yes --layer-count --layer-summary <file>`
(65.6 s of the timeline, 4,100 render calls).

- Layers 120 to 132; pass-throughs 37 to 49; slices 87; deepest nesting 7; 1 top layer, under
  one axis-aligned clip; 0 isolation groups; 0 clips that are not axis-aligned.
- Composite ops for each frame: 83 to 87 (median 83). Count time (`layerCountMs`) median
  5.6 ms on this machine.
- Animated values that are not slots: up to 20, all `opacity`. Frames with a new layout: 222
  of 4,100; frames with the fallback "non-slot value changed": 204.
- Every frame (4,100 of 4,100) falls back with "raster above the cap". At scale 3: the root
  raster is 78.0 MB; 8 rasters of a frame are above the 16 MB cap; the largest dimension is
  7,354 px; all rasters of a frame together are 0.50 to 0.56 GB (peak 1.12 GB).
- Frames 1,000 to 4,100: 35 rasters kept and 5 new for each frame (median); new pixels
  5,313,847 for each frame (median). A full frame at scale 3 is 1,206 × 2,334 = 2,814,804 px.
  So, as counted, the layer plan rasters 1.9 times the pixels of today's full frame on each
  frame. It removes no raster work on the ident page in this state.

Causes, from the code (estimates, not measured one by one):

1. The root raster. `scaleStep` takes the smallest step at or above the scale, so a raster can
   be up to 2 times the scale in each axis (4 times the bytes); and the root got the 25%
   margin (2.25 times the bytes). 78.0 MB / 2.25 = 34.7 MB without the margin (estimate). The
   root layer does not move, so it gets no margin now (WebLayerCount, after 11d47a7e4). It is
   still above 16 MB on the ident page until the root raster is made at its own scale, not at
   a step: a decision for stage 1 (section 6, decision 4: the enlargement rule is for moving
   layers).
2. Large layer bounds. Layers whose content is far outside the viewport give regions of up to
   7,354 px (the 25% margin is in the layer's own units after the inverse transform).
3. 5 new rasters for each frame. The counter now writes the reason for each new raster
   (`newWhy`: none held, new serial, scale, region) and the first 8 of a frame (`newList`).
   The next run gives the cause.

css-finite fixture (`python3 tools/ios/test_layer_count.py`, the same engine): 140 render
frames, 2 layers, 0 pass-throughs, 4 slices, 2 axis-aligned clips, 0 isolation groups; 51
frames with a new layout (the opacity animation is not a slot); root raster at scale 3 25.9 MB
with the margin, 11.5 MB without it (estimate: 25.9 / 2.25). The 3 failures of that test are
the root cap; the test is unchanged, because its expected values describe the root without
a margin.

Answers for stage 1 and stage 2:

- (a) Isolation groups are not needed on the ident page (0 in all frames).
- (b) The one clip is axis-aligned: the scissor of the composite op is enough.
- (c) The cap decides the result. Without a change to the root scale and to the bounds of
  layers outside the viewport, stage 1 falls back on every frame of the ident page.
- (d) Opacity is the only animated value that is not a slot (up to 20 values). Stage 1 leaves
  it out; the opacity slot is on branch `wip/opacity-slot`.
- (e) For 83 ops the op section is 83 × 64 = 5,312 bytes, and the uniform buffer of the
  composite plan (128 floats for each op, section 9.9) is 83 × 512 = 42,496 bytes.

### 8.1 Stage 1 raster rules (owner, 2026-12-03: "Just ship layers")

Rules in `labs/demos/foafnaut/WebLayers.lean` (`frameOf`), commit b504e2869:

1. A layer that does not move (no transform slot on it or on an ancestor; the root included) is
   rastered at its own scale σ (`scaleOf` of its matrix), with the region it needs (its bounds
   cut to the inverse viewport), and no margin. The raster is kept only at that scale
   (`exact`). Root at scale 3: 1,208 × 2,336, 11.3 MB.
2. A moving layer takes the first candidate that is under the layer cap (16 MiB) and the
   texture dimension: (a) the scale step at or above σ with a margin of 256 target px around
   the viewport, snapped outward to 64 raster px; (b) σ with the margin; (c) σ with no margin;
   (d) 0.7072·σ with the margin; (e) 0.7072·σ with no margin. 0.7072 is the lowest scale that
   `scaleValid` accepts at σ. A margin region is always cut to the layer bounds, so content
   outside the viewport is not rastered.
3. A raster is kept while the layout serial, the layer and the slice are the same, the host
   has it, its region covers the needed region, and the scale is valid (exact, or σ in
   [s/2, s·√2]). A translation inside the margin and a scale change inside that range make no
   new raster.
4. The page cap is 256 MB (`pageCap`).

Cause of the stage 0 result and of the first stage 1 library (80eef816f): a moving layer that
covers the viewport is 31 to 53 MB at its scale step with the margin (layers 1, 7 and 8 of the
ident page, σ 1.2 and 14.8), so every frame with no new layout gave `raster-above-cap`.
Measured on 80eef816f, ident page, 2600 frames, scale 3 and scale 2: 0 composite frames.

Estimate for b504e2869 (simulation of rules 1 to 3 over a per-frame dump of the ident page at
scale 3, `--layer-dump-every 1`; not the engine):

| Window | Frames | New layout (fallback) | Above cap | Frames with no new raster | Textures held, max |
|---|---|---|---|---|---|
| 0 to 20 s | 1,250 | 214 | 0 | 766 | 221 MB |
| 25 to 40 s | 937 | 3 | 0 | 872 | 97 MB |

In 25 to 40 s the new rasters come from region misses only (62 frames): a moving layer leaves
its margin. The page needs at most 221 MB of textures at scale 3, under the 256 MB cap.

### 8.2 Rasters across a new layout (commit f613b6942)

Phone build 8 (section 8.4): after each new layout serial the engine gave one fallback frame
and then made all 40 to 45 rasters again (20 to 34 MPx). The serial was part of the raster key.

Rule now: a raster keeps the scene sections (data, tiles) of its sub-scene and the name of its
layer (`LayerId.name`). When no raster of this serial fits an op, the engine looks at the held
rasters of other serials with the same layer name that fit the op (host has it, region covers,
scale valid). It makes the sub-scene of the new layout at that raster's scale and region; if the
data and tiles bytes are equal to the stored bytes, the raster is used again with the new serial,
layer and slice. Equal bytes give equal pixels, so no hash and no collision risk. A new layout
serial is no longer a fallback (`non-slot-value-changed` is not sent).

Cost: one `toScene` of a sub-scene for each op with no raster of the current serial, in the first
composite frame of a layout (the same work as making the raster, without the raster pass).

### 8.3 Why rasters are made in motion (estimate, simulation of section 8.1 rules, scale 3)

Reasons for a new raster in paint frames (no new layout), by part:

| Part | region miss | scale out of range | no raster for the layer |
|---|---|---|---|
| 0 to 5 s | 55 | 2 | 32 |
| 5 to 20 s | 213 | 154 | 26 |
| 20 to 25 s | 21 | 0 | 0 |
| 25 to 40 s | 62 | 0 | 0 |

In 5 to 20 s the region misses are mostly 3 layers in a zoom (layers 66, 67 and 18 at σ 36 to
48; their bounds are 3,473 to 16,930 target px, so the viewport window moves across them by more
than the 256 px margin); the scale misses are 6 small layers (68 to 73) that grow from σ 0.018:
13 rasters each, one for each scale step.

Proposal for the largest count (region misses): make the margin proportional to the motion of the
layer. The engine has the layer's matrix of the last frame; the margin in target px becomes
max(256, 4 × the movement of the viewport window in the layer between the two frames), cut to the
layer cap by the candidates of 8.1 rule 2. Second proposal (scale): a layer whose raster at the
largest scale of its transform animation is under 1 MiB is made at that scale once; this needs the
animation end value from the engine (stage 3 look-ahead).

### 8.4 Phone result of stage 1 (build 8)

Measured by the coordinator on the phone, commit 7ce7e5d4b of `wip/ios-next-build-8` (engine
b504e2869): see section 9.17 of `docs/designissues/2026-12-03-bubblepopview-frame-path.md`.
Short form: at scale 3 frames served each second 18.0 / 32.2 / 45.7 / 60 (0-5, 5-20, 20-25,
25 s on) against 12-14 / 24-25 / 27-28 / 32-37 on the plain path; 81 of 94, 442 of 467 and 120 of
124 frames composite; all fallback frames were `non-slot-value-changed` (now removed, 8.2).
Texture peak 212 MB; footprint 518 to 641 MB against 354 to 436 MB plain (not explained by the
textures; open).

### 8.5 Host rule for a refused raster (approved by the coordinator 2026-12-03; contract 9.1, 9.7)

Today a raster the host cannot make turns layers off for the session. Proposal, one contract:

1. The request carries the host's budget in `layerLimits` (9.1): `textureDimension`,
   `layerBytes` and `pageBytes`. The engine uses these values in place of `layerCap` and
   `pageCap` when they are present, and the smaller of the two when both are set. No second
   constant on the host that must equal the engine's.
2. When the host still refuses a raster (allocation failure, a limit it did not send), it draws
   the frame from a plain packet: it sends the same render request again without
   `compositeLayers` for that frame, and in the next request it sends `compositeRefused: [id]`.
   The engine records the layer of each refused raster with the layout serial, and gives the
   fallback `raster-refused` for frames of that serial that need that layer. A new layout serial
   clears the record. Layers stay on.
3. Counts: the host reports `compositeErrors` (9.8) and the engine's fallback reasons; three
   refusals in one second turn layers off for that second only.

### 8.6 Default policy (owner, 2026-12-03)

Owner, verbatim: "Seems like layers or some successor should be default except when memory or
gpu constrained". So from phone build 9 the composite path is the default frame path of
BubblePopView; `-BubblePopLayers 0` keeps the plain path for comparison runs. Lean decides
"constrained"; the host only reports what it measures.

Inputs, in `layerLimits` of every request (one contract with 9.1; absent field: no limit from it):

| Field | Type | Source on iOS | Source on Linux and macOS desktop |
|---|---|---|---|
| `textureDimension` | number | wgpu `max_texture_dimension_2d` | the same |
| `layerBytes`, `pageBytes` | number | the host's texture budget (8.5) | the same |
| `memoryAvailableBytes` | number | `os_proc_available_memory()` at the request | absent |
| `memoryWarning` | boolean | a `UIApplicationDidReceiveMemoryWarningNotification` since the last request | absent |
| `lowPowerMode` | boolean | `NSProcessInfo.lowPowerModeEnabled` | absent |
| `thermalState` | number | `NSProcessInfo.thermalState`: 0 nominal, 1 fair, 2 serious, 3 critical | absent |

Rule (`WebLayers.policy`, a pure function of these inputs and of the bytes of the rasters held,
`heldBytes`):

1. **Plain**: `memoryWarning` or `memoryAvailableBytes` less than `heldBytes + 128 MiB`
   (reason `memory-constrained`), `thermalState` 3 (reason `thermal`), or `textureDimension`
   less than the larger side of the target (reason `texture-constrained`). The frame is a
   fallback with that reason. The engine forgets its rasters; a fallback reply has no `release`
   list, so the host frees all its layer textures when it reads one of these three reasons.
   Code: `WebLayers.policy`, commit bd8808c59.
2. **Reduced**: `lowPowerMode`, or `thermalState` 2, or `memoryAvailableBytes` less than
   `2 × pageCap`. Moving layers use only the candidates without the margin (8.1 rule 2 (c) and
   (e)); `pageBytes` becomes the smaller of `pageCap` and `memoryAvailableBytes / 4`.
3. **Full**: otherwise; the rules of 8.1.

The result goes in the reply head as `compositePolicy` (`full`, `reduced`, `plain`), so that the
host frame record shows it. A refused raster or a composite error never turns the policy to
plain for the session: the host draws one plain frame and sends `compositeRefused` (8.5).

Open: the 128 MiB reserve and the factor 2 are proposals, not measured. The phone footprint is
100 to 420 MB above the plain path while textures are at most 212 MB; part of it goes with a
batch of new rasters (about 90 MB for 44 rasters, 37 MPx, coordinator's run b13-layers-s3-tap).
When that cost is known, it goes into rule 1 as the expected bytes of the next raster batch.

## 9. Stage 1 wire contract (version `lean-composite-v1`)

Status: this is the contract for stage 1. It was written before the stage 1 engine code, so that
the GPU host side (`gpu.rs`, `tools/ios/view-host`, `BubblePopView.m`) can be written at the
same time. The engine side is in `labs/demos/foafnaut/WebLayers.lean` (stage 1). A change to this
section changes the version string. Stage 1 composites only layers that animate `transform`. A
layer that animates `opacity` is a fallback until the opacity slot exists (branch
`wip/opacity-slot`).

### 9.1 Request fields

The host sends these fields in the JSON request of every op of the session (`render`, `nodeAt`
and the others). The values are the same between two frames, so that the layout key does not
change between ops.

| Field | Type | Meaning |
|---|---|---|
| `compositeLayers` | number | `1`: the host can draw a composite frame of version `lean-composite-v1`. Absent or `0`: the engine gives only today's packet. |
| `compositeHave` | array of numbers | The raster ids whose textures the host holds now. The engine uses this list, not its own record of what it sent. Empty or absent: the host holds no texture. |
| `compositeShaders` | number | The version of `rasterWgsl` and `compositeWgsl` that the host holds. `0` or absent: none. |
| `layerLimits` | object | `{"textureDimension": n, "layerBytes": b, "pageBytes": p}`. `textureDimension`: the largest width and height of a 2D texture on the device (wgpu `max_texture_dimension_2d`). `layerBytes`: the largest raster the host makes (width × height × 4). `pageBytes`: the largest sum of the raster bytes of one frame that the host holds. The engine uses the smaller of each value and its own cap (`layerCap` 16 MiB, `pageCap` 256 MiB); an absent field leaves the engine cap. Section 8.5. |
| `compositeRefused` | array of numbers | The raster ids of the last composite reply that the host could not make (section 8.5). The engine does not send an op for such a raster's layer in this layout serial: the frame is a fallback with the reason `raster-refused`. Absent or empty: none. |
| `timelineMs` | number | As on `wip/css-compositor`: the animation time of the frame. |

### 9.2 Packet

The packet framing does not change (`decode_packet`, `tools/ios/view-host/src/lib.rs`). All
words are little-endian 32-bit:

- Word 0 is the total length in bytes.
- Word 1 is the JSON length.
- Word 2 is the section count `n`.
- Then come `n` words of section lengths, then the JSON head, then the sections.
- Each section starts on a 4-byte boundary (zero padding).

A reply is a composite frame if and only if its JSON head has
`"compositeAbi": "lean-composite-v1"`. Any other reply is today's packet (`abi`, `width`,
`height`, `dataSection`, `tilesSection`, `wgsl`), and the host draws it as today.

### 9.3 JSON head of a composite frame

| Field | Type | Meaning |
|---|---|---|
| `compositeAbi` | string | `"lean-composite-v1"`. |
| `width`, `height` | numbers | The size of the target (the window or drawable) in pixels. |
| `clear` | array of 4 numbers | The clear colour of the target, premultiplied RGBA in 0 to 1. Today it is `[1,1,1,1]` (opaque white, the start value of `samplePixel`). |
| `rasters` | array | The rasters to make in this frame, before the composite pass, in list order. Each: `{"id", "serial", "width", "height", "dataSection", "tilesSection", "grouped"}`. |
| `release` | array of numbers | The raster ids that the engine will not use again. The host deletes those textures. |
| `compositeSection` | number | The index of the section that holds the composite ops. |
| `compositeOps` | number | The number of ops in that section. |
| `compositeSame` | boolean | `true`: the ops, the rasters used and the target size are the same as in the last composite frame, and `rasters` is empty. The host makes no GPU submit and keeps the shown image. |
| `shaderVersion` | number | The version of the two shaders below. |
| `rasterWgsl` | string | Present only when the request's `compositeShaders` is not equal to `shaderVersion`. The scene shader in its transparent form (9.5). |
| `rasterGroupedWgsl` | string | Present under the same rule. The grouped scene shader (group stack of 8) in its transparent form (9.5). |
| `compositeWgsl` | string | Present under the same rule. The composite shader (9.6). |
| `nativeAnimation`, `compositorNextMs` | | As on `wip/css-compositor`. |

### 9.4 Rasters

- A raster id is a 32-bit number in 1 to 2^31 − 1. The engine never uses an id two times in a
  session. `serial` is the `Laid.serial` of the layout that made the raster. It is for records
  only.
- `width` and `height` are at least 1 and at most `layerLimits.textureDimension`.
- The texture format is `rgba8unorm` with premultiplied alpha (open decision 1). There is no
  sRGB conversion: the values are in the colour space that today's shader writes to the target.
- `dataSection` and `tilesSection` are section indexes. They use the encoding of today's scene
  sections: `dataSection` holds 32-bit floats and `tilesSection` holds 32-bit unsigned words.
  They describe a scene of `width` by `height` in the texture's pixel coordinates, with the
  origin at the top-left corner of the texture.
- The host makes a raster with these settings:
  - The render plan mode `svg-layer` (`RenderPlan.lean`). The engine op `web_render_plan` gives
    the pipeline, as it does for `svg-offscreen` today.
  - The WGSL `rasterGroupedWgsl` when the raster's `grouped` is `true`, else `rasterWgsl`.
  - The texture as the colour target.
  - Load op clear to `(0,0,0,0)`.
  - No blending.
- A raster that is not in `release` stays valid in all later frames, fallback frames included.
- The host can delete a texture between two frames, for example after a memory warning. The
  host then does not put that id in the next `compositeHave`, and the engine sends the raster
  again.
- If the host cannot make a raster (texture creation fails), the host does these steps:
  1. It does not present this frame and keeps the image shown.
  2. It adds one to `compositeErrors`.
  3. It sends `compositeLayers: 0` for the rest of the session. The engine then gives today's
     packet.

### 9.5 Raster shader

`rasterWgsl` is today's scene shader with two changes:

- A sample starts from transparent `(0,0,0,0)`, not from white.
- The fragment output is premultiplied.

`rasterGroupedWgsl` is the grouped scene shader (the form that today's packet sends when the
scene has static group opacity) with a group stack of 8 and the same two changes. A raster has
`grouped: true` when its slice has static group opacity inside the layer. A raster whose
groups nest deeper than 8 is a fallback (`raster-nesting`, 9.7).

Both have the same bindings and entry points as today's `wgsl`. Thus the host binds a raster
scene in the same way that it binds a frame scene today.

### 9.6 Composite ops

The composite section holds `compositeOps` records in paint order (the host draws op 0
first). Each record is 16 words (64 bytes):

| Word | Type | Meaning |
|---|---|---|
| 0 | u32 | Kind. `1`: textured quad. Other values are reserved (stage 2: isolation groups). If the host reads an unknown kind, it refuses the frame, with the same steps as for a failed raster. |
| 1 | u32 | Raster id. The id is in `compositeHave` of the request or in `rasters` of this reply. |
| 2 to 7 | f32 | The affine `a b c d e f` from texture pixel `(u, v)` to target pixel `(x, y)`: `x = a·u + c·v + e`, `y = b·u + d·v + f`. This is the order of `Math.Affine2` and of SVG `matrix(a,b,c,d,e,f)`. `(0,0)` is the top-left corner of the texture and `(width, height)` is its bottom-right corner. |
| 8 | f32 | Opacity, in (0, 1]. The engine does not send an op of opacity 0. |
| 9 | u32 | Clip kind. `0`: no clip. `1`: scissor rectangle in words 10 to 13. |
| 10 to 13 | u32 | Scissor `x0 y0 x1 y1` in target pixels. `x1` and `y1` are exclusive. `x0 ≤ x1 ≤ width` and `y0 ≤ y1 ≤ height`. All four are zero when word 9 is 0. |
| 14 | u32 | The slice number of the layer. It is for records and traces only. |
| 15 | u32 | Reserved, 0. |

The host draws one composite pass into the target:

- Render plan mode `composite-window`, with load op clear to `clear`.
- For each op, in order: one draw of 6 vertices with the op's texture, the op's 64 bytes as a
  uniform, and the scissor of words 9 to 13. When word 9 is 0, the scissor is the whole target.
- Blend state: colour and alpha source factor `One`, destination factor `OneMinusSrcAlpha`
  (premultiplied "over").
- Sampler: linear filter, clamp to edge.

The engine keeps at least one transparent pixel on each edge of a raster's content. Thus clamp
to edge adds no colour.

The engine sends this composite shader as `compositeWgsl` (version 1):

```wgsl
struct Op { w : array<vec4<u32>, 4> };
struct Size { v : vec4<f32> };  // target width, target height, texture width, texture height
@group(0) @binding(0) var layerTexture : texture_2d<f32>;
@group(0) @binding(1) var layerSampler : sampler;
@group(0) @binding(2) var<uniform> op : Op;
@group(0) @binding(3) var<uniform> size : Size;
struct Out { @builtin(position) position : vec4<f32>, @location(0) uv : vec2<f32> };
@vertex fn vs_composite(@builtin(vertex_index) i : u32) -> Out {
  var corners = array<vec2<f32>, 6>(vec2(0.0, 0.0), vec2(1.0, 0.0), vec2(0.0, 1.0),
                                    vec2(0.0, 1.0), vec2(1.0, 0.0), vec2(1.0, 1.0));
  let corner = corners[i];
  let u = corner.x * size.v.z;
  let v = corner.y * size.v.w;
  let a = bitcast<f32>(op.w[0].z); let b = bitcast<f32>(op.w[0].w);
  let c = bitcast<f32>(op.w[1].x); let d = bitcast<f32>(op.w[1].y);
  let e = bitcast<f32>(op.w[1].z); let f = bitcast<f32>(op.w[1].w);
  let x = a * u + c * v + e;
  let y = b * u + d * v + f;
  var out : Out;
  out.position = vec4<f32>(2.0 * x / size.v.x - 1.0, 1.0 - 2.0 * y / size.v.y, 0.0, 1.0);
  out.uv = corner;
  return out;
}
@fragment fn fs_composite(input : Out) -> @location(0) vec4<f32> {
  return textureSample(layerTexture, layerSampler, input.uv) * bitcast<f32>(op.w[2].x);
}
```

Binding 2 holds the op's 16 words in the order of the section. One possible method is one
uniform buffer with a dynamic offset and a stride of 256 bytes. Binding 3 holds `(width,
height, rasterWidth, rasterHeight)` as four 32-bit floats.

### 9.7 Fallback

The engine gives the whole frame in today's packet, never a mix of the two, when one of the
conditions below is true. The reply then has no `compositeAbi` and has
`compositeFallback: [reason, …]`. The host draws the frame as today and keeps its textures.

| Reason | When |
|---|---|
| `isolation` | A layer with child layers has an opacity in (0, 1), or a static opacity scope is around a child layer (section 3.2; stage 2). |
| `clip-not-axis-aligned` | A clip that crosses a layer boundary is not an axis-aligned rectangle in target pixels. |
| `non-slot-value-changed` | Not sent from commit f613b6942 (section 8.2): a new layout is drawn as a composite frame, and its rasters are found again by their sub-scene bytes. Before: an animated value that is not a slot changed the layout. |
| `opacity-layer` | Not sent from the commit after 4d08acdd0 on `wip/layers-stage0`: an opacity slot is word 8 of the op (section 10). A layer with child layers and an opacity in (0, 1) gives `isolation`. |
| `scale-step` | Reserved; the engine of stage 1 does not send it. A layer whose scale leaves the valid range of its raster (`Layers.valid`) gets a new raster at the new step in the same composite frame, and the old id goes in `release`. Look-ahead and hysteresis are stage 3. |
| `raster-above-cap` | No candidate of section 8.1 rule 2 is at or below 16 MiB and `textureDimension` for some raster, or the rasters of the frame are above 256 MB (`pageCap`, section 8.1). |
| `raster-nesting` | The static group opacity in a slice nests deeper than 8. |
| `raster-refused` | A raster of this layout serial for a layer of the frame is in `compositeRefused` of a request (section 8.5). It ends at the next layout serial. |
| `marks` | Find marks, a selection, a splash or a link frame is present. |
| `no-layers` | The page has no layer. |

### 9.8 What the host reports

In the next request, the host sends `compositeHave` (9.1). In its frame record (the
`bubblepopFrames` record on the phone, the frame trace on the desktop), it reports these fields
for each second or run:

| Field | Meaning |
|---|---|
| `compositeFrames` | The frames drawn from a composite reply. |
| `compositeSameFrames` | The composite replies with `compositeSame: true` (no submit). |
| `fallbackFrames` | The replies with `compositeFallback`. `fallbackReasons` gives a count for each reason. |
| `rastersMade` | The rasters made. |
| `rasterPx` | The sum of the pixels (width × height) of the rasters made. |
| `textureBytes` | The bytes of the textures held (width × height × 4), at the end of the second and at its peak. |
| `compositeOps` | The ops in each composite frame: the mean and the maximum. |
| `gpuRasterMs` | The GPU time of the raster passes, from the pass timer. |
| `gpuCompositeMs` | The GPU time of the composite pass, from the pass timer. |
| `compositeErrors` | The rasters that the host could not make (9.4). |

The phone launch option `-BubblePopLayers 1` sends `compositeLayers: 1`.

### 9.9 Render plans of the two new modes

The host asks `web_render_plan` (`NativeRenderPlan.request`, `RenderPlan.lean`) with the same
arguments as today: mode, format, width, height, floatCount, maxUniformBytes, maxDimension,
maxStorageBytes, maxBufferBytes. Stage 1 adds the two modes below. Until the engine of stage 1
is on the host, `web_render_plan` refuses them. A refused plan follows 9.4: the host counts
`compositeErrors` and sends `compositeLayers: 0`.

The host's first reading was: the plan of `svg-window`, plus checks of the mode, of the format
`rgba8unorm`, of the layer clear `(0,0,0,0)`, and of 6 vertices for the composite. The plans
below differ from that reading at these points:

- `svg-layer`: the texture usage has `texture-binding`. The plan has no readback. The commands
  end at `endPass`, with no `submit` and no `present`: all raster passes and the composite pass
  of one frame go in one command encoder, with one submit after the composite pass.
- `composite-window`: the layout is `explicit`. The entry points are `vs_composite` and
  `fs_composite`. The plan has a blend state, a sampler and 4 bindings. The pass clear is the
  head's `clear` (white today). `setScissor`, `setBindGroup` and `draw` repeat once for each op
  (`perOp`). The uniform buffer is 2 slots of 256 bytes for each op.

`svg-layer`, for a raster of `width` by `height` with `floatCount` storage floats (the
arguments as for `svg-offscreen`; the format argument is ignored, and the format is always
`rgba8unorm`):

```json
{"abi":"lean-render-plan-v1","mode":"svg-layer","width":W,"height":H,"format":"rgba8unorm",
 "uniform":{"floatCount":F,"rowCount":F/4,"bytes":4F,"offset":0,
            "bindingType":"read-only-storage","usage":["storage","copy-dst"]},
 "pipeline":{"layout":"auto","vertexEntry":"vertex","fragmentEntry":"fragment",
             "topology":"triangle-list"},
 "bindGroup":{"index":0,"layoutIndex":0,"binding":0},
 "pass":{"clear":[0,0,0,0],"load":"clear","store":"store"},
 "draw":{"vertexCount":3,"instanceCount":1,"firstVertex":0,"firstInstance":0},
 "texture":{"usage":["render-attachment","texture-binding"],"depth":1},
 "commands":["beginPass","setPipeline","setBindGroup","draw","endPass"]}
```

Checks, as for `svg-offscreen`: 0 < W ≤ maxDimension, 0 < H ≤ maxDimension, 0 < F,
F a multiple of 4, 4F ≤ maxStorageBytes, 4F ≤ maxBufferBytes, F ≤ `maxSceneFloats`. The tile
words are binding 1 of the same bind group, as today.

`composite-window`, for a frame of `opCount` ops (the host passes `floatCount = 128 × opCount`,
which is 2 slots of 256 bytes for each op), on the surface format of the window:

```json
{"abi":"lean-render-plan-v1","mode":"composite-window","width":W,"height":H,"format":"bgra8unorm",
 "uniform":{"floatCount":F,"rowCount":F/4,"bytes":4F,"offset":0,"bindingType":"uniform",
            "usage":["uniform","copy-dst"],"slotBytes":256,"dynamicOffset":true},
 "pipeline":{"layout":"explicit","vertexEntry":"vs_composite","fragmentEntry":"fs_composite",
             "topology":"triangle-list",
             "blend":{"color":{"src":"one","dst":"one-minus-src-alpha","operation":"add"},
                      "alpha":{"src":"one","dst":"one-minus-src-alpha","operation":"add"}}},
 "bindGroup":{"index":0,"layoutIndex":0,"binding":0,
              "entries":[{"binding":0,"type":"texture","sampleType":"float","viewDimension":"2d"},
                         {"binding":1,"type":"sampler","filter":"linear","address":"clamp-to-edge"},
                         {"binding":2,"type":"uniform","dynamicOffset":true,"size":64},
                         {"binding":3,"type":"uniform","dynamicOffset":true,"size":16}]},
 "pass":{"clear":[1,1,1,1],"load":"clear","store":"store"},
 "draw":{"vertexCount":6,"instanceCount":1,"firstVertex":0,"firstInstance":0},
 "surface":{"alphaMode":"opaque","usage":["render-attachment"]},
 "perOp":["setScissor","setBindGroup","draw"],
 "commands":["beginPass","setPipeline","perOp","endPass","submit","present"]}
```

Here `format` is the format argument (`bgra8unorm` or `rgba8unorm`), as for `svg-window`.
Slot `2i` holds op `i`'s 64 bytes, as they are in the composite section. Slot `2i + 1` holds its
`(width, height, rasterWidth, rasterHeight)` as four 32-bit floats. For op `i`, binding 2 has
the dynamic offset `512 i`, and binding 3 has the dynamic offset `512 i + 256`. Checks:
0 < W ≤ maxDimension, 0 < H ≤ maxDimension, 0 < F, F a multiple of 128, 64 ≤ maxUniformBytes,
4F ≤ maxBufferBytes. A frame with 0 ops still needs the clear: the host then passes
`floatCount = 128` and draws no op.

The bind group layout is explicit because the auto layout has no dynamic offsets (the host's
choice). The bindings and the WGSL of 9.6 do not change.

### 9.10 Return code of a frame on the phone

`bpk_view_render` returns `2` for a reply with `compositeSame: true`: the frame is the same and
the host made no submit. `BubblePopView` counts it as `compositeSameFrames`, not as a frame
shown. The codes `1`, `0` and `-1` do not change.

### 9.11 Pixel rasters: page canvases (2026-12-08, issue 1502)

Tracking: https://github.com/danbri/factoidal-core/issues/1502 (canvas page frame cost in hosts with
no layers). Before this section a page with a Canvas 2D canvas never got a composite frame: the
engine put the whole canvas bitmap into the scene of every plain frame as an image (Particle Rex at
402 x 874, scale 3: 5.7 MB and 117 to 128 ms of render for each frame on Linux).

- Request: `compositeCanvas: true` with `compositeLayers: 1` says that the host takes pixel
  rasters. `native-core` `LayerRequest::augment` sends it; every host that uses `native-renderer`
  takes them. The version stays `lean-composite-v1`: the engine sends none of the fields below to a
  host that does not ask for them.
- A raster with `bytesSection` (in place of `dataSection` and `tilesSection`) is a pixel raster: the
  section holds the premultiplied RGBA8 bytes of the whole texture, `width * height * 4`, row by row.
  The host copies them into a texture of exactly that size (no raster pass, no larger pooled
  texture).
- `pixelUpdates`: `[{"id","x","y","width","height","bytesSection"}]`: new pixels for a rectangle of
  a held pixel raster, copied before the composite pass. `compositeSame` is never true with an
  update. A frame that the host does not submit (no drawable, refused) drops the textures of its
  updates, so the next request does not name them and the engine sends their whole pixels again.
- The engine (`WebDocument.canvasSegments`, `canvasFixedItem`, `canvasRunItems`,
  `canvasScrollItems`; `WebLayers.Fixed.pixels`): the page scene is cut at its canvases in paint
  order (the order of `withCanvasNodes`); each run of nodes is a scene raster (scroll tiles in the
  browser, one target-sized raster with no chrome), each canvas a pixel raster between them, with
  the op that scales the canvas bitmap to its layout box. The damage is the canvas's rectangle
  drawn since the last composite frame (`Canvas.damage`; `PageCanvas.Store.sent` after each
  composite frame). A page with CSS animations or marks keeps the plain frame.
- Check: `python3 tools/ios/test_offline_page_draws.py --lib LIB` (Particle Rex at scale 1: one
  pixel raster, then updates only; the picture composed on the CPU against the plain frame).

### 9.12 Canvas ops drawn by the host's GPU (2026-12-08, issue 1502)

Tracking: https://github.com/danbri/factoidal-core/issues/1502. With 9.11 the canvas pixels went to
the host as a texture, but each script turn still rastered every Canvas 2D draw on the CPU in Lean
(Particle Rex at 402 x 874, scale 3, canvas 804 x 1748: a turn of 53 ms median on Linux, of which
script work is 1.7 ms). With this section the engine keeps the draws and the host's GPU draws them.

- Request: `gpuCanvas: true` with `compositeCanvas: true`; `canvasShaders` (the canvas shader
  version the host holds, 0 for none) and `canvasImages` (the ids of the canvas images it holds).
  `native-core` `LayerRequest::augment` sends all three. A host that does not send `gpuCanvas` gets
  9.11 unchanged.
- Engine, Lean (`L4Factoidal.PageCanvas.Record`, `.Gpu`; `PageCanvas.Store.withGpu`, called by
  `WebDocument.gpuCanvasesOn` at the first such request): each element canvas of the page from
  then on has `Canvas.gpu`. A draw is kept as a `GOp` (device-space edges or an axis-aligned
  rectangle, the paint, alpha, operator and clip paths) and not rastered. The CPU raster stays the
  reference: `Canvas.realize` (`Record.materialize`) draws the kept ops with the functions and inputs
  of the CPU path, so its bytes are those of the CPU path (`#guard`s in `PageCanvas/Tests.lean`,
  and equal frame hashes from `tools/ios/bench-canvas-turn.py` with and without `--gpu-canvas`).
- What stays on the CPU: a draw with a shadow, a clip that is not an axis-aligned rectangle, an
  operator other than source-over, lighter, destination-out, source-atop, destination-over and xor,
  a conic gradient, `putImageData`. Such a draw first draws the kept ops into the bitmap, draws on
  the CPU, and the log is the bitmap again (`.base`), which the host takes in full. A canvas whose
  pixels are read (`getImageData`, `toDataURL`, `createPattern` or `drawImage` of it,
  `ImageBitmap`) is drawn by the CPU from then on (`Canvas.toCpu`). A plain frame draws the kept
  ops on the CPU for that frame only (`Store.realized`).
- The log: its first op is `.base` (the bitmap), `.clear`, or an op that covers the canvas with
  opaque paint (`GOp.covers`); such an op starts the log again, so a page that fills its canvas in
  each frame keeps one frame of ops. Past `maxLog` (8,192) ops the log is drawn into the bitmap.
  `Canvas.logSent` counts the ops the host has (`Store.sent` after a composite frame).
- Frame (`WebLayers.Fixed.canvas`, `fixedFrameOf`; `Gpu.plan`): for a canvas texture the host
  holds, the ops after `logSent`; for a new texture, from the first op: `.base` gives the bytes
  (`bytesSection`, or a `pixelUpdates` rectangle of the whole texture when it is held), `.clear` or
  a cover gives `clearPixels: true` on the new raster. Then `canvasDraws`:
  `[{"id","clear","ops","opsSection","edgesSection","tablesSection"}]`, `canvasImages`:
  `[{"id","width","height","bytesSection"}]` (only images not in `canvasImages` of the request),
  `canvasShaderVersion`, and `canvasWgsl` when the host does not hold that version.
- Op words (48 `u32`/`f32` each), edges (5 `f32`), gradient tables (1,024 premultiplied RGBA `f32`
  entries): the header of `PageCanvas/Gpu.lean`. The WGSL is `Gpu.wgsl`: coverage as `scanRow`
  (16 sample rows a pixel, the exact covered length of each row), a rectangle as `rectCoverage`,
  times the clip rectangle's coverage and alpha, the paint at the pixel centre (`Ready.atF`:
  colour, linear and radial gradient tables, images with the clamp, repeat and smoothing rules of
  `samplePattern`). The blend of word 1 is a fixed blend state with the source premultiplied and
  scaled.
- Host (`native-renderer` `canvas_gpu.rs`, `Compositor::encode_rasters`): after the pixel updates,
  one render pass for each canvas draw into the held texture (load, or clear), one draw of 6
  vertices for each op with the pipeline of its blend and the bind group of its image. It keeps at
  most 256 images (least recently used go; the next request does not name them). A frame that the
  host refuses drops the textures of its pixel updates and canvas draws (`frame_touched`).
- Checks: `PageCanvas/Tests.lean` (kept ops drawn on the CPU equal the CPU path, byte for byte);
  `FOAFNAUT_LAYERS_GPU_CANVAS=1` of `gpu::layers_run` (the GPU picture against the CPU picture of a
  plain session, lavapipe); `bench-canvas-turn.py --gpu-canvas` (turn time; frame hashes equal to a
  run without it).
- Result, 2026-12-08, Linux x86-64 container only (not yet on a phone): Particle Rex turn (402 x 874
  at scale 3, 60 turns after 10, load 4.1 to 4.4) median 5.6 ms, p95 8.2 ms with `--gpu-canvas`,
  against 53.3 ms and 94.1 ms with the CPU raster (same library, no `--gpu-canvas`). Picture on lavapipe
  (`layers_run`, `FOAFNAUT_LAYERS_GPU_CANVAS=1`, scale 3): the fixture
  `tools/ios/fixtures/canvas-gpu-ops.html` at 1.5 s and 3 s: 4 pixels over 16 levels (share
  0.0001%), largest difference 18, longest row 1 px; 121 composite frames, 0 fallback frames, 5,757
  canvas ops drawn, one upload of the canvas (1.25 MB) and no other pixel update. Particle Rex: 241
  composite frames, 0 fallback; share over 16 levels 0.06%, longest row 39 px, all in its ground
  specks, which `Math.random` places differently in the two sessions (so this page is not a picture
  check of the GPU path).

## 10. Stage 2: what the reply needs for an animated opacity of a layer

Stage 1 gives the fallback `opacity-layer` when an animated opacity value is below 1, and
`non-slot-value-changed` when an animated opacity that is not a slot changes the layout serial.
On the ident page at scale 3 the dump of commit 80eef816f shows 20 animated opacity values that
are not slots; no node with one of them is a layer (`layerName` is null in `notSlots`). The
opacity slot of the compositor agent (after A5) must use the contract of section 9, not a second
one. The rules below are what the engine and the host need for it.

1. **Value source.** An opacity slot arrives in the same `values` table as a transform slot, keyed
   by the node name, with `(transform?, opacity?)`. A change of a slot value does not change the
   layout serial. If it changes the serial, the engine gives `non-slot-value-changed` and no
   composite frame is possible.
2. **Layer boundary.** A node with an opacity slot is a layer. `WebLayerCount.isLayer` and
   `Layers.split` treat it as a layer boundary, as they do for a node with a transform slot. Its
   raster is made at opacity 1.
3. **Leaf layer (no child layers).** No new wire field. The opacity goes in word 8 of the op
   (section 9.6): the product of the slot opacity and the static opacities of its ancestors. A
   raster stays valid when only the opacity changes (`Layers.valid` does not read the opacity).
   A change of word 8 makes `compositeSame` false; it makes no new raster.
4. **Opacity 0.** The engine sends no op for the layer, but it keeps the raster in `held` and does
   not put its id in `release`. A fade-in then needs no new raster. The host does not change.
   Replaced on 2026-12-04 by section 13.8: the raster is released, and made again when the layer
   has an op again.
5. **Layer with child layers and an opacity in (0, 1).** Group opacity is not the same as the
   opacity on each child, where children overlap. This needs an isolation group: draw the
   children into an intermediate texture, then draw that texture with the opacity. Op kind 2
   (reserved in 9.6) is for it: proposed `2` = begin group (words 10 to 13: the group's target
   rectangle), `3` = end group (word 8: opacity). Until the host has kinds 2 and 3, the engine
   gives `isolation` for such a frame.
6. **Fallback table.** Rules 1 to 3 are in the opacity slot of the compositor agent
   (`wip/opacity-slot`: `WebPaint.fadeTag`, `Slots.alphas`; the layout draws the element at
   opacity 1). Rule 4 was in `WebLayers.frameOf` (`hiddenOf`: a held raster of this serial whose
   layer or an ancestor has opacity 0 stays held); removed on 2026-12-04 (section 13.8). `opacity-layer` is no longer sent; rule 5
   cases give `isolation` (`plan.isolations`).
7. **Check.** The CPU compare of section 9 (`replay-frame-loop.py --composite-check-at`) runs on
   a page whose fade has an opacity slot, at times inside the fade.
8. **Open: static opacity scopes on HTML pages.** Finding of the compositor agent (2026-12-03):
   on an HTML page the placed opacity scope paths have the inline `svg` root's node id as prefix
   (`WebRender.placeSVG`, `WebRenderSVG.scopeOpacity`: `root :: scope.path`), but `LayerId.path`
   is the source path with no prefix. `Layers.noteScopes` (`s.path == l.id.path`, `isPrefixOf`)
   then never matches, and every static scope stays inside each raster's sub-scene. The picture
   is the same where the scope holds one layer; where a static `g` opacity is around a layer and
   other content, the result differs from group opacity. Fix with the opacity slot's
   `svgRootOf` (branch `wip/opacity-slot`).

## 11. Build 9 engine result and generality (measured 2026-12-03, Linux)

Engine of commit a1a046410 (in the build 9 candidate 7f0cbd270, merged to `main` as cd75490e8).
Owner, 2026-12-03, verbatim: "I hope all this work generalises to other web content on same
engine/browser". Times are at load 4 to 7 on a 4-vCPU VM; counts of layouts, render calls and
rasters do not depend on the load.

### 11.1 Ident page: rasters across a new layout (section 8.2)

Command: `python3 tools/ios/replay-frame-loop.py --lib LIB --html
tools/ios/pages/foafnaut-ident-sound-noconv.html --points 402x778 --scale S --step 16 --frames 2600
--host-rule phone --compositor yes --composite`, summary by part with a local script.

| Part (s) | 0-5 | 5-20 | 20-25 | 25-40 |
|---|---|---|---|---|
| Fallback frames, scale 3 (b504e2869 before) | 0 (120) | 0 (94) | 0 (5) | 0 (3) |
| Rasters made, scale 3 (before) | 166 (112) | 592 (1,254) | 21 (220) | 62 (182) |
| Rasters made, scale 2 (before) | 86 (72) | 420 (1,098) | 14 (213) | 42 (162) |
| Texture peak MB, scale 3 | 114 | 221 | 97 | 97 |
| Texture peak MB, scale 2 | 98 | 194 | 84 | 84 |

`tools/ios/test_layers_content_key.py`: 9 pass, 0 fail (out of 9); on lib 80eef816f, 4 pass, 5 fail.
`tools/frame-budget.py gate`: 35 checks, 12 pass, 0 fail, 14 expected failures, 9 not run.

### 11.2 Slow composite frames: all are layouts

Command as in 11.1 with `--frame-work --stats` (`--stats`, added in ca40554e5, writes
`layoutWhy`, `WebDocument.renderWhy`, of each render call).

| Part (s) | 0-5 | 5-20 | 20-25 | 25-40 |
|---|---|---|---|---|
| Render calls (composite, no fallback) | 313 | 937 | 313 | 937 |
| Calls that lay out (scale 3 and 2, the same) | 121 | 88 | 5 | 3 |
| `layoutWhy` `nonSlotValue:opacity` | 120 | 82 | 0 | 0 |
| `layoutWhy` `valueStart:transform` | 0 | 6 | 5 | 3 |
| `layoutWhy` `firstFrame` | 1 | 0 | 0 | 0 |
| Scale 3: frames above 16.7 / 33 / 100 ms | 135 / 121 / 121 | 113 / 88 / 88 | 6 / 5 / 5 | 3 / 3 / 3 |
| Scale 2: frames above 16.7 / 33 / 100 ms | 123 / 121 / 121 | 96 / 91 / 89 | 9 / 5 / 5 | 5 / 3 / 3 |

Every frame above 100 ms is a frame that lays out (scale 2, 5-20 s: 3 frames of 33 to 100 ms keep
the layout). Median render ms at scale 3 (frame-work run): a layout with no raster made 275 to
519; a layout with rasters made 353 to 395; a kept layout with rasters made 3.6 to 4.6; a kept
layout with no raster made 3.3 to 4.3. So raster work is a small part; the layout is the cost.
The reply has no field that splits the layout time from the compare of sub-scene bytes
(section 8.2): that split is not measured.

The 202 layouts of `nonSlotValue:opacity` come from animated `opacity` values, which are not paint
slots today. Branch `wip/opacity-slot` (compositor agent) makes `opacity` a paint value: the
replay data expect it to remove 202 of the 217 layout frames, all of them in 0 to 20 s. The 14
layouts of `valueStart:transform` (an animated transform that starts) and the first frame stay.

### 11.3 Audit: rules fitted to one page (item a)

Method: every number and every rule in `labs/demos/foafnaut/WebLayers.lean`, in the layer fields of
`WebDocument.compositeLayersFrame` and in `formal/lean4/L4Factoidal/Rendering/Layers.lean` was read,
and its source was looked up in this record. No page name, element id or class appears in the code.
Commit ecc2d2c3c on `wip/layers-next`.

| Place | Rule | Class |
|---|---|---|
| `Layers.scaleValid` | raster scale valid for σ in [s/2, s·√2] | general (section 3.3) |
| `Layers.scaleStep`, `stepScale` | steps of 2^k × device scale | general |
| `WebLayers` candidate list, `0.7072` | 1/√2 rounded up, the lowest scale `scaleValid` takes | general |
| `WebLayers.groupedDepth` 8 | group stack of the grouped raster shader | general (shader limit) |
| `WebLayers.layerCap` 16 MiB | one raster | general, fitted on one page: ident (section 8.1). Comment added. |
| `WebLayers.pageCap` 256 MiB | all rasters of a frame | general, fitted on one page: ident at scale 3. Comment added. |
| `WebLayers.marginPx` 256, `gridPx` 64 | region of a moving layer | general, fitted on one page: ident simulation (section 8.3). Comment added. |
| `WebLayers.policy` 128 MiB reserve, 512 MiB reduced | default policy (section 8.6) | general, not measured on any page |
| `WebLayers.leafBounds` pad | 2 stroke widths for every stroke | defect: right only for `stroke-miterlimit` 4. A miter reaches `miterLimit/2` stroke widths. Fixed: `max 2 (miterLimit/2)`. |
| `Input.maxDim`, `compositeLayersFrame` default | 16384 when the host does not send `layerLimits.textureDimension` | defect: 16384 is the iPhone's Metal value; WebGPU guarantees 8192. Fixed: `defaultTextureDimension` 8192. |
| `WebLayerCount.Input.maxDim` 16384 | the count op (diagnostic) | general; the request value replaces it (`WebDocument` passes the same default) |

The fixed defects change no frame of the ident page: its strokes have the initial miter limit, and
the replay host and both device hosts send `textureDimension`.

### 11.4 Pages with no layer (item b)

The host agent ran the picture gate of section 4 on six pages (record of that run:
https://github.com/danbri/factoidal-core/issues/1337#issuecomment-7394044198). On five pages every
frame is the fallback `no-layers`. The cause in the engine, for each page:

| Page | Why no element is a layer | Correct? |
|---|---|---|
| `web-render/fixtures/status.html` (static text) | no animation element and no animated slot: `WebPaint.prepare` returns the empty plan (`animated.isEmpty && slots.isEmpty`) | yes |
| `pages/solving-showcase.html` (long page) | same: no animation; its one `svg` is static | yes |
| `pages/showcase-tables-svg.html` (SVG) | same: two static `svg` elements | yes |
| `pages/particle-rex.html` | the game draws with script on a canvas each frame; no CSS or SMIL animation. (The first run stopped on the engine error "stylesheet resource missing or duplicated for node 12": the Google Fonts `link` with no subresource from the harness, `validateResources`.) | yes |
| `css-transitions.html` (host agent's page: `transform` and `opacity` transitions on three `div`) | the transitions give `transform` slots (`WebPaint.animatedSlots`), but `WebPaint.paintable` (WebPaint.lean, line 126) is false for every element outside the SVG namespace, so the slot goes to `Plan.unpaintable` and the frame lays out (https://github.com/danbri/factoidal-core/issues/1391, item 1). `background-color` is not a slot at all. | no: a gap |

So the layer rule takes CSS and SMIL animations of `transform` and `opacity` on SVG shapes and
groups only. An HTML element becomes a layer when the paint stage gives it a paint slot. What the
layer rule needs from that fix (sent to the compositor agent through the coordinator):

1. Plan target: each HTML element with a `transform` or `opacity` paint slot is a `WebPaint.Plan`
   target with `group := some (WebPaint.reservedId node)`.
2. Scene node: the HTML paint emits one `.group (some (reservedId node)) base children` node that
   holds all primitives of the element and of its descendants, adjacent in paint order (the
   stacking context that a transform or an opacity below 1 makes). `WebLayerCount.isLayer` finds
   it through `Index.groups`.
3. Value form: `base` and each frame value are a full 2D affine `Transform` in scene units, with
   `transform-origin` applied (translate(o) · M · translate(−o), o in the border box).
4. Values come by DOM node as `Std.TreeMap Nat (Transform × Option Float)` (as `WebPaint.state`
   gives for SVG), opacity clamped to [0, 1]. A change of only these values keeps `Laid.serial`
   and makes no layout.
5. An `overflow` clip of an ancestor is a `.clipped` node outside the group, axis-aligned in scene
   units (else `clip-not-axis-aligned`). Rule 5 of section 10 (`isolation`) stays.

### 11.5 Scroll with the same rasters and ops (design, no code)

Scroll is the most common motion of ordinary pages; the iOS host has no scroll path
(`docs/designissues/2026-12-03-foafnaut-ios-browser-foundation.md`, stage 3).

What exists:

- `layers:true` (Deno desktop host and the Hub): `pageArtifact`, a band of the page around the
  scroll position, and `chromeArtifact`; the host scrolls inside the band with no engine call and
  asks for the next band ahead (`docs/designissues/2026-11-25-foafnaut-display-list.md` section 1).
  The band answer is kept (`keptPageRef`) and patched by the retained compile
  (`WebPaint.retainedAnswer`). The Rust desktop host and the iOS host do not send `layers:true`.
- https://github.com/danbri/factoidal-core/issues/1124 (retained display list): stages A and B kept
  the scene bytes and binary sections; stage C, a display list with a dirty set where a scroll-band
  change patches ranges, is open. Measured cost of a new band on `index.html`: 598 M instructions.
- https://github.com/danbri/factoidal-core/issues/398 (scene state on the GPU), item 2: "a scroll
  ... moves an existing texture rather than redrawing it". That item is this design.

Design:

1. The page content that does not move with an animation is the root layer (layer 0). A page with
   a scroll range gets its root rasters by band: horizontal bands of fixed height in CSS pixels
   (for example one viewport height, snapped to the 64 px grid of section 8.1), each a raster of
   the root layer with its own `region`. A band is a raster of section 9.4 with `exact` true; no new
   raster kind.
2. The scroll offset is the translation of the root op's matrix: op `e`, `f` of section 9.6 get
   −scrollX, −scrollY times the scale. A scroll inside the held bands is a frame with new op
   matrices and no new raster: the `compositeSame` rule of section 9.3 does not apply (the ops
   change), but no layout and no raster work run.
3. The engine sends the bands that the viewport needs plus one band before and one after in the
   scroll direction (prefetch), and releases bands two bands away (`release`, section 9.3). The
   page cap and the default policy limit the count of bands held.
4. A `position: fixed` element is its own layer whose op matrix does not take the scroll
   translation. A `position: sticky` element is its own layer whose op translation is the
   sticky offset of CSS Positioned Layout Level 3 (sticky positioning), computed in Lean from the scroll offset. Both need
   the scene group of item 2 of section 11.4; they are the same interface as an animated HTML
   element, with a value that comes from the scroll offset and not from an animation.
5. Scroll input stays a decision in Lean (gesture to offset); the host sends the offset in the
   request, as `nativeScroll` does on the desktop.
6. Relation to issue 1124: the band rasters need the sub-scene bytes of a band (as `subScene`
   gives for a layer). The kept display list of stage C gives these bytes without a new scene when
   only the band changes; until stage C, a new band costs a scene of that band (as on the desktop
   today). Relation to issue 398: this is item 2 of 398 with the raster textures of stage 1 as the
   kept textures; items 1, 3 and 4 of 398 stay separate.

Order: after the HTML paint slots of section 11.4 (fixed and sticky need the same scene group), and
after the iOS host has a scroll input path. Tracking: https://github.com/danbri/factoidal-core/issues/1383.

### 11.6 A page with no layer costs the same with layers asked (item c)

Rule: a page with no layer must cost no more with `compositeLayers: 1` than without. Measured with
`tools/ios/perf/callgrind-render.sh` (10 kept render calls after 3 warm-up calls; recordings of
`replay-frame-loop.py --record` at scale 3, 402x778, with the composite fields added for the
second run). Millions of instructions per call:

| Page | layers off | layers on, a1a046410 | layers on, f563c9f2a |
|---|---|---|---|
| `web-render/fixtures/status.html` | 1.33 | 4.21 | 1.41 |
| `pages/solving-showcase.html` (long page) | 1.14 | 1.46 | 1.21 |

Cause of the 2.9 M: `WebDocument.withCompositeFallback` copied the whole answer head of the kept
plain frame on every frame to add `compositeFallback` (`String.Slice.toString`, `utf8_strlen`:
2.8 M per call on `status.html`). Fix f563c9f2a: the reasons are part of `PlainKey` and go into the
kept answer once. The rest (0.07 M) is the parse of the composite request fields and
`WebLayers.frameOf` up to the `no-layers` decision.

Render calls: the same with layers on and off. With the phone rule of the replay host, a page
that does not change gets 4 render calls in 120 ticks; wheel input makes no render call because the
iOS host has no scroll path (section 11.5). CPU time per call is not given: it depends on the load
(4 to 7), and the instruction counts above do not.

A gate keeps this: page `status-static` of `tools/frame-budget/pages.json` (`"layersAsked": true`)
gives `layersAskedPercent`, the repeated kept request with `compositeLayers: 1` as a percentage of
the same request without (`tools/frame-budget.py gate --instructions`). Budget 110%. Measured:
105.5% on the engine of 557f02256 (PASS), 309.6% on a1a046410 (FAIL). Commit 5fcaf7579, which also
lets `tools/ios/perf/callgrind-render.sh` take a relative output directory and exit 0 after a good
run (it exited 2).

### 11.7 Margin rule of section 8.3: tried and reverted

Rule tried (557f02256): the margin of a new raster of a moving layer is max(256, 4 × the motion of
the viewport window in the layer since the last composite frame), in target pixels. Replay as in
11.1, rasters made by part (0-5 / 5-20 / 20-25 / 25-40 s):

| | scale 3 | scale 2 |
|---|---|---|
| Before (a1a046410) | 166 / 592 / 21 / 62 | 86 / 420 / 14 / 42 |
| With the rule | 167 / 602 / 21 / 62 | 86 / 432 / 21 / 62 |
| Texture peak MB, before / with | 221 / 220 | 194 / 169 |

The rule makes more rasters, not fewer, so it is reverted (ca111098e). Reading of the counts (not
measured): with rasters kept across a new layout (section 8.2), most region misses of the 8.3
simulation are gone; a wider margin makes a moving layer's raster reach the layer cap sooner, and
the candidates of 8.1 then fall to a lower scale, which is out of the valid range sooner. The base
of 8.3 (region miss 213, scale 154 at 5-20 s) was a simulation of the rules before section 8.2;
the next proposal needs a new count by reason on the engine of a1a046410.

### 11.8 Defect: a raster origin with a fraction blurs every edge of a layer

Found by the host agent with the picture gate on the page that the phone app shows
(`tools/ios/pages/foafnaut-ident-sound-noconv.html`, build 9 library, scale 2). The composite op of
the frame at 1.5 s draws raster 48 (the slice with the two HTML chips, `#hint` and `#snd`) with
the affine [1, 0, 0, 1, 131.189, 0.625]: a translation with a fraction. The host samples the
raster with a linear filter, so 0.12 to 0.24 of the coverage of each edge pixel moves to its
neighbour (column 401, rows 1464 and 1465: plain (128,128,174) and (21,18,46), composed
(112,112,155) and (37,34,64)). The chips do not move; `#hint` has an opacity animation only.
Picture gate on that page: 3 of 3 samples fail (longest row 359 to 441 px, largest difference 91).
Two plain runs: 0 pixels differ.

Cost: the default of phone build 9 (layers on) blurs the chip text on the app's own page. The gate
found it only when it ran on that page; the first gate pages had no layer with a fractional
position and no transform motion.

Cause: the raster's region started at the slice's bounds minimum (or the margin window cut to the
bounds), in layer content units, with a fraction in target pixels. `textureToTarget` gives the op a
translation of σ·x0 + e − 1, which keeps that fraction. Also: `movesOf` is true for every paint
target, not only for a layer with an animated transform, because `WebPaint.state` gives a value
for each target; so the chips' layer took the moving-layer rules (scale step, margin, 64 px grid
in raster pixels), and the grid did not remove the fraction of `e`.

Rule: a raster made at the op's own scale has its origin on whole target pixels. Fix
(`labs/demos/foafnaut/WebLayers.lean`, branch `wip/layers-origin-snap`): `snapRegion` takes the
corners of the region in target pixels to `floor` (origin) and `ceil` (far corner) when the op is
a uniform scale and a translation, and back to content units; the raster size is the snapped size
(each side grows by less than 1 px at each end). `mk` applies it to each candidate whose scale is
the op's scale (σ), for a layer that moves and for one that does not. The sub-scene uses the same
region origin, so each edge of the content lands in the raster where the plain path draws it on
the screen. `#guard` cases in the module: origin and size at bounds (79.5945, 0.3125) at scale 2
with translation (0.6, 0.25); the region covers the bounds; the op translation is whole (158, −1);
the left edge reaches target 159.789 as on the plain path; no snap for rotation, skew or unequal
scales; a region on whole pixels does not grow.

Not checked without a built library: the picture gate on the two ident pages at scale 2 and 3, and
the raster count of the cut-paper replay (841 rasters in 2,600 frames at scale 3 and 2 with
`--host-rule phone --composite`). A snapped origin gives the same sub-scene bytes for the same
content position, so reuse across a layout (section 8.2) is expected to stay the same or improve
(estimate, not measured).

Stage B (a settle raster when a transform motion ends at a fraction) is in section 11.10. It was not in this change: stage A
is not yet checked on a built library. The layer rule does not drop the layer when its animation
ends: the paint targets of the plan stay layers, and a held raster of another layout serial is used
again when its sub-scene bytes are equal (section 8.2). A sub-scene of a paint layer is in its
content units, so the raster of the motion has the same bytes after the `valueEnd:transform`
layout, and it is used again with a fractional op. So stage B is needed. Proposal: in the search
for a held raster of another serial (`again`), a raster at the op's scale whose op would be a
translation with a fraction is not used again; a new raster is made (snapped by stage A) and
counted with reason `settle`. Inside one layout serial nothing changes, so a moving layer is not
made again on each frame. A layer whose value stays in the `animated` list at rest (no new
layout; for example `animation-fill-mode: forwards`, if the compositor keeps reporting it) is not
covered by that rule; it needs a per-layer rest test (the same op matrix in two frames). Check: a
replay with the built library that counts, after the end of each animation, the ops with a
fractional translation.

### 11.9 Defect: every paint target took the moving-layer rules

Cause: `movesOf` asked whether the layer had a value in the frame. `WebPaint.state` gives a value
for every paint target, so a layer with an opacity animation only, and a layer whose transform
animation had ended (frozen), took the moving-layer rules of section 8.1: a raster at a scale step,
with the 256 px margin and the 64 px grid, and no `exact` flag.

Fix (`wip/layers-origin-snap`, commit after 7eb8eb426): `WebPaint.transformMoving` gives the
targets whose transform can change after this frame: a script or compositor `transform` value
(`Slots.transforms`, `Slots.matrices`), a declarative `transform` animation in its active duration
or before its begin, and one that begins by an offset after now. An opacity value or animation,
a frozen or removed transform animation, and a begin on a click that has not come are not in the
list. `WebLayers.movesOf` takes the layer names of these targets (`movingNames`). The request path:
`WebDocument.answerWith` gives the list to `compositeLayersFrame`. `#guard` cases: `transformMoving`
(opacity only: none; active at 500 ms: the target; frozen at 2,000 ms: none; offset begin at
3,000 ms: the target; a script transform value: the target; a script opacity value: none) and
`movesOf` (an opacity-only layer does not move; a layer under a moving layer moves; nothing moves
after the end; the root never moves).

Not covered: a CSS animation through the compositor whose matrix stays in `Slots.matrices` after
its end (for example `animation-fill-mode: forwards`) still counts as moving.

Cost of the present rule at scale 3 (measured, `.claude-runs/margins2.py`, library `lib-f563.so`,
1,000 frames of 16 ms, `--host-rule every --composite`). A layer is "never moved" when its op
matrix is the same in all frames; "at rest" when its matrix changed in the run but not within
200 ms of the sample; "moving" otherwise. Bytes outside the viewport are the texture bytes of
each raster that the viewport does not cover (axis-aligned ops only): an upper bound of the margin
bytes, because a layer that is partly off the screen also counts.

| Page, time | never moved: layers, bytes, outside | at rest: layers, bytes, outside | moving: layers, outside |
|---|---|---|---|
| cut-paper, 1.5 s | 3, 33.9 MB, 0.10 MB | 6, 22.8 MB, 0.17 MB | 17, 2.57 MB |
| cut-paper, 15 s | 3, 33.9 MB, 0.10 MB | 20, 24.0 MB, 1.01 MB | 17, 0.04 MB |
| sound-noconv, 1.5 s | 3, 33.9 MB, 0.10 MB | 11, 32.5 MB, 0.06 MB | 17, 0.15 MB |
| sound-noconv, 15 s | 3, 33.9 MB, 0.10 MB | 11, 32.5 MB, 0.07 MB | 17, 0.00 MB |

So the margins of layers that do not move cost 0.16 to 1.1 MB of texture on these pages: the
margin is cut to the layer's bounds, and these layers are on the screen. The larger effect of the
defect is that such a layer kept a raster at a scale step with a region on the 64 px grid, so its
op could have a fraction (section 11.8) and a scale that is not the op's scale. With the fix, a
layer at rest is made at its own scale with its region snapped (`exact`), which section 11.8 and
stage B (section 11.10) need. The counts of rasters and the texture peak with the fix are not
measured: they need a built library.

### 11.10 Stage B: a `settle` raster when a layer comes to rest at a fraction

Rule: a layer at rest (`movesOf` false, section 11.9) draws from a raster whose op is the identity
scale with a whole-number translation. Fix (`WebLayers.settles`, `settleAfter`, `frameOf`): a held
raster that fits the op (same layout serial, or another serial with equal sub-scene bytes, section
8.2) is not used when all of these hold: the layer has been at rest for `settleAfter` = 30 frames in
a row (`State.rest`, by layer name); the op is a uniform scale and a translation; the raster's op
is not the identity scale with a whole translation (a fraction of more than 1e-6 target pixels, or
a texture scale that is not 1, which is the case of a raster made at a scale step in motion); and
the new raster at the op's scale fits the layer cap and the texture dimension. The engine then
makes a new raster at the op's scale with its origin snapped (section 11.8). Its op is the identity
scale and whole, so it is used in the next frames. A layer in motion is never refused, so motion
makes no extra raster. A layer that rests for fewer than 30 frames between two motions keeps its
raster (0.5 s at 60 Hz). A raster that the caps keep at a lower scale stays (no settle when the
raster at the op's scale does not fit).

"At rest" for a CSS animation: `WebDocument.compositorTransformMoving` gives the nodes whose CSS
`transform` animation moves at the frame (`Compositor.Part.moving`: active, or before its start
while it plays). Before this, every compositor matrix counted as moving (`Slots.matrices`), and
`compositedFrame` gives a matrix for each animation past its end with a fill, so a layer of a CSS
animation never came to rest (section 11.9, "Not covered"). An infinite animation, with its holds,
moves for all its life, so it gets no settle raster.

Estimate of the count (`.claude-runs/settlecount.py`, library b5efacbc6 with stage A only, scale 3,
2,000 frames of 16 ms, `--host-rule phone --composite`): a slice counts once when its op stays the
same for N frames and is a uniform scale that is not the identity scale with a whole translation.
That counts holds inside a running animation too, which the rule above does not refuse, so these
are upper bounds.

| Page | rasters today | N = 3 | N = 10 | N = 30 | N = 60 | bytes at N = 30 |
|---|---|---|---|---|---|---|
| cut-paper | 762 | 573 | 343 | 96 | 77 | 89.9 MB |
| sound-noconv | 790 | 431 | 309 | 64 | 45 | 98.6 MB |

The bytes are the sum over the 32 s (each settle raster replaces a held raster, which is
released), not a peak. 3 to 0 of the counted ops have a fraction only (texture scale 1); the rest
are rasters made at a scale step. With 3 frames the upper bound is 55% to 75% of the rasters, so the
count is 30 frames: upper bound 12.6% and 8.1%.

Picture gate at scale 3, sample 1.5 s, on the sound page (host agent, library b5efacbc6, stage A
only): one row of 40 px fails at target row 759, x 792 to 831. That is the lower end of
`path.drop` in `<g transform="translate(675.28,0)">` (line 155 of
`tools/ios/pages/foafnaut-ident-sound-noconv.html`; x 675.28 × 1.206 = 814 target px). Its
animation `fall` (translateY −640 to 2250 px, linear) has delay 1.15 s and duration 1.03 s, so at
1.5 s it is at 34% of its motion, about 54 target px for each 16 ms frame. Its raster is at the
scale step 1.5 and the op scale is 0.804 (σ = 1.206 / 1.5). So the layer moves at that sample; the
sample needs the `edges` rule, or a sample time when no drop falls (the last drop ends at
2.31 + 1.07 = 3.38 s). Stage B does not change a layer in motion.

Each raster of a reply now has a `reason` (`WebLayers.rasterReasons`, a closed list): `new` (no
raster of the layer is held), `host` (a held raster fits; the host does not have it), `region`,
`scale`, `layout` (another serial, other sub-scene bytes) and `settle`. A host that does not read
the field ignores it. `tools/ios/replay-frame-loop.py --composite` writes `rasterReasons` on each
composite line and `rastersByReason` in its summary.

`#guard` cases: one `g` in a 48 × 40 frame at device scale 1. Run A (translation): in motion at
(10.3, 5.7) one raster `new` with a unit op; in motion at (10.55, 5.2) no raster, op with a
fraction; 29 frames at rest, no raster; the 30th frame at rest one `settle` raster, unit op; then
none. Run B (uniform scale 0.804, as the rain at scale 3): in motion the raster is at scale step 1
and the op scale is 0.804, no raster after the first; the 30th frame at rest one `settle` raster,
op scale 1 and whole. Run C: 29 frames at rest between two motions, no raster after the first.
`WebPaint.transformMoving`: a compositor matrix with no moving CSS animation does not move.
`settles` is false in motion and for a unit op, true for a fraction and for a texture scale that is
not 1.

What a built library must show (not measured: no lab build here). On the 2,600-frame replay of
both ident pages (`--host-rule phone --composite`, scale 3 and 2): `rastersByReason` with `settle`
at most once for each layer and each end of a transform animation; the other counts and the
texture peak within a few rasters of the commit 2 library; at the rest samples of the picture gate
(1.5, 8, 15, 24, 32 s) no op of a layer at rest with a fractional translation, and the gate rule
of section 11.8 (share of pixels that differ by more than 16 levels under 0.5%, longest row 32 px
or less) passed on `foafnaut-ident-sound-noconv.html` and on `foafnaut-ident-cut-paper.html`.

## 12. Scroll: measured cost on Linux and a proposal for the phone (2026-12-04)

Tracking: https://github.com/danbri/factoidal-core/issues/1393 (scroll on the iOS host).

### 12.1 The desktop scroll contract

`labs/demos/foafnaut/native-desktop/src/main.rs` (lines 785 to 793 and 2168 to 2172):

1. The host sends `shell.scroll`: the scroll position before the frame, in rows (device pixels).
2. The host sends `nativeScroll: true`; the engine then owns the scroll position.
3. A wheel or trackpad event adds `wheelMotion` (the delta of the event).
4. A key or scrollbar command adds `nativeScrollCommand` (line, page, home, end).
5. The engine clamps the position to the scroll limit of the layout.
6. The answer gives `scrollPosition`, the position after the frame.
7. The host stores `scrollPosition` and sends it as `shell.scroll` in the next request.
8. A frame of motion or of a command with no `scrollPosition` is a host error.
9. With `layers: true` the answer head adds the band: `top`, `view`, `bandTop`, `bandHeight`,
   `keepFrom`, `keepTo`, `scrollLimit` (`WebDocument.layersBand`, `layersJSON`).
10. While the scroll stays inside `keepFrom` to `keepTo`, a host that holds the band can show the
    view from it with no engine call; outside, it asks for a new band.

The iOS host sends none of these fields. A pan on the phone gives no scroll today (section 11.5).

### 12.2 Measured matrix (Linux, library `.claude-runs/lib-f563.so` of f563c9f2a)

Command: `tools/ios/replay-frame-loop.py --scroll-step N [--layers-band]` under callgrind, one
process at a time, `nice -n 15` (`.claude-runs/matrix3.py`, results
`.claude-runs/matrix3-results.jsonl`). Points 402 x 778. Instructions for each render call,
measured:

| Page, path, scale, step | first call | each later call |
|---|---|---|
| long-text, plain, s3, 8 | 2,958 M | 1,953 to 1,959 M |
| long-text, plain, s2, 8 | 3,004 M | 1,978 to 2,002 M |
| long-text, band, s3, 8 | 2,986 M | 67.9 M for frames 1 to 21; 571 to 675 M from frame 22 |
| long-text, band, s3, 60 | 2,986 M | 67.9 M for frames 1 and 2; then 571 to 679 M |
| long-text, band, s2, 8 | 3,066 M | 67.7 M (all 30 frames inside the keep window) |
| status, plain, s3, 8 | 786 M | 727 to 729 M |
| status, band, s3 / s2 | 579 / 577 M | 11.4 / 11.3 M while the scroll moves; 5.1 / 5.0 M at the limit |
| showcase-tables-svg, band, s3 / s2 | 106 / 103 M | 1.46 / 1.41 M |

Answer bytes: plain 1.85 to 2.55 MB per frame; band 1.87 to 2.06 MB per frame. The
composite of stage 1 falls back with `no-layers` on all three pages.

Gate (commit b5ed20f9b): pages `long-text-scroll` (plain) and `long-text-scroll-band` of
`tools/frame-budget/pages.json`, scale 3, 30 frames, scroll step 8, budgets measured + 10%.
Measured: 2,176 M and 19.4 M per render call. `tools/frame-budget.py gate --measured
.claude-runs/scroll-measure.json`: 16 of 16 checks PASS. The budgets are fitted on this one page.

Findings:

- Each band call from frame 22 costs 571 to 679 M because the replay host does not hold the band.
  It sends `layers: true` and `shell.scroll` on each frame, so once the scroll leaves the keep
  window the engine makes a new band on each call. A host that holds the band (rule 10 above)
  makes one engine call for each band, not one for each frame.
- Scroll limits: status 491 rows at s3 and 349 at s2; showcase 0 at s3 and 18 at s2. So long-text
  is the only page of the three with a long scroll. The iOS foundation record
  (`2026-12-03-foafnaut-ios-browser-foundation.md`, page table) names `status.html` as its "long
  scroll" page: at the phone's points it scrolls less than one screen. Use long-text there.

### 12.3 Related work

- https://github.com/danbri/factoidal-core/issues/1124 (kept display list, `have` and byte
  patches): the band answer reuses the kept page; the phone does not send `layers: true`.
- https://github.com/danbri/factoidal-core/issues/398 (scene state kept on the GPU).
- https://github.com/danbri/factoidal-core/issues/1383 (compositor layers on the GPU): the root
  layer of a scroll page is the band.
- https://github.com/danbri/factoidal-core/issues/1309 (native host frame parity): the request
  fields of 12.1 are part of that parity.
- `docs/designissues/2026-11-25-foafnaut-display-list.md` (display list and band).
- `docs/designissues/2026-12-03-foafnaut-ios-browser-foundation.md`, stage 3 (pan and scroll).

### 12.4 Proposal

1. Bands, not tiles, for the root layer. The engine already gives a band with a keep window; a
   band is one raster as wide as the view. Tiles help only for pages wider than the view.
2. The scroll offset is a paint value: the op translation of the band raster. The engine draws the
   band once, exact, at the device scale; a scroll frame inside the keep window is a composite with
   a new translation and no engine call.
3. The engine gives: the band raster, `bandTop`, `keepFrom`, `keepTo`, `scrollLimit`, and
   `scrollPosition`. Prefetch: when the scroll reaches the middle of the keep window in the
   direction of motion, ask for the next band; release a band 2 bands away.
4. Memory at scale 3 (estimate): a band of 3,293 rows x 1,206 px x 4 bytes is 15.9 MB; two bands
   held (current and prefetch) are 31.8 MB. Texture limits: WebGPU default
   `maxTextureDimension2D` 8,192; iPhone Metal 16,384. A band of 3,293 rows is inside both.
5. First phone stage: the iOS host sends `shell.scroll`, `nativeScroll: true` and `wheelMotion`
   from a pan, and stores `scrollPosition` (rule 7). Then it sends `layers: true` and holds the
   band (rule 10). Then the compositor draws the band raster with the offset op.
6. Expected gain (estimate, long-text, s3, 24 device px for each frame): plain costs 1,953 to
   1,959 M for each frame. With a held band, frames inside the keep window make no engine call; at
   the measured keep window (21 frames) a new band costs about 600 M, so about 29 M for each frame
   on average: about 67 times fewer instructions. With the prefetch of item 3 the cost moves off
   the frames that show motion. Not measured on the phone.

### 12.5 Scroll stage 1: the band plan is a Lean function (2026-12-04)

Branch `wip/1393-scroll-bands`. Module `formal/lean4/L4Factoidal/FrameCost/ScrollPlan.lean`
(imported by `L4Factoidal.FrameCost`). It ports the desktop host's prefetch rules
(`labs/demos/foafnaut/scroll_prefetch.ts`) from milliseconds to frames. The host decides nothing.

- Input, each frame: the scroll (rows, after the engine clamp), the scroll delta of the frame, the
  last speed estimate, the view and the scroll limit (`view`, `scrollLimit` of the layers answer),
  the held bands (`bandTop`, `bandHeight` of their answers), the band asked for and not given yet,
  the frames that a band takes to come (`bandFrames`, the host measures it), the texture limit, the
  row bytes and the memory budget, and `current` (section 12.7).
- Output (`Plan`): `display` (`band k offset`: held band k, band row `offset` at the top of the
  view; `wait k offset behind`: band k at its edge, `behind` rows short of the scroll; `render`: no
  held band is near), `hold` (the bands to keep; the host releases the others), `ask` (the scroll
  to make the next band at, and `urgent`), `velocity` (the new speed estimate).
- A band is asked for by a render request with `shell.scroll` = the ask scroll and `layers: true`
  (the engine's band is a function of the scroll, `FrameCost.Band.band`). So the host needs no new
  request field: the contract is the one of section 12.1 (`shell.scroll`, `nativeScroll`,
  `wheelMotion`, `layers`).
- Theorems: `choose_band_fits` (a band that the plan shows fits the scroll, so the composite reads
  only band rows, `composite_row_lt`); `coast_lt` (a fling ends); `plan_old` (section 12.7). 29
  `#guard` cases on the numbers of `scroll_prefetch_test.ts`. Constants: `askMarginRows` 256 (the
  desktop's `PREFETCH_MARGIN_ROWS`), `coastPerMille` 967 (UIKit's normal deceleration rate, 0.998
  per ms, at 60 Hz). None is fitted on a page.
- How the host gets the answer. Until a lab build, `tools/ios/scroll-plan-server.lean` runs
  `ScrollPlan.plan` as a line server (`lean --run`) and the replay host calls it. Proposal for the
  next lab build: an engine export `web_scroll_plan` (JSON in, JSON out, the same fields), so that
  UIKit, the Rust desktop host and the Deno host call the same function. A field of the frame reply
  cannot carry it: a frame that shows a held band makes no engine call.

### 12.6 Measured: a host that holds bands (Linux, `lib-f563.so`, long-text, scale 3)

Command: `tools/ios/perf/keep-bands-cost.py --lib LIB --out DIR --html
tools/ios/fixtures/long-text.html --plan-lean-path P --frames 60 --scroll-step 8` (then 40, then
`--scroll-deltas` of int(300 x 0.92^k), k = 0 to 59), callgrind, one process at a time, `nice -n
15`. `bandFrames` 2, budget 64 MB. P is a directory with the olean of `ScrollPlan` (`lean -o`). Instructions for each engine call, measured:

| Scroll | engine calls | frames with no call | wait frames | first call | each later call | peak band memory |
|---|---|---|---|---|---|---|
| 8 px a frame (24 rows) | 3 | 57 | 0 | 2,932 M (render) | 582 and 614 M | 47.7 MB |
| 40 px a frame (120 rows) | 10 | 50 | 0 | 2,932 M (render) | 582 to 632 M (9 asks) | 63.5 MB |
| fling, 300 px x 0.92^k | 12 | 48 | 1 (704 rows behind) | 2,932 M (render) | 577 to 629 M (11 asks) | 63.5 MB |

- A frame inside a held band makes no engine call: 0 engine instructions. The plain path costs
  1,953 to 1,959 M for each frame (12.2). So the target "no frame above 2 times the in-band cost
  except the frames that make a band" holds: the only frames with engine work are the frames that
  make a band (3, 10 and 12 of 60 above). The frame that the host draws from a held band is GPU work
  (one textured quad); it is not in these counts.
- An ask costs about 600 M, about 0.31 of a plain frame. The replay counts it in the frame that
  asks. On the phone the ask must run on the engine thread while frames show held bands; otherwise
  each ask frame misses its budget.
- Band time on this Linux machine (4 vCPU Xeon 2.3 GHz; wall time, no valgrind, `renderMs` of the
  replay lines): 125 to 143 ms for each ask, median of each run. That is 8 frames at 60 Hz. The phone time is not measured.

When a band takes longer to come (`tools/ios/replay-frame-loop.py --keep-bands --band-frames N`,
no callgrind, measured):

| bandFrames | 40 px a frame: wait frames, most rows behind | fling: wait frames, most rows behind, render frames |
|---|---|---|
| 2 | 0, 0 | 1, 704, 1 |
| 6 | 0, 0 | 25, 2,162, 2 |
| 10 | 26, 568 | 19, 2,162, 3 |

So at 8 to 10 frames for each band (the Linux time above), a fast scroll goes past the bands: one
ask covers 768 rows of keep range (256 points at scale 3), and at 120 rows a frame that is 6.4
frames of motion. Section 12.8 gives the change that removes this.

Gate pages (`tools/frame-budget/pages.json`): `long-text-scroll-kept` (8 px a frame) and
`long-text-scroll-kept-fast` (40 px a frame), beside `long-text-scroll` and
`long-text-scroll-band`. With `"scroll": {"keep": {...}}` the gate host is the replay's
`KeepBands`; it records only the engine calls, and adds the metrics `keptEngineCalls`,
`keptWaitFrames`, `keptRenderFrames`, `keptBandBytesMax`. It needs the olean of `ScrollPlan` (the
lake build, or `FRAME_BUDGET_PLAN_LEAN_PATH`). Budgets: measured + 10%, fitted on this one page;
the band memory budget is the page's 64 MB. `tools/frame-budget.py gate --measured` on the
measure of the two pages: 11 of 11 checks PASS. Measured: engine calls 3 and 10, wait frames 0 and
0, render frames 1 and 1, band memory 47.7 and 63.5 MB. `instructionsPerRenderCall` of the fast
page (the gate's callgrind loop over the asks of frames 1 to 9) is 779 M, against 582 to 632 M for
each ask in the dumps of `keep-bands-cost.py`; the cause of the difference is not known. The slow
page has only 2 asks in its window, so the gate does not take that metric for it.

### 12.7 A page that changes: held bands are old

A held band shows the page as it was when the band was made. On a page with a running animation, or
after a script, timer or input turn that changes the page, a held band would freeze the picture.
The plan's input `current` is true only when the last answer had `layers.animating` and
`layers.animations` false and no turn changed the page after the bands were made. When it is
false, the plan renders at the scroll and releases every band (`plan_old`). Gap: on this library,
with the requests of the replay (no presentation turn), the band answers of the ident page, of
`css-svg-animation.html` and of the many-html page give `animating` false and the same picture at
0, 500 and 1,000 ms. So no replay run checks this rule on a page that changes; only the theorem and
the `#guard` check it. Stage 2 (an animation on its own layer over the band) is not in stage 1.

### 12.8 A fling that goes past the bands, and memory

Rule (`choose`): when no held band fits the scroll, show the nearest held band at its edge, a band
behind the motion first (`wait`; the picture lags the scroll, it never goes ahead of it), if it is
at most one view away; else make a frame at the scroll (`render`, one long frame). No frame shows a
blank region. Other rule, not chosen: always `wait`, never `render` (no long frame, but the picture
can stop for many frames). This is a policy choice; it needs a measurement on the phone.

The change that removes most waits (proposal, not built): the band height as a request field
(`bandRows`), chosen by the plan from the speed: rows of at least view + 2 x speed x `bandFrames`.
At 120 rows a frame and 10 frames for each band that is 2,269 + 2,400 = 4,669 rows. An 8,192-row
band at scale 3 is 39.5 MB (estimate: 8,192 x 1,206 x 4), inside the iPhone texture limit of 16,384
rows and inside the WebGPU default 8,192. Its cost is not measured.

Memory, worst case: `keep` keeps the shown band, then near bands while the held bytes plus the band
asked for stay inside the budget. So held + asked is at most max(budget, shown band + asked band).
At scale 3 with a 64 MB budget: 64 MB; measured peak 63.5 MB (3 held, 1 asked, 4 x 15.9 MB). A
band taller than the host's texture limit is never shown (`usable`, one `#guard`).

### 12.9 Other pages, and fixed and sticky boxes

Keep mode, 40 px a frame, 60 frames, scale 3 (`tools/ios/replay-frame-loop.py --keep-bands
--scroll-step 40`, measured):

| Page | scroll limit (rows) | engine calls | wait frames | peak band memory |
|---|---|---|---|---|
| `status.html` | 491 | 1 | 0 | 15.9 MB |
| many-html (`tools/ios/fixtures/css-many-html-animations.html` of `main`) | 0 | 1 | 0 | 15.9 MB |
| `solving-showcase.html` | 185 | 1 | 0 | 15.9 MB |
| `long-text-fixed.html` (new fixture) | 93,919 | 10 | 0 | 63.5 MB |

Each short page fits in one band: one engine call for 60 frames. The plan names no page.

`position: fixed`: the engine lays a fixed box out against the initial containing block at page
row 0 (`Rendering/Layout.lean`, `layoutRoot`), and the plain path moves the whole page by the
scroll. Measured on `long-text-fixed.html` (plain CPU frame, case 4 of `tools/ios/test_replay_scroll.py`): the fixed red bar
is in rows 65 to 184 at scroll 0 and in no row at scroll 3,000. This is a defect of the plain path
too: https://github.com/danbri/factoidal-core/issues/1394 (position: fixed boxes scroll with the
page), with an expected failure in `tools/ios/test_replay_scroll.py`. A band copies it. The rule for
bands: a fixed box is its own layer, drawn at a translation that does not follow the scroll; a
sticky box is its own layer whose translation is the scroll clamped to its containing block. Stage 1
does not have either layer. Sticky is parsed (`BoxPosition.lean`); its paint is not checked.

### 12.10 Plan for the iOS host agent (do not edit before the host agent takes it)

Files of the host: `BubblePopView.m` and `tools/ios/view-host` (branch `wip/ios-host-next`).

1. Pan: on each `UIPanGestureRecognizer` change, delta rows = -(translation.y in points) x scale.
   Send in the next frame request: `shell.scroll` (the last `scrollPosition`), `nativeScroll: true`,
   `wheelMotion` = delta rows. Store the `scrollPosition` of the answer.
2. Finger lifts: velocity of the recognizer in points a second / 60 x scale = rows a frame. Each
   frame after that, delta = `ScrollPlan.coast` of the last delta, until it is 0.
3. Every frame: call the plan (`web_scroll_plan` after the next lab build) with the inputs of
   section 12.5. Do what it says: release the bands not in `hold`; if `ask`, start a render with
   `shell.scroll` = ask scroll and `layers: true` on the engine thread (urgent: the frame waits for
   it); measure the frames from ask to answer and send that as `bandFrames`.
4. Draw: `band k offset` and `wait k offset _`: draw band k's raster under the chrome with the op
   translation -(offset) rows (the scroll offset is a paint value, `composite_eq_frame`); `render`:
   draw the answer of the urgent request.
5. Send `layers: true` on every render request of a scroll page, as the desktop host does.
6. Record for each frame: display, offset, behind, engine call (yes or no), ask scroll, urgent,
   held bands and their bytes, frame time, CPU time of the process, thermal state, Low Power Mode.
   The replay's line (`tools/ios/replay-frame-loop.py --keep-bands`) has the same fields, so the two
   can be compared.
7. Check on the phone: long-text at scale 3, slow and fast pans and one fling: wait frames, most
   rows behind, frames above the budget.

## 13. Memory peak of layers on the sound page (2026-12-04)

Question (coordinator, from phone build 10, commit 39654b52a, layers at scale 3, page
`tools/ios/pages/foafnaut-ident-sound-noconv.html`): at second 13 the phone held 206 MB of layer
textures, unmapped memory was 385 MB and the footprint 515 MB; about 180 MB is charged beyond
the layer textures. Which rasters make the peak, what does one raster cost on the GPU, and what
lowers the peak?

### 13.1 Method

Tool: `tools/ios/perf/raster-seconds.py` (new). It drives the engine library as `gpu::layers_run`
does (a script session, one presentation turn and one render call with `compositeLayers: 1` for
each 16 ms step) and follows the host's `TextureCache` exactly (release, a remake under the same
id, eviction above 256 MiB), so `compositeHave` is what a GPU host sends. No GPU. Each second gives
rasters, raster pixels, texture bytes held, and the 3 largest rasters with their layer
(`--names`, one `layerCount` call per frame with rasters). `--in-flight K` is a model: a texture
that the cache drops stays allocated for K more frames, because the GPU frees it only when the
submissions that use it are complete. `allocated` = held + dropped in the last K frames.

Libraries (Linux, measured 2026-12-04):

- `os1.so` (sha256 prefix 2b51f43a24ba7a2d): the library built for the opacity-slot build of
  2026-12-03 23:56; its commit is not recorded. Its replay agrees with phone build 10: texture peak
  211.0 MB at 13,136 ms (phone `textureBytesPeak` 205.5 MB); steady texture bytes 33.9 MB after
  18 s (phone 34 MB); 0 rasters after 18 s (phone 0); 464 rasters (phone 437 in 60 s; all
  rasters of the replay are in the first 18 s). It gives no raster reasons.
- Stage B library of e740513f8 (sha256 prefix 3cf850d967f477c8): it gives raster reasons. It is
  not an ancestor or descendant of build 10: it does not have `wip/opacity-slot`. On this page it
  rasters two layers inside a group at opacity 0 (13.4), so its steady state is wrong for the phone
  question. Its reasons are given beside the os1 numbers for the seconds where both make the same
  layers.

Commands (run from the repository root; `$S` is the session scratchpad):

```
python3 tools/ios/perf/raster-seconds.py --lib $S/os1.so --html tools/ios/pages/foafnaut-ident-sound-noconv.html --seconds 26 --names --in-flight 2 --frames-out F
python3 tools/ios/perf/raster-seconds.py --lib $S/lib-stageb/libweb-render.so --html tools/ios/pages/foafnaut-ident-sound-noconv.html --seconds 25 --names
```

### 13.2 Table (measured, Linux replay, scale 3, 1206 x 2334, 16 ms steps)

Bytes are MB (10^6). "held end" and "held max": texture bytes held at the end of the second and
the highest in the second. "alloc max": the `--in-flight 2` model. Layer names: `paintN` is a
group layer; `tunK` is the K-th `circle.tun` (element path `@2.1.9.5.3.1.0.1.0.0.0.1.K`).

| s | rasters | Mpx | held end | held max | alloc max (K=2) | fallback | stage B: rasters, reasons | 3 largest (os1) |
|---|---|---|---|---|---|---|---|---|
| 0 | 42 | 38.2 | 49.2 | 92.4 | 137.5 |  | 55: new 41, region 12, layout 2 | paint55 1484x2466; paint31 1208x2337; paint31 1208x2337 |
| 1 | 35 | 3.0 | 59.6 | 59.6 | 59.7 |  | 39: region 18, new 17, scale 4 | root 1008x2321; 608x130; 608x130 |
| 2 | 25 | 10.2 | 63.5 | 63.8 | 86.3 |  | 29: region 15, scale 7, new 7 | paint53 1209x2337; paint53 1208x2336; paint53 1208x2336 |
| 3 | 46 | 140.5 | 46.1 | 69.2 | 119.6 |  | 51: region 49, scale 2 | paint53 1795x2319; paint55 1944x1957; paint55 1484x2466 |
| 4 | 0 | 0.0 | 46.1 | 46.1 | 46.1 |  | 4: region 4 |  |
| 5 | 4 | 0.6 | 39.3 | 46.1 | 48.4 |  | 8: region 4, scale 4 | paint53 523x527; paint55 523x527; paint61 112x112 |
| 6 | 5 | 1.1 | 41.5 | 41.5 | 42.5 |  | 9: region 5, new 4 | paint73 524x519; paint75 524x519; paint75 515x519 |
| 7 | 1 | 0.0 | 41.5 | 41.5 | 41.5 | isolation 1 | 5: region 4, new 1 | paint91 112x112 |
| 8 | 0 | 0.0 | 36.5 | 41.5 | 41.5 |  | 4: region 4 |  |
| 9 | 38 | 67.9 | 102.1 | 104.5 | 129.5 |  | 46: scale 33, region 6, layout 6, new 1 | paint73 1794x2216; paint75 1794x2216; paint75 1484x2466 |
| 10 | 50 | 35.2 | 136.9 | 140.5 | 163.1 |  | 54: scale 42, region 8, new 4 | tun0 1794x2075; tun1 1794x2075; paint209 1484x2466 |
| 11 | 41 | 48.5 | 174.7 | 179.2 | 204.2 |  | 46: scale 33, region 9, new 4 | tun2 1794x2075; tun3 1794x2075; tun4 1794x2075 |
| 12 | 4 | 12.7 | 172.3 | 175.6 | 189.3 |  | 8: region 8 | paint209 1484x2466; paint209 1407x2433; paint209 1208x2336 |
| 13 | 84 | 217.5 | 88.9 | 211.0 | 398.3 | isolation 34 | 221: layout 99, region 87, scale 34, new 1 | paint213 1730x2362; tun0 1730x2362; tun1 1730x2362 |
| 14 | 3 | 0.5 | 34.9 | 88.9 | 157.9 |  | 10: scale 6, region 4 | paint209 695x704; paint213 146x146; paint239 146x146 |
| 15 | 40 | 50.5 | 71.9 | 71.9 | 85.9 |  | 103: region 74, layout 25, new 4 | paint201 1208x2337 (3 times) |
| 16 | 37 | 17.4 | 47.5 | 82.2 | 93.6 |  | 41: scale 20, region 13, new 8 | paint382 730x4202; paint397 730x4202; paint382 666x3842 |
| 17 | 9 | 0.1 | 48.1 | 48.1 | 48.1 |  | 16: layout 10, region 5, scale 1 | paint339 109x171; paint352 107x170; paint347 137x130 |
| 18 to 25 | 0 | 0.0 | 33.9 | 33.9 to 48.1 | 33.9 to 48.1 |  | 4 a second, region (13.4) |  |

Whole run (os1, 26 s): 464 rasters, 644,020,012 raster pixels, held peak 211,036,516 bytes at
13,136 ms; allocated peak 305.0 MB (K=1), 398.3 MB (K=2), 488.7 MB (K=3), 395.5 MB (K=2 at
33 ms steps). Stage B library (25 s): 798 rasters (new 92, layout 142, region 358, scale 188,
settle 18), held peak 225.2 MB at 13,136 ms.

### 13.3 The animations of 9 to 14 s (page source, `@keyframes` and `.play` rules)

- 8.8 to 9.75 s, `camA` scale 1 to 40 (zoom into stage A): paint73, paint75 (the character of
  `fx`/`fy`/`flip`), paint83 and paint91 are made again at each scale band (reason `scale`), up
  to 1794 x 2216, then clipped to the view (1208 x 2336 to 1484 x 2466, reason `region`).
- 9.75 s, `stageA` opacity to 0 and `stageB` opacity to 1 (step-end): a new layout serial; 6
  layers are made again in one frame (reason `layout`, stage B library: 6 rasters of 11 to 14 MB).
- 9.75 to 11.9 s, the six `circle.tun` (`tun`: scale 0 to 24 in 0.95 s, delays 9.75, 9.99,
  10.23, 10.47, 10.71, 10.95 s) inside `camB` at scale 30: each circle is made again at each
  doubling of its scale (3 x 3, 4, 8, 14, 25, 47, 92, 182, 362, 722, 1442, 1794 x 2075, then
  1208 x 2336 clipped): 13 to 15 rasters for each circle, reason `scale`. All six stay held
  after their animation ends: 6 x 11.3 MB = 68 MB from 11.9 s. All six end at the same radius and
  the last one (fill #15122e) covers the other five.
- 12 s: `boil` of the hopB character (paint209, `rotate` with `step-end`, 0.72 s, 3 steps) at
  camB scale 30: each step moves the clipped region, so paint209 is made again 4 times a second
  (reason `region`, 1208 to 1484 x 2336 to 2466).
- 13.0 to 14.3 s, `camB` scale 30 to 1 (zoom out of the eye): the region of the view in the layer
  grows in each frame, so paint213, paint209 and the six `tun` circles are made again in each
  composite frame (reason `region`, 8 rasters a frame, up to 1730 x 2362 = 16.3 MB each). This
  is the peak: 129 MB of the 211 MB held at 13,136 ms is these 8 rasters, made in that frame; 90
  to 94 MB is dropped in each of the frames 13,088 to 13,136. 34 frames of second 13 fall back
  (reason `isolation`; phone build 10: 23 at second 14). From 14.3 s the layers fit in the view
  and the rasters are small.
- The other 82 MB held at the peak: two slices of the root layer (11.3 MB, 1208 x 2336, and 9.4
  MB, 1008 x 2321), paint201 (11.3, made at 9.8 s), paint225, paint229 and paint234 (2.5), and
  four stage A layers that are invisible since 9.75 s
  (stageA opacity 0): paint33 11.3, paint73 11.3, paint75 13.7, paint91 11.3, together 47.6 MB.
  The engine releases them at about 14 s.

### 13.4 Stage B library: two layers rastered under opacity 0

Without the opacity slot the stage B library rasters paint209 (in `stageB`, opacity 0 until
9.75 s) 4 times a second from 0 to 9.75 s, and paint75 (in `stageA`, opacity 0 from 9.75 s) 4 times a
second from 14 s to the end, each 1208 to 1484 x 2336 to 2466 (`boil` step, reason `region`). Its
steady state is 4 rasters a second and 92.7 to 96.6 MB held, against 0 and 33.9 MB with os1. A
build that merges stage B must keep the opacity slot; the gate in 13.7 item 7 checks this.

### 13.5 GPU memory of one raster (read of `layers.rs` and `gpu.rs` at e740513f8)

For a raster of W x H pixels, `Compositor::encode_rasters`:

1. Texture: one `create_texture`, `Rgba8Unorm`, `sample_count` 1, one mip level, no resolve target,
   no depth, usage `RENDER_ATTACHMENT | TEXTURE_BINDING | COPY_SRC`: W x H x 4 bytes. A texture
   from the pool is used instead when one of the same W, H and format is there. The pool bound is
   0 by default (`POOL_BUDGET_BYTES`; `-BubblePopTexturePoolMiB` sets it, at most 64 MiB), so a
   pooled texture is dropped at once.
2. Two storage buffers "raster scene" (data words and tile words of the raster's sections), sized
   to the sections, made for each raster and dropped at the end of the loop iteration. Each
   `queue.write_buffer` also copies the bytes through wgpu's staging memory. On this page the
   sections are small: at most 3.7 MB in one second (stage B library, second 13: 221 rasters).
3. One bind group. No memory of note.

When the memory goes back:

- A texture is dropped by the cache when the engine releases its id, when a raster is made again
  under its id (the old one goes to the pool, which drops it with bound 0), or by an eviction
  above 256 MiB. The texture that a frame drops was sampled by the composite of the frame before,
  which is submitted and possibly not complete. wgpu frees the memory only after the last
  submission that uses it is complete and the device is polled; the host polls with no wait
  (`device.poll(Poll)`) after a frame that makes or drops textures. So a dropped texture stays
  allocated for about one to two frames.
- The storage buffers and the staging copies of a frame are freed when that frame's submission is
  complete.

Expected bytes in a second with 45 rasters (phone build 10, second 13: 45 rasters, 138.4 M raster
pixels, so 12.3 MB a raster on average): 553 MB of textures made in the second. With about 8
rasters in each frame with rasters (13.3), one frame drops about 8 x 12.3 = 98 MB. Allocated =
held + dropped textures not yet freed: 206 + 98 = 304 MB with one frame pending, 206 + 197 = 403
MB with two. Storage buffers add less than 4 MB.

Does this explain the 180 MB? Mostly. In the phone's steady state the memory beyond textures is
111.3 - 34 = 77 MB (unmapped memory minus texture bytes; drawables, pipelines, the composite
target and other host memory). At second 13 it is 385 - 206 = 179 MB, so 102 MB more than in the
steady state. One frame of dropped textures not yet freed is 94 MB in the replay at the peak
frame (K=1 model) and about 98 MB at the phone's raster rate: this explains about 95 to 100 of the
102 MB (estimate). The replay cannot see:

- when Metal gives the memory of a freed texture back (it can keep it in a cache that the
  footprint still counts), the rounding of each allocation, and the iOS memory compressor;
- the phone's frame pacing: the number of frames between a drop and the free, and the number of
  drawables in use (CAMetalLayer, up to 3);
- the staging chunks of wgpu (`write_buffer`) and other transient objects of a composite pass;
- the timeline of the app (the phone's second 13 ends with 206 MB held; the replay holds 88.9 MB
  at the end of its second 13, because its frames are faster).

### 13.6 Other pages (measured, Linux replay, scale 3, 16 ms steps, K=2)

| page | library | rasters | held peak MB | alloc peak MB (K=2) | note |
|---|---|---|---|---|---|
| finite-animation (`tools/ios/fixtures/css-finite-animation.html`, 5 s) | os1 | 5 | 13.5 | 13.8 | all rasters at 0 s; no remake |
| finite-animation | stage B | 55 (new 4, layout 50, settle 1) | 12.8 | 13.3 | 50 small layout rasters in second 0 |
| many-html (`css-many-html-animations.html`, 6 s) | both | 0 | 0 | 0 | every frame falls back, reason `no-layers` |
| timer-transitions (`css-timer-transitions.html`, HTML, 6 s) | both | 0 | 0 | 0 | every frame falls back, reason `no-layers` |
| ident-cut-paper (`tools/ios/pages/foafnaut-ident-cut-paper.html`, 25 s) | os1 | 449 | 205.9 at 13,104 ms | 369.8 | the same camB zoom-out makes the peak |
| svg-gallery (6 s) | os1 | 0 | 0 | 0 | `no-layers` |

So no HTML-animation page of `tools/ios/layers-gate-pages.json` makes layers today: the layer
plan has no layer for an animated HTML box. The peak is a property of pages that zoom a camera
over full-view content (both ident pages).

### 13.7 Proposal (estimates from the os1 model at the peak frame 13,136 ms: held 211.0 MB, allocated 305.0 MB at K=1, 398.3 MB at K=2; no code before review)

1. Release at once the rasters of a layer whose effective opacity is 0 or that leaves the op
   list (engine). At the peak: paint33, paint73, paint75 and paint91 (stage A, opacity 0 since
   9.75 s) hold 47.6 MB until about 14 s. Saving: 47.6 MB held (measured held set; the effect is
   an estimate). Other pages: any page that hides a group with opacity 0 or removes it. No change
   to the picture. No constant.
2. Reuse the dropped texture for the next raster of the same frame (host). Keep the textures that
   the frame releases or replaces in a list for the frame (not in the pool bound); a new raster
   takes one whose size is at or above its own (draw into a sub-rectangle; the composite op
   samples that rectangle), and the rest are dropped at the end of the frame. With size classes
   (W and H rounded up to a multiple of 256 px; a constant not fitted to this page) a remake of a
   near size takes the old texture. At the peak frames all 8 remakes find a texture of the same
   class except when the region grows from 1208 x 2336 to 1730 x 2362 (one frame). Saving: most of
   one frame of pending frees, about 90 MB (K=1 model) to 187 MB (K=2); cost: up to 16% more held
   bytes for rounding (1208 x 2336 to 1280 x 2560), about +25 MB at the peak. Phone evidence for
   the direction: with `-BubblePopTexturePoolMiB 16` the peak footprint was 419.5 MB against 515.
   Other pages: any page that makes a layer again at a near size (motion, region, scale).
3. A lower raster scale for a layer in a scale motion, and a settle raster at the full scale when
   it comes to rest (engine; stage B has the settle). At the peak, the 8 region rasters of the
   camB zoom-out (1730 x 2362, 16.3 MB each, 129 MB) at half the linear scale are 4.1 MB each:
   held 211 to about 114 MB (-97), dropped bytes for each frame 94 to about 24 MB. Saving: about
   167 MB (K=1) to 237 MB (K=2). It also cuts second 3 (f1disc 9 to 1, 140 Mpx) and the `tun`
   ladder of 10 to 11 s. Picture: soft during the zoom, exact after the settle. The factor 1/2 is
   chosen on this page (fitted); the phone's plain path already draws at scale 2 in motion. Other
   pages: only a transform animation that changes scale; finite-animation has none (no change).
4. A bound on raster pixels for each frame, with the old raster drawn scaled until its turn
   (engine). Bound to 2 large rasters a frame: dropped bytes for each frame 94 to about 33 MB;
   held does not change. Saving: about 60 MB (K=1) to 120 MB (K=2). Risk: in a zoom-out the old
   raster does not cover the larger region, so the edges are empty until the turn. Not
   recommended for a region that grows.
5. A raster keyed by content, so that a new layout serial keeps it (engine). At the peak: 0 to
   2 MB (the layout rasters of second 13 are paint225, paint229, paint234, about 2 MB). At 9.75 s
   it removes 6 rasters of 11 to 14 MB in one frame (about 70 MB made and dropped) and their raster
   time. Not a peak saving on this page.
6. Do not raster a layer that a later opaque layer of the same geometry covers (engine). At the
   peak: 5 of the 6 `tun` circles, 5 x 16.3 = 82 MB held and 5 of the 8 remakes in each frame.
   Saving: about 140 MB (K=1). The exact rule (same shape and transform, opaque fill, later in
   paint order) is fitted to this page; a general test of opaque cover for paths is not cheap.
7. A gate (tools): `raster-seconds.py` on ident-sound with K=1 must stay under a budget for
   allocated bytes, and the steady state after 18 s must be 0 rasters a second. It catches 13.4.

Order proposed: 1, 2, 3, then 7. Together (estimate, K=1): held at the peak 211 - 48 (item 1) - 97
(item 3) = about 66 MB; pending frees about 24 MB before item 2 and near 0 after it; allocated
about 70 to 90 MB against 305 MB in the model. On the phone that is about 515 - 215 = 300 MB
at second 13 (estimate; it assumes the 77 MB of steady non-texture memory does not change).

### 13.8 Item 1 result: release the rasters of a layer with no op (2026-12-04)

Rule (`WebLayers.frameOf`, commit 0d9f5eb18; it replaces rule 4 of section 10): a held raster
stays held only when an op of the frame's plan draws it. `Layers.frame` gives no op for a layer
whose effective opacity is 0 (its own animated opacity, or the animated opacity of a layer on its
path to the root of the layer tree, is 0), and no op for a layer that is not in the view or not in
the layer tree of the frame's serial. So the rasters of such a layer are in the `release` list of
the frame where its op goes, and are made again in the frame where it has an op again. No
constant, no page name.

Test: `tools/ios/test_layers_hidden_release.py` with the page
`tools/ios/fixtures/layers-hidden-release.html` (an SVG group whose animated opacity is 0 from 0.6
to 1.4 s, then 1 again; step-end keyframes, so no frame is between). Checks: a group raster is held
at 0.5 s; no group raster is held from 0.7 to 1.35 s; held bytes in that window are lower than at
0.5 s; a group raster is made again at 1.4 to 1.6 s; the composed picture at 400, 1008 and 1712 ms
agrees with the plain picture (`replay-frame-loop --composite`, no pixel above 64, at most 1% above
8).
- Build 11 library (before): 7 pass, 3 fail (out of 10). The three held and made-again checks fail.
- Item 1 library (lab build of 0d9f5eb18, `tools/buildslot.sh -p 2`, 675 s): 10 pass, 0 fail (out
  of 10).

Picture gate (`gpu::layers_run`, lavapipe, `layers-gate-pages.json`, item 1 library; each sample
by its rule):
- Scale 3: ident-sound 7 of 7 samples pass (6 exact, largest share 0.19%, longest row 23 px; the
  1.5 s sample by rule edges, as recorded for the falling drop); ident-cut-paper 3 of 3 exact
  (largest share 0.03%, row 23 px). Pages: 2 pass, 0 fail (out of 2). Fallback frames: 22
  (`isolation`, ident-sound), as on build 12.
- Scale 2: ident-sound 7 of 7 samples pass (largest share 0.27%, longest row 20 px; all 7 pass the
  exact rule); ident-cut-paper 3 of 3 exact (largest share 0.06%, row 20 px). Pages: 2 pass, 0 fail
  (out of 2).
- Runs: scale 3 03:04:23 to 03:13:38 UTC, scale 2 03:19:59 to 03:24:01 UTC.

Memory (`raster-seconds.py`, ident-sound, scale 3, 16 ms steps, 30 s, K=1; measured on Linux):

| Library | rasters | held peak | allocated peak (K=1) |
|---|---|---|---|
| build 12 (675643e26) | 444 | 216.2 MB at 13,136 ms | 310.2 MB at 13,216 ms |
| build 12 + item 1 (0d9f5eb18) | 444 | 163.6 MB at 13,136 ms | 257.6 MB at 13,216 ms |

So item 1 gives 52.6 MB less held and 52.6 MB less allocated at the peak frame (the estimate of
13.7 was 47.6 MB, from the os1 library; the cause of the 5.0 MB difference is not measured). ident-cut-paper: held 211.0 to 154.2 MB (-56.8), allocated 317.7 to 260.9 MB (-56.8).
The raster count does not change on these pages: the group of stage A does not come back.

### 13.9 Item 7 result: the raster gate (2026-12-04)

Change: `tools/ios/perf/raster-gate.py` with budgets in `tools/ios/perf/raster-budgets.json`.
It runs `raster-seconds.py` (no GPU, scale 3, 16 ms steps, `--in-flight 1`) on each page of
`tools/ios/layers-gate-pages.json` that has a budget, and checks three rules:

1. Rest (every page, no budget): no raster in a second at rest whose second before was also at
   rest (`restRastersAfterRest` = 0). A frame is at rest when the page's commands did not change
   and the op geometry (all op words except the raster id) is the same as in the frame before.
2. Steady (a page with `steadyFrom`): from `steadyFrom` to the end, at most
   `steadyRastersPerSecond` rasters in each second. Rule 1 cannot see the fault of 13.4 on the
   ident pages, because `boil` (step-end, infinite) changes the op geometry, so no second of
   those pages is at rest. `steadyFrom` is read from the page source: ident-sound 20 s (the end of
   its 20 s animations), ident-cut-paper 23 s (`hint`, 1 s from 22 s).
3. Allocated peak: `allocatedBytesPeak` with K=1 at or under `allocatedPeakMB`. Each budget is
   the build 12 value rounded up, and is fitted to that one library and page; the file says so.

`raster-seconds.py` also gets the model options of item 2 (`--size-class`, `--reuse`, `--fit`,
`--pool-mib`, 13.10) and the rest fields (`restFrames`, `atRest`, `restRasters`,
`restRastersAfterRest`).

Measured (`raster-gate.py --lib LIB`, Linux, 2026-12-04, about 25 s for each library):

| Library | Result | ident-sound allocated / held peak | ident-cut-paper allocated / held peak |
|---|---|---|---|
| build 12 (`wip/ios-build-12` 675643e26) | 10 pass, 0 fail (out of 10) | 310.2 / 216.2 MB | 317.7 / 211.0 MB |
| build 12 + item 1 (0d9f5eb18) | 10 pass, 0 fail (out of 10) | 257.6 / 163.6 MB | 260.9 / 154.2 MB |
| stage B with no opacity slot (the library of 13.4) | 7 pass, 3 fail (out of 10) | 318.9 / 225.2 MB | 322.1 / 215.4 MB |

The three failures of the stage B library: steady on ident-sound (seconds 20 to 29: 22, 4, 4, 7, 4,
4, 4, 6, 4, 5 rasters), steady on ident-cut-paper (seconds 23 to 29: 7, 4, 4, 4, 6, 4, 5), and the
allocated peak of ident-cut-paper (322.1 MB, budget 320). So the gate catches the fault of 13.4
(4 rasters each second while the page is steady). finite-animation (55 rasters with stage B, 5
with build 12) passes on all three: its extra rasters are in seconds that are not at rest.

Budgets (`allocatedPeakMB`): ident-sound 320, ident-cut-paper 320, finite-animation 14,
paint-write-reads 1. Not in the gate yet: lettering (0 rasters at scale 3, measured on build 12),
svg-gallery, timer-transitions and many-html (a `no-layers` fallback in the earlier runs of this
section), and the other pages of the set (not measured with this tool).

### 13.10 Item 2 result: the host reuses the textures that a frame releases (2026-12-04)

Change (`labs/demos/foafnaut/native-desktop/src/layers.rs`, host only; `gpu.rs` gets two switches
for `layers_run`):

- From `prepare` to the end of `encode_rasters` (or the start of `encode_composite`, or
  `refuse_frame`), the pool holds every texture that the frame drops: the textures of its
  `release` list, the old textures of rasters made again under their id, and evictions. A new
  raster of the frame takes one of them (`TexturePool::take_fit`). At the end of the hold the pool
  is trimmed to min(pool bound, room under the page cap), so with the default bound 0 the pool is
  empty after every frame. This holds for any page; no constant is fitted to a page.
- Size class `SIZE_CLASS_PX` = 1: a raster takes only a texture of its exact size. With a class N
  above 1, a raster takes the smallest texture that is at least its size and less than N px larger
  on each side, draws only its own corner (viewport and scissor; the clear covers the whole
  texture), and the composite quad covers the whole texture.
- `-BubblePopTexturePoolMiB` (and `FOAFNAUT_LAYERS_POOL_MIB`) set the bound of the same pool, as
  before. So there is one mechanism: the pool keeps textures for later frames up to its bound, and
  in a frame it keeps all that the frame drops.
- Comparison switches of `layers_run`: `FOAFNAUT_LAYERS_FRAME_REUSE=0` (the behaviour before this
  change) and `FOAFNAUT_LAYERS_SIZE_CLASS=N`.

Why the class is 1, not 256 (the form in the request):

1. Textures made at sizes rounded up to 256 px raise the allocated peak on every page in the model
   (table below): at the peak frames the held set grows, so reuse does not lower the peak, and the
   rounding adds bytes to every held texture (1795 x 2253 becomes 2048 x 2304, +16.7%).
2. Exact creation with reuse of a larger texture (best fit, less than 256 px larger) lowers the
   peak in the model, but it changes the composed picture. Measured (`layers_run`, item 1
   library, ident-sound, ident-cut-paper, finite-animation and paint-write-reads at scale 3 and 2):
   9 of 32 composite pictures differ from the run with no reuse, by 2 to 34 pixels (ident-sound at
   8, 15, 24 and 32 s at both scales, ident-cut-paper at 8 s at scale 2); the plain pictures do not
   differ (0 of 32). Cause: the contract composite shader (9.6) draws the whole texture with a
   linear filter, so where an op places a raster at a fraction of a pixel or scales it, the edge
   pixels mix with the transparent rest of the larger texture. A class above 1 needs a composite
   shader that samples only the raster's rectangle: an engine contract change, not done here.

Model (`raster-seconds.py`, scale 3, 16 ms steps, K=1, item 1 library; measured on Linux;
allocated peak / held peak in MB, then textures made of all rasters):

| Page | no reuse (before) | rounded to 256, reuse | exact, reuse in the frame (this change) | best fit < 256 px | best fit, pool 16 MiB |
|---|---|---|---|---|---|
| ident-sound (444 rasters) | 257.6 / 163.6, 444 | 261.6 / 169.8, 226 | 242.9 / 163.6, 372 | 243.1 / 164.1, 272 | 259.0 / 166.4, 185 |
| ident-cut-paper (451) | 260.9 / 154.2, 451 | 287.0 / 173.8, 244 | 246.3 / 154.2, 393 | 246.4 / 154.7, 287 | 259.1 / 155.2, 201 |
| finite-animation (5) | 13.1 / 12.8, 5 | 16.3 / 15.7, 5 | 13.1 / 12.8, 5 | 13.1 / 12.8, 5 | 13.1 / 12.8, 5 |
| paint-write-reads, HTML (3) | 0.6 / 0.6, 3 | 1.6 / 1.6, 3 | 0.6 / 0.6, 3 | 0.6 / 0.6, 3 | 0.6 / 0.6, 3 |

Commands: `raster-seconds.py --in-flight 1` with `--size-class 256 --reuse` (rounded),
`--size-class 1 --reuse` (this change), `--size-class 256 --reuse --fit` (best fit), and the same
with `--pool-mib 16`. Rounding with class 64 and 128 (also measured): ident-sound 246.9 and 255.8
MB, ident-cut-paper 254.8 and 263.5 MB. So this change gives 14.7 MB (ident-sound) and 14.6 MB
(ident-cut-paper) less allocated at the peak, 13 to 16% fewer textures made, and no change on the
two small pages (their rasters are not made again at the same size). The held peak does not
change. A 16 MiB pool makes fewer textures again, at +12.7 to +15.9 MB allocated at the peak in
the model, so its default stays 0.

Checks:
- Unit and GPU tests of `layers.rs` (lavapipe): 28 pass, 0 fail (out of 28). New:
  `take_fit_gives_the_smallest_texture_of_the_size_class`,
  `a_hold_keeps_the_textures_of_a_frame_above_the_bound`, and
  `a_frame_reuses_the_texture_that_it_releases` (default: an 8 x 8 raster takes the released 8 x 8
  texture, with the pool bound 0; class 8: a 6 x 6 raster in a reused 8 x 8 texture; pixels equal
  to the runs with no reuse). The two `tls::tests` failures of the whole `cargo test` (handshake
  deadline, unknown issuer) are in code that this change does not touch; they need network
  behaviour that this container does not give.
- Picture (`layers_run`, lavapipe, item 1 library, ident-sound, ident-cut-paper, finite-animation
  and paint-write-reads at scale 3 and 2, `FOAFNAUT_LAYERS_OUT`): this change against the run with
  no reuse: 0 of 32 composite pictures and 0 of 32 plain pictures differ by one byte. Gate pages
  with this change: scale 3, 3 pass, 1 fail (out of 4); scale 2, 4 pass, 0 fail (out of 4). The
  fail is finite-animation at 3,000 ms (row 122 px); the run with no reuse fails the same sample,
  and build 12 does too (https://github.com/danbri/factoidal-core/issues/1396, finite-animation:
  one edge row at scale 3).
- Textures made by the host in those runs (made / taken from the pool): scale 3 ident-sound 375 /
  0 before, 319 / 56 after; ident-cut-paper 125 / 0 before, 107 / 18 after; scale 2 ident-sound
  277 / 0 before, 260 / 17 after; ident-cut-paper 75 / 0 before, 74 / 1 after; finite-animation and
  paint-write-reads 5 and 3, no reuse, at both scales.
- Runs: 03:25 to 03:50 UTC (best fit and no reuse), 04:03 to 04:15 UTC (this change).

### 13.11 Held bytes at rest on the page of the app (2026-12-04)

Phone, build 11 (record section 9.22 of the frame path record): `textureBytes` at rest 100,816,904
B against 33,870,820 B on build 10. Model (`raster-seconds.py` with a dump of the held set at the
end of the run; ident-sound, scale 3, 16 ms steps, 35 s, `--in-flight 1`; measured on Linux):

| Library | held at rest (17 to 35 s) | rasters held | rasters held with no op |
|---|---|---|---|
| build 10 (os1) | 33,870,820 B | 23 | 0 |
| build 12 (os2, stage B) | 100,821,736 B | 44 | 21 (66,950,916 B) |
| build 12 + item 1 (0d9f5eb18, section 13.8) | 33,870,820 B | 23 | 0 |

Cause (measured): the 21 extra rasters of build 12 belong to layers that have no op at rest: their
opacity is 0 at the end of their animation (the four 1214 x 258 bands `@2.1.9.1.3.{1,3,5,7}.0`, last
op opacity 0.0001 to 0.0009 at 2.4 to 3.1 s), or their op goes at the end of a scene (last op
opacity 1; a layer above them goes to opacity 0 or the layer leaves the view; which of the two is
not split here) (`paint33`,
`paint73`, `paint75`, `paint91`, `paint201`: 11.3 to 13.7 MB each, full-page groups of earlier
scenes; `paint209`, `paint213`, `paint225`, `paint229`, `paint234`, `paint239`; the six 182 x 182 groups `@2.1.9.5.3.1.0.1.0.0.0.1.{0..5}`).
Rule 4 of section 10 kept the raster of a layer with no op. On build 10 they went anyway: build 10
made a new layout serial at most frames (55 serials by 15.2 s, the os1 regression of the frame path
record), and a raster of an old serial that no op of the new serial uses was released. os2 removed
those layouts (4 serials in the run), so rule 4 kept the 21 rasters to the end. Item 1 replaces
rule 4: these rasters are released in the frame where their op goes. No other change is needed for
this number: with item 1 the held set at rest is the build 10 set, byte for byte.

The 33.9 MB that stays (item 1 library, every raster drawn by an op of the last frame):

| Rasters | Layer | Size (px) | Bytes | Op changes after 30 s | Why it is a layer at rest |
|---|---|---|---|---|---|
| 2 | root (two slices, below and above `paint247`) | 1208 x 2336, 1008 x 2322 | 20,649,856 | no | the root |
| 1 | `paint247` (group under the camera group `paint31`, transform and opacity slots) | 1208 x 2337 | 11,292,384 | no (last change 15.7 s) | parent of the 12 layers below, whose ops change after 30 s; its content is painted between them |
| 4 | `paint257`, `paint278`, `paint299`, `paint320` (groups under `paint247`, transform slot) | 278 to 282 square | 1,247,712 | yes (34.8 to 35.0 s) | animations that do not end (boil, nict, idlehop) |
| 8 | `paint264` ... `paint334` (groups in the four above, transform slot) | 62 x 62 | 123,008 | yes (28.9 to 34.9 s) | animations that do not end |
| 8 | `paint339` ... `paint369` (groups under `paint247`, transform and opacity slots) | 100 to 137 wide | 557,860 | no (last change 17.4 to 18.1 s) | finished animations; 0.56 MB, not changed here |

So the target of the coordinator (at rest not above 33.9 MB) is met by item 1. A further step (put
a layer whose animations have all ended back into its parent raster) could save at most the 0.56 MB
of the last row: `paint247` has child layers that move after 30 s, and the root raster does not get
smaller when it takes `paint247`'s content (estimate from the sizes above, not measured).

Checks with the item 1 library:
- Raster gate (`tools/ios/perf/raster-gate.py`, check 4 is new: held at rest under `restHeldMB` from
  `restFrom`): item 1 library 14 pass, 0 fail (out of 14); build 12 library 13 pass, 1 fail (out of 14): ident-sound held at rest 100.8 MB, budget 34 MB.
  Budgets (measured, rounded up; fitted to each page): ident-sound 34 MB from 20 s (33.87),
  ident-cut-paper 25 MB from 23 s (24.77; build 12 is the same), finite-animation 13 MB from 3 s
  (12.06), paint-write-reads 1 MB from 6 s (0.60).
- A later change after rest (`gpu::layers_run`, lavapipe, a page set in the session scratch area
  with the `actions` field of `layers-gate-pages.json`): ident-sound, a tap on the "Sound: on" chip
  at 30 s (text and state change: plain pictures at 29.5 and 30.6 s differ in 30,870 bytes) and a tap
  on the picture at 31 s (the story starts again); samples 29.5, 30.2 and 30.6 s by rule exact, 31.2,
  31.6, 32.6 and 34 s by rule edges. ident-cut-paper: a tap on the picture at 31 s; 30.6 s exact,
  31.2 and 32.6 s edges.
  - Scale 3: 2 pass, 0 fail (out of 2); largest share 0.19%, longest row 23 px (ident-sound) and
    0.19%, 22 px (ident-cut-paper). Fallback frames: 22 for each page (`isolation`).
  - Scale 2: 2 pass, 0 fail (out of 2); largest share 0.28%, longest row 15 px (ident-sound) and 0.28%, 14 px (ident-cut-paper). Fallback frames: 22 for each page (`isolation`).
- Runs: taps scale 3 04:34:57 to 04:43:57 UTC, scale 2 05:08:13 to 05:16:26 UTC; raster gate 05:16 to 05:17 UTC (no GPU; the machine load was 7.8 from other work, which does not
  change these counts).
- Picture gate of the page set (both ident pages, both scales): section 13.8 (item 1 library): 2
  pass, 0 fail (out of 2) at each scale.

### 13.12 Issue 1396: the edge row of finite-animation at scale 3 (2026-12-04)

https://github.com/danbri/factoidal-core/issues/1396 (finite-animation: at rest at scale 3 one edge
row of 122 px differs from the plain picture, largest difference 120).

Cause (measured: `raster-seconds.py` with a dump of the ops at 2,992 and 3,008 ms, item 1 library,
scale 3, and a list of the differing pixels of the `layers_run` pictures):
- The run makes 5 rasters: `new` 4 (root 1208 x 2336; the slide rect `@1.1.1` 578 x 458 at op scale
  0.5025; the rotated group `late` (`paint20`) 542 x 122 at op scale 0.5025; the fade circle
  `@1.1.3` 244 x 244) and `settle` 1 (the slide rect again, 293 x 232, op scale 1, at 2,000 ms).
- At 3,000 ms the settle raster has replaced the motion raster of the slide rect. The group `late`
  has no settle raster: its op is a rotation (affine [0.4352, 0.2512, -0.2512, 0.4352, 411.38,
  793.96]), and `settles` asks for a uniform scale and a translation. So its 2x raster of the motion
  is composed at rest. This is permitted and is not the defect.
- The differing pixels are row 904 only, x 480 to 601: the part of `late` that crosses the bottom
  edge of the SVG viewport. That edge is at 904.5 px (300 user units x 3.015). The op's scissor is
  [0, 0, 1206, 905]: `scissorOf` rounds a clip edge outward (`ceil`). The plain picture draws row 904
  half covered (229, 189, 138); the composite drew it in full (214, 138, 46). At scale 2 the edge is
  at 603 px, a whole pixel, so the sample passes.

Fix (`WebLayers.lean`, commits 9b1b80183 and b997522b2): `edgeWord` puts in op word 15, for the
first and last column and row of the scissor, 255 x (1 - coverage of that pixel by the clip). The
composite shader (`shaderVersion` 2) multiplies the sample of those pixels by their coverage. A clip
on whole pixels gives word 15 = 0, so frames with such clips do not change. `replay-frame-loop.py`
(CPU composite) and the test copy of the shader in `layers.rs` follow. The expected failure of the
3 s sample is removed from `layers-gate-pages.json` in the same commit. Limit: when a scissor is one
pixel wide or high, the two bytes of that axis multiply, which is not the exact coverage.

Checks (library of b997522b2, lab build with `tools/buildslot.sh -p 2`, 281 s):
- Picture gate (`gpu::layers_run`, lavapipe, `layers-gate-pages.json` with no expected failure):
  - Scale 3: finite-animation, ident-sound, ident-cut-paper: 3 pass, 0 fail (out of 3).
    finite-animation: largest share 0.007%, longest row 3 px (before: row 122 px, the expected
    failure). ident-sound 0.19%, 23 px; ident-cut-paper 0.03%, 23 px: the values of the item 1
    library (section 13.8), so the edge word changes nothing on the page of the app.
  - Scale 2: 3 pass, 0 fail (out of 3). finite-animation 0.011%, 2 px; ident-sound 0.27%, 20 px;
    ident-cut-paper 0.06%, 20 px (item 1 library: the same).
  - Fallback frames: 22 on ident-sound (`isolation`), 0 on the other two, at each scale.
  - Runs: scale 3 05:26:51 to 05:37:21 UTC, scale 2 05:41:11 to 05:45:51 UTC.
- `layers.rs` tests with the GPU tests (lavapipe): 28 pass, 0 fail (out of 28); the naga check of
  the version 2 shader text is one of them.
- `test_gate_pages.py`: 68 pass, 0 fail (out of 68). `raster-gate.py`: 14 pass, 0 fail (out of 14).
  `test_layers_hidden_release.py` (CPU composite with the edge word): 10 pass, 0 fail (out of 10).
- A host that holds the version 1 shader text sends `compositeShaders` 1; the engine then sends
  the version 2 texts with the next frame (contract 9.6). No host change.

### 13.13 Ordinary browser frames (5 December 2026, browser integration checkpoint)

The [browser integration record](2026-12-05-browser-compositor-integration.md)
states the model, proposed lemmas and test boundary before extending this path
to ordinary browser chrome and native hit frames. A separate internal view
identity distinguishes chrome and scroll changes under one layout serial;
the public raster serial and v1 wire contract remain unchanged. Desktop and
UIKit share frame transport, and a successful-presentation receipt controls
whether `compositeSame` may skip drawing. Selection, Find, splash and existing
isolation/clip/resource fallbacks retain the plain path. The
[validation record](../20261205-browser-compositor-validation.md) reports the
source-matched 20-root build, 87 passing browser runtime tests, CPU picture
comparisons, paired call measurements and platform compiler results. Those
measurements do not establish a new frame rate or installed browser acceptance.

## 14. Scroll as a composite of fixed rasters (2026-12-07)

Owner, 2026-12-07, verbatim, on the iPhone: "Scrolling is juddery especially when left to ineria
ie after a rapid touch event or series." Work: https://github.com/danbri/factoidal-core/issues/1473.

Cause, measured (Linux, library of `d89cb3046`, `tools/ios/fixtures/long-text.html`, scale 3,
402 x 874 points, 8 points a frame, `replay-frame-loop.py --scroll-step 8 --step 16`): every scroll
frame of a page with no paint target is a plain frame. The layout is kept, but the scene of the
view is made, culled, tiled and sent again: render median 104.9 ms, maximum 131.8 ms for each frame
(`status.html`: 86.6 ms while it moves). With `compositeLayers: 1` the frame falls back with
`no-layers`. So each step of a fling is about 100 ms of engine work on the main thread.

Change (branch `wip/1473-scroll`): with `compositeLayers: 1`, a shell, `nativeScroll: true`, no
paint target, no marks and no page canvas, the engine answers a composite frame of fixed rasters
(`WebLayers.fixedFrameOf`, `WebDocument.scrollFixedItems`):

1. The page as tiles of up to 1,024 rows (`WebLayers.tileRowsFor`: inside the layer cap), each the
   `pageLayer` of its rows (the nodes of the band of a layers answer). Tile `k` is drawn at row
   `top + k·rows − scroll` with the page area as its scissor. The tiles of the view are drawn; one
   tile before and one after (only the one in the direction of `wheelMotion` while it moves) are
   held, and a tile ahead is made only in a frame that makes no other raster.
2. The thumb of the scroll indicator (`WebShell.scrollThumb`, `scrollThumbNodes`;
   `scrollIndicator_thumb` states that the plain indicator is these nodes at that place).
3. The chrome (`chromeLayer`), keyed by the shell without its scroll.

A raster is named by a key of what its scene reads (tile: layout number, width, tile rows, tile;
chrome: the shell without its scroll, width, mapping, fonts). A frame whose only change is the
scroll names the same rasters: no scene is made, only the op rows change. Every held raster that no
key names is released. The layout sections of such a frame (native links: no links in them) are
kept by the layout number (`fixedLayoutKept`). The rubber band of the iOS conventions
(`WebHistory.rubberBand`, section 3a of `2026-12-03-foafnaut-ios-browser-foundation.md`) moves
the tiles by `overscrollShown` rows.

Not changed: a page with a paint target (animations) keeps `frameOf` and the plain path, so it
scrolls as before and shows no rubber band; selection, find and the splash fall back (`marks`).
Tiles do not prefetch more than one tile; at 1,024 rows (341 points at scale 3) a fast fling at
3,000 points a second needs a new tile about every 7 frames at 60 Hz.

Measured (Linux, 4 vCPU shared with three other Lean builds, load about 25; same page and size,
`replay-frame-loop.py --scroll-step 8 --step 16 --wheel --native-links --composite`, 40 frames;
library of `d89cb3046` against the library of this branch, commit 5188c2b48):

| | first frame | render p50 | p90 | max | frames above 16 ms (of 39) |
|---|---|---|---|---|---|
| before (plain, `no-layers`) | 626 ms | 176.1 ms | 223.2 ms | 313.7 ms | 39 |
| after (fixed composite) | 809 ms | 1.5 ms | 5.8 ms | 65.2 ms | 2 (new tiles) |

`status.html`: max render 280.6 ms before, 0.3 ms after. The first frame makes 3 tiles and the
chrome (3,072 rows for a view of 2,557). Textures held: 20.1 MB (4 tiles of 4.9 MB, chrome, thumb).

Picture check (`--composite-check 7`, scroll step 40, 5 frames): the CPU composite of the rasters
against the CPU plain frame differs by more than 8 levels in 5.2% to 5.4% of pixels, by more than
16 in 1.9%, by more than 64 in 110 to 135 pixels (0.004%). The differences are text and line edges
in the chrome and the page alike, also at scroll 0: the CPU reference of a layer raster
(`NativeSVG.Scene.rgbaLayer`) averages all sample offsets at each pixel, the plain CPU frame
samples adaptively (doc of `rgbaLayer`). A wrong tile row would give large differences in whole
rows. Not checked: the GPU picture (Metal) on the phone, and the gate rule of section 11.8 on this
page (it needs the GPU compare).


### 14.1 Tiles ahead of a fling, made on worker tasks (2026-12-07)

Work: https://github.com/danbri/factoidal-core/issues/1473. The fling is now a Lean decision
(`WebHistory.flingStep`, section 3a of `2026-12-03-foafnaut-ios-browser-foundation.md`); each
step answers the travel still to come (`remaining`), and the next frame sends it as
`flingRemaining`.

Cost of one scroll tile, measured (Linux, library of `abff4bf09`, `long-text.html`, scale 3,
1,206 pixels wide, load about 4.5): a tile of 1,024 rows 70 to 88 ms; of 512 rows 52 to 74 ms; of
256 rows 40 to 62 ms. The cost follows the rows that the tile scene keeps: the tile and
`bandMargin` (512 rows) above and below it (`pageLayer`, `nearNodes`). So smaller tiles do not
bring a tile under one frame, and a tile ahead made in a frame of its own (the rule before this
change) is still a frame of 60 to 90 ms; holding more tiles ahead only moves those frames to the
start of the fling.

Change:

1. `WebLayers.scrollTiles` holds the tiles that cover `flingRemaining` rows past the view in the
   direction of motion, at least 1 and at most `maxAheadTiles` (3, at most 3 x 4.9 MB of
   textures at 1,206 pixels wide). Theorem `scrollTiles_ahead_le`.
2. `fixedFrameOf` makes the sections of a tile ahead on a worker thread (`Task.spawn` of
   `fixedSections`), at most one started in each frame and only in a frame that makes no drawn
   raster. A frame that draws the tile takes the result (`Task.get`). The task's closure holds the page
   scene; the runtime marks all objects that a task can reach as shared between threads, once for
   each page (see the costs below). With no worker threads (wasm32) the task runs at its start, as the rule
   before did. With `cpu` (tests) the rule before is kept.

Measured with the fling of the iOS host (`replay-frame-loop.py --wheel --native-links --composite
--step 16 --pace`, 160 frames, release speed 3 points per ms down the page, the engine's
`flingStep` motions recorded once with `--fling-record` and replayed to each library with
`--fling-replay`; `--pace` starts each frame 16 ms after the last, as a display link does):

| run | render p50 | p90 | max | frames above 16 ms (of 159) |
|---|---|---|---|---|
| before (`abff4bf09`), run 1 | 3.0 ms | 3.6 ms | 106.2 ms | 6 (frames 1, 3, 13, 26, 50, 157: one tile each) |
| before, run 2 | 3.0 ms | 5.5 ms | 125.6 ms | 6 |
| tasks (landed), run 1 | 4.8 ms | 9.1 ms | 149.3 ms | 3 (frames 1, 3, 92) |
| tasks (landed), run 2 | 4.6 ms | 5.6 ms | 67.1 ms | 2 (frames 1, 3) |

The frames that draw a new tile (13, 26, 50) went from 66 to 113 ms to 3 to 8 ms. Two costs
remain in that build: frame 1 (61 to 66 ms), where the first task started and the runtime marked
the whole page scene as shared; and frame 3, where the fling reaches the first tile ahead 2 frames
after its task started (the fling starts at the page's first frame in this replay; after a pan
the tiles ahead are started during the pan). The median went up by about 1.5 ms (atomic reference
counts on the shared objects).

Variant not landed: the tile scene made on the main thread and only it given to the task
(`{scene with glyphRuns := #[], links := #[]}`). Measured the same way (load 4.3, two runs): each
frame that started a task cost 36 to 83 ms (frames 1 to 5), because each start then makes the
tile's node list on the main thread and marks a new part of the page as shared; 8 frames above
16 ms against 6 before. The landed form pays the walk of the page once.

Open: the first task of a page (61 to 66 ms on this VM), and the median cost of the shared
objects; a fling that reaches a tile less than about 3 frames after its task started still waits
for it. Not measured on the phone.

### 14.2 A frame does not wait for a tile (2026-12-09)

Work: https://github.com/danbri/factoidal-core/issues/1495 (moto g06: scroll frames of 285 to
572 ms on the new tab page, build cb4f59ee6a). Section 14.1 left one wait: a frame that draws a
tile whose task has not ended takes it with `Task.get`, and a drawn tile with no task is made in
the frame.

Change: before each request the engine's IO entry reads which tile tasks have ended
(`WebLayers.markReady`, `IO.hasFinished`, which does not wait). When the host has shown a frame
of the page's layout (`Fixed.group`, `State.shownGroups`), a drawn tile that is not ready is not
drawn in this frame: its task starts if it has none, and a later frame draws it. The clear colour
shows in its place (white; the page background is not used yet), as WebKit and Chrome show an
empty area while a tile is not ready. The answer gives `compositeDeferred` (tiles not drawn) and
`compositeWaited` (drawn tiles that the frame made or waited for). The first frame of a layout
still makes its tiles. The logical model (`Id`) does not run `markReady` and keeps the rule of
14.1. Check: `#guard readyRun` in `WebLayers.lean`; frame budget page `long-text-fling-android`
(`scrollTileWaitFrames` and `scrollFallbackFrames`, budget 0).

Measured (Linux, 4 vCPU, load about 1; `long-text.html` at 377 x 794 points, scale 1.91, the moto
g06 view; `replay-frame-loop.py --composite --wheel --native-links --fling -6 --step 16 --pace`,
160 frames; libraries of cac85108 and of this change, two runs each):

| | render p50 | frames above 16 ms after frame 1 | tile frames deferred |
|---|---|---|---|
| before, runs 1 and 2 | 2.34, 2.30 ms | frame 3: 66 ms, 71 ms (a tile wait) | 0, 0 |
| after, runs 1 and 2 | 2.38, 2.16 ms | none; frame 6: 36 ms (no raster made) | 6, 8 |

Not the cause of the moto defect, as far as Linux shows: the new tab page is 3 tiles high (2,600
rows at scale 1.91), its first frame makes all of them, and a fling or touch swipes with the moto
fields give no engine frame above 2.2 ms after the first and no layout. The long phone frames
are probably in a host stage (pipeline creation, upload, acquire or present on the Mali-G52); the
`bubblepopFrameSplit` lines of the phone run name the stage. Open on issue 1495.
