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
the frame, over the layer's bounds). Estimate for the ident page at scale 3, not measured: 25
to 40 MB. Stage 0 gives the count.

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

- The layer, slice, byte and raster numbers are estimates until stage 0 runs.
- The GPU cost of a composite pass on the phone, and the cost for each pixel of a layer raster
  with the shader that has no group stack.
- Whether the SVG viewport puts a `.clipped` node around all layers of the ident page.
- The phone's largest texture dimension.
- The cost of `valuesAt` on the phone.
- That `nodeAt` gets `timelineMs` from the host.
- The first frame rasters every layer: an estimate of 300 to 450 ms of GPU time at 44 ns for
  each pixel. Not measured; a later stage can spread the rasters over frames.
