import WebLayerCount
import WebRenderSVG

/-! # WebLayers: a frame as layer rasters and composite ops (stage 1 of the compositor layers)

Stage 1 of `docs/designissues/2026-12-03-gpu-compositor-layers.md` (issue
https://github.com/danbri/factoidal-core/issues/1383). The wire contract is section 9 of that
record (version `lean-composite-v1`). Only a request with `compositeLayers: 1` reaches this
module; every other request gets today's packet.

For one frame the engine:

1. splits the layout's scene tree into layers (`Rendering.Layers.split`, kept for each layout
   serial), with the paint targets of the layout as the layers (`WebLayerCount.isLayer`);
2. makes the composite plan of the frame's values (`Rendering.Layers.frame`);
3. checks the fallback rules of record section 9.7 (any one gives today's packet);
4. for each op, finds a raster that the host holds and that is valid for the op
   (`Rendering.Layers.valid`), or makes a new one: the slice's leaves, under their wrappers below
   the layer, as a scene of their own in the raster's pixels, through `WebPaint.cull` and
   `WebRenderSVG.toScene`, with the transparent shaders;
5. writes the composite section: one record of 16 words for each op.

A raster's region and scale follow record section 8.1. A layer that does not move (the root,
and every layer with no animated transform) is rastered at the op's own scale with the window
that the frame needs: the slice's bounds (approximate, `leafBounds`) inside the inverse of the
viewport. A moving layer is rastered at the scale step of record section 3.3 (`scaleStep`), with
the viewport widened by `marginPx` target pixels and the region snapped outward to `gridPx`
raster pixels, cut to the bounds. A held raster is kept while its region contains the window the
frame needs and its scale is valid. Each raster has one transparent pixel on each edge.

The layer's own opacity and the static opacity scopes at or above the layer are in the op's
opacity (or in an isolation group, which is a fallback in stage 1); the sub-scene keeps only the
scopes below the layer. -/
namespace WebLayers
open L4Factoidal L4Factoidal.Rendering L4Factoidal.Rendering.Layers

/-- The version of `rasterWgsl`, `rasterGroupedWgsl` and `compositeWgsl` (request field
`compositeShaders`). -/
def shaderVersion : Nat := 1

/-- The group stack of the grouped raster shader (contract 9.5). -/
def groupedDepth : Nat := 8

/-- The texture dimension that WebGPU guarantees on every adapter (WebGPU default limits,
`maxTextureDimension2D`). -/
def defaultTextureDimension : Nat := 8192

/-- Stage 1: the bytes of one raster (a 2048 × 2048 `rgba8unorm` texture). Fitted on one page:
the ident page (`tools/ios/pages/foafnaut-ident-sound-noconv.html`) at scale 3, where moving layers
of 31 to 53 MB fell back on every frame (record section 8.1). The host's `layerBytes` lowers it. -/
def layerCap : Nat := 16 * 1024 * 1024
/-- Stage 1: the bytes of all rasters of a frame. Fitted on one page: what the ident page
(`tools/ios/pages/foafnaut-ident-sound-noconv.html`) needs at scale 3, at most 256 MB (record
section 8.1). The host's `pageBytes` and the default policy (section 8.6) lower it. -/
def pageCap : Nat := 256 * 1024 * 1024
/-- The margin around the viewport of a moving layer's region, in target pixels, and the grid of
its region in raster pixels (record section 8.1). Fitted on one page: the margin was chosen from a
simulation of the ident page (`tools/ios/pages/foafnaut-ident-sound-noconv.html`, record section
8.3); no other page has been measured. -/
def marginPx : Float := 256

/-- The key of an op's viewport window in `State.views`. -/
def viewKey (name : String) (slice : Nat) : String := name ++ "#" ++ toString slice

/-- Record section 8.3, margin rule: the margin of a moving layer's new raster, in target pixels,
is `marginPx` or 4 times the motion of the viewport window in the layer since the last composite
frame (the largest move of a side, in target pixels at scale `σ`), whichever is larger. The
candidates of section 8.1 then cut a raster above the layer cap.
Says: a window that moved by `d` target px gets a margin of at least `4 d`. Does not say: that
the next frames stay inside it (a motion that speeds up can leave it). -/
def marginOf (prev : Option WebHit.Bounds) (view : WebHit.Bounds) (σ : Float) : Float :=
  match prev with
  | none => marginPx
  | some (a0, b0, a1, b1) =>
    let (x0, y0, x1, y1) := view
    let d := max (max (a0 - x0).abs (b0 - y0).abs) (max (a1 - x1).abs (b1 - y1).abs)
    max marginPx (4 * d * σ)
def gridPx : Float := 64

/-- The composite shader of contract section 9.6. -/
def compositeWgsl : String :=
  "struct Op { w : array<vec4<u32>, 4> };\n" ++
  "struct Size { v : vec4<f32> };\n" ++
  "@group(0) @binding(0) var layerTexture : texture_2d<f32>;\n" ++
  "@group(0) @binding(1) var layerSampler : sampler;\n" ++
  "@group(0) @binding(2) var<uniform> op : Op;\n" ++
  "@group(0) @binding(3) var<uniform> size : Size;\n" ++
  "struct Out { @builtin(position) position : vec4<f32>, @location(0) uv : vec2<f32> };\n" ++
  "@vertex fn vs_composite(@builtin(vertex_index) i : u32) -> Out {\n" ++
  "  var corners = array<vec2<f32>, 6>(vec2(0.0, 0.0), vec2(1.0, 0.0), vec2(0.0, 1.0),\n" ++
  "                                    vec2(0.0, 1.0), vec2(1.0, 0.0), vec2(1.0, 1.0));\n" ++
  "  let corner = corners[i];\n" ++
  "  let u = corner.x * size.v.z;\n" ++
  "  let v = corner.y * size.v.w;\n" ++
  "  let a = bitcast<f32>(op.w[0].z); let b = bitcast<f32>(op.w[0].w);\n" ++
  "  let c = bitcast<f32>(op.w[1].x); let d = bitcast<f32>(op.w[1].y);\n" ++
  "  let e = bitcast<f32>(op.w[1].z); let f = bitcast<f32>(op.w[1].w);\n" ++
  "  let x = a * u + c * v + e;\n" ++
  "  let y = b * u + d * v + f;\n" ++
  "  var out : Out;\n" ++
  "  out.position = vec4<f32>(2.0 * x / size.v.x - 1.0, 1.0 - 2.0 * y / size.v.y, 0.0, 1.0);\n" ++
  "  out.uv = corner;\n" ++
  "  return out;\n" ++
  "}\n" ++
  "@fragment fn fs_composite(input : Out) -> @location(0) vec4<f32> {\n" ++
  "  return textureSample(layerTexture, layerSampler, input.uv) * bitcast<f32>(op.w[2].x);\n" ++
  "}\n"

/-- A raster sent to the host. `region` is in layer content units; `width` and `height` are the
texture's, with the edge pixels. -/
structure Raster where
  id : Nat
  serial : Nat
  layer : Nat
  slice : Nat
  step : Int
  scale : Float
  /-- Made at the op's own scale (a layer that does not move): kept only at that scale. -/
  exact : Bool := false
  region : Rect
  width : Nat
  height : Nat
  grouped : Bool
  /-- The name of the layer (`LayerId.name`); a raster of a new layout is looked for only among
  the rasters of a layer with the same name. -/
  name : String := ""
  /-- The scene sections of the raster's sub-scene (data, tiles), as sent. A raster of another
  layout serial is used again only when the sub-scene of the new layout gives the same bytes. -/
  data : ByteArray := .empty
  tiles : ByteArray := .empty

def Raster.bytes (r : Raster) : Nat := r.width * r.height * 4

/-- What the engine keeps between frames. -/
structure State where
  nextId : Nat := 1
  /-- The rasters sent and not released. -/
  held : Array Raster := #[]
  /-- The layer tree of the last layout, by its serial. -/
  tree : Option (Nat × LayerTree) := none
  /-- The layout serial of the last frame (composite or not). -/
  lastSerial : Option Nat := none
  /-- The composite section, width and height of the last composite frame. -/
  lastFrame : Option (ByteArray × Nat × Nat) := none
  /-- The viewport window of the last composite frame in each op's content units, by layer name
  and slice (`viewKey`): the motion of the window gives the margin of a new raster (section 8.3). -/
  views : Std.TreeMap String WebHit.Bounds := {}
  /-- The layers whose raster the host refused (`compositeRefused`), with the layout serial;
  cleared by a new serial (record section 8.5). -/
  refused : List (Nat × Nat) := []

instance : Inhabited State := ⟨{}⟩

/-- The inputs of one frame. -/
structure Input where
  scene : Scene
  plan : WebPaint.Plan
  values : Std.TreeMap Nat (Transform × Option Float)
  serial : Nat
  width : Nat
  height : Nat
  /-- Device pixels per CSS pixel (`zoomUnit / 100`). -/
  deviceScale : Float
  hostHas : List Nat := []
  shaders : Nat := 0
  /-- `layerLimits.textureDimension`. A host that does not send it gets 8192, the
  `maxTextureDimension2D` that WebGPU guarantees on every adapter (WebGPU §3.6.2, default limits).
  Until 2026-12-03 the default was 16384, the value of the iPhone's Metal device. -/
  maxDim : Nat := defaultTextureDimension
  /-- The host's budgets (`layerLimits.layerBytes`, `.pageBytes`); the engine uses the smaller of
  each and its own cap. -/
  layerBytes : Option Nat := none
  pageBytes : Option Nat := none
  /-- `compositeRefused`: raster ids of the last reply that the host could not make. -/
  refusedIds : List Nat := []
  /-- The host's state for the default policy (record section 8.6): `memoryAvailableBytes`,
  `memoryWarning`, `lowPowerMode`, `thermalState` (0 to 3). -/
  memoryAvailable : Option Nat := none
  memoryWarning : Bool := false
  lowPowerMode : Bool := false
  thermalState : Nat := 0
  marks : Bool := false
  /-- `compositeCpu: true` (tests): each new raster also carries its CPU pixels
  (`NativeSVG.Scene.rgbaLayer`, premultiplied RGBA) as `pixelsSection`. -/
  cpu : Bool := false

/-! ## Bounds, clips and the sub-scene -/

/-- The bounds of a leaf in its owner layer's content units, widened for strokes: a miter join
reaches `miterLimit / 2` stroke widths from the vertex (SVG 2 §13.5.5), and every other join and
cap reaches less than 2 stroke widths. Before 2026-12-03 the pad was 2 stroke widths for every
miter limit, which is the reach of the initial limit 4 only. -/
def leafBounds (layers : Array Layer) (l : Leaf) : Option WebHit.Bounds :=
  let p := l.item.primitive
  (WebHit.geometryBounds p.geometry).map fun (x0,y0,x1,y1) =>
    let pad := match p.style.stroke with
      | .none => 0
      | _ => max 2 (p.style.miterLimit / 2) * p.style.strokeWidth
    let b : WebHit.Bounds := (x0-pad,y0-pad,x1+pad,y1+pad)
    let paintLayer := ((layers[l.owner]?).map (·.form == .paint)).getD false
    let b := if paintLayer then b else WebHit.Bounds.through p.transform b
    l.wrapsRev.foldl (fun b w => WebHit.Bounds.through w.transform b) b

def sliceBounds (lt : LayerTree) (start count : Nat) : Option WebHit.Bounds :=
  (List.range count).foldl (fun (acc : Option WebHit.Bounds) i =>
    match (lt.leaves[start+i]?).bind (leafBounds lt.layers) with
    | some b => some ((acc.map (·.union b)).getD b)
    | none => acc) none

/-- The leaf as a node in its owner layer's content units: under the wrappers below the layer;
for a `.paint` layer with no transform and opacity (they are the op's); the opacity scopes at or
above the layer left out (they are the op's, or an isolation group). -/
def leafNode (lt : LayerTree) (l : Leaf) : Node :=
  let layer := (lt.layers[l.owner]?).getD default
  let p := l.item.primitive
  let p := if layer.form == .paint then {p with transform := identity, opacity := 1} else p
  let p := if l.owner == 0 then p else
    {p with opacityScopes := p.opacityScopes.filter fun s => !(s.path.isPrefixOf layer.id.path)}
  l.wrapsRev.foldl (fun n w => match w with
    | .group gid t => .group gid t [n]
    | .clipped gid t clip => .clipped gid t clip [n]) (.paint {l.item with primitive := p})

/-- The sub-scene of raster `r`: the slice's leaves in the raster's pixels. -/
def subScene (lt : LayerTree) (r : Raster) : Scene :=
  let (x0,y0,_,_) := r.region
  { width := r.width, height := r.height,
    mapping := {sx := r.scale, sy := r.scale, tx := 1, ty := 1, minX := x0, minY := y0,
                viewportWidth := Float.ofNat r.width, viewportHeight := Float.ofNat r.height},
    tree := ((List.range' r.slice (sliceCount lt r)).filterMap fun i => (lt.leaves[i]?).map (leafNode lt)) }
where
  sliceCount (lt : LayerTree) (r : Raster) : Nat :=
    ((lt.layers[r.layer]?).bind fun l => (l.slices.find? (·.1 == r.slice)).map (·.2)).getD 0

/-- The affine from raster pixels to target pixels for an op at `m` (layer content to target). -/
def textureToTarget (r : Raster) (m : Transform) : Transform :=
  let (x0,y0,_,_) := r.region
  let k := 1 / r.scale
  Math.Affine2.compose .float m ⟨k,0,0,k,x0-k,y0-k⟩

/-- The scissor of a layer in target pixels: the clips of the layer and of the layers above it
(`CompositePlan.clips`), each axis-aligned; `none` when no clip applies. -/
def scissorOf (lt : LayerTree) (plan : CompositePlan) (width height : Nat) (layer : Nat) :
    Option (Nat × Nat × Nat × Nat) := Id.run do
  let mut chain : List Nat := []
  let mut at_ := layer
  for _ in [:lt.layers.size] do
    if at_ == 0 then break
    chain := at_ :: chain
    at_ := ((lt.layers[at_]?).map (·.parent)).getD 0
  let rects := plan.clips.toList.filter (fun c => chain.contains c.layer) |>.map fun c =>
    WebHit.Bounds.through c.matrix (c.clip.x, c.clip.y, c.clip.x + c.clip.width, c.clip.y + c.clip.height)
  if rects.isEmpty then return none
  let W := Float.ofNat width
  let H := Float.ofNat height
  let (x0,y0,x1,y1) := rects.foldl (fun (r : WebHit.Bounds) b =>
    (max r.1 b.1, max r.2.1 b.2.1, min r.2.2.1 b.2.2.1, min r.2.2.2 b.2.2.2)) (0,0,W,H)
  let nat := fun (f : Float) (hi : Float) => (max 0 (min hi f)).toUInt64.toNat
  let a := nat x0.floor W
  let b := nat y0.floor H
  return some (a, b, max a (nat x1.ceil W), max b (nat y1.ceil H))

/-! ## The composite section -/

@[inline] private def pushU32 (bytes : ByteArray) (w : UInt32) : ByteArray :=
  ((bytes.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8 |>.push (w >>> 24).toUInt8
@[inline] private def pushF32 (bytes : ByteArray) (x : Float) : ByteArray :=
  pushU32 bytes x.toFloat32.toBits

/-- One op record of 16 words (contract 9.6). -/
def opRecord (bytes : ByteArray) (rasterId : Nat) (m : Transform) (opacity : Float)
    (scissor : Option (Nat × Nat × Nat × Nat)) (slice : Nat) : ByteArray :=
  let b := pushU32 (pushU32 bytes 1) rasterId.toUInt32
  let b := pushF32 (pushF32 (pushF32 (pushF32 (pushF32 (pushF32 b m.a) m.b) m.c) m.d) m.e) m.f
  let b := pushF32 b opacity
  let b := match scissor with
    | some (x0,y0,x1,y1) => pushU32 (pushU32 (pushU32 (pushU32 (pushU32 b 1) x0.toUInt32) y0.toUInt32) x1.toUInt32) y1.toUInt32
    | none => pushU32 (pushU32 (pushU32 (pushU32 (pushU32 b 0) 0) 0) 0) 0
  pushU32 (pushU32 b slice.toUInt32) 0

private def quote (s : String) : String := (JSON.Json.string s).toString

/-! ## One frame -/

/-- A planned op: the raster (held or new), the matrix, opacity, scissor and slice. -/
private structure Planned where
  raster : Raster
  fresh : Bool
  matrix : Transform
  opacity : Float
  scissor : Option (Nat × Nat × Nat × Nat)

/-- The result of one frame: today's packet with these fallback reasons, or a composite answer. -/
inductive Outcome where
  | fallback (reasons : List String)
  | composite (answer : String × Array ByteArray)

/-- A layer moves when it or a layer above it has an animated transform (a slot); its matrix can
then change in a frame with the same layout. The root does not move. -/
def movesOf (lt : LayerTree) (ix : WebLayerCount.Index) (layer : Nat) : Bool := Id.run do
  let mut at_ := layer
  for _ in [:lt.layers.size] do
    if at_ == 0 then return false
    let some l := lt.layers[at_]? | return false
    if (ix.values.get? l.id.name).isSome then return true
    at_ := l.parent
  return false

/-- The default policy of record section 8.6. -/
inductive Policy where
  | full
  | reduced
  | plain (reason : String)

def Policy.name : Policy → String
  | .full => "full"
  | .reduced => "reduced"
  | .plain _ => "plain"

/-- Record section 8.6: plain when memory, heat or the texture size do not allow layers; reduced
under Low Power Mode, a serious thermal state or less than twice the page cap of memory; else
full. `heldBytes`: the bytes of the rasters the engine holds. -/
def policy (input : Input) (heldBytes : Nat) : Policy :=
  let reserve := 128 * 1024 * 1024
  if input.memoryWarning || input.memoryAvailable.any (· < heldBytes + reserve) then .plain "memory-constrained"
  else if input.thermalState ≥ 3 then .plain "thermal"
  else if input.maxDim < max input.width input.height then .plain "texture-constrained"
  else if input.lowPowerMode || input.thermalState == 2 || input.memoryAvailable.any (· < 2 * pageCap) then .reduced
  else .full

/-- A layer is hidden when it or a layer above it has an animated opacity of 0: `Layers.frame`
gives no op for it, and its raster is kept (record section 10, rule 4). -/
def hiddenOf (lt : LayerTree) (ix : WebLayerCount.Index) (layer : Nat) : Bool := Id.run do
  let mut at_ := layer
  for _ in [:lt.layers.size] do
    if at_ == 0 then return false
    let some l := lt.layers[at_]? | return false
    if let some (_, some o) := ix.values.get? l.id.name then
      if o ≤ 0 then return true
    at_ := l.parent
  return false

/-- One frame (see the module doc). The state changes also on a fallback (the layout serial
and the layer tree). -/
def frameOf (st : State) (input : Input) : Outcome × State := Id.run do
  let ix := WebLayerCount.index input.plan input.values
  let lt := match st.tree with
    | some (s, t) => if s == input.serial then t else split (WebLayerCount.isLayer ix) input.scene.tree
    | none => split (WebLayerCount.isLayer ix) input.scene.tree
  -- refused rasters (record section 8.5): record their layers for this serial, forget them
  let refusedNow := (st.held.toList.filter fun r => input.refusedIds.contains r.id).map fun r => (r.serial, r.layer)
  let refused := (st.refused ++ refusedNow).filter (·.1 == input.serial)
  let keep := st.held.filter fun r => !input.refusedIds.contains r.id
  let st := {st with tree := some (input.serial, lt), lastSerial := some input.serial, refused := refused, held := keep}
  let capLayer := match input.layerBytes with | some b => min b layerCap | none => layerCap
  let heldBytes := st.held.foldl (fun n r => n + r.bytes) 0
  let pol := policy input heldBytes
  -- plain by policy: a fallback, and the engine forgets its rasters; the host frees its
  -- textures on these reasons (record section 8.6)
  if let .plain why := pol then
    return (.fallback [why], {st with held := #[], lastFrame := none})
  let reduced := match pol with | .reduced => true | _ => false
  let capPage0 := match input.pageBytes with | some b => min b pageCap | none => pageCap
  let capPage := if reduced then (match input.memoryAvailable with | some a => min capPage0 (a / 4) | none => capPage0)
    else capPage0
  let mut reasons : List String := []
  if lt.layers.size ≤ 1 then reasons := reasons ++ ["no-layers"]
  if input.marks then reasons := reasons ++ ["marks"]
  -- a new layout serial is not a fallback (record section 8.2): its rasters are found again by
  -- the bytes of their sub-scenes
  -- an opacity slot is word 8 of the op (record section 10); a layer with child layers and an
  -- opacity in (0, 1) gives `isolation` below
  let m := input.scene.mapping
  let root : Transform := ⟨m.sx,0,0,m.sy,m.tx-m.minX*m.sx,m.ty-m.minY*m.sy⟩
  let W := Float.ofNat input.width
  let H := Float.ofNat input.height
  let values : Values := fun id => ix.values.get? id.name
  let plan := frame lt values {width := W, height := H, root}
  if !plan.isolations.isEmpty then reasons := reasons ++ ["isolation"]
  if plan.clips.any (·.kind == .general) then reasons := reasons ++ ["clip-not-axis-aligned"]
  if plan.ops.any (fun op => refused.any (·.2 == op.layer)) then reasons := reasons ++ ["raster-refused"]
  if !reasons.isEmpty then return (.fallback reasons, st)
  -- the rasters of the frame
  let hostHas := input.hostHas
  let mut nextId := st.nextId
  let mut planned : Array Planned := #[]
  let mut aboveCap := false
  let mut views : Std.TreeMap String WebHit.Bounds := {}
  for op in plan.ops do
    let some sb := sliceBounds lt op.start op.count | continue
    let some inv := WebLayerCount.inverse op.matrix | continue
    let view := WebHit.Bounds.through inv (0,0,W,H)
    let some needed := WebLayerCount.intersect sb view | continue
    let scissor := scissorOf lt plan input.width input.height op.layer
    if scissor.any (fun (a,b,c,d) => a ≥ c || b ≥ d) then continue
    let σ := scaleOf op.matrix
    let key := viewKey (((lt.layers[op.layer]?).map (·.id.name)).getD "") op.start
    let margin := marginOf (st.views.get? key) view σ
    views := views.insert key view
    -- a layer with an animated transform (a slot) moves; every other layer, the root included,
    -- keeps its matrix while the layout is the same
    let moves := movesOf lt ix op.layer
    let fitsOp := fun (r : Raster) => hostHas.contains r.id && Rect.contains r.region needed &&
      (if r.exact then (r.scale - σ).abs ≤ 1e-6 * σ else scaleValid r.scale op.matrix)
    let held := st.held.find? fun r => r.serial == input.serial && r.layer == op.layer && r.slice == op.start &&
      fitsOp r
    -- a raster of another layout serial, for a layer of the same name, whose sub-scene in the
    -- new layout gives the same scene bytes
    let name := ((lt.layers[op.layer]?).map (·.id.name)).getD ""
    let again := if held.isSome then none else
      st.held.find? fun r => r.serial != input.serial && r.name == name && fitsOp r &&
        !(planned.any (·.raster.id == r.id)) &&
        (let moved := {r with serial := input.serial, layer := op.layer, slice := op.start}
         match WebRenderSVG.toScene (WebPaint.cull (subScene lt moved)) with
         | .ok n => match n.layerSections with
           | .ok (data, tiles, _) => data == r.data && tiles == r.tiles
           | .error _ => false
         | .error _ => false)
    match held.orElse fun _ => again.map fun r => {r with serial := input.serial, layer := op.layer, slice := op.start} with
    | some r => planned := planned.push ⟨r, false, textureToTarget r op.matrix, op.opacity, scissor⟩
    | none =>
      -- rules of record section 8.1: a layer that does not move is rastered at its own scale with
      -- the window it needs; a moving layer at a scale step, with a margin of `marginPx` target
      -- pixels around the viewport, snapped outward to `gridPx` raster pixels, cut to its bounds
      let step := if moves then scaleStep input.deviceScale σ else 0
      let wide := WebHit.Bounds.through inv (-margin, -margin, W + margin, H + margin)
      let wideR := (WebLayerCount.intersect sb wide).getD needed
      let snapAt := fun (scale : Float) =>
        let g := gridPx / scale
        let snapped : WebHit.Bounds := ((wideR.1 / g).floor * g, (wideR.2.1 / g).floor * g,
          (wideR.2.2.1 / g).ceil * g, (wideR.2.2.2 / g).ceil * g)
        (WebLayerCount.intersect sb snapped).getD needed
      -- candidates in order; the first that fits the layer cap and the texture dimension is
      -- used. A moving layer prefers its scale step with the margin; when that is above the cap,
      -- its own scale with the margin, then without; then 1/√2 of its own scale (the lowest
      -- scale that `scaleValid` accepts at σ), with and without the margin.
      -- 0.7072 is just above 1/√2, so that `scaleValid lo` holds at σ after rounding
      let lo := σ * 0.7072
      let cands : List (Float × WebHit.Bounds) := if !moves then [(σ, needed)] else
        let s0 := stepScale input.deviceScale step
        if reduced then [(σ, needed), (lo, needed)]
        else [(s0, snapAt s0), (σ, snapAt σ), (σ, needed), (lo, snapAt lo), (lo, needed)]
      let mk := fun ((scale, region) : Float × WebHit.Bounds) =>
        let (rw, rh) := rasterSize (region.2.2.1 - region.1) (region.2.2.2 - region.2.1) scale
        ({ id := nextId, serial := input.serial, layer := op.layer,
           slice := op.start, step := step, scale := scale, exact := !moves, region := region,
           width := rw + 2, height := rh + 2, grouped := false, name := name } : WebLayers.Raster)
      let fits := fun (r : WebLayers.Raster) =>
        r.width ≤ input.maxDim && r.height ≤ input.maxDim && r.bytes ≤ capLayer
      let all := cands.map mk
      let r := match all.find? fits with
        | some r => r
        | none => all.headD (mk (σ, needed))
      nextId := nextId + 1
      if !fits r then aboveCap := true
      planned := planned.push ⟨r, true, textureToTarget r op.matrix, op.opacity, scissor⟩
  let used := planned.toList.map (·.raster)
  let usedIds := used.map (·.id)
  let total := (used.foldl (fun (acc : List Nat × Nat) r =>
    if acc.1.contains r.id then acc else (r.id :: acc.1, acc.2 + r.bytes)) ([], 0)).2
  if aboveCap || total > capPage then return (.fallback ["raster-above-cap"], st)
  -- the sub-scenes of the new rasters
  let mut sections : Array ByteArray := #[]
  let mut rasterJson : List JSON.Json := []
  let mut made : Array Raster := #[]
  for p in planned do
    if !p.fresh then continue
    let sub := WebPaint.cull (subScene lt p.raster)
    let native := match WebRenderSVG.toScene sub with
      | .ok n => n.layerSections.map fun x => (n, x)
      | .error x => .error x
    match native with
    | .error x => return (.fallback ["raster-error: " ++ x], st)
    | .ok (n, data, tiles, nesting) =>
      if nesting > groupedDepth then return (.fallback ["raster-nesting"], st)
      let r := {p.raster with grouped := nesting > 0, data := data, tiles := tiles}
      let k := sections.size
      sections := (sections.push data).push tiles
      let mut cpuField : List (String × JSON.Json) := []
      if input.cpu then
        cpuField := [("pixelsSection", JSON.Json.number (toString sections.size))]
        sections := sections.push n.rgbaLayer
      made := made.push r
      rasterJson := rasterJson ++ [.object ([("id", .number (toString r.id)), ("serial", .number (toString r.serial)),
        ("width", .number (toString r.width)), ("height", .number (toString r.height)),
        ("dataSection", .number (toString k)), ("tilesSection", .number (toString (k+1))),
        ("grouped", .bool r.grouped)] ++ cpuField)]
  let opsBytes := planned.foldl (fun b p =>
    opRecord b p.raster.id p.matrix p.opacity p.scissor p.raster.slice) (ByteArray.emptyWithCapacity (planned.size * 64))
  -- rasters of a hidden layer of this serial stay held (rule 4 of record section 10)
  let hidden := st.held.filter fun r => r.serial == input.serial && !usedIds.contains r.id &&
    hiddenOf lt ix r.layer
  let release := st.held.toList.filter (fun r => !usedIds.contains r.id && !hidden.any (·.id == r.id))
    |>.map (·.id)
  -- the rasters used again, with the serial, layer and slice of this frame
  let kept := planned.foldl (fun (acc : Array Raster) p =>
    if p.fresh || acc.any (·.id == p.raster.id) then acc else acc.push p.raster) hidden
  let same := made.isEmpty && release.isEmpty && st.lastFrame.any fun (b, w, h) =>
    b == opsBytes && w == input.width && h == input.height
  let shaders := if input.shaders == shaderVersion then "" else
    ",\"rasterWgsl\":" ++ NativeSVG.layerShaderJSON false ++
    ",\"rasterGroupedWgsl\":" ++ NativeSVG.layerShaderJSON true ++
    ",\"compositeWgsl\":" ++ quote compositeWgsl
  let num := fun (n : Nat) => toString n
  let head := "{\"compositeAbi\":\"lean-composite-v1\",\"width\":" ++ num input.width ++ ",\"height\":" ++ num input.height ++
    ",\"clear\":[1,1,1,1],\"rasters\":" ++ (JSON.Json.array rasterJson).toString ++
    ",\"release\":" ++ (JSON.Json.array (release.map fun i => .number (toString i))).toString ++
    ",\"compositeSection\":" ++ num sections.size ++ ",\"compositeOps\":" ++ num planned.size ++
    ",\"compositeSame\":" ++ toString same ++ ",\"compositePolicy\":\"" ++ pol.name ++ "\"" ++ ",\"shaderVersion\":" ++ num shaderVersion ++ shaders ++ "}"
  let st := {st with nextId, held := kept ++ made, lastFrame := some (opsBytes, input.width, input.height), views}
  return (.composite (head, sections.push opsBytes), st)

end WebLayers
