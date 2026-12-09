import WebLayerCount
import WebRenderSVG
import L4Factoidal.PageCanvas.Gpu

/-! # WebLayers: a frame as layer rasters and composite ops (stage 1 of the compositor layers)

Stage 1 of `docs/designissues/2026-12-03-gpu-compositor-layers.md` (issue
https://github.com/danbri/factoidal-core/issues/1383). The wire contract is section 9 of that
record (version `lean-composite-v1`). Only a request with `compositeLayers: 1` reaches this
module; every other request gets today's packet.

For one frame the engine:

1. splits the scene tree into layers (`Rendering.Layers.split`, kept by layout serial and
   browser view), with the paint targets of the layout as the layers (`WebLayerCount.isLayer`);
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
`compositeShaders`). Version 2: the composite shader weights the edge pixels of a scissor by op
word 15 (`edgeWord`). -/
def shaderVersion : Nat := 2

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
def gridPx : Float := 64

/-- The composite shader of contract section 9.6 (version 2: edge coverage of the scissor). -/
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
  "  var k = bitcast<f32>(op.w[2].x);\n" ++
  "  if (op.w[2].y == 1u) {\n" ++
  "    let px = u32(input.position.x); let py = u32(input.position.y); let e = op.w[3].w;\n" ++
  "    if (px == op.w[2].z) { k = k * (1.0 - f32(e & 255u) / 255.0); }\n" ++
  "    if (py == op.w[2].w) { k = k * (1.0 - f32((e >> 8u) & 255u) / 255.0); }\n" ++
  "    if (px + 1u == op.w[3].x) { k = k * (1.0 - f32((e >> 16u) & 255u) / 255.0); }\n" ++
  "    if (py + 1u == op.w[3].y) { k = k * (1.0 - f32((e >> 24u) & 255u) / 255.0); }\n" ++
  "  }\n" ++
  "  return textureSample(layerTexture, layerSampler, input.uv) * k;\n" ++
  "}\n"

/-- A raster sent to the host. `region` is in layer content units; `width` and `height` are the
texture's, with the edge pixels. -/
structure Raster where
  id : Nat
  serial : Nat
  /-- Internal composition identity. Zero retains the shell-free page path;
  browser chrome/scroll changes get another view without changing `serial`. -/
  view : Nat := 0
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
  /-- Why the raster was made (one of `rasterReasons`); sent as `reason`. -/
  reason : String := ""
  /-- The shader kinds of its sub-scene (`NativeSVG.Scene.shaderKinds`), sent as `shaderKinds`;
  all kinds for a host that does not send `rasterShaderKinds`. -/
  kinds : Nat := NativeSVG.shaderKindsAll

def Raster.bytes (r : Raster) : Nat := r.width * r.height * 4

/-- Layout and browser composition must both match before direct raster reuse. -/
def Raster.sameScene (r : Raster) (serial view : Nat) : Bool :=
  r.serial == serial && r.view == view

def Raster.sameSlice (r : Raster) (serial view layer slice : Nat) : Bool :=
  r.sameScene serial view && r.layer == layer && r.slice == slice

/-- Kind: cache admission. Says: unchecked same-slice reuse requires the same
layout, view, layer and slice. Does not say: the caller assigned those identities
to the right scene or that the raster covers the requested viewport. -/
theorem Raster.sameSlice_identity (r : Raster) (serial view layer slice : Nat)
    (h : r.sameSlice serial view layer slice = true) :
    r.serial = serial ∧ r.view = view ∧ r.layer = layer ∧ r.slice = slice := by
  simpa [Raster.sameSlice, Raster.sameScene, Bool.and_eq_true, and_assoc] using h

/-- Kind: compatibility. Says: the shell-free default view reduces the scene
identity check to its original layout serial check. Does not say: all host
presentation or raster-cache behaviour is established by this predicate. -/
theorem Raster.sameScene_default (r : Raster) (serial : Nat) (h : r.view = 0) :
    r.sameScene serial 0 = (r.serial == serial) := by
  simp [Raster.sameScene, h]

#print axioms Raster.sameSlice_identity
#print axioms Raster.sameScene_default

/-- The reasons for a new raster, sent as the `reason` of each raster of a reply (record section
11.10). `new`: no raster of the layer is held. `host`: a held raster fits, but the host does not
have it. `region`: a held raster does not cover the region that the op needs. `scale`: a held
raster covers it at a scale that is not valid for the op. `layout`: a raster of another layout
serial covers it, with other sub-scene bytes. `settle`: a held raster fits, but the layer is at
rest and the raster's op would be a translation with a fraction (`settles`). -/
def rasterReasons : List String := ["new", "host", "region", "scale", "layout", "settle"]

/-- What the engine keeps between frames. -/
structure State where
  nextId : Nat := 1
  /-- The rasters sent and not released. -/
  held : Array Raster := #[]
  /-- The layer tree by layout serial and internal browser view identity. -/
  tree : Option ((Nat × Nat) × LayerTree) := none
  /-- The layout serial of the last frame (composite or not). -/
  lastSerial : Option Nat := none
  /-- The composite section, width and height of the last composite frame. -/
  lastFrame : Option (ByteArray × Nat × Nat) := none
  /-- Refused layers by (layout serial, view). A view can change layer indices
  without changing the page layout; marks keep this identity (record 8.5). -/
  refused : List ((Nat × Nat) × Nat) := []
  /-- The frames each layer (by name) has been at rest without a break, up to the last frame
  (`settleAfter`). -/
  rest : Std.TreeMap String Nat := {}
  /-- Scroll tiles ahead of the view whose raster sections a worker thread makes
  (`fixedFrameOf`), by fixed key; a frame that draws one takes its result. -/
  pending : Array (String × Task (Except String (ByteArray × ByteArray × Nat × Nat))) := #[]
  /-- The keys of `pending` whose tasks had ended when this frame's request came (`markReady`,
  run by the engine's IO entry before each request). -/
  ready : List String := []
  /-- True when `markReady` ran for this frame: only then may a frame draw without a scroll tile
  whose task has not ended (`fixedFrameOf`). The logical model (`Id`) never sets it, so there a
  frame takes each task's result (`Task.get`), as before. -/
  readyKnown : Bool := false
  /-- The tile groups (`Fixed.group`) that a frame has drawn: the layout of a page that the host
  has shown. A missing tile of such a group can wait for its task. -/
  shownGroups : List String := []

instance : Inhabited State := ⟨{}⟩

/-- Before a frame: which tasks of scroll tiles have ended (issue
https://github.com/danbri/factoidal-core/issues/1495, long frames while scrolling on the moto g06).
`IO.hasFinished` does not wait. -/
def markReady (st : State) : BaseIO State := do
  let mut ready : List String := []
  for (key, task) in st.pending do
    if ← IO.hasFinished task then ready := key :: ready
  return {st with ready, readyKnown := true}

/-- The inputs of one frame. -/
structure Input where
  scene : Scene
  plan : WebPaint.Plan
  values : Std.TreeMap Nat (Transform × Option Float)
  /-- The plan targets whose transform can change after this frame (`WebPaint.transformMoving`).
  A layer moves only when it or a layer above it is one of them (`movesOf`). -/
  transformMoving : List Nat := []
  serial : Nat
  /-- Internal browser composition identity; the existing shell-free path is zero. -/
  view : Nat := 0
  width : Nat
  height : Nat
  /-- Device pixels per CSS pixel (`zoomUnit / 100`). -/
  deviceScale : Float
  hostHas : List Nat := []
  shaders : Nat := 0
  /-- `rasterShaderKinds`: the raster shaders the host holds, each `2 * kinds + grouped`. None: a
  host that takes only the shaders of all kinds (`rasterWgsl`, `rasterGroupedWgsl`). Issue 1495:
  a raster's shader holds only the kinds of its sub-scene, so that a phone driver compiles less. -/
  shaderKindsHave : Option (List Nat) := none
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
  /-- `canvasShaders`: the version of the canvas op shader that the host holds (contract 9.12). -/
  canvasShaders : Nat := 0
  /-- `canvasImages`: the ids of the canvas images that the host holds (9.12). -/
  canvasImages : List UInt32 := []

/-- The kinds of a new raster: those of its sub-scene for a host that takes a shader for each set
of kinds (`rasterShaderKinds`), else all kinds. -/
def Input.rasterKinds (input : Input) (kinds : Nat) : Nat :=
  if input.shaderKindsHave.isSome then kinds else NativeSVG.shaderKindsAll

/-- The `shaderKinds` field of a raster entry, for a host that sends `rasterShaderKinds`. -/
def Input.kindsField (input : Input) (r : Raster) : List (String × JSON.Json) :=
  if input.shaderKindsHave.isSome then [("shaderKinds", .number (toString r.kinds))] else []

/-- The `rasterShaders` field of a head: for each `(kinds, grouped)` of the new rasters that the
host does not hold (`rasterShaderKinds`), the shader text; empty for a host that does not send
`rasterShaderKinds`. -/
def Input.rasterShadersField (input : Input) (made : Array Raster) : String :=
  match input.shaderKindsHave with
  | none => ""
  | some held =>
    let keys := made.foldl (fun (ks : List Nat) r =>
      let key := 2 * r.kinds + (if r.grouped then 1 else 0)
      if held.contains key || ks.contains key then ks else ks ++ [key]) []
    if keys.isEmpty then "" else
    ",\"rasterShaders\":[" ++ ",".intercalate (keys.map fun key =>
      "{\"key\":" ++ toString key ++ ",\"kinds\":" ++ toString (key / 2) ++ ",\"grouped\":" ++
        toString (key % 2 == 1) ++ ",\"wgsl\":" ++ NativeSVG.layerShaderKindsJSON (key % 2 == 1) (key / 2) ++ "}") ++ "]"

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

/-- The region of a raster of a layer that does not move, with its origin on whole target pixels
(record section 11.8): for an op `m` that is a uniform scale and a translation, the corners of
`r` in target pixels go to `floor` (origin) and `ceil` (far corner), and back to layer content
units. The raster is made at the scale of `m`, so `textureToTarget` then gives a whole-number
translation, the host's linear filter samples texel centres, and each edge of the content is on
the target pixel where the plain path draws it. The region contains `r` (`min`/`max` against the
rounding of the division). Also gives the raster size in pixels, without the edge pixels.
`none` for any other `m` (rotation, skew, unequal scales). Until 2026-12-03 the origin was the
bounds minimum with a fraction: the chips of the ident page were blurred by 0.12 to 0.24 of
coverage on each edge at scale 2. -/
def snapRegion (m : Transform) (r : WebHit.Bounds) : Option (WebHit.Bounds × Nat × Nat) :=
  if m.b == 0 && m.c == 0 && m.a > 0 && (m.d - m.a).abs ≤ 1e-9 * m.a then
    let (x0,y0,x1,y1) := r
    let px0 := (m.a*x0 + m.e).floor
    let py0 := (m.d*y0 + m.f).floor
    let px1 := max px0 (m.a*x1 + m.e).ceil
    let py1 := max py0 (m.d*y1 + m.f).ceil
    some ((min x0 ((px0 - m.e)/m.a), min y0 ((py0 - m.f)/m.d),
           max x1 ((px1 - m.e)/m.a), max y1 ((py1 - m.f)/m.d)),
          (px1 - px0).toUInt64.toNat, (py1 - py0).toUInt64.toNat)
  else none

/-- Stage B of record section 11.8 (section 11.10): a held raster `r` is not used for a layer at
rest (`moves` false) at op `m` when `m` is a uniform scale and a translation and the raster's op
(`textureToTarget`) is not the identity scale with a whole-number translation: a translation with a
fraction of more than 1e-6 target pixels, or a scale that is not 1 (a raster made at a scale step
while the layer moved). A new raster is made at the op's scale with its origin snapped
(`snapRegion`): its op is the identity scale and a whole-number translation, so it is not refused
again. A layer in motion is never refused. `frameOf` also asks that the layer has been at rest for
`settleAfter` frames and that the new raster fits the caps. -/
def settles (moves : Bool) (r : Raster) (m : Transform) : Bool :=
  if moves || (snapRegion m (0, 0, 0, 0)).isNone then false else
  let t := textureToTarget r m
  let frac := fun (x : Float) => (x - x.round).abs > 1e-6
  (t.a - 1).abs > 1e-6 || (t.d - 1).abs > 1e-6 || t.b != 0 || t.c != 0 || frac t.e || frac t.f

/-- The frames a layer must be at rest (`movesOf` false in each) before a held raster is refused by
`settles`. A layer that rests for fewer frames between two motions (a gap between two animations)
keeps its raster, so it does not get a new raster at each rest. 30 frames is 0.5 s at 60 Hz. Chosen
from an estimate on the two ident pages at scale 3 (record section 11.10): with 3 frames an upper
bound of 573 and 431 settle rasters in 32 s against 762 and 790 rasters; with 30 frames 96 and 64.
Not fitted to a picture. -/
def settleAfter : Nat := 30

/-- The edge word of a scissor (op word 15, shader version 2): for the first column, first row,
last column and last row of the scissor (bytes 0 to 3), the part of that pixel that is outside the
clip, as 255 × (1 − coverage), rounded. 0 is a pixel that the clip covers in full, so a clip on whole
pixels gives 0 and the composite is as in version 1. The scissor rounds a clip edge that is not on a
whole pixel outward; without these bytes the composite draws that pixel row in full where the plain
picture draws it with partial coverage (https://github.com/danbri/factoidal-core/issues/1396: the
clip of an SVG viewport at 904.5 px, scale 3). When the scissor is one pixel wide or high, the two
bytes of that axis multiply, which is not the exact coverage. -/
def edgeWord (x0 y0 x1 y1 : Float) (a b c d : Nat) : UInt32 :=
  let byte := fun (cov : Float) =>
    let u := (255 * (1 - max 0 (min 1 cov))).round
    (max 0 (min 255 u)).toUInt32
  let first := fun (lo : Float) (i : Nat) => byte (Float.ofNat (i + 1) - lo)
  let last := fun (hi : Float) (i : Nat) => byte (hi - Float.ofNat (i - 1))
  first x0 a ||| (first y0 b <<< 8) ||| (last x1 c <<< 16) ||| (last y1 d <<< 24)

/-- The scissor of a layer in target pixels: the clips of the layer and of the layers above it
(`CompositePlan.clips`), each axis-aligned; `none` when no clip applies. The fifth value is the
edge word (`edgeWord`). -/
def scissorOf (lt : LayerTree) (plan : CompositePlan) (width height : Nat) (layer : Nat) :
    Option (Nat × Nat × Nat × Nat × UInt32) := Id.run do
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
  let clamp := fun (f : Float) (hi : Float) => max 0 (min hi f)
  let nat := fun (f : Float) (hi : Float) => (clamp f hi).toUInt64.toNat
  let a := nat x0.floor W
  let b := nat y0.floor H
  let c := max a (nat x1.ceil W)
  let d := max b (nat y1.ceil H)
  return some (a, b, c, d, edgeWord (clamp x0 W) (clamp y0 H) (clamp x1 W) (clamp y1 H) a b c d)

/-! ## The composite section -/

@[inline] private def pushU32 (bytes : ByteArray) (w : UInt32) : ByteArray :=
  ((bytes.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8 |>.push (w >>> 24).toUInt8
@[inline] private def pushF32 (bytes : ByteArray) (x : Float) : ByteArray :=
  pushU32 bytes x.toFloat32.toBits

/-- One op record of 16 words (contract 9.6; word 15 is the edge word of the scissor from shader
version 2, 0 without a clip). -/
def opRecord (bytes : ByteArray) (rasterId : Nat) (m : Transform) (opacity : Float)
    (scissor : Option (Nat × Nat × Nat × Nat × UInt32)) (slice : Nat) : ByteArray :=
  let b := pushU32 (pushU32 bytes 1) rasterId.toUInt32
  let b := pushF32 (pushF32 (pushF32 (pushF32 (pushF32 (pushF32 b m.a) m.b) m.c) m.d) m.e) m.f
  let b := pushF32 b opacity
  let (b, edges) := match scissor with
    | some (x0,y0,x1,y1,e) => (pushU32 (pushU32 (pushU32 (pushU32 (pushU32 b 1) x0.toUInt32) y0.toUInt32) x1.toUInt32) y1.toUInt32, e)
    | none => (pushU32 (pushU32 (pushU32 (pushU32 (pushU32 b 0) 0) 0) 0) 0, 0)
  pushU32 (pushU32 b slice.toUInt32) edges

-- A clip on whole pixels gives edge word 0; the SVG viewport edge of issue 1396 (904.5 px) gives
-- 128 in the byte of the last row; a first column covered 0.75 gives 64 in byte 0.
#guard edgeWord 0 0 1206 905 0 0 1206 905 == 0
#guard edgeWord 0 0 1206 904.5 0 0 1206 905 == ((128 : UInt32) <<< 24)
#guard edgeWord 10.25 0 20 30 10 0 20 30 == 64

private def quote (s : String) : String := (JSON.Json.string s).toString

/-! ## One frame -/

/-- A planned op: the raster (held or new), the matrix, opacity, scissor and slice. -/
private structure Planned where
  raster : Raster
  fresh : Bool
  matrix : Transform
  opacity : Float
  scissor : Option (Nat × Nat × Nat × Nat × UInt32)

/-- The result of one frame: today's packet with these fallback reasons, or a composite answer. -/
inductive Outcome where
  | fallback (reasons : List String)
  | composite (answer : String × Array ByteArray)

/-- A layer moves when it or a layer above it is in `moving` (the layer names of the targets whose
transform can change, `WebPaint.transformMoving`); its matrix can then change in a frame with the
same layout. The root does not move. Until 2026-12-03 the test was "has a value", which every paint
target has (`WebPaint.state`), so a layer with an opacity animation only took the moving-layer
rules (record section 11.9). -/
def movesOf (lt : LayerTree) (moving : List String) (layer : Nat) : Bool := Id.run do
  let mut at_ := layer
  for _ in [:lt.layers.size] do
    if at_ == 0 then return false
    let some l := lt.layers[at_]? | return false
    if moving.contains l.id.name then return true
    at_ := l.parent
  return false

/-- The layer names of the targets in `nodes`. -/
def movingNames (plan : WebPaint.Plan) (nodes : List Nat) : List String :=
  nodes.filterMap fun n => (plan.targets.get? n).map fun t => (WebLayerCount.layerIdOf t).name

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

/-- One frame (see the module doc). The state changes also on a fallback (the layout serial
and the layer tree). -/
def frameOf (st : State) (input : Input) : Outcome × State := Id.run do
  let ix := WebLayerCount.index input.plan input.values
  let sceneKey := (input.serial,input.view)
  let lt := match st.tree with
    | some (key, t) => if key == sceneKey then t else split (WebLayerCount.isLayer ix) input.scene.tree
    | none => split (WebLayerCount.isLayer ix) input.scene.tree
  -- Refused rasters (record section 8.5): remember their layers only for this
  -- exact layout/view, and forget the corresponding held raster bytes.
  let refusedNow := (st.held.toList.filter fun r => input.refusedIds.contains r.id).map fun r =>
    ((r.serial,r.view), r.layer)
  let refused := (st.refused ++ refusedNow).filter (·.1 == sceneKey)
  let keep := st.held.filter fun r => !input.refusedIds.contains r.id
  let st := {st with tree := some (sceneKey, lt), lastSerial := some input.serial, refused := refused, held := keep}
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
  -- A new layout or browser view is not a fallback (record section 8.2): its
  -- rasters may be found again by exact equality of their sub-scene bytes.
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
  let moving := movingNames input.plan input.transformMoving
  let mut nextId := st.nextId
  let mut planned : Array Planned := #[]
  let mut aboveCap := false
  let mut restNext : Std.TreeMap String Nat := {}
  for op in plan.ops do
    let some sb := sliceBounds lt op.start op.count | continue
    let some inv := WebLayerCount.inverse op.matrix | continue
    let view := WebHit.Bounds.through inv (0,0,W,H)
    let some needed := WebLayerCount.intersect sb view | continue
    let scissor := scissorOf lt plan input.width input.height op.layer
    if scissor.any (fun (a,b,c,d,_) => a ≥ c || b ≥ d) then continue
    let σ := scaleOf op.matrix
    -- a layer whose transform can change (`movesOf`) moves; every other layer, the root included,
    -- keeps its matrix while the layout is the same
    let moves := movesOf lt moving op.layer
    let fitsOp := fun (r : Raster) => hostHas.contains r.id && Rect.contains r.region needed &&
      (if r.exact then (r.scale - σ).abs ≤ 1e-6 * σ else scaleValid r.scale op.matrix)
    -- a held raster that fits but whose op would have a fraction at rest is not used (`settles`,
    -- record section 11.10)
    let name := ((lt.layers[op.layer]?).map (·.id.name)).getD ""
    let restN := if moves then 0 else (st.rest.getD name 0) + 1
    restNext := restNext.insert name restN
    -- the raster that a settle makes (at the op's scale, the region it needs) fits the caps
    let restFits := match snapRegion op.matrix needed with
      | some (_, w, h) => w + 2 ≤ input.maxDim && h + 2 ≤ input.maxDim && (w + 2) * (h + 2) * 4 ≤ capLayer
      | none => false
    let settle := fun (r : Raster) => restN ≥ settleAfter && restFits && settles moves r op.matrix
    let sameSlice := fun (r : Raster) => r.sameSlice input.serial input.view op.layer op.start
    let heldFit := st.held.find? fun r => sameSlice r && fitsOp r
    let held := heldFit.filter (!settle ·)
    -- A raster of another layout or browser view is reused only after the
    -- same-name sub-scene gives exactly the same bytes in the new scene.
    let sameBytes := fun (r : Raster) =>
      let moved := {r with serial := input.serial, view := input.view, layer := op.layer, slice := op.start}
      match WebRenderSVG.toScene (WebPaint.cull (subScene lt moved)) with
      | .ok n => match n.layerSections with
        | .ok (data, tiles, _, _) => data == r.data && tiles == r.tiles
        | .error _ => false
      | .error _ => false
    let otherScene := fun (r : Raster) => !r.sameScene input.serial input.view && r.name == name &&
      !(planned.any (·.raster.id == r.id))
    let again := if held.isSome || heldFit.isSome then none else
      st.held.find? fun r => otherScene r && fitsOp r && !settle r && sameBytes r
    match held.orElse fun _ => again.map fun r =>
        {r with serial := input.serial, view := input.view, layer := op.layer, slice := op.start} with
    | some r => planned := planned.push ⟨r, false, textureToTarget r op.matrix, op.opacity, scissor⟩
    | none =>
      -- why a new raster is made (`rasterReasons`)
      let scaleOk := fun (r : Raster) =>
        if r.exact then (r.scale - σ).abs ≤ 1e-6 * σ else scaleValid r.scale op.matrix
      let covers := fun (r : Raster) => Rect.contains r.region needed
      let related := st.held.toList.filter fun r => sameSlice r || otherScene r
      let why :=
        if heldFit.isSome ||
           related.any (fun r => otherScene r && fitsOp r && settle r && sameBytes r) then "settle"
        else if related.isEmpty then "new"
        else if related.any (fun r => !hostHas.contains r.id && covers r && scaleOk r) then "host"
        else if related.any (fun r => covers r && scaleOk r) then "layout"
        else if related.any scaleOk then "region"
        else "scale"
      -- rules of record section 8.1: a layer that does not move is rastered at its own scale with
      -- the window it needs; a moving layer at a scale step, with a margin of `marginPx` target
      -- pixels around the viewport, snapped outward to `gridPx` raster pixels, cut to its bounds
      let step := if moves then scaleStep input.deviceScale σ else 0
      let wide := WebHit.Bounds.through inv (-marginPx, -marginPx, W + marginPx, H + marginPx)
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
      -- a raster at the op's own scale: its origin on whole target pixels (`snapRegion`, record
      -- section 11.8), so that the op of a layer whose matrix is a translation has a whole-number
      -- translation. This holds for a moving layer only at the matrix of the frame that made its
      -- raster.
      let mk := fun ((scale, region0) : Float × WebHit.Bounds) =>
        let snapped := if (scale - σ).abs ≤ 1e-6 * σ then snapRegion op.matrix region0 else none
        let region := (snapped.map (·.1)).getD region0
        let (rw, rh) := match snapped with
          | some (_, w, h) => (w, h)
          | none => rasterSize (region.2.2.1 - region.1) (region.2.2.2 - region.2.1) scale
        ({ id := nextId, serial := input.serial, view := input.view, layer := op.layer,
           slice := op.start, step := step, scale := scale, exact := !moves, region := region,
           width := rw + 2, height := rh + 2, grouped := false, name := name, reason := why } : WebLayers.Raster)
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
    | .ok (n, data, tiles, nesting, kinds) =>
      if nesting > groupedDepth then return (.fallback ["raster-nesting"], st)
      let r := {p.raster with grouped := nesting > 0, data := data, tiles := tiles, kinds := input.rasterKinds kinds}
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
        ("grouped", .bool r.grouped), ("reason", .string r.reason)] ++ input.kindsField r ++ cpuField)]
  let opsBytes := planned.foldl (fun b p =>
    opRecord b p.raster.id p.matrix p.opacity p.scissor p.raster.slice) (ByteArray.emptyWithCapacity (planned.size * 64))
  -- Release (record section 13.8; it replaces rule 4 of section 10). A held raster stays held
  -- only when an op of `plan.ops` of this frame draws it. `Layers.frame` gives no op for a layer
  -- whose effective opacity is 0 (its own animated opacity, or the animated opacity of a layer on
  -- its path to the root of the layer tree, is 0), and no op for a layer that is not in the view
  -- or not in the tree of this serial. So the rasters of such a layer are released in the frame
  -- where its op goes. When the layer has an op again, its raster is made again.
  let release := st.held.toList.filter (fun r => !usedIds.contains r.id) |>.map (·.id)
  -- the rasters used again, with the serial, layer and slice of this frame
  let kept := planned.foldl (fun (acc : Array Raster) p =>
    if p.fresh || acc.any (·.id == p.raster.id) then acc else acc.push p.raster) #[]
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
    ",\"compositeSame\":" ++ toString same ++ ",\"compositePolicy\":\"" ++ pol.name ++ "\"" ++ ",\"shaderVersion\":" ++ num shaderVersion ++ shaders ++
    input.rasterShadersField made ++ "}"
  let st := {st with nextId, held := kept ++ made, rest := restNext, lastFrame := some (opsBytes, input.width, input.height)}
  return (.composite (head, sections.push opsBytes), st)

/-! ## Fixed rasters: scroll tiles, the chrome and the scroll indicator

Record section 14 of `docs/designissues/2026-12-03-gpu-compositor-layers.md` (issue
https://github.com/danbri/factoidal-core/issues/1473): a browser page with no paint target scrolls
as a composite of rasters that do not depend on the scroll. The caller (`WebDocument`) names each
raster by a key of its content and gives its scene; a raster that the host holds under the same
key is used again, so a scroll inside the held tiles makes no raster and no scene: only the op
translations change. -/

/-- The `view` of a fixed raster: no browser view of `frameOf` has this number (browser views
count up from 1, one for each new browser composition), so `frameOf` never takes a fixed raster
for one of its slices (`Raster.sameScene`). Below 2^32: a larger `Nat` literal is parsed from
decimal text at each use in the generated C (`tools/lean-literal-parse-audit.py`). -/
def fixedView : Nat := 2^31 - 1

/-- The pixels of a pixel raster (contract 9.11 of the layers record: a page canvas, issue
https://github.com/danbri/factoidal-core/issues/1502): the premultiplied RGBA8 bytes of the
whole texture (`width × height × 4`, row by row), and the rectangle `(x, y, w, h)` that changed
since the host's texture got its pixels (`none`: no change). -/
structure Pixels where
  bitmap : ByteArray
  damage : Option (Nat × Nat × Nat × Nat) := none

/-- The GPU draws of a page canvas texture in one frame (contract 9.12 of the layers record,
issue https://github.com/danbri/factoidal-core/issues/1502): the bitmap to write first (none: keep
the texture's pixels), whether the pass clears the texture first, and the op words
(`L4Factoidal.PageCanvas.Gpu`). -/
structure CanvasDraws where
  base : Option ByteArray := none
  clear : Bool := false
  draws : L4Factoidal.PageCanvas.Gpu.Draws := {}

/-- One raster of a fixed frame. `key` names its content: two items with the same key must have
the same scene. `dx`, `dy`: the op translation in whole target pixels (texture pixel `(u, v)` to
target pixel `(u + dx, v + dy)`); `transform`, when given, is the op's affine in place of that
translation. `draw` false: the raster is held (made if absent and `make`) but no op draws it (a
tile ahead of the scroll). `make` false: used only when held. `pixels`: a pixel raster (9.11),
whose texture is made from bytes and changed by rectangles, with no scene (`scene` is not
read). -/
structure Fixed where
  key : String
  width : Nat
  height : Nat
  scene : Unit → Scene
  dx : Nat := 0
  dy : Int := 0
  scissor : Option (Nat × Nat × Nat × Nat × UInt32) := none
  draw : Bool := true
  make : Bool := true
  transform : Option Transform := none
  pixels : Option Pixels := none
  /-- A canvas drawn by the host's GPU (9.12): its draws, given whether the host holds the
  texture. -/
  canvas : Option (Bool → CanvasDraws) := none
  /-- The tile group of a scroll tile: the key prefix of the tiles of one page layout (empty: not
  a tile). When the host has shown a frame of the group, a drawn tile that is not made yet is made
  on a worker thread and the frame is drawn without it (`fixedFrameOf`). -/
  group : String := ""
  /-- A page WebGPU or WebGL canvas (issue https://github.com/danbri/factoidal-core/issues/1311):
  the page session and the DOM node of the canvas whose texture the host's page GPU replay holds.
  The raster is made with `clearPixels`; each frame that draws it names it in `pageGpuCanvases`, and
  the host draws the texture into it with `pageGpuWgsl` before the composite pass. -/
  pageGpu : Option (Nat × Nat) := none

/-- The bytes of the rectangle `(x, y, w, h)` of RGBA8 rows of width `W`, row by row. -/
def rectBytes (bitmap : ByteArray) (W x y w h : Nat) : ByteArray := Id.run do
  if x == 0 && w == W then return bitmap.extract (4 * W * y) (4 * W * (y + h))
  let mut out := ByteArray.emptyWithCapacity (4 * w * h)
  for r in [:h] do
    let off := 4 * (W * (y + r) + x)
    out := bitmap.copySlice off out out.size (4 * w)
  return out

#guard (rectBytes ⟨#[0,0,0,0, 1,1,1,1, 2,2,2,2, 3,3,3,3]⟩ 2 1 0 1 2).toList == [1,1,1,1, 3,3,3,3]
#guard (rectBytes ⟨#[0,0,0,0, 1,1,1,1, 2,2,2,2, 3,3,3,3]⟩ 2 0 1 2 1).toList == [2,2,2,2, 3,3,3,3]

/-- The blit of a page GPU canvas texture into its pixel raster of the same size (issue
https://github.com/danbri/factoidal-core/issues/1311): texel for pixel, premultiplied (the page
canvas holds straight colour, as `WebDocument.canvasBlitShader` reads it). The host compiles it with
entry points `vertex` and `fragment` and binds the texture at group 0, binding 0. -/
def pageGpuWgsl : String :=
  "@group(0) @binding(0) var src:texture_2d<f32>;\n" ++
  "@vertex fn vertex(@builtin(vertex_index) i:u32)->@builtin(position) vec4f {" ++
  "let v=array<vec2f,3>(vec2f(-1,-1),vec2f(3,-1),vec2f(-1,3));return vec4f(v[min(i,2u)],0,1);}\n" ++
  "@fragment fn fragment(@builtin(position) p:vec4f)->@location(0) vec4f {" ++
  "let size=vec2f(textureDimensions(src));let t=vec2u(clamp(p.xy,vec2f(0.0),size-vec2f(1.0)));" ++
  "let c=textureLoad(src,t,0);return vec4f(c.rgb*c.a,c.a);}\n"

/-- The raster name of a fixed key. -/
def fixedName (key : String) : String := "fixed:" ++ key

/-- The raster sections of a fixed item: its scene culled, compiled and tiled. -/
def fixedSections (item : Fixed) : Except String (ByteArray × ByteArray × Nat × Nat) :=
  match WebRenderSVG.toScene (WebPaint.cull (item.scene ())) with
  | .error x => .error x
  | .ok n => n.layerSections

/-- A composite frame of fixed rasters (see the section doc). The policy, cap and refusal rules
are those of `frameOf`; every held raster that no item names is released. An item that is not
drawn and not held (a tile ahead) has its sections made on a worker thread (`Task.spawn`), at
most one started in each frame and only in a frame that makes no raster of a drawn item; a later
frame that draws it takes the result (`Task.get`, at once when the task has ended). So a fling
that moves into tiles started some frames before makes no scene on the main thread. Where Lean
runs tasks at once (no worker threads, as in wasm32) the start costs the scene, as before. With
`cpu` (tests) a tile ahead is made in the frame, as before, with its CPU pixels. -/
def fixedFrameOf (st : State) (input : Input) (items : List Fixed) : Outcome × State := Id.run do
  let refusedNow := st.held.toList.filter fun r => input.refusedIds.contains r.id
  let keep := st.held.filter fun r => !input.refusedIds.contains r.id
  let st := {st with held := keep}
  let heldBytes := st.held.foldl (fun n r => n + r.bytes) 0
  let pol := policy input heldBytes
  if let .plain why := pol then
    return (.fallback [why], {st with held := #[], lastFrame := none})
  if !refusedNow.isEmpty then return (.fallback ["raster-refused"], st)
  if input.marks then return (.fallback ["marks"], st)
  let capLayer := match input.layerBytes with | some b => min b layerCap | none => layerCap
  let capPage := match input.pageBytes with | some b => min b pageCap | none => pageCap
  let heldOf := fun (key : String) =>
    st.held.find? fun r => r.name == fixedName key && r.view == fixedView && input.hostHas.contains r.id
  let mut nextId := st.nextId
  let mut sections : Array ByteArray := #[]
  let mut rasterJson : List JSON.Json := []
  let mut made : Array Raster := #[]
  let mut used : Array Raster := #[]
  let mut ops := ByteArray.emptyWithCapacity (items.length * 64)
  let mut opCount := 0
  let mut madeDrawn := false
  let mut madeAhead := false
  let mut started : Array (String × Task (Except String (ByteArray × ByteArray × Nat × Nat))) := #[]
  let mut taken : List String := []
  let mut deferred : List String := []
  -- drawn tiles whose sections this frame made or waited for (`Task.get` of a task not ended)
  let mut waited := 0
  let mut shown : List String := []
  let mut updates : List JSON.Json := []
  let mut canvasDraws : List JSON.Json := []
  let mut canvasImages : List JSON.Json := []
  let mut pageGpuCanvases : List JSON.Json := []
  let mut imageIds : Array UInt32 := #[]
  -- drawn items first, so that a tile ahead is made only in a frame that makes no drawn raster
  for item in items.filter (·.draw) ++ items.filter (!·.draw) do
    let mut found : Option Raster := used.find? (·.name == fixedName item.key)
    if found.isNone then found := heldOf item.key
    let pend := if input.cpu then none else (st.pending.find? (·.1 == item.key)).map (·.2)
    if let some draws := item.canvas then
      -- a canvas drawn by the host's GPU (9.12): the bitmap or a clear, then the op words
      let d := draws found.isSome
      if let some bm := d.base then
        if bm.size != item.width * item.height * 4 then
          return (.fallback ["raster-error: canvas bytes"], st)
      match found with
        | some r =>
          if let some bm := d.base then
            updates := updates ++ [.object [("id", .number (toString r.id)), ("x", .number "0"), ("y", .number "0"),
              ("width", .number (toString item.width)), ("height", .number (toString item.height)),
              ("bytesSection", .number (toString sections.size))]]
            sections := sections.push bm
        | none =>
          if item.width == 0 || item.height == 0 then continue
          if item.width > input.maxDim || item.height > input.maxDim || item.width * item.height * 4 > capLayer then
            return (.fallback ["raster-above-cap"], st)
          let r : Raster := {
            id := nextId, serial := 0, view := fixedView, layer := 0, slice := 0,
            step := 0, scale := 1, exact := true,
            region := (0, 0, Float.ofNat item.width, Float.ofNat item.height),
            width := item.width, height := item.height, grouped := false,
            name := fixedName item.key,
            reason := if st.held.any (·.name == fixedName item.key) then "host" else "new" }
          nextId := nextId + 1
          let bytesField : List (String × JSON.Json) := match d.base with
            | some _ => [("bytesSection", .number (toString sections.size))]
            | none => [("clearPixels", .bool true)]
          rasterJson := rasterJson ++ [.object ([("id", .number (toString r.id)),
            ("serial", .number "0"), ("width", .number (toString r.width)),
            ("height", .number (toString r.height)), ("reason", .string r.reason)] ++ bytesField)]
          if let some bm := d.base then sections := sections.push bm
          made := made.push r
          madeDrawn := true
          found := some r
      let some target := found | continue
      for (id, img) in d.draws.images do
        if imageIds.contains id || input.canvasImages.contains id then continue
        imageIds := imageIds.push id
        canvasImages := canvasImages ++ [.object [("id", .number (toString id)), ("width", .number (toString img.width)),
          ("height", .number (toString img.height)), ("bytesSection", .number (toString sections.size))]]
        sections := sections.push img.data
      if d.draws.count > 0 || d.clear then
        canvasDraws := canvasDraws ++ [.object [("id", .number (toString target.id)), ("clear", .bool d.clear),
          ("ops", .number (toString d.draws.count)), ("opsSection", .number (toString sections.size)),
          ("edgesSection", .number (toString (sections.size + 1))),
          ("tablesSection", .number (toString (sections.size + 2)))]]
        sections := ((sections.push d.draws.ops).push d.draws.edges).push d.draws.tables
    else if let some (page, node) := item.pageGpu then
      -- a page WebGPU or WebGL canvas (issue 1311): a pixel raster that the host fills from its
      -- page GPU replay in each frame that draws it
      if found.isNone then
        if item.width == 0 || item.height == 0 then continue
        if item.width > input.maxDim || item.height > input.maxDim || item.width * item.height * 4 > capLayer then
          return (.fallback ["raster-above-cap"], st)
        let r : Raster := {
          id := nextId, serial := 0, view := fixedView, layer := 0, slice := 0,
          step := 0, scale := 1, exact := true,
          region := (0, 0, Float.ofNat item.width, Float.ofNat item.height),
          width := item.width, height := item.height, grouped := false,
          name := fixedName item.key,
          reason := if st.held.any (·.name == fixedName item.key) then "host" else "new" }
        nextId := nextId + 1
        rasterJson := rasterJson ++ [.object [("id", .number (toString r.id)),
          ("serial", .number "0"), ("width", .number (toString r.width)),
          ("height", .number (toString r.height)), ("reason", .string r.reason), ("clearPixels", .bool true)]]
        made := made.push r
        madeDrawn := true
        found := some r
      if let some r := found then
        if item.draw then
          pageGpuCanvases := pageGpuCanvases ++ [.object [("id", .number (toString r.id)),
            ("page", .number (toString page)), ("node", .number (toString node))]]
    else if let some px := item.pixels then
      -- a pixel raster (9.11): bytes for a new texture, else the changed rectangle
      if px.bitmap.size != item.width * item.height * 4 then
        return (.fallback ["raster-error: canvas bytes"], st)
      match found with
      | some r =>
        if let some (x, y, w, h) := px.damage then
          if w > 0 && h > 0 && x + w ≤ item.width && y + h ≤ item.height then
            updates := updates ++ [.object [("id", .number (toString r.id)), ("x", .number (toString x)),
              ("y", .number (toString y)), ("width", .number (toString w)),
              ("height", .number (toString h)), ("bytesSection", .number (toString sections.size))]]
            sections := sections.push (rectBytes px.bitmap item.width x y w h)
      | none =>
        if item.width == 0 || item.height == 0 then continue
        if item.width > input.maxDim || item.height > input.maxDim || item.width * item.height * 4 > capLayer then
          return (.fallback ["raster-above-cap"], st)
        let r : Raster := {
          id := nextId, serial := 0, view := fixedView, layer := 0, slice := 0,
          step := 0, scale := 1, exact := true,
          region := (0, 0, Float.ofNat item.width, Float.ofNat item.height),
          width := item.width, height := item.height, grouped := false,
          name := fixedName item.key,
          reason := if st.held.any (·.name == fixedName item.key) then "host" else "new" }
        nextId := nextId + 1
        rasterJson := rasterJson ++ [.object [("id", .number (toString r.id)),
          ("serial", .number "0"), ("width", .number (toString r.width)),
          ("height", .number (toString r.height)), ("bytesSection", .number (toString sections.size)),
          ("reason", .string r.reason)]]
        sections := sections.push px.bitmap
        made := made.push r
        madeDrawn := true
        found := some r
    else if found.isNone && item.make && item.width > 0 && item.height > 0 then
      let tooBig := item.width > input.maxDim || item.height > input.maxDim ||
        item.width * item.height * 4 > capLayer
      if tooBig && item.draw then return (.fallback ["raster-above-cap"], st)
      -- a drawn tile of a page layout that the host has shown, whose task has not ended or not
      -- started: the frame is drawn without it (the clear colour shows there) and a later frame
      -- takes it, so a scroll frame never waits for a tile (issue 1495)
      let ready := pend.isSome && st.ready.contains item.key
      let wait := st.readyKnown && !input.cpu && item.draw && !tooBig && !ready &&
        item.group != "" && st.shownGroups.contains item.group
      if wait then
        if pend.isNone && !started.any (·.1 == item.key) then
          started := started.push (item.key, Task.spawn fun _ => fixedSections item)
        deferred := item.key :: deferred
        continue
      if !tooBig && !item.draw && !input.cpu && pend.isNone && !madeDrawn && !madeAhead then
        -- a tile ahead: its sections on a worker thread; a later frame that draws it takes them
        started := started.push (item.key, Task.spawn fun _ => fixedSections item)
        madeAhead := true
      if !tooBig && (item.draw || (input.cpu && !madeDrawn && !madeAhead)) then
        -- the sections: a task started for this tile, else made now (with CPU pixels for tests)
        let (built, pixels) : Except String (ByteArray × ByteArray × Nat × Nat) × Option ByteArray :=
          match pend with
          | some task => (task.get, none)
          | none =>
            match WebRenderSVG.toScene (WebPaint.cull (item.scene ())) with
            | .error x => (.error x, none)
            | .ok n => (n.layerSections, if input.cpu then some n.rgbaLayer else none)
        if pend.isSome then taken := item.key :: taken
        if item.draw && item.group != "" && !ready then waited := waited + 1
        match built with
          | .error x => return (.fallback ["raster-error: " ++ x], st)
          | .ok (data, tiles, nesting, kinds) =>
            if nesting > groupedDepth then return (.fallback ["raster-nesting"], st)
            let r : Raster := {
              id := nextId, serial := 0, view := fixedView, layer := 0, slice := 0,
              step := 0, scale := 1, exact := true,
              region := (0, 0, Float.ofNat item.width, Float.ofNat item.height),
              width := item.width, height := item.height, grouped := nesting > 0, kinds := input.rasterKinds kinds,
              name := fixedName item.key, data := data, tiles := tiles,
              reason := if st.held.any (·.name == fixedName item.key) then "host" else "new" }
            nextId := nextId + 1
            let k := sections.size
            sections := (sections.push data).push tiles
            -- `compositeCpu` (tests): the raster's CPU pixels, as `frameOf` gives them
            let mut cpuField : List (String × JSON.Json) := []
            if let some rgba := pixels then
              cpuField := [("pixelsSection", JSON.Json.number (toString sections.size))]
              sections := sections.push rgba
            made := made.push r
            if item.draw then madeDrawn := true else madeAhead := true
            rasterJson := rasterJson ++ [.object ([("id", .number (toString r.id)),
              ("serial", .number "0"), ("width", .number (toString r.width)),
              ("height", .number (toString r.height)), ("dataSection", .number (toString k)),
              ("tilesSection", .number (toString (k+1))), ("grouped", .bool r.grouped),
              ("reason", .string r.reason)] ++ input.kindsField r ++ cpuField)]
            found := some r
    match found with
    | none => if item.draw then return (.fallback ["raster-missing"], st)
    | some r =>
      if !used.any (·.id == r.id) then used := used.push r
      if item.draw then
        if item.group != "" && !shown.contains item.group then shown := item.group :: shown
        let m : Transform := item.transform.getD ⟨1, 0, 0, 1, Float.ofNat item.dx, Float.ofInt item.dy⟩
        ops := opRecord ops r.id m 1 item.scissor 0
        opCount := opCount + 1
  let total := used.foldl (fun (n : Nat) r => n + r.bytes) 0
  if total > capPage then return (.fallback ["raster-above-cap"], st)
  let usedIds := used.toList.map (·.id)
  let release := st.held.toList.filter (fun r => !usedIds.contains r.id) |>.map (·.id)
  let same := made.isEmpty && updates.isEmpty && canvasDraws.isEmpty && pageGpuCanvases.isEmpty && release.isEmpty && st.lastFrame.any fun (b, w, h) =>
    b == ops && w == input.width && h == input.height
  let shaders := if input.shaders == shaderVersion then "" else
    ",\"rasterWgsl\":" ++ NativeSVG.layerShaderJSON false ++
    ",\"rasterGroupedWgsl\":" ++ NativeSVG.layerShaderJSON true ++
    ",\"compositeWgsl\":" ++ quote compositeWgsl
  let num := fun (n : Nat) => toString n
  let head := "{\"compositeAbi\":\"lean-composite-v1\",\"width\":" ++ num input.width ++ ",\"height\":" ++ num input.height ++
    ",\"clear\":[1,1,1,1],\"rasters\":" ++ (JSON.Json.array rasterJson).toString ++
    (if updates.isEmpty then "" else ",\"pixelUpdates\":" ++ (JSON.Json.array updates).toString) ++
    (if canvasDraws.isEmpty then "" else ",\"canvasDraws\":" ++ (JSON.Json.array canvasDraws).toString ++
      ",\"canvasShaderVersion\":" ++ toString L4Factoidal.PageCanvas.Gpu.shaderVersion ++
      (if input.canvasShaders == L4Factoidal.PageCanvas.Gpu.shaderVersion then "" else
        ",\"canvasWgsl\":" ++ quote L4Factoidal.PageCanvas.Gpu.wgsl)) ++
    (if canvasImages.isEmpty then "" else ",\"canvasImages\":" ++ (JSON.Json.array canvasImages).toString) ++
    (if pageGpuCanvases.isEmpty then "" else ",\"pageGpuCanvases\":" ++ (JSON.Json.array pageGpuCanvases).toString ++
      ",\"pageGpuWgsl\":" ++ quote pageGpuWgsl) ++
    ",\"release\":" ++ (JSON.Json.array (release.map fun i => .number (toString i))).toString ++
    ",\"compositeSection\":" ++ num sections.size ++ ",\"compositeOps\":" ++ num opCount ++
    ",\"compositeSame\":" ++ toString same ++ ",\"compositePolicy\":\"fixed\"" ++
    (if deferred.isEmpty then "" else ",\"compositeDeferred\":" ++ num deferred.length) ++
    (if waited == 0 then "" else ",\"compositeWaited\":" ++ num waited) ++
    ",\"shaderVersion\":" ++ num shaderVersion ++ shaders ++ input.rasterShadersField made ++ "}"
  -- the tasks of tiles still named ahead are kept; a task of a tile no item names is dropped
  let pending := (st.pending.filter fun (key, _) =>
    !taken.contains key && items.any fun i => i.key == key) ++ started
  -- the groups shown: those drawn now, and those still named that were shown before
  let shownGroups := shown ++ (st.shownGroups.filter fun g =>
    !shown.contains g && items.any (·.group == g))
  let st := {st with nextId, held := used, pending, lastFrame := some (ops, input.width, input.height)}
  let st := {st with shownGroups, ready := [], readyKnown := false}
  return (.composite (head, sections.push ops), st)

/-- The scroll tiles of a page: tile `k` holds page rows `k * rows .. (k+1) * rows`. -/
def tileRowsFor (width capLayer : Nat) : Nat :=
  max 1 (min 1024 (capLayer / (4 * max 1 width)))

/-- The most scroll tiles held ahead of the view in the direction of a fling (record section 14 of
the layers record): 3 tiles of at most 1,024 rows, at most 3 x 4.9 MB of textures at the 1,206
pixels of an iPhone 17 Pro at scale 3, and never more than `layerCap` each. -/
def maxAheadTiles : Nat := 3

/-- The tiles that the view `scroll .. scroll + view` needs (`drawn`), and the tiles to hold
ahead, nearest first: one before and one after, or with a direction of motion (`motion`: the
request's `wheelMotion`, positive when the content moves down, so the scroll goes up) only those
in that direction: enough to cover `ahead` rows past the view (the travel still to come of a fling,
`flingRemaining`), at least one and at most `maxAheadTiles`. `last` is the last tile of the page. -/
def scrollTiles (scroll view rows last : Nat) (motion : Int) (ahead : Nat := 0) : List Nat × List Nat :=
  let rows := max 1 rows
  let first := scroll / rows
  let lastShown := min last ((scroll + max 1 view - 1) / rows)
  let drawn := (List.range (lastShown + 1 - first)).map (first + ·)
  -- tiles ahead: those that hold rows of the next `ahead` rows past the view, 1 to maxAheadTiles
  let count := fun (n : Nat) => min maxAheadTiles (max 1 n)
  let before := if first > 0 && motion ≥ 0 then
      let n := count (if motion > 0 then first - (scroll - min scroll ahead) / rows else 1)
      (List.range (min n first)).map (first - 1 - ·)
    else []
  let after := if lastShown < last && motion ≤ 0 then
      let n := count (if motion < 0 then (scroll + max 1 view - 1 + ahead) / rows - lastShown else 1)
      (List.range (min n (last - lastShown))).map (lastShown + 1 + ·)
    else []
  (drawn, before ++ after)

-- a view of 2,300 rows at scroll 1,500 with tiles of 1,024 rows: tiles 1 to 3; ahead 0 and 4
#guard scrollTiles 1500 2300 1024 10 0 == ([1, 2, 3], [0, 4])
-- moving down the page (wheelMotion < 0): only the tile after
#guard scrollTiles 1500 2300 1024 10 (-24) == ([1, 2, 3], [4])
-- at the top, moving up: no tile before 0
#guard scrollTiles 0 2300 1024 10 24 == ([0, 1, 2], [])
-- the last tile is not passed
#guard scrollTiles 9000 2300 1024 10 0 == ([8, 9, 10], [7])
-- a fling down the page with 2,500 rows to come: the tiles to row 6,299, tiles 4 and 5 and 6
#guard scrollTiles 1500 2300 1024 10 (-24) 2500 == ([1, 2, 3], [4, 5, 6])
-- 4,000 rows to come: still at most 3 tiles
#guard scrollTiles 1500 2300 1024 10 (-24) 4000 == ([1, 2, 3], [4, 5, 6])
-- near the end of the page: no tile past the last
#guard scrollTiles 6500 2300 1024 9 (-24) 4000 == ([6, 7, 8], [9])
-- a fling up the page: the tiles before, nearest first
#guard scrollTiles 5000 2300 1024 10 24 3000 == ([4, 5, 6, 7], [3, 2, 1])
#guard scrollTiles 1500 2300 1024 10 24 3000 == ([1, 2, 3], [0])

/-- Kind: bound. Says: a frame holds at most `maxAheadTiles` tiles ahead in the direction of a
motion, whatever the travel still to come. -/
private theorem aheadList_length (c : Bool) (n k : Nat) (f : Nat → Nat) :
    (if c = true then (List.range (min (min maxAheadTiles n) k)).map f else []).length ≤ maxAheadTiles := by
  split
  · simp only [List.length_map, List.length_range]; omega
  · simp

theorem scrollTiles_ahead_le (scroll view rows last : Nat) (motion : Int) (ahead : Nat) (h : motion ≠ 0) :
    (scrollTiles scroll view rows last motion ahead).2.length ≤ maxAheadTiles := by
  unfold scrollTiles
  simp only
  rcases Int.lt_or_gt_of_ne h with hm | hm
  · have h1 : decide (0 ≤ motion) = false := by simp only [decide_eq_false_iff_not]; omega
    simp only [h1, Bool.and_false, Bool.false_eq_true, if_false, List.nil_append]
    exact aheadList_length _ _ _ _
  · have h1 : decide (motion ≤ 0) = false := by simp only [decide_eq_false_iff_not]; omega
    simp only [h1, Bool.and_false, Bool.false_eq_true, if_false, List.append_nil]
    exact aheadList_length _ _ _ _

#print axioms scrollTiles_ahead_le

/-- Kind: coverage. Says: the drawn tiles are consecutive from the tile of `scroll`. Does not
say: that they reach the bottom of the view when the page ends before it (the composite clear,
white, shows there, as the plain frame's scene shows its own background). -/
theorem scrollTiles_first (scroll view rows last : Nat) (motion : Int) (h : scroll / max 1 rows ≤ last) :
    (scrollTiles scroll view rows last motion).1.head? = some (scroll / max 1 rows) := by
  unfold scrollTiles
  simp only
  have : scroll / max 1 rows ≤ min last ((scroll + max 1 view - 1) / max 1 rows) := by
    apply Nat.le_min.mpr
    refine ⟨h, Nat.div_le_div_right ?_⟩
    have := Nat.le_max_left 1 view
    omega
  have hpos : 0 < min last ((scroll + max 1 view - 1) / max 1 rows) + 1 - scroll / max 1 rows := by omega
  cases hk : min last ((scroll + max 1 view - 1) / max 1 rows) + 1 - scroll / max 1 rows with
  | zero => omega
  | succ n => simp [List.range_succ_eq_map]

#print axioms scrollTiles_first

/-! ## Checks of `snapRegion` (record section 11.8)

A layer that does not move, at bounds origin (79.5945, 0.3125) in CSS pixels, at scale 2, with a
translation that has a fraction (0.6, 0.25): the raster origin goes to whole target pixels, the
raster covers the bounds, the op's translation is a whole number, and an edge of the content lands
on the target pixel where the plain path draws it. -/

private def snapM : Transform := ⟨2, 0, 0, 2, 0.6, 0.25⟩
private def snapB : WebHit.Bounds := (79.5945, 0.3125, 120.2, 30.7)
private def snapR : Raster :=
  let base : Raster := {
    id := 0
    serial := 0
    layer := 1
    slice := 0
    step := 0
    scale := 2
    exact := true
    region := (0, 0, 0, 0)
    width := 0
    height := 0
    grouped := false }
  match snapRegion snapM snapB with
  | some (region, w, h) => { base with id := 1, region := region, width := w + 2, height := h + 2 }
  | none => base
private def whole (x : Float) : Bool := (x - x.round).abs ≤ 1e-9

-- the origin in target pixels: floor(2 × 79.5945 + 0.6) = 159, floor(2 × 0.3125 + 0.25) = 0
#guard (snapRegion snapM snapB).any fun ((x0, y0, _, _), _, _) =>
  (2*x0 + 0.6 - 159).abs ≤ 1e-9 && (2*y0 + 0.25).abs ≤ 1e-9
-- the size: ceil(2 × 120.2 + 0.6) − 159 = 82, ceil(2 × 30.7 + 0.25) − 0 = 62
#guard (snapRegion snapM snapB).any fun (_, w, h) => w == 82 && h == 62
-- the raster covers the bounds
#guard (snapRegion snapM snapB).any fun (region, _, _) => Rect.contains region snapB
-- the op of a translate-only layer has a whole-number translation (158 = 159 − 1 edge pixel)
#guard snapR.id == 1 && whole (textureToTarget snapR snapM).e && whole (textureToTarget snapR snapM).f
#guard ((textureToTarget snapR snapM).e - 158).abs ≤ 1e-9 && ((textureToTarget snapR snapM).f + 1).abs ≤ 1e-9
-- the left edge of the content (x = 79.5945) is at target 159.789 through the raster, as on the
-- plain path (2 × 79.5945 + 0.6)
#guard
  let u := (snapB.1 - snapR.region.1) * snapR.scale + 1
  let t := textureToTarget snapR snapM
  (t.a * u + t.e - (2 * snapB.1 + 0.6)).abs ≤ 1e-9
-- a rotation, a skew or unequal scales: no snap (the region is today's)
#guard (snapRegion ⟨2, 0, 0, 3, 0, 0⟩ snapB).isNone
#guard (snapRegion ⟨0, 1, -1, 0, 0, 0⟩ snapB).isNone
-- already on whole pixels: the region does not grow
#guard (snapRegion ⟨1, 0, 0, 1, 0, 0⟩ (10, 20, 30, 40)).any fun (r, w, h) =>
  r == (10, 20, 30, 40) && w == 20 && h == 20

/-! ## Checks of `movesOf` (record section 11.9)

The root, layer 1 (`chip`, an opacity animation only) and layer 2 (`card`, a transform animation),
with layer 3 (`label`) below `card`. `moving` is what `movingNames` gives for
`WebPaint.transformMoving`: the names of the targets whose transform can change. -/

private def movesTree : LayerTree :=
  { layers := #[{id := {name := "root"}}, {id := {name := "chip"}}, {id := {name := "card"}},
                {id := {name := "label"}, parent := 2}], leaves := #[] }

-- an opacity animation only: not in `moving`, so the layer does not move
#guard !movesOf movesTree ["card"] 1
-- a transform animation in progress: the layer and the layers below it move
#guard movesOf movesTree ["card"] 2 && movesOf movesTree ["card"] 3
-- after the end of the transform animation (`transformMoving` gives no target): nothing moves
#guard !movesOf movesTree [] 2 && !movesOf movesTree [] 3
-- the root never moves
#guard !movesOf movesTree ["root"] 0

/-! ## Checks of `settles` and the `settle` raster (record section 11.10)

One `g#f` with a rectangle, a paint target, in a 48 × 40 frame at device scale 1. Each run gives,
for each frame, the reasons of the new rasters and whether every op is the identity scale with a
whole-number translation (`unit`).

Run A (translation only): frame 1 in motion at (10.3, 5.7) makes a raster (`new`, snapped: unit);
frame 2 in motion at (10.55, 5.2) uses it with a fraction; the next 29 frames at rest (below
`settleAfter`) make none; the 30th frame at rest makes one `settle` raster, unit; the next makes
none.

Run B (uniform scale 0.804, as the rain of the ident page at scale 3): in motion the raster is at
the scale step 1, so its op has scale 0.804 (not unit); at rest, at the 30th frame, one `settle`
raster at scale 0.804, whose op is unit.

Run C: a layer that rests for 29 frames between two motions makes no raster. -/

private def settleScene : Option Scene :=
  (NativeSVG.parse ("<svg xmlns='http://www.w3.org/2000/svg' width='48' height='40'>" ++
    "<g id='f'><rect x='5' y='6' width='20' height='10' fill='teal'/></g></svg>") 48 40).toOption.map
    WebRenderSVG.fromScene

private def settlePlan : WebPaint.Plan :=
  {targets := ({} : Std.TreeMap Nat WebPaint.Target).insert 0 {node := 0, group := some "f", path := [], base := ""}}

private def word32 (b : ByteArray) (i : Nat) : UInt32 :=
  b[i]!.toUInt32 ||| (b[i+1]!.toUInt32 <<< 8) ||| (b[i+2]!.toUInt32 <<< 16) ||| (b[i+3]!.toUInt32 <<< 24)

private def f32At (b : ByteArray) (i : Nat) : Float := (Float32.ofBits (word32 b i)).toFloat

/-- Whether every op of the last frame is the identity scale with a whole-number translation. -/
private def opsUnit (st : State) : Option Bool :=
  match st.lastFrame with
  | some (b, _, _) =>
    let n := b.size / 64
    if n == 0 then none else
    some ((List.range n).all fun k =>
      let o := 64 * k
      (f32At b (o+8) - 1).abs ≤ 1e-6 && (f32At b (o+20) - 1).abs ≤ 1e-6 &&
      f32At b (o+12) == 0 && f32At b (o+16) == 0 && whole (f32At b (o+24)) && whole (f32At b (o+28)))
  | none => none

/-- One frame of the check: the new state, the reasons of the new rasters, and `opsUnit`. -/
private def settleFrame (st : State) (m : Transform) (moving : Bool) : Option (State × List String × Bool) := do
  let scene ← settleScene
  let input : Input := {
    scene := scene
    plan := settlePlan
    values := ({} : Std.TreeMap Nat (Transform × Option Float)).insert 0 (m, none)
    transformMoving := if moving then [0] else []
    serial := 1
    width := 48
    height := 40
    deviceScale := 1
    hostHas := st.held.toList.map (·.id) }
  match frameOf st input with
  | (.composite _, st') =>
    let fresh := st'.held.toList.filter fun r => !(st.held.any (·.id == r.id))
    let unit ← opsUnit st'
    some (st', fresh.map (·.reason), unit)
  | (.fallback _, _) => none

/-- The frames of a run, each a matrix and whether the layer moves. -/
private def settleRun (frames : List (Transform × Bool)) : Option (List (List String × Bool)) := do
  let mut st : State := {}
  let mut out : List (List String × Bool) := []
  for (m, moving) in frames do
    let (st', reasons, unit) ← settleFrame st m moving
    st := st'
    out := out ++ [(reasons, unit)]
  return out

private def tA1 : Transform := ⟨1, 0, 0, 1, 10.3, 5.7⟩
private def tA2 : Transform := ⟨1, 0, 0, 1, 10.55, 5.2⟩
private def tB1 : Transform := ⟨0.804, 0, 0, 0.804, 10.3, 5.7⟩
private def tB2 : Transform := ⟨0.804, 0, 0, 0.804, 10.55, 5.2⟩

private def rests (m : Transform) (n : Nat) : List (Transform × Bool) := List.replicate n (m, false)
private def none' (n : Nat) (unit : Bool) : List (List String × Bool) := List.replicate n ([], unit)

-- run A: translation with a fraction; one `settle` raster at the 30th frame at rest
#guard settleRun ([(tA1, true), (tA2, true)] ++ rests tA2 31) ==
  some ([(["new"], true), ([], false)] ++ none' 29 false ++ [(["settle"], true), ([], true)])
-- run B: uniform scale 0.804; in motion the op scales the texture and no raster is made; at rest
-- one `settle` raster at the op's scale, whose op is unit
#guard settleRun ([(tB1, true), (tB2, true)] ++ rests tB2 31) ==
  some ([(["new"], false), ([], false)] ++ none' 29 false ++ [(["settle"], true), ([], true)])
-- run C: 29 frames at rest between two motions: no raster after the first
#guard (settleRun ([(tB1, true), (tB2, true)] ++ rests tB2 29 ++ [(tB2, true), (tB2, true)])).map (·.map (·.1)) ==
  some ([["new"]] ++ List.replicate 32 [])
-- `settles`: never for a layer in motion; for a fraction or a texture scale that is not 1 at rest;
-- not for a raster whose op is already unit
#guard !settles true {snapR with region := (0.3, 0, 10, 10), exact := false} snapM
#guard settles false {snapR with region := (0.3, 0, 10, 10), exact := false} snapM
#guard !settles false snapR snapM
#guard settles false {snapR with scale := 4} snapM
#guard rasterReasons.contains "settle" && settleAfter == 30

/-! ## Checks of `fixedFrameOf` (record section 14)

Two rasters of the 48 × 40 test scene: `a` drawn, `b` ahead. Frame 1 makes `a` and starts the
task of `b` (it is not sent); frame 2 makes nothing and is `compositeSame`; frame 3 draws `b`: it
is made from the task's result; frame 4 moves `a` by 5 rows: no raster, not same; frame 5 names `a`
only: `b` is released. With `cpu` a tile ahead is made in a frame that makes no drawn raster, as
before the tasks. -/

private def fixedRun (frames : List (List (Scene → Fixed))) (cpu : Bool := false) :
    Option (List (Nat × Bool × List Nat × Nat)) := do
  let scene ← settleScene
  let mut st : State := {}
  let mut out : List (Nat × Bool × List Nat × Nat) := []
  for items in frames do
    let input : Input := {
      scene := scene, plan := settlePlan, values := {}, serial := 1, width := 48,
      height := 40, deviceScale := 1, hostHas := st.held.toList.map (·.id), cpu }
    match fixedFrameOf st input (items.map (· scene)) with
    | (.composite (head, _), st') =>
      let fresh := st'.held.toList.filter fun r => !(st.held.any (·.id == r.id))
      let released := st.held.toList.filter (fun r => !(st'.held.any (·.id == r.id))) |>.map (·.id)
      let same : Bool := (head.splitOn "\"compositeSame\":true").length > 1
      out := out ++ [(fresh.length, same, released, st'.held.size)]
      st := st'
    | (.fallback _, _) => none
  return out

/-- Pixel rasters (contract 9.11): frame 1 makes the 2 × 2 canvas from its 16 bytes; frame 2 has
no damage, so it is `compositeSame`; frame 3 has a damage of one pixel: no raster, a
`pixelUpdates` entry with 4 bytes, not same; frame 4 has a damage outside the canvas: nothing sent.
Each result: (rasters made, same, the pixel update text, its byte section sizes). -/
private def pixelRun (damages : List (Option (Nat × Nat × Nat × Nat))) : Option (List (Nat × Bool × Bool × List Nat)) := do
  let scene ← settleScene
  let mut st : State := {}
  let mut out := []
  for d in damages do
    let px : Pixels := ⟨ByteArray.mk (Array.replicate 16 9), d⟩
    let m : Transform := ⟨10, 0, 0, 10, 4, 0⟩
    let item : Fixed := {
      key := "canvas|7|2x2", width := 2, height := 2, transform := some m,
      pixels := some px, scene := fun _ => scene }
    let input : Input := {
      scene := scene, plan := settlePlan, values := {}, serial := 1, width := 48,
      height := 40, deviceScale := 1, hostHas := st.held.toList.map (·.id) }
    match fixedFrameOf st input [item] with
    | (.composite (head, sections), st') =>
      let fresh := st'.held.toList.filter fun r => !(st.held.any (·.id == r.id))
      let same : Bool := (head.splitOn "\"compositeSame\":true").length > 1
      let update : Bool := (head.splitOn "\"pixelUpdates\"").length > 1
      out := out ++ [(fresh.length, same, update, (sections.pop.toList.map (·.size)))]
      st := st'
    | (.fallback _, _) => none
  return out

#guard pixelRun [none, none, some (1, 1, 1, 1), some (1, 1, 2, 2)] ==
  some [(1, false, false, [16]), (0, true, false, []), (0, false, true, [4]), (0, true, false, [])]

private def fixedItem (key : String) (dy : Int) (draw : Bool) (sc : Scene) : Fixed :=
  { key, width := 48, height := 40, scene := fun _ => sc, dy, draw }

#guard fixedRun [[fixedItem "a" 0 true, fixedItem "b" 0 false], [fixedItem "a" 0 true, fixedItem "b" 0 false],
    [fixedItem "a" 0 true, fixedItem "b" 40 true], [fixedItem "a" 5 true, fixedItem "b" 40 false],
    [fixedItem "a" 5 true]] ==
  some [(1, false, [], 1), (0, true, [], 1), (1, false, [], 2), (0, false, [], 2), (0, false, [2], 1)]
/-- Frames of tiles of one group `g` with `markReady`'s facts (issue 1495): each frame gives the
keys whose tasks have ended. Each result: (rasters made, `compositeDeferred` count). -/
private def readyRun (frames : List (List (Scene → Fixed) × List String)) :
    Option (List (Nat × Nat)) := do
  let scene ← settleScene
  let mut st : State := {}
  let mut out : List (Nat × Nat) := []
  for (items, ready) in frames do
    let st0 : State := {st with readyKnown := true, ready := ready}
    let input : Input := {
      scene := scene, plan := settlePlan, values := {}, serial := 1, width := 48,
      height := 40, deviceScale := 1, hostHas := st.held.toList.map (·.id) }
    match fixedFrameOf st0 input (items.map (· scene)) with
    | (.composite (head, _), st') =>
      let fresh := st'.held.toList.filter fun r => !(st.held.any (·.id == r.id))
      let deferred := match (head.splitOn "\"compositeDeferred\":").drop 1 with
        | rest :: _ => (rest.takeWhile Char.isDigit).toNat!
        | [] => 0
      out := out ++ [(fresh.length, deferred)]
      st := st'
    | (.fallback _, _) => none
  return out

private def tileItem (key : String) (dy : Int) (draw : Bool) (sc : Scene) : Fixed :=
  { key, group := "g|", width := 48, height := 40, scene := fun _ => sc, dy, draw }

-- frame 1: the group is not shown yet, so `a` is made in the frame and the task of `b` starts;
-- frame 2: `b` is drawn but its task has not ended: the frame is drawn without it (no wait);
-- frame 3: the task has ended: `b` is made from it; frame 4: `c` was never started: its task
-- starts and the frame is drawn without it; frame 5: `c` is made from its task
#guard readyRun [([tileItem "a" 0 true, tileItem "b" 40 false], []),
    ([tileItem "a" 0 true, tileItem "b" 40 true], []),
    ([tileItem "a" 0 true, tileItem "b" 40 true], ["b"]),
    ([tileItem "b" 0 true, tileItem "c" 40 true], []),
    ([tileItem "b" 0 true, tileItem "c" 40 true], ["c"])] ==
  some [(1, 0), (0, 1), (1, 0), (0, 1), (1, 0)]
-- with `cpu`: frame 1 makes `a` only, frame 2 makes `b`, frame 3 makes nothing
#guard fixedRun (cpu := true) [[fixedItem "a" 0 true, fixedItem "b" 0 false],
    [fixedItem "a" 0 true, fixedItem "b" 0 false], [fixedItem "a" 0 true, fixedItem "b" 0 false]] ==
  some [(1, false, [], 1), (1, false, [], 2), (0, true, [], 2)]
-- a fixed raster is never taken by `frameOf` for a slice: its view is `fixedView`
#guard fixedView == 2147483647

end WebLayers
