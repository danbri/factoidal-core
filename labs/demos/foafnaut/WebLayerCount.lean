import WebPaint
import L4Factoidal.Rendering.Layers

/-! # WebLayerCount: what the compositor layers of one frame would cost (engine op `layerCount`)

Stage 0 of `docs/designissues/2026-12-03-gpu-compositor-layers.md` (issue
https://github.com/danbri/factoidal-core/issues/1383). This module only counts. It draws
nothing and changes no engine state; no host reads it to draw.

The layers are the paint targets of the layout (`WebPaint.Plan.targets`: the SVG `g`, `text`
and shape elements whose `transform` or `opacity` a frame sets with no layout). The split and
the frame are `Rendering.Layers.split` and `Rendering.Layers.frame` on the layout's scene tree
(`Laid.scene.tree`, before `WebPaint.patch` and `WebPaint.cull`), with the frame's values from
`WebPaint.state`.

For each slice drawn, and for each device scale asked (`layerScales`, default 3 and 2), the raster
is the slice's bounds in layer content units inside the inverse of the viewport with a margin of
25% on each side (record section 3.6), at the scale step of the frame (`Layers.scaleStep`). A
raster that the caller holds (`layerHave`) is kept when it is still valid (`Layers.valid` for the
region inside the inverse viewport); otherwise the frame needs a new raster. The answer's `have` is
the set of rasters after the frame (kept and new); a raster not used in the frame is released.

Bounds are approximate: a path's bounds are those of its points and control points
(`WebHit.geometryBounds`), widened by the stroke width when it has a stroke; clips inside a slice
are not applied. -/
namespace WebLayerCount
open L4Factoidal L4Factoidal.Rendering L4Factoidal.Rendering.Layers

def pathKey (p : List Nat) : String := String.intercalate "." (p.map toString)

def layerIdOf (t : WebPaint.Target) : LayerId :=
  {name := t.group.getD ("@" ++ pathKey t.path), path := t.path}

/-- The targets by group id and by source path, and the frame's values by layer name. -/
structure Index where
  groups : Std.TreeMap String LayerId := {}
  shapes : Std.TreeMap String LayerId := {}
  values : Std.TreeMap String (Transform × Option Float) := {}

def index (plan : WebPaint.Plan) (values : Std.TreeMap Nat (Transform × Option Float)) : Index :=
  plan.targets.foldl (fun ix node t =>
    -- an HTML paint slot (`Target.frame`) is not a layer: stage 3 of
    -- docs/designissues/2026-12-04-html-paint-slots.md (`WebLayers.frameOf` falls back)
    if t.frame.isSome then ix else
    let id := layerIdOf t
    let ix := match t.group with
      | some g => {ix with groups := ix.groups.insert g id}
      | none => {ix with shapes := ix.shapes.insert (pathKey t.path) id}
    match values.get? node with
    | some v => {ix with values := ix.values.insert id.name v}
    | none => ix) {}

def isLayer (ix : Index) : Node → Option LayerId
  | .group (some g) _ _ => ix.groups.get? g
  | .clipped (some g) _ _ _ => ix.groups.get? g
  | .paint item => if item.primitive.element.isEmpty then none else ix.shapes.get? (pathKey item.primitive.element)
  | _ => none

/-- The bounds of a leaf in its owner layer's content units. The primitive's own transform is the
base of a `.paint` layer, so it is not applied for the leaf of such a layer. -/
def leafBounds (layers : Array Layer) (l : Leaf) : Option WebHit.Bounds :=
  let p := l.item.primitive
  (WebHit.geometryBounds p.geometry).map fun (x0,y0,x1,y1) =>
    let pad := match p.style.stroke with
      | .none => 0
      | _ => p.style.strokeWidth
    let b : WebHit.Bounds := (x0-pad,y0-pad,x1+pad,y1+pad)
    let paintLayer := ((layers[l.owner]?).map (·.form == .paint)).getD false
    let b := if paintLayer then b else WebHit.Bounds.through p.transform b
    l.wrapsRev.foldl (fun b w => WebHit.Bounds.through w.transform b) b

def scaled (f : Float) (m : Transform) : Transform := ⟨m.a*f,m.b*f,m.c*f,m.d*f,m.e*f,m.f*f⟩

def inverse (m : Transform) : Option Transform :=
  let det := m.a*m.d - m.b*m.c
  if !(det.abs > 1e-12) then none else
  some ⟨m.d/det, -m.b/det, -m.c/det, m.a/det, (m.c*m.f - m.d*m.e)/det, (m.b*m.e - m.a*m.f)/det⟩

def intersect (a b : WebHit.Bounds) : Option WebHit.Bounds :=
  let r : WebHit.Bounds := (max a.1 b.1, max a.2.1 b.2.1, min a.2.2.1 b.2.2.1, min a.2.2.2 b.2.2.2)
  if r.1 < r.2.2.1 && r.2.1 < r.2.2.2 then some r else none

/-- A raster that the caller holds: device scale in percent, layout serial, layer, slice start,
scale step, region. -/
structure Held where
  scale : Nat
  serial : Nat
  layer : Nat
  slice : Nat
  step : Int
  region : WebHit.Bounds

private def numF (x : Float) : JSON.Json :=
  if x.isFinite then .number (toString ((x * 1000).round / 1000)) else .number "0"
private def numN (n : Nat) : JSON.Json := .number (toString n)
private def numI (n : Int) : JSON.Json := .number (toString n)

def Held.toJson (h : Held) : JSON.Json :=
  let (x0,y0,x1,y1) := h.region
  .array [numN h.scale, numN h.serial, numN h.layer, numN h.slice, numI h.step, numF x0, numF y0, numF x1, numF y1]

private def jnum? : JSON.Json → Option Float
  | .number s => (CSS.number s).toOption
  | _ => none

def Held.ofJson : JSON.Json → Option Held
  | .array [s, se, l, sl, st, x0, y0, x1, y1] => do
    let s ← jnum? s; let se ← jnum? se; let l ← jnum? l; let sl ← jnum? sl; let st ← jnum? st
    let x0 ← jnum? x0; let y0 ← jnum? y0; let x1 ← jnum? x1; let y1 ← jnum? y1
    let nat := fun (f : Float) => f.round.toUInt64.toNat
    let int : Float → Int := fun f => if f < 0 then -((-f).round.toUInt64.toNat : Int) else (f.round.toUInt64.toNat : Int)
    some ⟨nat s, nat se, nat l, nat sl, int st, (x0,y0,x1,y1)⟩
  | _ => none

/-- The inputs of one count. -/
structure Input where
  scene : Scene
  plan : WebPaint.Plan
  values : Std.TreeMap Nat (Transform × Option Float)
  serial : Nat
  /-- The width and height of the frame in pixels at `requestScale` (device pixels per CSS pixel). -/
  width : Nat
  height : Nat
  requestScale : Float
  scales : List Float := [3, 2]
  held : List Held := []
  /-- The animated values in the layout key: not slots (`[node, property]`), and their text. -/
  notSlots : List (Nat × String) := []
  notSlotText : String := ""
  marks : Bool := false
  maxDim : Nat := 16384
  layerCap : Nat := 16 * 1024 * 1024
  pageCap : Nat := 64 * 1024 * 1024
  /-- Also give the per-layer dump (`dump`): one record for each layer and each op. -/
  dump : Bool := false

/-- One count: the JSON answer and the rasters held after the frame. -/
def transformJson (m : Transform) : JSON.Json :=
  .array [numF m.a, numF m.b, numF m.c, numF m.d, numF m.e, numF m.f]

/-- The clip rectangle in target pixels that applies to the ops of `layer`: the viewport
`(0,0,W,H)` and the bounds of every crossing clip of the layer and its ancestor layers. -/
def clipOf (lt : LayerTree) (plan : CompositePlan) (W H : Float) (layer : Nat) : Option WebHit.Bounds := Id.run do
  let mut chain : List Nat := []
  let mut at_ := layer
  for _ in [:lt.layers.size] do
    if at_ == 0 then break
    chain := at_ :: chain
    at_ := ((lt.layers[at_]?).map (·.parent)).getD 0
  let rects := plan.clips.toList.filter (fun c => chain.contains c.layer) |>.map fun c =>
    WebHit.Bounds.through c.matrix (c.clip.x, c.clip.y, c.clip.x + c.clip.width, c.clip.y + c.clip.height)
  return rects.foldl (fun (r : Option WebHit.Bounds) b => r.bind (intersect · b)) (some (0,0,W,H))

def formName : Form → String
  | .root => "root" | .group => "group" | .clipped => "clipped" | .paint => "paint"

def count (input : Input) : JSON.Json := Id.run do
  let ix := index input.plan input.values
  let lt := split (isLayer ix) input.scene.tree
  let m := input.scene.mapping
  let root : Transform := ⟨m.sx,0,0,m.sy,m.tx-m.minX*m.sx,m.ty-m.minY*m.sy⟩
  let w := Float.ofNat input.width
  let h := Float.ofNat input.height
  let values : Values := fun id => ix.values.get? id.name
  let plan := frame lt values {width := w, height := h, root}
  let bounds := lt.leaves.map (leafBounds lt.layers)
  let sliceBounds := fun (s n : Nat) => (List.range n).foldl (fun (acc : Option WebHit.Bounds) i =>
    match bounds[s+i]?.join with
    | some b => some ((acc.map (·.union b)).getD b)
    | none => acc) none
  let real := lt.layers.toList.drop 1
  let layerCount := real.length
  let passThroughs := real.filter (·.passThrough)
  let slices := lt.layers.foldl (fun n l => n + l.slices.length) 0
  let rootSlices := ((lt.layers[0]?).map (·.slices.length)).getD 0
  let maxDepth := lt.layers.foldl (fun n l => max n l.depth) 0
  let topLayers := real.filter (·.depth == 1)
  let topClipped := topLayers.filter fun l => l.between.any fun w => match w with
    | .clipped _ _ _ => true
    | .group _ _ => false
  let axis := plan.clips.toList.filter (·.kind == .axisAligned)
  let general := plan.clips.toList.filter (·.kind == .general)
  -- the rasters of the frame, for each scale
  let mut perScale : List (String × JSON.Json) := []
  let mut newHave : List Held := []
  let mut aboveCapAny := false
  for ds in input.scales do
    let f := ds / input.requestScale
    let pct := (ds * 100).round.toUInt64.toNat
    let W := w * f
    let H := h * f
    let mut rasters := 0
    let mut total := 0
    let mut rootBytes := 0
    let mut largest := 0
    let mut aboveCap := 0
    let mut fresh := 0
    let mut freshPx := 0
    let mut kept := 0
    let mut offscreen := 0
    let mut degenerate := 0
    -- why each new raster is new: no raster held for the slice, a new serial, the scale band,
    -- or the region (the first 8 of each frame, for diagnosis)
    let mut freshWhy : Std.TreeMap String Nat := {}
    let mut freshList : List JSON.Json := []
    let mut opDump : Array JSON.Json := #[]
    for op in plan.ops do
      let M := scaled f op.matrix
      let first := input.dump && ds == input.scales.headD 3
      let base : List (String × JSON.Json) := [("layer", numN op.layer), ("start", numN op.start),
        ("count", numN op.count), ("opacity", numF op.opacity), ("matrix", transformJson M),
        ("clip", match clipOf lt plan W H op.layer with
          | some (x0,y0,x1,y1) => .array [numF x0, numF y0, numF x1, numF y1]
          | none => .null),
        ("bounds", match sliceBounds op.start op.count with
          | some (x0,y0,x1,y1) => .array [numF x0, numF y0, numF x1, numF y1]
          | none => .null)]
      let sbO := sliceBounds op.start op.count
      let invO := inverse M
      let skip : Option String := match sbO, invO with
        | none, _ => some "no bounds"
        | _, none => some "degenerate"
        | some sb, some inv => if (intersect sb (WebHit.Bounds.through inv (0,0,W,H))).isNone then some "offscreen" else none
      if let some why := skip then
        if why == "degenerate" then degenerate := degenerate + 1
        if why == "offscreen" then offscreen := offscreen + 1
        if first then opDump := opDump.push (.object (base ++ [("raster", .string why)]))
        continue
      let some sb := sbO | continue
      let some inv := invO | continue
      let view := WebHit.Bounds.through inv (0,0,W,H)
      let wide := WebHit.Bounds.through inv (-0.25*W,-0.25*H,1.25*W,1.25*H)
      let some needed := intersect sb view | continue
      -- the root layer does not move: no margin (a margin of 25% made the root raster of the
      -- ident page 25.9 MB at scale 3, above the 16 MB cap)
      let region := if op.layer == 0 then needed else (intersect sb wide).getD needed
      let σ := scaleOf M
      let step := scaleStep ds σ
      let held := input.held.find? fun hd => hd.scale == pct && hd.serial == input.serial &&
        hd.layer == op.layer && hd.slice == op.start &&
        valid {key := default, scale := stepScale ds hd.step, full := false, region := hd.region} M needed
      let (rw, rh) := rasterSize (region.2.2.1 - region.1) (region.2.2.2 - region.2.1) (stepScale ds step)
      let bytes := rasterBytes (rasterDims (region.2.2.1 - region.1) (region.2.2.2 - region.2.1) (stepScale ds step) input.maxDim)
      rasters := rasters + 1
      total := total + bytes
      if op.layer == 0 then rootBytes := rootBytes + bytes
      largest := max largest (max rw rh)
      if rw > input.maxDim || rh > input.maxDim || rw * rh * 4 > input.layerCap then aboveCap := aboveCap + 1
      let rasterJson := fun (why : String) => JSON.Json.object [("scale", numF (stepScale ds step)),
        ("region", .array [numF region.1, numF region.2.1, numF region.2.2.1, numF region.2.2.2]),
        ("width", numN rw), ("height", numN rh), ("bytes", numN bytes), ("why", .string why)]
      match held with
      | some hd =>
        kept := kept + 1
        newHave := hd :: newHave
        if first then opDump := opDump.push (.object (base ++ [("raster", rasterJson "kept")]))
      | none =>
        fresh := fresh + 1
        freshPx := freshPx + rw * rh
        let same := input.held.find? fun hd => hd.scale == pct && hd.layer == op.layer && hd.slice == op.start
        let why := match same with
          | none => "none held"
          | some hd =>
            if hd.serial != input.serial then "new serial"
            else if !(scaleValid (stepScale ds hd.step) M) then "scale"
            else "region"
        freshWhy := freshWhy.insert why (freshWhy.getD why 0 + 1)
        if first then opDump := opDump.push (.object (base ++ [("raster", rasterJson why)]))
        if freshList.length < 8 then
          freshList := freshList ++ [.object [("layer", numN op.layer), ("slice", numN op.start),
            ("why", .string why), ("width", numN rw), ("height", numN rh), ("scale", numF σ)]]
        newHave := ⟨pct, input.serial, op.layer, op.start, step, region⟩ :: newHave
    if aboveCap > 0 || total > input.pageCap then aboveCapAny := aboveCapAny || ds == input.scales.headD 3
    perScale := perScale ++ [(toString pct, JSON.Json.object [
      ("rasters", numN rasters), ("bytes", numN total), ("rootBytes", numN rootBytes),
      ("largestDimension", numN largest), ("aboveCap", numN aboveCap), ("overPageCap", .bool (total > input.pageCap)),
      ("kept", numN kept), ("new", numN fresh), ("newPixels", numN freshPx),
      ("offscreen", numN offscreen), ("degenerate", numN degenerate),
      ("newWhy", .object (freshWhy.toList.map fun (k, n) => (k, numN n))),
      ("opDump", .array opDump.toList),
      ("newList", .array freshList)])]
  let reasons : List String :=
    (if plan.isolations.isEmpty then [] else ["isolation group needed"]) ++
    (if general.isEmpty then [] else ["clip not axis-aligned"]) ++
    (if aboveCapAny then ["raster above the cap"] else []) ++
    (if input.marks then ["marks or selection present"] else [])
  let byProperty := input.notSlots.foldl (fun (acc : Std.TreeMap String Nat) (_, p) => acc.insert p (acc.getD p 0 + 1)) {}
  let targetNodes := input.plan.targets
  let animatedOpacityLayers := input.values.foldl (fun n _ v => if v.2.isSome then n + 1 else n) 0
  let layerDump : List JSON.Json := if !input.dump then [] else
    (List.range lt.layers.size).filterMap fun i => lt.layers[i]?.map fun l =>
      let v := ix.values.get? l.id.name
      .object [("index", numN i), ("name", .string l.id.name), ("parent", numN l.parent),
        ("depth", numN l.depth),
        ("kind", .string (if i == 0 then "root" else if l.passThrough then "pass-through" else formName l.form)),
        ("transformSlot", .bool v.isSome), ("opacitySlot", .bool ((v.bind (·.2)).isSome)),
        ("ownOpacity", numF l.ownOpacity)]
  let notSlotDump : List JSON.Json := if !input.dump then [] else
    input.notSlots.map fun (n, p) => .object [("node", numN n), ("property", .string p),
      ("layerName", match input.plan.targets.get? n with
        | some t => .string (layerIdOf t).name
        | none => .null)]
  return .object ((if input.dump then [("dump", JSON.Json.object [("layers", .array layerDump),
      ("notSlots", .array notSlotDump)])] else []) ++ [
    ("serial", numN input.serial),
    ("layers", numN layerCount),
    ("passThroughs", numN passThroughs.length),
    ("passThroughNames", .array ((passThroughs.take 16).map fun l => .string l.id.name)),
    ("slices", numN slices),
    ("rootSlices", numN rootSlices),
    ("leaves", numN lt.leaves.size),
    ("maxDepth", numN maxDepth),
    ("topLayers", numN topLayers.length),
    ("topLayersUnderClip", numN topClipped.length),
    ("ops", numN plan.ops.size),
    ("removed", numN plan.removed),
    ("isolations", numN plan.isolations.size),
    ("isolationScopes", numN (plan.isolations.toList.filter (·.scope.isSome)).length),
    ("clipsAxisAligned", numN axis.length),
    ("clipsGeneral", numN general.length),
    ("animatedOpacityLayers", numN animatedOpacityLayers),
    ("notSlots", numN input.notSlots.length),
    ("notSlotsByProperty", .object (byProperty.toList.map fun (p, n) => (p, numN n))),
    ("notSlotNodesThatAreLayers", numN (input.notSlots.filter fun (n, _) => targetNodes.contains n).length),
    ("notSlotHash", .string (toString input.notSlotText.hash)),
    ("marks", .bool input.marks),
    ("fallback", .array (reasons.map .string)),
    ("scales", .object perScale),
    ("have", .array (newHave.reverse.map Held.toJson))])

end WebLayerCount
