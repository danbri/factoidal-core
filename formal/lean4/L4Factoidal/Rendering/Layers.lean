import L4Factoidal.Rendering.Scene

/-! # Compositor layers: the split of a scene tree into layers, and one frame of them

Design record: `docs/designissues/2026-12-03-gpu-compositor-layers.md`, sections 3.1 to 3.3
and 4. Tracking: https://github.com/danbri/factoidal-core/issues/1383.

This module is pure and total. No host calls it to draw: stage 0 of the record uses it only
to count what the layers of a page would cost (`WebDocument`, op `layerCount`).

* `split isLayer tree` walks the tree once, with a work stack (as `Node.lowerListTR` of
  `Scene.lean`), and gives a `LayerTree`: index 0 is the root (the page), then one `Layer` for
  each node that `isLayer` names, in the order in which the walk meets them. Each layer keeps
  its parent layer, the static wrappers (`between`) from its parent layer down to it, its own
  base transform, and its `parts` in paint order: `slice`s (runs of static leaves) and
  `child` layers. A slice is a range of `LayerTree.leaves`. A slice is never empty. A layer with
  no slice is a pass-through: it has no raster of its own.
* `frame lt values viewport` gives a `CompositePlan`: for each slice that is shown, one
  composite op with the matrix from layer content to target pixels (the product down the tree)
  and the opacity product. A layer whose opacity is not above 0 and its subtree give no op.
  It lists the isolation groups (record section 3.2) and the clips that cross a layer boundary,
  each with its class (axis-aligned in target pixels or not).
* `scaleStep`, `valid`, `rasterDims`, `rasterBytes`: the raster key and validity of record
  section 3.3.

The layout of the code follows the scene tree (`Rendering.Node`): a layer is a `.group`, a
`.clipped` or a `.paint` node. Static `g` opacity is not a node: the SVG reader puts an
`OpacityScope` (the source path of the `g` and its opacity) on every leaf under it. So the
static opacity scopes of a layer are read from the leaves (`noteScopes`), by source path. -/
namespace L4Factoidal.Rendering.Layers
open L4Factoidal.Rendering

/-- A layer: the name of its scene group (or a name for a painted shape), and the source path
of its element (`Primitive.element`, `OpacityScope.path`). The path is empty when unknown; then
no static opacity scope is matched to the layer. -/
structure LayerId where
  name : String
  path : List Nat := []
  deriving Repr, BEq, Inhabited

/-- A static node with children between a layer and a descendant leaf or layer. -/
inductive Wrap where
  | group (id : Option String) (transform : Transform)
  | clipped (id : Option String) (content : Transform) (clip : ClipRect)
  deriving Repr

instance : Inhabited Wrap := ⟨.group none identity⟩

/-- The transform from the wrapper's content to its parent frame. -/
def Wrap.transform : Wrap → Transform
  | .group _ t => t
  | .clipped _ t _ => t

/-- A part of a layer, in paint order: a run of `count` static leaves from `LayerTree.leaves`
at `start`, or a child layer (its index in `LayerTree.layers`). -/
inductive Part where
  | slice (start count : Nat)
  | child (layer : Nat)
  deriving Repr, BEq, Inhabited

/-- The scene node that a layer is. -/
inductive Form where
  | root | group | clipped | paint
  deriving Repr, BEq, Inhabited

structure Layer where
  id : LayerId
  /-- Index of the parent layer; the root's is 0. -/
  parent : Nat := 0
  depth : Nat := 0
  form : Form := .root
  /-- The static wrappers from the parent layer's content down to this layer, outer first. -/
  between : List Wrap := []
  /-- The node's own transform in the layout (`.group`, `.clipped` content, or the primitive's). -/
  base : Transform := identity
  /-- The clip of a `.clipped` layer, in its parent frame (as `Node.clipped`). -/
  clip : Option ClipRect := none
  /-- The static opacity of the layer itself: the `OpacityScope` with the layer's path, or the
  primitive's opacity for a `.paint` layer. -/
  ownOpacity : Float := 1
  /-- Static opacity scopes around this layer and below its parent layer. -/
  scopes : List OpacityScope := []
  parts : Array Part := #[]
  deriving Repr

instance : Inhabited Layer := ⟨{id := default}⟩

/-- One leaf, with the frame in which the walk met it. `parent`, `groupsRev` and `clipsRev` are
those of `Node.lowerListTR`; `wrapsRev` are the wrappers below the owning layer (innermost
first). -/
structure Leaf where
  owner : Nat
  wrapsRev : List Wrap
  item : PaintItem
  parent : Transform
  groupsRev : List (Option String)
  clipsRev : List ClipRect
  deriving Repr

def withClips (clips : List ClipRect) (item : PaintItem) : PaintItem :=
  {item with primitive := {item.primitive with clips := clips ++ item.primitive.clips}}

/-- The leaf lowered as `Node.lowerList` lowers it. -/
def Leaf.lower (l : Leaf) : PaintItem :=
  withClips l.clipsRev.reverse {l.item with primitive := l.item.primitive.lowerUnder l.parent l.groupsRev.reverse}

structure LayerTree where
  layers : Array Layer
  leaves : Array Leaf
  deriving Repr

/-- A pending sibling list with its frame. -/
structure Frame where
  nodes : List Node
  parent : Transform
  groupsRev : List (Option String)
  clipsRev : List ClipRect
  owner : Nat
  wrapsRev : List Wrap

/-- Leaf `index` goes to layer `owner`: the last slice grows, or a new slice starts. -/
def addLeaf (layers : Array Layer) (owner index : Nat) : Array Layer :=
  layers.modify owner fun l => match l.parts.back? with
    | some (.slice s c) =>
      if s + c == index then {l with parts := l.parts.pop.push (.slice s (c+1))}
      else {l with parts := l.parts.push (.slice index 1)}
    | _ => {l with parts := l.parts.push (.slice index 1)}

/-- A new layer under `owner`: the owner gets a `child` part. -/
def addLayer (layers : Array Layer) (owner : Nat) (layer : Layer) : Array Layer × Nat :=
  let index := layers.size
  let depth := ((layers[owner]?).map (·.depth)).getD 0 + 1
  ((layers.modify owner fun l => {l with parts := l.parts.push (.child index)}).push
    {layer with parent := owner, depth}, index)

/-- Static opacity scopes of a leaf, matched to each layer of its owner chain by source path:
the scope of the layer's own path is the layer's own opacity; a scope whose path is above the
layer's and not above its parent layer's is around the layer (`Layer.scopes`). The chain is at
most `fuel` long. -/
def noteScopes (layers : Array Layer) (scopes : List OpacityScope) : Nat → Nat → Array Layer
  | 0, _ => layers
  | fuel+1, at_ =>
    if at_ == 0 then layers else
    match layers[at_]? with
    | none => layers
    | some l =>
      let parentPath := ((layers[l.parent]?).map (·.id.path)).getD []
      let layers := if l.id.path.isEmpty then layers else scopes.foldl (fun acc s =>
        if s.path == l.id.path then
          (if l.form == .paint then acc else acc.modify at_ fun x => {x with ownOpacity := s.opacity})
        else if s.path.isPrefixOf l.id.path && !(s.path.isPrefixOf parentPath) &&
            !((acc[at_]?).any fun x => x.scopes.any (·.path == s.path)) then
          acc.modify at_ fun x => {x with scopes := x.scopes ++ [s]}
        else acc) layers
      noteScopes layers scopes fuel l.parent

/-- The work-stack walk (see the module doc). Each recursive call is a tail call. -/
def splitLoop (isLayer : Node → Option LayerId) :
    List Frame → Array Layer → List Leaf → Nat → LayerTree
  | [], layers, acc, _ => ⟨layers, acc.reverse.toArray⟩
  | ⟨[],_,_,_,_,_⟩ :: rest, layers, acc, n => splitLoop isLayer rest layers acc n
  | ⟨.paint item :: siblings,parent,groups,clips,owner,wraps⟩ :: rest, layers, acc, n =>
    match isLayer (.paint item) with
    | none =>
      let layers := noteScopes (addLeaf layers owner n) item.primitive.opacityScopes (layers.size+1) owner
      splitLoop isLayer (⟨siblings,parent,groups,clips,owner,wraps⟩ :: rest) layers
        (⟨owner,wraps,item,parent,groups,clips⟩ :: acc) (n+1)
    | some id =>
      let layer : Layer := {id := id, form := .paint, between := wraps.reverse,
                            base := item.primitive.transform, ownOpacity := item.primitive.opacity}
      let (layers,c) := addLayer layers owner layer
      let layers := noteScopes (addLeaf layers c n) item.primitive.opacityScopes (layers.size+1) c
      splitLoop isLayer (⟨siblings,parent,groups,clips,owner,wraps⟩ :: rest) layers
        (⟨c,[],item,parent,groups,clips⟩ :: acc) (n+1)
  | ⟨.group gid transform children :: siblings,parent,groups,clips,owner,wraps⟩ :: rest, layers, acc, n =>
    match isLayer (.group gid transform children) with
    | none =>
      splitLoop isLayer (⟨children,Math.Affine2.compose .float parent transform,gid :: groups,clips,owner,
        .group gid transform :: wraps⟩ :: ⟨siblings,parent,groups,clips,owner,wraps⟩ :: rest) layers acc n
    | some id =>
      let (layers,c) := addLayer layers owner {id := id, form := .group, between := wraps.reverse, base := transform}
      splitLoop isLayer (⟨children,Math.Affine2.compose .float parent transform,gid :: groups,clips,c,[]⟩ ::
        ⟨siblings,parent,groups,clips,owner,wraps⟩ :: rest) layers acc n
  | ⟨.clipped gid content clip children :: siblings,parent,groups,clips,owner,wraps⟩ :: rest, layers, acc, n =>
    match isLayer (.clipped gid content clip children) with
    | none =>
      splitLoop isLayer (⟨children,Math.Affine2.compose .float parent content,gid :: groups,
        clip.lowerUnder parent :: clips,owner,.clipped gid content clip :: wraps⟩ ::
        ⟨siblings,parent,groups,clips,owner,wraps⟩ :: rest) layers acc n
    | some id =>
      let layer : Layer := {id := id, form := .clipped, between := wraps.reverse,
                            base := content, clip := some clip}
      let (layers,c) := addLayer layers owner layer
      splitLoop isLayer (⟨children,Math.Affine2.compose .float parent content,gid :: groups,
        clip.lowerUnder parent :: clips,c,[]⟩ :: ⟨siblings,parent,groups,clips,owner,wraps⟩ :: rest) layers acc n
termination_by pending => (pending.map fun frame => 1 + sizeOf frame.nodes).sum
decreasing_by
  all_goals simp_all [List.cons.sizeOf_spec, Node.paint.sizeOf_spec,
    Node.group.sizeOf_spec, Node.clipped.sizeOf_spec]
  all_goals omega

/-- The layer tree of `tree` (a scene tree under the identity, as `Scene.tree`). -/
def split (isLayer : Node → Option LayerId) (tree : List Node) : LayerTree :=
  splitLoop isLayer [⟨tree,identity,[],[],0,[]⟩] #[{id := ⟨"",[]⟩}] [] 0

/-- A layer with no slice of its own. -/
def Layer.passThrough (l : Layer) : Bool := !l.parts.any fun p => match p with
  | .slice _ _ => true
  | .child _ => false

def Layer.slices (l : Layer) : List (Nat × Nat) := l.parts.toList.filterMap fun p => match p with
  | .slice s c => some (s,c)
  | .child _ => none

def Layer.children (l : Layer) : List Nat := l.parts.toList.filterMap fun p => match p with
  | .slice _ _ => none
  | .child c => some c

/-! ## One frame -/

/-- The target: its size in pixels, and the matrix from scene units to target pixels
(`Scene.mapping`, as `WebPaint.cull` makes it). -/
structure Viewport where
  width : Float
  height : Float
  root : Transform := identity
  deriving Repr

inductive ClipClass where
  /-- After the matrix the clip is a rectangle with sides parallel to the target's (a scissor). -/
  | axisAligned
  /-- Rotated or skewed: a clip in the composite shader. -/
  | general
  deriving Repr, BEq, Inhabited

/-- One composite op: the slice's raster drawn with `matrix` (layer content to target pixels)
and `opacity`. -/
structure Op where
  layer : Nat
  start : Nat
  count : Nat
  matrix : Transform
  opacity : Float
  deriving Repr

/-- A clip that crosses a layer boundary: a `.clipped` wrapper in a layer's `between`, or the
clip of a `.clipped` layer. -/
structure ClipUse where
  layer : Nat
  matrix : Transform
  clip : ClipRect
  kind : ClipClass
  deriving Repr

/-- A temporary texture that exact group opacity needs: the layer's own opacity in (0, 1) on a
layer with child layers and more than one slice in its subtree (`scope` none; `enter`), or a
static opacity scope in (0, 1) around a layer (`scope` its source path). -/
structure Isolation where
  layer : Nat
  scope : Option (List Nat)
  opacity : Float
  deriving Repr

structure CompositePlan where
  ops : Array Op := #[]
  isolations : Array Isolation := #[]
  clips : Array ClipUse := #[]
  /-- Layers met whose opacity is not above 0: they and their subtrees give no op. -/
  removed : Nat := 0
  /-- Layers shown, with their matrix and opacity. -/
  shown : Array (Nat × Transform × Float) := #[]
  deriving Repr

/-- The values of a frame by layer: its transform, and its opacity when the frame gives one. -/
abbrev Values := LayerId → Option (Transform × Option Float)

def nearZero (x : Float) : Bool := x.abs < 1e-6

def ClipClass.of (m : Transform) : ClipClass :=
  if (nearZero m.b && nearZero m.c) || (nearZero m.a && nearZero m.d) then .axisAligned else .general

/-- The opacity of layer `l` itself in this frame: the frame's value, else the static one. -/
def ownOpacityAt (values : Values) (l : Layer) : Float :=
  match values l.id with
  | some (_, some o) => o
  | _ => l.ownOpacity

/-- Layer `l` is drawn in this frame only when its own opacity is above 0. -/
def ownShown (values : Values) (l : Layer) : Bool := ownOpacityAt values l > 0

def transformAt (values : Values) (l : Layer) : Transform :=
  match values l.id with
  | some (m, _) => m
  | none => l.base

/-- A stack entry of `frameLoop`: a layer, its next part, its matrix and its opacity. -/
structure Visit where
  layer : Nat
  next : Nat
  matrix : Transform
  opacity : Float

/-- The loop of `slicesBelow`: a work stack of layers, and the count `n`. Each step takes one
layer. With no fuel left the answer is 2. -/
def slicesBelowLoop (lt : LayerTree) : Nat → List Nat → Nat → Nat
  | 0, _, _ => 2
  | _+1, [], n => n
  | fuel+1, c :: rest, n => match lt.layers[c]? with
    | none => slicesBelowLoop lt fuel rest n
    | some l => slicesBelowLoop lt fuel (l.children ++ rest) (n + l.slices.length)

/-- The slices in the subtree of layer `c`: its own and those of every descendant layer, shown in
this frame or not. Fuel: the number of layers plus one (a layer tree has each layer once). With
no fuel left the answer is 2, so that `enter` keeps the isolation group. -/
def slicesBelow (lt : LayerTree) (c : Nat) : Nat := slicesBelowLoop lt (lt.layers.size + 1) [c] 0

/-- The child layer `c` under a parent at `matrix` and `opacity`: its clips, isolation groups,
and its visit (none when it is not shown).

The layer's own opacity in (0, 1) gives an isolation group only when the subtree of the layer
has more than one slice (`slicesBelow`). With one slice, the one op of the subtree has the
product of the opacities down the tree, and group opacity on a group with one raster gives the
same picture as that opacity on the raster: no second raster overlaps it
(https://github.com/danbri/factoidal-core/issues/1385, rule A). A static opacity scope around
the layer keeps its isolation group: the scope can hold content of the parent layer too. -/
def enter (lt : LayerTree) (values : Values) (plan : CompositePlan) (c : Nat) (matrix : Transform)
    (opacity : Float) : CompositePlan × Option Visit :=
  match lt.layers[c]? with
  | none => (plan, none)
  | some l =>
    -- the static wrappers between the parent and the layer, with their clips
    let (m, clips) := l.between.foldl (fun (m, cs) w => match w with
      | .group _ t => (Math.Affine2.compose .float m t, cs)
      | .clipped _ t clip =>
        let cm := Math.Affine2.compose .float m clip.transform
        (Math.Affine2.compose .float m t, cs.push {layer := c, matrix := cm, clip, kind := ClipClass.of cm}))
      (matrix, plan.clips)
    let own := transformAt values l
    let clips := match l.clip with
      | some clip =>
        -- `WebPaint.patch` moves the clip of an animated `.clipped` group with it
        let ct := if (values l.id).isSome then own else clip.transform
        let cm := Math.Affine2.compose .float m ct
        clips.push {layer := c, matrix := cm, clip, kind := ClipClass.of cm}
      | none => clips
    let scopeProduct := l.scopes.foldl (fun p s => p * s.opacity) 1
    let o := opacity * scopeProduct * ownOpacityAt values l
    if ownShown values l && o > 0 then
      let screen := Math.Affine2.compose .float m own
      let iso := l.scopes.filterMap fun s =>
        if s.opacity < 1 then some {layer := c, scope := some s.path, opacity := s.opacity} else none
      let ownO := ownOpacityAt values l
      let iso := if ownO < 1 && !l.children.isEmpty && slicesBelow lt c > 1 then
        iso ++ [{layer := c, scope := none, opacity := ownO}] else iso
      ({plan with clips, isolations := plan.isolations ++ iso.toArray, shown := plan.shown.push (c, screen, o)},
        some ⟨c, 0, screen, o⟩)
    else ({plan with clips, removed := plan.removed + 1}, none)

/-- The parts walk with a stack of visits. `fuel` bounds the steps: each step takes a part of a
layer, and `frame` gives the number of parts of the tree plus one. -/
def frameLoop (lt : LayerTree) (values : Values) : Nat → List Visit → CompositePlan → CompositePlan
  | 0, _, plan => plan
  | _+1, [], plan => plan
  | fuel+1, v :: rest, plan =>
    match (lt.layers[v.layer]?).bind (·.parts[v.next]?) with
    | none => frameLoop lt values fuel rest plan
    | some (.slice s n) =>
      frameLoop lt values fuel ({v with next := v.next + 1} :: rest)
        {plan with ops := plan.ops.push {layer := v.layer, start := s, count := n, matrix := v.matrix, opacity := v.opacity}}
    | some (.child c) =>
      match enter lt values plan c v.matrix v.opacity with
      | (plan, some w) => frameLoop lt values fuel (w :: {v with next := v.next + 1} :: rest) plan
      | (plan, none) => frameLoop lt values fuel ({v with next := v.next + 1} :: rest) plan

def partCount (lt : LayerTree) : Nat := lt.layers.foldl (fun n l => n + l.parts.size + 1) 1

/-- One frame of the layer tree: see the module doc and record section 3.2. The root's own
opacity is that of its values (normally none: 1). -/
def frame (lt : LayerTree) (values : Values) (viewport : Viewport) : CompositePlan :=
  match lt.layers[0]? with
  | none => {}
  | some root =>
    if ownShown values root then
      frameLoop lt values (partCount lt) [⟨0, 0, viewport.root, ownOpacityAt values root⟩] {}
    else {removed := 1}

/-! ## Raster key and validity (record section 3.3) -/

/-- The largest singular value of the linear part of `m`: how many target pixels one unit of
layer content is at most. -/
def scaleOf (m : Transform) : Float :=
  let s := m.a*m.a + m.b*m.b + m.c*m.c + m.d*m.d
  let det := m.a*m.d - m.b*m.c
  let disc := max 0 (s*s - 4*det*det)
  Float.sqrt ((s + Float.sqrt disc) / 2)

/-- The scale of step `k`: `2^k × deviceScale`. -/
def stepScale (deviceScale : Float) (k : Int) : Float :=
  deviceScale * Float.pow 2 (Float.ofInt k)

/-- The step of a raster made at scale `σ`: the smallest `k` (from -16 to 16) with
`stepScale deviceScale k ≥ σ`, so that the raster is not enlarged when it is made. -/
def scaleStep (deviceScale σ : Float) : Int :=
  if !(σ > 0) || !(deviceScale > 0) then 0 else
  let k := (Float.log2 (σ / deviceScale)).ceil
  let k := max (-16) (min 16 k)
  let k : Int := if k < 0 then -((-k).toUInt64.toNat : Int) else (k.toUInt64.toNat : Int)
  -- one correction for the rounding of `log2`
  if stepScale deviceScale k < σ && k < 16 then k + 1 else k

structure RasterKey where
  serial : Nat
  layer : Nat
  slice : Nat
  step : Int
  deriving Repr, BEq, Inhabited

/-- A rectangle `x0 y0 x1 y1` in layer content units. -/
abbrev Rect := Float × Float × Float × Float

def Rect.contains (outer inner : Rect) : Bool :=
  outer.1 ≤ inner.1 && outer.2.1 ≤ inner.2.1 && inner.2.2.1 ≤ outer.2.2.1 && inner.2.2.2 ≤ outer.2.2.2

structure Raster where
  key : RasterKey
  /-- The scale of the step (`stepScale`). -/
  scale : Float
  /-- The raster covers the whole slice, not only the part in the viewport. -/
  full : Bool
  /-- The rastered region in layer content units. -/
  region : Rect

/-- The scale part of validity: the frame's scale is in `[s/2, s·√2]` for the raster's scale `s`. -/
def scaleValid (scale : Float) (m : Transform) : Bool :=
  let σ := scaleOf m
  σ ≥ scale / 2 && σ ≤ scale * 1.4142135623730951

/-- A raster is valid for a frame at `m` that needs region `needed` (the slice inside the inverse
viewport) while the scale is valid and the raster covers the region. -/
def valid (r : Raster) (m : Transform) (needed : Rect) : Bool :=
  scaleValid r.scale m && (r.full || r.region.contains needed)

/-- Pixels of a length at a scale, rounded up; 0 for a length that is not above 0. -/
def pixelsOf (length scale : Float) : Nat :=
  let x := (length * scale).ceil
  if x > 0 then x.toUInt64.toNat else 0

/-- The raster's size in pixels, before any cap. -/
def rasterSize (width height scale : Float) : Nat × Nat :=
  (pixelsOf width scale, pixelsOf height scale)

/-- The size with each side at most the texture dimension `maxDim`. -/
def rasterDims (width height scale : Float) (maxDim : Nat) : Nat × Nat :=
  let (w, h) := rasterSize width height scale
  (min w maxDim, min h maxDim)

/-- Bytes of an `rgba8unorm` raster. -/
def rasterBytes (dims : Nat × Nat) : Nat := dims.1 * dims.2 * 4

/-! ## Theorems (record section 4) -/


def pendingLower (pending : List Frame) : List PaintItem :=
  pending.flatMap fun f => (Node.lowerList f.parent f.groupsRev.reverse f.nodes).map (withClips f.clipsRev.reverse)

theorem withClips_addClip (clips : List ClipRect) (clip : ClipRect) (item : PaintItem) :
    withClips clips (item.addClip clip) = withClips (clips ++ [clip]) item := by
  simp [withClips, PaintItem.addClip, Primitive.addClip, List.append_assoc]

theorem withClips_nil : withClips [] = id := by
  funext item
  cases item with
  | mk source primitive => cases primitive; rfl

/-- The loop invariant of `split_reassemble`: the leaves made so far, then the pending frames. -/
theorem splitLoop_leaves (isLayer : Node → Option LayerId) (pending : List Frame) (layers : Array Layer)
    (acc : List Leaf) (n : Nat) :
    (splitLoop isLayer pending layers acc n).leaves.toList.map Leaf.lower =
      acc.reverse.map Leaf.lower ++ pendingLower pending := by
  induction pending, layers, acc, n using splitLoop.induct isLayer
  all_goals
    rw [splitLoop]
    simp_all (config := {zetaDelta := true}) [pendingLower, Node.lowerList, Node.lower, List.map_append, List.append_assoc,
      List.map_map, Function.comp_def, withClips_addClip, Leaf.lower]

/-- Says: the leaves of the split, each lowered with the frame in which the walk met it
(`Leaf.lower`), in the order of `LayerTree.leaves`, are exactly the paint items that
`Node.lowerList` gives for the tree under the identity: no leaf is lost, repeated or moved, and each
keeps its transform, groups and clips (the same Float operations in the same order).
Does not say: that the layers' `parts` give the leaves in this order (`frame_order` is not proved;
the `#guard`s check it on small trees), nor anything of a frame with values other than the base
transforms. Pixel equality of a composited frame rests on tests (record section 4). -/
theorem split_reassemble (isLayer : Node → Option LayerId) (tree : List Node) :
    (split isLayer tree).leaves.toList.map Leaf.lower = Node.lowerList identity [] tree := by
  simp [split, splitLoop_leaves, pendingLower, withClips_nil]

/-- Layer `i` exists and its own opacity in this frame is above 0. -/
def Shown (lt : LayerTree) (values : Values) (i : Nat) : Prop :=
  ∃ l, lt.layers[i]? = some l ∧ ownShown values l = true

/-- `enter` adds no composite op. -/
theorem enter_ops (lt : LayerTree) (values : Values) (plan : CompositePlan) (c : Nat) (m : Transform) (o : Float) :
    (enter lt values plan c m o).1.ops = plan.ops := by
  unfold enter
  split
  · rfl
  · simp only []
    split <;> rfl

/-- A visit that `enter` gives is of a layer that is shown. -/
theorem enter_shown (lt : LayerTree) (values : Values) (plan : CompositePlan) (c : Nat) (m : Transform) (o : Float)
    (w : Visit) (h : (enter lt values plan c m o).2 = some w) : Shown lt values w.layer := by
  unfold enter at h
  split at h
  · simp at h
  · rename_i l hl
    simp only [] at h
    split at h
    · rename_i hs
      simp at h
      subst h
      exact ⟨l, hl, by simp_all⟩
    · simp at h

/-- The invariant of `frame_shown`: every op and every visit on the stack is of a shown layer. -/
theorem frameLoop_shown (lt : LayerTree) (values : Values) :
    ∀ (fuel : Nat) (stack : List Visit) (plan : CompositePlan),
    (∀ op ∈ plan.ops.toList, Shown lt values op.layer) → (∀ v ∈ stack, Shown lt values v.layer) →
    ∀ op ∈ (frameLoop lt values fuel stack plan).ops.toList, Shown lt values op.layer := by
  intro fuel
  induction fuel with
  | zero => intro stack plan hp _; simpa [frameLoop] using hp
  | succ fuel ih =>
    intro stack plan hp hs
    cases stack with
    | nil => simpa [frameLoop] using hp
    | cons v rest =>
      have hv := hs v (List.mem_cons_self ..)
      have hr : ∀ x ∈ rest, Shown lt values x.layer := fun x m => hs x (List.mem_cons_of_mem _ m)
      simp only [frameLoop]
      split
      · exact ih rest plan hp hr
      · apply ih
        · intro op m
          simp at m
          rcases m with m | m
          · exact hp op (by simpa using m)
          · subst m; exact hv
        · intro x m
          simp at m
          rcases m with m | m
          · subst m; exact hv
          · exact hr x m
      · rename_i c _
        split
        · rename_i plan' w he
          apply ih
          · intro op m
            have := enter_ops lt values plan c v.matrix v.opacity
            rw [he] at this
            simp at this
            rw [this] at m
            exact hp op m
          · intro x m
            simp at m
            rcases m with m | m | m
            · subst m
              have := enter_shown lt values plan c v.matrix v.opacity _ (by rw [he])
              exact this
            · subst m; exact hv
            · exact hr x m
        · rename_i plan' he
          apply ih
          · intro op m
            have := enter_ops lt values plan c v.matrix v.opacity
            rw [he] at this
            simp at this
            rw [this] at m
            exact hp op m
          · intro x m
            simp at m
            rcases m with m | m
            · subst m; exact hv
            · exact hr x m

/-- Says: every composite op of a frame is of a layer that exists and whose own opacity in the
frame (`ownOpacityAt`: the frame's value, else the static one) is above 0.
Does not say: that every shown layer gives an op, nor anything of the op's matrix or opacity. -/
theorem frame_shown (lt : LayerTree) (values : Values) (vp : Viewport) :
    ∀ op ∈ (frame lt values vp).ops.toList, Shown lt values op.layer := by
  unfold frame
  split
  · simp
  · rename_i root hroot
    split
    · rename_i hs
      apply frameLoop_shown
      · simp
      · intro x m
        simp at m
        subst m
        exact ⟨root, hroot, hs⟩
    · simp

/-- Says: when the frame gives layer `c` an opacity that is not above 0 (0, a negative number, or
NaN), no composite op of the frame is of layer `c`.
Does not say: that the layer's descendants give no op (`frame` does not visit them, but this theorem
does not state it), nor that the pixels equal those of the present path, where `WebPaint.patch`
fades each primitive. -/
theorem frame_opacity_zero (lt : LayerTree) (values : Values) (vp : Viewport) (c : Nat) (l : Layer)
    (m : Transform) (o : Float) (hl : lt.layers[c]? = some l) (hv : values l.id = some (m, some o))
    (ho : ¬ o > 0) : ∀ op ∈ (frame lt values vp).ops.toList, op.layer ≠ c := by
  intro op hop heq
  obtain ⟨l', hl', hs⟩ := frame_shown lt values vp op hop
  rw [heq, hl] at hl'
  cases hl'
  simp [ownShown, ownOpacityAt, hv] at hs
  exact ho hs

/-- Says: for a raster that covers its whole slice (`full`), validity does not depend on the
translation part of the frame's matrix, nor on the region that the frame needs: a translation
keeps such a texture valid (record section 3.3).
Does not say: that a raster cut to the viewport (`full` false) stays valid under a translation (it
does not when the needed region leaves the rastered region), nor anything of the pixels. -/
theorem valid_translation (r : Raster) (m : Transform) (e f : Float) (needed needed' : Rect)
    (hfull : r.full = true) :
    valid r {m with e := e, f := f} needed = valid r m needed' := by
  simp only [valid, hfull]
  rfl

/-- Says: a raster with each side at most the texture dimension `maxDim` (`rasterDims`) has at most
`maxDim * maxDim * 4` bytes.
Does not say: that a page's rasters fit the page budget of record section 3.5 (the budget
assignment of stage 3 is not written yet), nor that `maxDim` is the device's limit. -/
theorem rasterBytes_le (width height scale : Float) (maxDim : Nat) :
    rasterBytes (rasterDims width height scale maxDim) ≤ maxDim * maxDim * 4 := by
  unfold rasterBytes rasterDims
  exact Nat.mul_le_mul_right 4 (Nat.mul_le_mul (Nat.min_le_right _ _) (Nat.min_le_right _ _))


/-! ## Guards on small trees -/

private def sq (x : Float) : Primitive := {geometry := .rect x 0 10 10}
private def leaf (x : Float) (path : List Nat := []) (scopes : List OpacityScope := []) : Node :=
  .paint {primitive := {sq x with element := path, opacityScopes := scopes}}
private def tr (x y : Float) : Transform := ⟨1,0,0,1,x,y⟩
/-- Groups whose id starts with "L" are layers, with the path in the rest of the id's digits. -/
private def isL : Node → Option LayerId
  | .group (some g) _ _ | .clipped (some g) _ _ _ =>
    if g.startsWith "L" then some ⟨g, (g.drop 1).toString.toList.map fun c => c.toNat - '0'.toNat⟩ else none
  | .paint item => if item.primitive.element == [9] then some ⟨"P", [9]⟩ else none
  | _ => none
private def parts (lt : LayerTree) : List (List Part) := lt.layers.toList.map (·.parts.toList)
private def noValues : Values := fun _ => none
private def vp : Viewport := {width := 100, height := 100}

-- nested layers: root slice, L1 (slice, L12 (slice), slice), root slice
private def nested : List Node :=
  [leaf 0, .group (some "L1") (tr 5 0) [leaf 1, .group (some "L12") (tr 1 0) [leaf 2], leaf 3], leaf 4]
#guard parts (split isL nested) ==
  [[.slice 0 1, .child 1, .slice 4 1], [.slice 1 1, .child 2, .slice 3 1], [.slice 2 1]]
#guard (split isL nested).leaves.toList.map (·.owner) == [0,1,2,1,0]
#guard (split isL nested).layers.toList.map (·.parent) == [0,0,1]
#guard (split isL nested).layers.toList.map (·.depth) == [0,1,2]
#guard ((frame (split isL nested) noValues vp).ops.toList.map fun o => (o.layer, o.start)) ==
  [(0,0),(1,1),(2,2),(1,3),(0,4)]
-- the matrix of L12 is the product down the tree (translations 5 and 1)
#guard ((frame (split isL nested) noValues vp).ops.toList.map (·.matrix.e)) == [0,5,6,5,0]
-- a frame value replaces the base transform
#guard ((frame (split isL nested) (fun i => if i.name == "L1" then some (tr 50 0, none) else none) vp).ops.toList.map
  (·.matrix.e)) == [0,50,51,50,0]
-- a pass-through wrapper: L2 holds only L23
private def wrapper : List Node := [.group (some "L2") identity [.group (some "L23") (tr 1 1) [leaf 0, leaf 1]]]
#guard (split isL wrapper).layers.toList.map (·.passThrough) == [true, true, false]
#guard parts (split isL wrapper) == [[.child 1], [.child 2], [.slice 0 2]]
-- an empty slice is dropped: a group with no leaf gives no part
#guard parts (split isL [.group none identity [], .group (some "L1") identity [], leaf 0]) ==
  [[.child 1, .slice 0 1], []]
-- a static wrapper between layers is kept in `between`, and composed in the frame
private def wrapped : List Node := [.group none (tr 3 0) [.group (some "L1") (tr 4 0) [leaf 0]]]
#guard (split isL wrapped).layers[1]!.between.length == 1
#guard ((frame (split isL wrapped) noValues vp).ops.toList.map (·.matrix.e)) == [7]
-- opacity 0 removes the subtree
#guard (frame (split isL nested) (fun i => if i.name == "L1" then some (identity, some 0) else none) vp).ops.toList.map
  (·.layer) == [0,0]
#guard (frame (split isL nested) (fun i => if i.name == "L1" then some (identity, some 0) else none) vp).removed == 1
-- an opacity inside (0, 1) on a layer with child layers and more than one slice below it needs an
-- isolation group; on a leaf layer not
#guard slicesBelow (split isL nested) 1 == 3
#guard ((frame (split isL nested) (fun i => if i.name == "L1" then some (identity, some 0.5) else none) vp).isolations.toList.map
  (·.layer)) == [1]
#guard (frame (split isL nested) (fun i => if i.name == "L12" then some (identity, some 0.5) else none) vp).isolations.isEmpty
#guard ((frame (split isL nested) (fun i => if i.name == "L1" then some (identity, some 0.5) else none) vp).ops.toList.map
  (·.opacity)) == [1,0.5,0.5,0.5,1]
-- a static scope (path [5], opacity 0.5) around child layer L56: an isolation group
private def scopeTree : List Node :=
  [.group (some "L5") identity [leaf 0 [5,1] [{path := [5], opacity := 0.5}],
    .group (some "L56") identity [leaf 1 [5,6,1] [{path := [5,6], opacity := 0.8}, {path := [5], opacity := 0.5}]]]]
#guard (split isL scopeTree).layers.toList.map (·.ownOpacity) == [1, 0.5, 0.8]
#guard (split isL scopeTree).layers.toList.map (·.scopes.length) == [0, 0, 0]
-- L5's own opacity 0.5 holds child L56: one isolation group
#guard ((frame (split isL scopeTree) noValues vp).isolations.toList.map (·.layer)) == [1]
private def aroundTree : List Node :=
  [.group (some "L5") identity [leaf 0 [5,1], .group none identity [
    .group (some "L578") identity [leaf 1 [5,7,8,1] [{path := [5,7], opacity := 0.5}]]]]]
#guard (split isL aroundTree).layers[2]!.scopes.map (·.path) == [[5,7]]
#guard ((frame (split isL aroundTree) noValues vp).isolations.toList.map (·.scope)) == [some [5,7]]
#guard ((frame (split isL aroundTree) noValues vp).ops.toList.map (·.opacity)) == [1, 0.5]
-- rule A of https://github.com/danbri/factoidal-core/issues/1385: a chain of layers with one leaf
-- (as the eye of `g.wx` on the ident pages: wx > wy > wf > circle) gives no isolation group for an
-- opacity on its top layer; the one op has the opacity
private def half (name : String) : Values := fun i => if i.name == name then some (identity, some 0.5) else none
private def chain : List Node :=
  [.group (some "L1") identity [.group (some "L12") (tr 1 0) [.group (some "L123") (tr 0 1) [leaf 0]]]]
#guard slicesBelow (split isL chain) 1 == 1
#guard (frame (split isL chain) (half "L1") vp).isolations.isEmpty
#guard ((frame (split isL chain) (half "L1") vp).ops.toList.map (·.opacity)) == [0.5]
-- an opacity on the two upper layers of the chain: the product on the one op, still no isolation
-- group (the root is not given a value: its own opacity would be in the product too)
private def twoHalves : Values := fun i =>
  if i.name == "L1" || i.name == "L12" then some (identity, some 0.5) else none
#guard (frame (split isL chain) twoHalves vp).isolations.isEmpty
#guard ((frame (split isL chain) twoHalves vp).ops.toList.map (·.opacity)) == [0.25]
-- two child layers with one leaf each: two rasters that can overlap, the isolation group stays
private def twoKids : List Node :=
  [.group (some "L1") identity [.group (some "L12") identity [leaf 0], .group (some "L13") identity [leaf 1]]]
#guard slicesBelow (split isL twoKids) 1 == 2
#guard ((frame (split isL twoKids) (half "L1") vp).isolations.toList.map (·.layer)) == [1]
-- a static scope around a layer with one leaf keeps its isolation group (the scope rule is not
-- changed)
#guard slicesBelow (split isL aroundTree) 2 == 1
-- no fuel: 2, so that `enter` keeps the isolation group
#guard slicesBelowLoop (split isL chain) 0 [1] 0 == 2
-- a clip across a layer boundary: axis-aligned, then rotated by the layer's frame value
private def clippedTree : List Node :=
  [.clipped none identity ⟨0,0,50,50,identity⟩ [.group (some "L1") identity [leaf 0]]]
#guard ((frame (split isL clippedTree) noValues vp).clips.toList.map (·.kind)) == [.axisAligned]
private def rot : Transform := ⟨0.8,0.6,-0.6,0.8,0,0⟩
#guard ((frame (split isL [.group none rot [.clipped (some "L1") identity ⟨0,0,5,5,identity⟩ [leaf 0]]]) noValues vp).clips.toList.map
  (·.kind)) == [.general]
-- a painted shape as a layer
#guard parts (split isL [leaf 0, leaf 1 [9], leaf 2]) == [[.slice 0 1, .child 1, .slice 2 1], [.slice 1 1]]
-- scale step and validity
#guard scaleStep 3 3 == 0
#guard scaleStep 3 4 == 1
#guard scaleStep 3 120 == 6
#guard scaleStep 3 1.4 == -1
#guard (scaleOf ⟨2,0,0,3,7,7⟩ - 3).abs < 1e-9
#guard valid {key := default, scale := 3, full := true, region := (0,0,1,1)} ⟨3,0,0,3,100,-40⟩ (0,0,5,5)
#guard !valid {key := default, scale := 3, full := true, region := (0,0,1,1)} ⟨6,0,0,6,0,0⟩ (0,0,5,5)
#guard !valid {key := default, scale := 3, full := false, region := (0,0,1,1)} ⟨3,0,0,3,0,0⟩ (0,0,5,5)
#guard rasterDims 100.2 50 3 4096 == (301, 150)
#guard rasterDims 2000 50 3 4096 == (4096, 150)
#guard rasterBytes (rasterDims 10 10 2 4096) == 1600

#print axioms split_reassemble
#print axioms frame_opacity_zero
#print axioms valid_translation
#print axioms rasterBytes_le

end L4Factoidal.Rendering.Layers
