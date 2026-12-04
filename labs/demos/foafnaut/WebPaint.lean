import WebRender
import WebHit
import L4Factoidal.Rendering.Smil
import L4Factoidal.JSON.Parser
import L4Factoidal.Rendering.Animation.Value

/-! # Paint-only changes: SVG `transform`, and SVG declarative animation

A change of the `transform` attribute of an SVG element moves what is drawn and
nothing else: no box, line or glyph of the page changes (SVG 2 §8.5: a transform
establishes a new user space; it does not take part in CSS layout). So such a change
must not lay the page out again, nor shape text again.

How (issue 1268, `FrameCost.paint_never_layouts`):

* `WebDocument` takes the `setAttribute` commands of `transform` out of the layout key
  (`slotKey`): the key keeps that the attribute was set, not its value. The layout is
  made with those attributes empty (the identity), and keeps a `Plan` of the elements
  whose transform a frame sets.
* A frame takes the kept layout, and `paint` puts each element's transform on its node
  of the scene: the group of a `g` or a `text` (by `id`; an element with none gets an
  id that no page can write, as it is only in the layout's copy of the arena), or the
  primitive of a shape or an image (by its source path). Only the band is drawn again.
* SVG animation (`animateTransform`, and `animate` of `opacity` on a shape), on the
  page clock (`animationTime`, ms) with the clicks of the page (`animationClicks`):
  `Smil` gives each animation's value at the time, and `paint` puts it on the scene
  in the same way. No script runs.
* An `opacity` value (a script's, an animation's, or a CSS animation's from the compositor,
  `WebDocument.compositedFrame`) is painted as the SVG reader draws it: on each primitive of a
  shape or of a `text` (whose glyphs are its paths), and as the opacity scope of a `g`
  (`OpacityScope`: the group's pixels are composited, then faded once), so that overlapping
  children do not show through each other. A value of 1 adds no scope (`placeScope_one`).

An element is painted this way when it is a `g`, `text` or a shape or `image`, its
SVG ancestors are `svg`, `g` or `a`, and neither it nor an ancestor is named by an
`href` or `url(#...)` of the document (`use`, `textPath`, clip paths and markers draw
another copy of what they name). Other script changes of `transform` are laid out as
before (`Plan.unpaintable`); an animation of another element or attribute is not run,
and the log says so: the element shows its base value. -/
namespace WebPaint
open L4Factoidal L4Factoidal.Rendering

def groupTags : List String := ["g","text"]
def shapeTags : List String := ["path","rect","circle","ellipse","line","polyline","polygon","image"]
/-- SVG animation elements (SVG 1.1 §19.2). They draw nothing; the layout's arena has a
comment in their place, so that the paths of the other elements stay. -/
def animationTags : List String := ["animate","animateTransform","set","animateMotion","animateColor"]

/-- Where an HTML paint slot was laid out (record `docs/designissues/2026-12-04-html-paint-slots.md`,
section 5.1): its border box `(x, y, w, h)` and its `transform-origin` `(cx, cy)` in the coordinates
of the parent of its scene group, and the transform from those coordinates to the coordinates of the
laid boxes (`Laid.boxes`, device pixels): a positive scale and a translation (`htmlFrames` refuses
any other). This is what a frame needs to make the matrix of a new value with no layout. -/
structure SlotFrame where
  node : Nat
  x : Float
  y : Float
  w : Float
  h : Float
  cx : Float
  cy : Float
  toBoxes : Transform := identity
  deriving Inhabited, Repr

structure Target where
  node : Nat
  /-- The `id` of the scene group of a `g` or `text`; `none` for a shape or image. -/
  group : Option String
  /-- The source path of the element (`Primitive.element`). -/
  path : List Nat
  /-- The `transform` attribute of the element in the page as parsed. -/
  base : String
  baseOpacity : Float := 1
  /-- For a `g`: the path of its opacity scope in the placed scene (`OpacityScope.path`): the id
  of its `svg` root, then its source path (`WebRender.placeSVG`, `WebRenderSVG.scopeOpacity`).
  None for a `text`, a shape or an image: the SVG reader puts their opacity on each primitive. -/
  scope : Option (List Nat) := none
  /-- For an HTML paint slot (`htmlFrames`): its slot frame. The matrix of a frame is then the
  value about the frame's origin (`slotMatrix`), not the value itself. None for an SVG target. -/
  frame : Option SlotFrame := none
  deriving Inhabited

inductive Kind where
  | transform (type : String)
  | opacity
  deriving Inhabited, BEq

structure Animation where
  target : Nat
  kind : Kind
  begins : List Smil.Begin
  dur : Nat
  active : Option Nat
  freeze : Bool
  values : Array (Array Float)
  keyTimes : Option (Array Float)
  discrete : Bool
  additive : Bool
  deriving Inhabited

structure Plan where
  targets : Std.TreeMap Nat Target := {}
  animations : Array Animation := #[]
  /-- Elements by `id`, for `id.click` begins. -/
  ids : Std.TreeMap String Nat := {}
  /-- The slots that this layout can not paint, each with the reason (`prepare`: `htmlElement`,
  `svgNotPaintable`, `referencedByUse`, `noSourcePath`, `duplicateId`, `noRootElement`;
  `WebDocument.layOutDOMIn`: `scriptAndCssSlot`, `importantOverride`, `noHtmlCascade`). The render
  entry writes the reason of the first in its layout reason (`unpaintableSlot:<reason>`). -/
  unpaintable : List (Nat × String) := []
  log : List String := []
  /-- The HTML elements that the layout laid out as `transform` paint slots
  (`Rendering.CSS.PositionStyle.slotGroup`, `WebDocument.layOutDOMIn`); `htmlFrames` makes their
  targets after the layout. -/
  htmlSlots : List Nat := []
  /-- For each laid box (by index in `Laid.boxes`) in the subtree of an HTML paint slot target: the
  slot targets of its ancestors and itself, innermost first (`htmlFrames`). A frame maps these boxes
  (`mapBoxes`). -/
  slotBoxes : Array (Nat × List Nat) := #[]
  deriving Inhabited

def Plan.empty (p : Plan) : Bool := p.targets.isEmpty

/-- The layout reason of a render that lays out again because the plan has a slot that it can not
paint (`WebDocument`, `renderWhy`): `unpaintableSlot:<reason of the first>`; `unpaintableSlot` when
the plan names none. -/
def unpaintableWhy (p : Plan) : String :=
  match p.unpaintable with
  | (_,why) :: _ => "unpaintableSlot:" ++ why
  | [] => "unpaintableSlot"

#guard unpaintableWhy {unpaintable := [(4,"htmlElement"),(5,"referencedByUse")]} == "unpaintableSlot:htmlElement"
#guard unpaintableWhy {} == "unpaintableSlot"

/-- The attributes a script sets that a frame paints with no layout. -/
def slotAttributes : List String := ["transform","opacity"]

/-- The values of a script's slots, by node: `transform` and `opacity`. `matrices` are the
`transform` values of CSS animations and transitions that the compositor gives as numbers
(`animatedTransformAffine`, `WebDocument.compositedFrame`); they are above `transforms`. -/
structure Slots where
  transforms : Std.TreeMap Nat String := {}
  opacities : Std.TreeMap Nat String := {}
  matrices : Std.TreeMap Nat Transform := {}
  /-- The `opacity` values of CSS animations and transitions that the compositor gives as
  numbers (`animatedOpacity`, `WebDocument.compositedFrame`); above `opacities`. -/
  alphas : Std.TreeMap Nat Float := {}
  /-- The `transform` values of CSS animations and transitions of HTML elements that the
  compositor gives as steps, because they have a percentage (`htmlTransformSteps`): an HTML slot
  resolves them against its box (`slotMatrix`). Above `matrices`. -/
  steps : Std.TreeMap Nat (List CSS.TransformStep) := {}
  deriving Inhabited

def Slots.isEmpty (s : Slots) : Bool :=
  s.transforms.isEmpty && s.opacities.isEmpty && s.matrices.isEmpty && s.alphas.isEmpty && s.steps.isEmpty

private def attr (n : DOM.Node) (key : String) : Option String :=
  (n.attrs.find? fun a => a.ns.isNone && a.lname == key).map (·.value)

private def href (n : DOM.Node) : Option String :=
  (n.attrs.find? fun a => a.lname == "href" && (a.ns.isNone || a.ns == some DOM.xlinkNS)).map (·.value)

/-- The ids that an `href` or a `url(#id)` of the document names. -/
def referencedIds (dom : DOM.Dom) : Std.TreeMap String Unit := Id.run do
  let mut out : Std.TreeMap String Unit := {}
  for n in dom.nodes do
    if n.type != .element then continue
    -- An animation names its target by `href`; it draws no copy of it.
    if n.ns == some DOM.svgNS && animationTags.contains n.lname then continue
    for a in n.attrs do
      let v := a.value.trimAscii.toString
      if a.lname == "href" && v.startsWith "#" then out := out.insert (v.drop 1).toString ()
      for part in (v.splitOn "url(").drop 1 do
        let inner := ((part.splitOn ")").headD "").trimAscii.toString
        let inner := (inner.replace "\"" "").replace "'" ""
        if inner.startsWith "#" then out := out.insert (inner.drop 1).toString ()
  return out

private def svgElement (n : DOM.Node) : Bool := n.type == .element && n.ns == some DOM.svgNS

/-- Why `paint` can not set the transform of element `id`, or `none` when it can (see the module
doc): `htmlElement` (not an SVG element), `svgNotPaintable` (an SVG element that is not a `g`,
`text`, shape or `image`, a `transform` that starts with `ref`, or an SVG ancestor other than
`svg`, `g` or `a`), `referencedByUse` (it or an SVG ancestor is named by an `href` or `url(#...)`).
Says: the first reason in that order. Does not say: that it is the only one. -/
def paintRefusal (dom : DOM.Dom) (referenced : Std.TreeMap String Unit) (id : Nat) : Option String := Id.run do
  let n := dom.get id
  if !svgElement n then return some "htmlElement"
  if !(groupTags.contains n.lname || shapeTags.contains n.lname) then return some "svgNotPaintable"
  if (attr n "transform").any (·.trimAscii.toString.startsWith "ref") then return some "svgNotPaintable"
  let mut at_ := some id
  for _ in [:dom.size+1] do
    let some k := at_ | return some "svgNotPaintable"
    let m := dom.get k
    if !svgElement m then return (if k != id then none else some "htmlElement")
    if k != id && !["g","svg","a"].contains m.lname then return some "svgNotPaintable"
    if (attr m "id").any referenced.contains then return some "referencedByUse"
    at_ := m.parent
  return some "svgNotPaintable"

/-- `id` is an element whose transform `paint` can set (see the module doc). -/
def paintable (dom : DOM.Dom) (referenced : Std.TreeMap String Unit) (id : Nat) : Bool :=
  (paintRefusal dom referenced id).isNone

/-- The `svg` root of SVG element `id`: the topmost element of its run of SVG ancestors (itself
when its parent is not an SVG element). The placed scene of an `svg` root prefixes the paths of
its opacity scopes with this id (`WebRender.placeSVG`). -/
def svgRootOf (dom : DOM.Dom) (id : Nat) : Option Nat := Id.run do
  let mut at_ := id
  for _ in [:dom.size+1] do
    match (dom.get at_).parent with
    | some k => if svgElement (dom.get k) then at_ := k else return some at_
    | none => return some at_
  return none

/-- An id that no page can hold: it starts with U+0001, which CSS can not select and
an `href` of the page does not name (the layout's copy of the arena only). -/
def reservedId (node : Nat) : String := Layout.slotGroupId node

private def count (dom : DOM.Dom) (value : String) : Nat :=
  dom.nodes.foldl (fun c n => if n.type == .element && attr n "id" == some value then c+1 else c) 0

private def setAttr (n : DOM.Node) (key value : String) : DOM.Node :=
  if n.attrs.any (fun a => a.ns.isNone && a.lname == key) then
    {n with attrs := n.attrs.map fun a => if a.ns.isNone && a.lname == key then {a with value} else a}
  else {n with attrs := n.attrs.push {lname := key, value}}

/-- The animation of an `animate` or `animateTransform` element, when this profile
runs it; else the reason. -/
def animationOf (dom : DOM.Dom) (id : Nat) (target : Nat) (base : Array Float) : Except String Animation := do
  let n := dom.get id
  let get := attr n
  let kind ← match n.lname, get "attributeName" with
    | "animateTransform", some "transform" => pure (Kind.transform ((get "type").getD "translate"))
    | "animate", some "opacity" => pure Kind.opacity
    | tag, name => throw s!"{tag} of {name.getD "?"} is not run"
  let dur ← match (get "dur").bind Smil.clockValue with
    | some d => if d == 0 then throw "dur 0" else pure d
    | none => throw "dur not a clock value"
  let begins := match get "begin" with
    | some b => Smil.beginList b
    | none => [.offset 0]
  let count : Option (Option Nat) := (get "repeatCount").map fun v =>
    if v.trimAscii.toString == "indefinite" then none
    else ((CSS.number v).toOption.map fun k => (k*1000).round.toUInt64.toNat)
  let repeatDur : Option (Option Nat) := (get "repeatDur").map fun v =>
    if v.trimAscii.toString == "indefinite" then none else Smil.clockValue v
  let values ← match Smil.valueList (get "values") (get "from") (get "to") (get "by") base with
    | some v => pure v
    | none => throw "no values"
  let keyTimes := ((get "keyTimes").map fun v =>
    ((v.splitOn ";").filterMap fun s => (CSS.number s.trimAscii.toString).toOption).toArray)
  return {
    target, kind, begins, dur, active := Smil.activeDuration dur count repeatDur,
    freeze := get "fill" == some "freeze", values, keyTimes,
    discrete := get "calcMode" == some "discrete", additive := get "additive" == some "sum"}

/-- The layout's copy of the arena, and the plan of a frame: animation elements become
comments, paintable targets get a group id, and `slots` (the elements whose
`transform` scripts set) that are not paintable are listed. -/
def prepare (dom : DOM.Dom) (slots : List Nat) : DOM.Dom × Plan := Id.run do
  let animated := (List.range dom.size).filter fun id =>
    let n := dom.get id
    svgElement n && animationTags.contains n.lname
  if animated.isEmpty && slots.isEmpty then return (dom,{})
  let referenced := referencedIds dom
  let mut out := dom
  let mut plan : Plan := {}
  for id in [:dom.size] do
    if let some v := attr (dom.get id) "id" then
      if !plan.ids.contains v then plan := {plan with ids := plan.ids.insert v id}
  let some root := WebHit.rootElement dom | return (dom,{plan with unpaintable := slots.map (·,"noRootElement")})
  let target : DOM.Dom → Plan → Nat → Except String (DOM.Dom × Plan) := fun out plan id => Id.run do
    if plan.targets.contains id then return .ok (out,plan)
    if let some why := paintRefusal dom referenced id then return .error why
    let n := dom.get id
    let some path := (WebRender.sourcePath dom root (dom.size+1) id []).toOption | return .error "noSourcePath"
    let base := (attr n "transform").getD ""
    let opacity := ((attr n "opacity").bind fun v => (CSS.number v).toOption).getD 1
    let (out,group) := if groupTags.contains n.lname then
        match attr n "id" with
        | some v => if count dom v == 1 then (out,some v) else (out,none)
        | none => ({out with nodes := out.nodes.set! id (setAttr n "id" (reservedId id))},some (reservedId id))
      else (out,none)
    if groupTags.contains n.lname && group.isNone then return .error "duplicateId"
    let scope := if n.lname == "g" then (svgRootOf dom id).map (· :: path) else none
    return .ok (out,{plan with targets := plan.targets.insert id {node := id, group, path, base, baseOpacity := opacity, scope}})
  for id in slots do
    match target out plan id with
    | .ok (o,p) => out := o; plan := p
    | .error why => plan := {plan with unpaintable := (id,why) :: plan.unpaintable}
  for id in animated do
    let n := dom.get id
    out := {out with nodes := out.nodes.set! id {n with type := .comment, data := "", lname := "", attrs := #[]}}
    let goal := match href n with
      | some h => if h.startsWith "#" then plan.ids.get? (h.drop 1).toString else none
      | none => n.parent
    let some goal := goal | plan := {plan with log := s!"{n.lname}: no target" :: plan.log}; continue
    match target out plan goal with
    | .error _ => plan := {plan with log := s!"{n.lname}: target {goal} is not painted alone; its base value shows" :: plan.log}
    | .ok (o,p) =>
      out := o; plan := p
      let base := if n.lname == "animate" then #[((plan.targets.get? goal).map (·.baseOpacity)).getD 1] else #[]
      match animationOf dom id goal base with
      | .ok a => plan := {plan with animations := plan.animations.push a}
      | .error e => plan := {plan with log := s!"{n.lname}: {e}" :: plan.log}
  return (out,plan)

/-- The reasons of `prepare` for the slots of the elements with the `id` values `ids` of `html`. -/
private def refusalsOf (html : String) (ids : List String) : List (Nat × String) :=
  let dom := DOM.parseHtmlDocument html
  let nodes := ids.filterMap fun v => (List.range dom.size).find? fun i => attr (dom.get i) "id" == some v
  (prepare dom nodes).2.unpaintable

private def refusalFixture : String :=
  "<!doctype html><div id=d>d</div><svg><defs><rect id=q width=2 height=2></rect></defs>" ++
  "<rect id=s width=2 height=2></rect></svg>"
-- an HTML element: `htmlElement`; an SVG `rect` that a `use` names: `referencedByUse`; an SVG
-- `rect` under an SVG element other than `svg`, `g` or `a` (`defs`): `svgNotPaintable`
#guard (refusalsOf refusalFixture ["d"]).map (·.2) == ["htmlElement"]
#guard (refusalsOf "<!doctype html><svg><rect id=r width=2 height=2></rect><use href=#r></use></svg>" ["r"]).map (·.2) ==
  ["referencedByUse"]
#guard (refusalsOf refusalFixture ["q"]).map (·.2) == ["svgNotPaintable"]
-- a paintable SVG `rect` gives no reason
#guard (refusalsOf refusalFixture ["s"]).isEmpty

/-- The click times on element `e` (or a node inside it). `clicks` are the hit nodes
with their times. -/
def clicksOn (dom : DOM.Dom) (clicks : List (Nat × Nat)) (e : Nat) : List Nat :=
  clicks.filterMap fun (t,node) =>
    if CSS.inclusiveAncestor dom e (dom.size+1) (some node) then some t else none

/-- The targets whose `transform` can change after this frame (record
`docs/designissues/2026-12-03-gpu-compositor-layers.md`, section 11.9): a script `transform` value
(`values.transforms`), a CSS `transform` animation that moves (`compositorMoving`; with no such list,
every compositor matrix, `values.matrices`), or a declarative `transform`
animation that is active at `now`, or that will begin by an offset after `now`. A target with an
`opacity` value or animation only, a `transform` animation that is frozen or removed, and one that
waits for a click that has not come are not in the list.
Says: which transforms a compositor must expect to move. Does not say: that a target in the list
moves in this frame. -/
def transformMoving (plan : Plan) (dom : DOM.Dom) (values : Slots) (now : Nat)
    (clicks : List (Nat × Nat)) (compositorMoving : Option (List Nat) := none) : List Nat := Id.run do
  -- `compositorMoving`: the nodes whose CSS `transform` animation moves (the compositor's
  -- `Part.moving`); it takes the place of `values.matrices`, which also holds the values of
  -- animations past their end (a fill, or a rest value)
  let mut out : List Nat := values.transforms.keys ++ compositorMoving.getD values.matrices.keys
  for a in plan.animations do
    let .transform _ := a.kind | continue
    if out.contains a.target then continue
    if a.begins.any (fun b => match b with | .offset ms => now < ms | _ => false) then
      out := a.target :: out
      continue
    let clicksOf := fun (e : Option String) => match e with
      | none => clicksOn dom clicks a.target
      | some name => match plan.ids.get? name with
        | some node => clicksOn dom clicks node
        | none => []
    let some start := Smil.beginAt a.begins clicksOf now | continue
    match Smil.phase start a.dur a.active a.freeze now with
    | .active _ _ | .before => out := a.target :: out
    | _ => pure ()
  return out

private def movingAnim (target : Nat) (kind : Kind) : Animation :=
  { target, kind, begins := [.offset 0], dur := 1000, active := some 1000, freeze := true,
    values := #[#[0], #[1]], keyTimes := none, discrete := false, additive := false }
private def movingPlan (as : List Animation) : Plan := {animations := as.toArray}

-- an opacity animation only: the target does not move
#guard transformMoving (movingPlan [movingAnim 7 .opacity]) default {} 500 [] == []
-- a transform animation in its active duration: the target moves
#guard transformMoving (movingPlan [movingAnim 7 (.transform "translate")]) default {} 500 [] == [7]
-- after the end of the active duration (frozen): the target does not move
#guard transformMoving (movingPlan [movingAnim 7 (.transform "translate")]) default {} 2000 [] == []
-- an offset begin after now: the target will move
#guard transformMoving (movingPlan [{movingAnim 7 (.transform "rotate") with begins := [.offset 3000]}]) default {} 500 [] == [7]
-- a script or compositor transform value: the target moves; an opacity value: not
#guard transformMoving {} default {transforms := ({} : Std.TreeMap Nat String).insert 3 "rotate(5)"} 0 [] == [3]
#guard transformMoving {} default {opacities := ({} : Std.TreeMap Nat String).insert 3 "0.5"} 0 [] == []
-- a compositor matrix of an animation past its end (a fill) does not move when the compositor
-- says that no transform animation of the node moves; without that list it counts
#guard transformMoving {} default {matrices := ({} : Std.TreeMap Nat Transform).insert 4 identity} 0 [] (some []) == []
#guard transformMoving {} default {matrices := ({} : Std.TreeMap Nat Transform).insert 4 identity} 0 [] == [4]
#guard transformMoving {} default {} 0 [] (some [4]) == [4]

/-! ### `transform` paint slots of HTML boxes

Record `docs/designissues/2026-12-04-html-paint-slots.md`, sections 5.1 to 5.3. An HTML element with
an animated `transform` is laid out with the identity (`[matrix(1,0,0,1,0,0)]`, not `none`: it is a
containing block and a stacking context for every value of the animation, CSS Will Change 1 §2)
and its scene group gets the id `Layout.slotGroupId` (`PositionStyle.slotGroup`). After the layout,
`htmlFrames` reads where the group is (`SlotFrame`). A frame sets the group's matrix to the value
about the box's `transform-origin` (`slotMatrix`): the matrix that the layout would give the box
(`Layout.transformBlockResult`), with no layout. The boxes of the slot subtree are mapped for the
hit test and the scroll extent (`mapBoxes`), as the layout maps them (`Result.transformed`: the
bounding box under each transform, innermost first). -/

/-- The matrix of the value `m` (in the coordinates of the box, before its origin) of the HTML slot
of `f`: `m` about the origin, as `Layout.transformBlockResult` makes it. -/
def slotMatrixOf (f : SlotFrame) (m : Transform) : Transform :=
  CSS.BoxTransform.about .float m f.cx f.cy

/-- The matrix of the HTML slot of `f` (node `id`) in a frame with `values`: steps
(`Slots.steps`, resolved against the box size, as `CSS.BoxTransform.matrixOf`), else a matrix
(`Slots.matrices`), else the text of a `transform` value (`Slots.transforms`); the identity when the
frame has no value. -/
def slotMatrix (f : SlotFrame) (values : Slots) (id : Nat) : Transform :=
  match values.steps.get? id with
  | some steps => slotMatrixOf f (CSS.BoxTransform.matrixOf steps f.w f.h)
  | none =>
    match values.matrices.get? id with
    | some m => slotMatrixOf f m
    | none =>
      match values.transforms.get? id with
      | some text => slotMatrixOf f ((NativeSVG.transformOf text).toOption.getD identity)
      | none => identity

/-- The matrices of the HTML slot targets of `plan` in a frame with `values`, by node, in the
coordinates of the laid boxes: the slot matrix conjugated by the frame's `toBoxes`. -/
def htmlBoxMatrices (plan : Plan) (values : Slots) : Std.TreeMap Nat Transform :=
  plan.targets.foldl (fun out id t => match t.frame with
    | some f =>
      let a := f.toBoxes
      -- `toBoxes` is a positive scale and a translation (`htmlFrames`): its inverse
      let inv : Transform := ⟨1/a.a,0,0,1/a.d,-a.e/a.a,-a.f/a.d⟩
      let m := slotMatrix f values id
      out.insert id (Math.Affine2.compose .float a (Math.Affine2.compose .float m inv))
    | none => out) {}

/-- The laid boxes with each box of an HTML slot subtree (`Plan.slotBoxes`) mapped by the matrices
of its slots, innermost first: its bounding box under each (`CSS.BoxTransform.bounds`), as
`Result.transformed` maps the boxes of a transformed fragment. -/
def mapBoxes (plan : Plan) (matrices : Std.TreeMap Nat Transform) (boxes : Array Layout.Box) : Array Layout.Box :=
  plan.slotBoxes.foldl (fun out (i,chain) => match out[i]? with
    | some b =>
      let b := chain.foldl (fun (b : Layout.Box) n => match matrices.get? n with
        | some m =>
          let (x,y,w,h) := CSS.BoxTransform.bounds m b.x b.y b.width b.height
          {b with x, y, width := w, height := h}
        | none => b) b
      out.set! i b
    | none => out) boxes

/-- The groups of the scene with an id of `wanted` (`Layout.slotGroupId`), each with the transform
from the coordinates of its parent to the coordinates of the scene's root. A loop over a work list,
not a recursion (the scene can be deep and large). -/
def slotGroupsIn (tree : List Node) (wanted : Std.TreeMap String Nat) : Std.TreeMap Nat Transform := Id.run do
  let mut work : List (Node × Transform) := tree.map (·,identity)
  let mut out : Std.TreeMap Nat Transform := {}
  for _ in [0:4194304] do
    match work with
    | [] => break
    | (node,above) :: rest =>
      work := rest
      match node with
      | .group id t children =>
        if let some g := id then
          if let some n := wanted.get? g then
            if !out.contains n then out := out.insert n above
        let inner := Math.Affine2.compose .float above t
        work := children.map (·,inner) ++ work
      | .clipped _ t _ children =>
        let inner := Math.Affine2.compose .float above t
        work := children.map (·,inner) ++ work
      | .paint _ => pure ()
  return out

/-- The value of `transform` has no effect on element `n` (CSS Transforms 1, "transformable
element"): a non-atomic inline box (`display: inline` that is not blockified: not an item of a flex
or grid container, not floated, not absolutely positioned), `display: contents`, a table column or
column group. -/
def notTransformable (dom : DOM.Dom) (styles : Array CSS.Computed) (n : Nat) : Bool :=
  match styles[n]? with
  | none => false
  | some s =>
    let parentFlexGrid := match (dom.get n).parent with
      | some p => match styles[p]? with
        | some ps => ps.display.isFlex || ps.display.isGrid
        | none => false
      | none => false
    s.pos.contents || s.display == .tableColumn || s.display == .tableColumnGroup ||
      (s.display == .inline && !parentFlexGrid && s.pos.float == .none && !s.pos.isAbsolute)

/-- Why HTML element `n` can not be a `transform` paint slot (record section 5.2), from the
document and the cascade, before the layout: `tableInternal` (a table-internal box other than a
column: the table layout does not transform it), `fixedDescendant` (a fixed-position descendant: the
layout places it outside the element's group, issue
https://github.com/danbri/factoidal-core/issues/1418), `stickyDescendant` (it or a descendant has
`position: sticky`), `scrollContainerAncestor` (an ancestor other than the root element and `body`
is a scroll container: stage 1 maps the scroll extent of the viewport only). `fixedUnder` and
`stickyUnder` are the elements with such a descendant (`descendantMarks`).
Says: the first reason in that order. Does not say: that the slot is drawn as the layout draws it
(the picture compare does). -/
def htmlSlotRefusal (dom : DOM.Dom) (styles : Array CSS.Computed) (fixedUnder stickyUnder : Std.TreeMap Nat Unit)
    (n : Nat) : Option String := Id.run do
  let some s := styles[n]? | return some "noBox"
  if s.display.isTableInternal && s.display != .tableColumn && s.display != .tableColumnGroup then
    return some "tableInternal"
  if fixedUnder.contains n then return some "fixedDescendant"
  if s.pos.position == .sticky || stickyUnder.contains n then return some "stickyDescendant"
  let mut at_ := (dom.get n).parent
  for _ in [:dom.size+1] do
    let some k := at_ | break
    let m := dom.get k
    if m.type != .element then break
    let root := m.parent.all fun p => (dom.get p).type != .element
    if !root && m.lname != "body" then
      if let some ks := styles[k]? then
        if ks.pos.scrolls || (ks.clipOverflow && !ks.overflowClipOnly) then return some "scrollContainerAncestor"
    at_ := m.parent
  return none

/-- The elements with a descendant (not itself) of position `fixed` (first) and `sticky` (second). -/
def descendantMarks (dom : DOM.Dom) (styles : Array CSS.Computed) : Std.TreeMap Nat Unit × Std.TreeMap Nat Unit := Id.run do
  let mut fixed : Std.TreeMap Nat Unit := {}
  let mut sticky : Std.TreeMap Nat Unit := {}
  for i in [:min dom.size styles.size] do
    let p := styles[i]!.pos.position
    if p != .fixed && p != .sticky then continue
    let mut at_ := (dom.get i).parent
    for _ in [:dom.size+1] do
      let some k := at_ | break
      if p == .fixed then fixed := fixed.insert k () else sticky := sticky.insert k ()
      at_ := (dom.get k).parent
  return (fixed,sticky)

/-- The plan with the targets of its HTML slots (`Plan.htmlSlots`), after the layout: for each, the
scene group with its id (`slotGroupsIn`) and its first laid box (its border box: `frameBox` and
`framedAtomic` put it first) give its `SlotFrame`. A slot with no group and either no box (no box is
made: `display: none`) or a box on which `transform` has no effect (`notTransformable`) needs no
paint and is not a target. The others are refused, with the reason (`Plan.unpaintable`):
`noSlotGroup` (a box but no group: the layout did not transform it), `transformedAncestor` (the
group is under a transform other than a positive scale and a translation: the laid boxes are bounds,
so the frame can not be read back from them), `noSlotBox` (a group but no box). `tree` and `boxes`
are those of the laid page (device pixels); `styles` are its cascade. Also the slot chain of each
box in a slot subtree (`Plan.slotBoxes`). -/
def htmlFrames (plan : Plan) (dom : DOM.Dom) (styles : Array CSS.Computed) (tree : List Node)
    (boxes : Array Layout.Box) : Plan := Id.run do
  if plan.htmlSlots.isEmpty then return plan
  let slotSet : Std.TreeMap Nat Unit := plan.htmlSlots.foldl (fun m n => m.insert n ()) {}
  let wanted : Std.TreeMap String Nat := plan.htmlSlots.foldl (fun m n => m.insert (Layout.slotGroupId n) n) {}
  let found := slotGroupsIn tree wanted
  let mut first : Std.TreeMap Nat Layout.Box := {}
  for b in boxes do
    if slotSet.contains b.source && !first.contains b.source then first := first.insert b.source b
  let mut out : Plan := {plan with htmlSlots := []}
  let mut framed : Std.TreeMap Nat Unit := {}
  for n in plan.htmlSlots do
    match found.get? n with
    | none =>
      if !first.contains n || notTransformable dom styles n then continue
      out := {out with unpaintable := (n,"noSlotGroup") :: out.unpaintable}
    | some a =>
      if !(a.b == 0 && a.c == 0 && a.a > 0 && a.d > 0) then
        out := {out with unpaintable := (n,"transformedAncestor") :: out.unpaintable}
        continue
      let some b := first.get? n
        | out := {out with unpaintable := (n,"noSlotBox") :: out.unpaintable}
          continue
      let x := (b.x - a.e) / a.a
      let y := (b.y - a.f) / a.d
      let w := b.width / a.a
      let h := b.height / a.d
      let (ox,ofWidth,oy,ofHeight) := ((styles[n]?).map (·.pos.transformOrigin)).getD (0,0.5,0,0.5)
      let f : SlotFrame := {node := n, x, y, w, h, cx := x+ox+ofWidth*w, cy := y+oy+ofHeight*h, toBoxes := a}
      let target : Target := {node := n, group := some (Layout.slotGroupId n), path := [], base := "", frame := some f}
      out := {out with targets := out.targets.insert n target}
      framed := framed.insert n ()
  if framed.isEmpty then return out
  let mut chains : Array (Nat × List Nat) := #[]
  let mut i := 0
  for b in boxes do
    let mut chain : List Nat := []
    let mut at_ := if b.source < dom.size then some b.source else none
    for _ in [:dom.size+1] do
      let some k := at_ | break
      if framed.contains k then chain := chain ++ [k]
      at_ := (dom.get k).parent
    if !chain.isEmpty then chains := chains.push (i,chain)
    i := i + 1
  return {out with slotBoxes := chains}

/-- The frame of a 50 × 20 box at (100, 40) with `transform-origin` at its centre (the initial
value), for the tests below. -/
private def slotTestFrame : SlotFrame := {node := 7, x := 100, y := 40, w := 50, h := 20, cx := 125, cy := 50}
private def nearTransform (p q : Transform) : Bool :=
  let near := fun (u v : Float) => Float.abs (u - v) < 1e-9
  near p.a q.a && near p.b q.b && near p.c q.c && near p.d q.d && near p.e q.e && near p.f q.f
-- `translate(10%, 2px)`: 10% of the box's width, as `Layout.transformBlockResult` resolves it
#guard nearTransform (slotMatrix slotTestFrame
  {steps := ({} : Std.TreeMap Nat (List CSS.TransformStep)).insert 7 [.translate 0 0.1 2 0]} 7)
  ⟨1,0,0,1,5,2⟩
-- a quarter turn about the centre of the box (125, 50)
#guard nearTransform (slotMatrix slotTestFrame
  {steps := ({} : Std.TreeMap Nat (List CSS.TransformStep)).insert 7 [.matrix 0 1 (-1) 0 0 0]} 7)
  ⟨0,1,-1,0,175,-75⟩
-- no value in the frame: the identity, as the layout path lays the slot out
#guard nearTransform (slotMatrix slotTestFrame {} 7) identity
-- the bounding box of a box under a quarter turn about its centre
#guard (mapBoxes {slotBoxes := #[(0,[7])]} (({} : Std.TreeMap Nat Transform).insert 7 ⟨0,1,-1,0,175,-75⟩)
  #[{source := 7, x := 100, y := 40, width := 50, height := 20}]).map (fun b => (b.x,b.y,b.width,b.height)) ==
  #[(115,25,20,50)]

/-- What the elements of the plan are at time `now`: their transforms and opacities, and
whether an animation runs or will begin by the clock (the host then draws the next
frame). `values` are the script values of `transform` and `opacity` slots. -/
def state (plan : Plan) (dom : DOM.Dom) (values : Slots) (now : Nat) (clicks : List (Nat × Nat)) :
    Std.TreeMap Nat (Transform × Option Float) × Bool := Id.run do
  let mut out : Std.TreeMap Nat (Transform × Option Float) := {}
  for (id,t) in plan.targets do
    let opacity := match values.alphas.get? id with
      | some a => some a
      | none => (values.opacities.get? id).map fun v => max 0 (min 1 ((CSS.number v).toOption.getD 1))
    let m := match t.frame with
      | some f => slotMatrix f values id
      | none =>
        match values.matrices.get? id with
        | some m => m
        | none => (NativeSVG.transformOf ((values.transforms.get? id).getD t.base)).toOption.getD identity
    out := out.insert id (m,opacity)
  let mut running := false
  for a in plan.animations do
    let clicks := fun (e : Option String) => match e with
      | none => clicksOn dom clicks a.target
      | some name => match plan.ids.get? name with
        | some node => clicksOn dom clicks node
        | none => []
    if a.begins.any (fun b => match b with | .offset ms => now < ms | _ => false) then running := true
    let some start := Smil.beginAt a.begins clicks now | continue
    let ph := Smil.phase start a.dur a.active a.freeze now
    if let .active _ _ := ph then running := true
    let frac : Float := match ph with
      | .active _ t | .frozen _ t => Float.ofNat t/Float.ofNat a.dur
      | _ => 0
    if ph == .before || ph == .removed then continue
    let some v := Smil.valueAt a.values a.keyTimes a.discrete frac | continue
    let (m,o) := (out.get? a.target).getD (identity,none)
    let baseOpacity := ((plan.targets.get? a.target).map (·.baseOpacity)).getD 1
    match a.kind with
    | .transform kind =>
      let some anim := Smil.transformValue kind v | continue
      out := out.insert a.target (if a.additive then Math.Affine2.compose .float m anim else anim,o)
    | .opacity =>
      let x := v.getD 0 1
      out := out.insert a.target (m,some (max 0 (min 1 (if a.additive then o.getD baseOpacity+x else x))))
  return (out,running)

/-- The opacity scopes of a primitive with the scope of the element at `path` at opacity `o`.
A scope with that path is taken out. For an opacity other than 1 the scope is put after the
scopes of the element's ancestors (their paths are prefixes of `path`) and before the others,
the scopes of its descendants: the SVG reader's order, outermost first
(`DisplayNode.withOpacityScope`). An opacity of 1 adds no scope: source-over of a group drawn
at opacity 1 is the source-over of its children (Compositing and Blending 1 §3.2), and the SVG
reader makes no scope for it. -/
def placeScope (path : List Nat) (o : Float) (scopes : List OpacityScope) : List OpacityScope :=
  let rest := scopes.filter (fun s => s.path != path)
  if o == 1 then rest else
  let k := (rest.takeWhile (fun s => s.path.isPrefixOf path)).length
  rest.take k ++ {path, opacity := o} :: rest.drop k

/-- The scopes with each `(path, opacity)` of `slots` set by `placeScope`, outermost first. -/
def placeScopes (slots : List (List Nat × Float)) (scopes : List OpacityScope) : List OpacityScope :=
  slots.foldl (fun acc (path,o) => placeScope path o acc) scopes

/-- Says: an opacity of 1 on the element at `path` leaves a primitive with the scopes it has
without the element's own scope; when it has none (the layout of an opacity slot makes none), it
keeps its scopes as they are. So a `g` at opacity 1 adds nothing to the opacity words of the
scene and does not raise its nesting (`Scene.gpuTiles`, `gpuDepthFor`).
Does not say: anything of an opacity other than 1, nor of the pixels. -/
theorem placeScope_one (path : List Nat) (o : Float) (scopes : List OpacityScope) (h : (o == 1) = true) :
    placeScope path o scopes = scopes.filter (fun s => s.path != path) := by
  simp only [placeScope, h, if_true]

/-- Says: when no scope of the primitive has the element's path, an opacity of 1 leaves its
scopes as they are (`placeScope_one`).
Does not say: that the element's scope is not on the primitive (that is the hypothesis). -/
theorem placeScope_one_none (path : List Nat) (o : Float) (scopes : List OpacityScope) (h : (o == 1) = true)
    (none : ∀ s ∈ scopes, s.path ≠ path) : placeScope path o scopes = scopes := by
  rw [placeScope_one path o scopes h, List.filter_eq_self]
  intro s hs
  simpa using none s hs

/-- Says: the scopes of the primitive with other paths than `path` are the same, in the same
order, before and after `placeScope`: a slot changes only the scope of its own element.
Does not say: where the element's scope is put, nor that the order puts the ancestors first
(that rests on the source paths of the scene, checked by the pixel tests). -/
theorem placeScope_others (path : List Nat) (o : Float) (scopes : List OpacityScope) :
    (placeScope path o scopes).filter (fun s => s.path != path) = scopes.filter (fun s => s.path != path) := by
  simp only [placeScope]
  split
  · rw [List.filter_filter]; simp
  · rw [List.filter_append, List.filter_cons]
    simp only [bne_self_eq_false, Bool.false_eq_true, if_false]
    rw [← List.filter_append, List.take_append_drop, List.filter_filter]
    simp

/-- Says: a slot adds at most one scope to a primitive, so the nesting of a scene rises by at
most the number of its group slots whose value is not 1.
Does not say: anything of a value of 1 (`placeScope_one`: no scope). -/
theorem placeScope_length (path : List Nat) (o : Float) (scopes : List OpacityScope) :
    (placeScope path o scopes).length ≤ scopes.length + 1 := by
  simp only [placeScope]
  have hf : (scopes.filter (fun s => s.path != path)).length ≤ scopes.length := List.length_filter_le _ _
  split
  · omega
  · rw [List.length_append, List.length_cons, ← Nat.add_assoc, ← List.length_append, List.take_append_drop]
    omega

/-- The fade and the scopes below a group target with transform and opacity `o`: a `g` with a
scope path gets its scope at `o` (`placeScope`); a `text` fades each of its primitives, as the
SVG reader puts a `text`'s opacity on each glyph path. -/
private def enterGroup (fade : Float) (slots : List (List Nat × Float)) (o : Option Float) (scope : Option (List Nat)) :
    Float × List (List Nat × Float) :=
  match o, scope with
  | some x, some path => (fade,slots ++ [(path,x)])
  | _, _ => (fade*o.getD 1,slots)

private def patchNodes (groups : Std.TreeMap String (Transform × Option Float × Option (List Nat)))
    (shapeOf : List Nat → Option (Transform × Option Float)) : Nat → Float → List (List Nat × Float) → List Node → List Node
  | 0, _, _, nodes => nodes
  | fuel+1, fade, slots, nodes => nodes.map fun
    | .group (some g) t children =>
      match groups.get? g with
      | some (m,o,scope) =>
        let (fade,slots) := enterGroup fade slots o scope
        .group (some g) m (patchNodes groups shapeOf fuel fade slots children)
      | none => .group (some g) t (patchNodes groups shapeOf fuel fade slots children)
    | .group none t children => .group none t (patchNodes groups shapeOf fuel fade slots children)
    | .clipped (some g) t clip children =>
      match groups.get? g with
      | some (m,o,scope) =>
        let (fade,slots) := enterGroup fade slots o scope
        .clipped (some g) m {clip with transform := m} (patchNodes groups shapeOf fuel fade slots children)
      | none => .clipped (some g) t clip (patchNodes groups shapeOf fuel fade slots children)
    | .clipped none t clip children => .clipped none t clip (patchNodes groups shapeOf fuel fade slots children)
    | .paint item =>
      let shape := if item.primitive.element.isEmpty then none else shapeOf item.primitive.element
      let scopes := if slots.isEmpty then item.primitive.opacityScopes else placeScopes slots item.primitive.opacityScopes
      -- the item itself when nothing changes, so that the retained compile finds it by address
      let rescoped := !slots.isEmpty && !(scopes == item.primitive.opacityScopes)
      if fade == 1 && shape.isNone && !rescoped then .paint item else
      let p := match shape with
        | some (m,o) => {item.primitive with transform := m, opacity := o.getD item.primitive.opacity}
        | none => item.primitive
      .paint {item with primitive := {p with opacity := p.opacity*fade, opacityScopes := scopes}}

/-- The scene with the transforms and opacities of `values` (by node) put on the nodes
of their elements. The opacity of a `g` is its opacity scope (`placeScope`), as the SVG reader
draws it; the opacity of a `text` (whose glyphs are its paths) fades each of its primitives, as
the SVG reader draws it too. The depth is that of the SVG reader's groups (at most 64 here).
The shapes are found by source path in a hash map: a search of a list for each primitive cost
38 M instructions (7.5% of a render call) on a page of 1,000 animated SVG `rect` (generality check
of 2026-12-03, `docs/designissues/2026-12-03-css-compositor.md`). -/
def patch (plan : Plan) (values : Std.TreeMap Nat (Transform × Option Float)) (scene : Scene) : Scene := Id.run do
  let mut groups : Std.TreeMap String (Transform × Option Float × Option (List Nat)) := {}
  let mut shapes : Std.HashMap (List Nat) (Transform × Option Float) := {}
  for (id,t) in plan.targets do
    let some (m,o) := values.get? id | continue
    match t.group with
    | some g => groups := groups.insert g (m,o,t.scope)
    | none => shapes := shapes.insert t.path (m,o)
  let shapeOf := fun (p : List Nat) => if shapes.isEmpty then none else shapes.get? p
  return {scene with tree := patchNodes groups shapeOf 64 1 [] scene.tree}

/-! ### `transform` slots of the script commands -/

/-- The value that stands for a script's `transform` or `opacity` in the layout key: it
can not be either, so the layout knows the slot (`unmark`). -/
def slotMark : String := "\x01transform"
def opacityMark : String := "\x01opacity"


private def field (c : JSON.Json) (k : String) : Option JSON.Json := c.field? k
private def nodeOf (c : JSON.Json) (k : String) : Option Nat :=
  match field c k with
  | some (.number n) => n.toNat?
  | _ => none

/-- The script commands (`WebRenderScript`, kept with one command for each node and
attribute) with the value of each `setAttribute` of `transform` replaced by
`slotMark`, and those values by node. A command is a slot only when no later command
could read the value: no `cloneNode`, `importNode` or `adoptNode` after it, and no
other command on the node's `transform` (`removeAttribute`, the `NS` forms). -/
def slots (commands : List JSON.Json) : List JSON.Json × Slots := Id.run do
  let op := fun (c : JSON.Json) => match field c "op" with | some (.string o) => o | _ => ""
  let name := fun (c : JSON.Json) => match field c "name" with | some (.string n) => n | _ => ""
  let arr := commands.toArray
  -- The last command that copies attribute values.
  let lastCopy := (List.range arr.size).foldl (fun acc i =>
    if ["cloneNode","importNode","adoptNode"].contains (op (arr.getD i .null)) then some i else acc) none
  let touched := commands.filterMap fun c =>
    if ["removeAttribute","setAttributeNS","removeAttributeNS"].contains (op c) && slotAttributes.contains (name c)
    then (nodeOf c "nodeId").map ((·,name c)) else none
  let mut out : Array JSON.Json := #[]
  let mut values : Slots := {}
  for i in [:arr.size] do
    let c := arr.getD i .null
    let isSlot := op c == "setAttribute" && slotAttributes.contains (name c) &&
      (match lastCopy with | some j => j < i | none => true) &&
      (match nodeOf c "nodeId" with | some n => !touched.contains (n,name c) | none => false)
    match isSlot, nodeOf c "nodeId", field c "value", c with
    | true, some n, some (.string v), .object fs =>
      let opacity := name c == "opacity"
      values := if opacity then {values with opacities := values.opacities.insert n v}
        else {values with transforms := values.transforms.insert n v}
      let mark := if opacity then opacityMark else slotMark
      out := out.push (.object (fs.map fun (k,x) => if k == "value" then (k,.string mark) else (k,x)))
    | _, _, _, _ => out := out.push c
  return (out.toList,values)

/-! ### `transform` slots of CSS animations and transitions

A request's `animated` field holds the values of the page's running CSS animations and
transitions at the frame's time, as `[node, property, value, transition]` items. A
`transform` value of an SVG element moves what is drawn and nothing else (SVG 2 §8.5),
as a script's `transform` does. So such an item is a slot too: `animatedSlots` takes its
value out of the layout key (the key keeps `slotMark`), and the frame paints the value
on the kept layout. Before this (until 2026-12-02), each new value made a new layout key,
and a page whose SVG animates by CSS was laid out, and its SVG read again, on each frame
(the iOS view, https://github.com/danbri/factoidal-core/issues/1337).

The layout before this change gives an animated SVG element the matrix of its computed
`transform` (`resolvedTransformText`, no reference box, in `svgAnimatedCascade`). A slot
paints the same matrix. A value is a slot only when its computed value is the value as
written: transform functions of `cssTransformFunctions` with numbers, `px` lengths and
angles only (CSS Transforms 1 §11: lengths become absolute; nothing else changes). Any
other value (`var()`, `calc()`, `em`, `%`, a 3D function) stays in the key. An element
with both an animation's and a transition's `transform`, or with any value that is not a
slot, keeps all its items in the key: the cascade orders them. The layout lays out with
its values (`Plan.unpaintable`) an element that is not painted alone, an element that
has a script slot too, and an element whose `transform` an `!important` declaration can
override (`importantOverAnimation` in `WebDocument`).

Not proved: that the painted frame equals the frame of the layout with the values. It
is measured by `tools/ios/replay-frame-loop.py --compare`. -/

/-- The transform functions that `animatedTransformMatrix` paints (lower case, as
`Animation.Value.parse` gives them). -/
def cssTransformFunctions : List String :=
  ["matrix","translate","translatex","translatey","scale","scalex","scaley","rotate","skew","skewx","skewy"]

/-- The units whose computed value is the specified value. -/
def absoluteUnits : List String := ["px","deg","rad","grad","turn"]

/-- The tokens of a `transform` value whose computed value is the value as written: transform
functions of `cssTransformFunctions` with numbers and `absoluteUnits` only. -/
def plainTransform (v : Animation.Value) : Bool :=
  v.all fun t => match t with
    | .num _ | .close | .comma => true
    | .dim _ u => absoluteUnits.contains u
    | .op name => cssTransformFunctions.contains name
    | _ => false

/-- The matrix text that the layout would give a CSS `transform` value on an SVG element
(`resolvedTransformText`), when the value's computed value is the value as written; `none`
for `none`. -/
def animatedTransformMatrix (value : String) : Option String :=
  let v := value.trimAscii.toString
  if v == "none" then some "none" else
  if v == slotMark || !plainTransform (Animation.Value.parse v) then none else
  let m := Animation.Value.resolvedTransformText v
  if m.startsWith "matrix(" then some m else none

/-- The matrix of a CSS `transform` value of an SVG element from its tokens, as numbers: the
value that `animatedTransformMatrix` gives as text, with no text made and none read again
(the compositor's frames, `WebDocument.compositedFrame`). The identity for `none`; none for a
value that is not a slot. The text path rounds each entry to six significant digits
(`Value.toTextPrecise`); this does not, so the two can differ in the last bits of a
coordinate (`tools/ios/replay-frame-loop.py --compare` counts the pixels). -/
def animatedTransformAffine (v : Animation.Value) : Option Transform :=
  if Animation.Value.isNone v then some identity else
  if v.isEmpty || !plainTransform v then none else
  match Animation.Value.readTransforms v with
  | none => none
  | some fs =>
    match Animation.Value.listMatrix none fs with
    | none => none
    | some m =>
      if !Animation.Matrix.is2D m then none else
      let t : Transform := ⟨m.at 0 0, m.at 0 1, m.at 1 0, m.at 1 1, m.at 3 0, m.at 3 1⟩
      if t.a.isFinite && t.b.isFinite && t.c.isFinite && t.d.isFinite && t.e.isFinite && t.f.isFinite
      then some t else none

/-- Why a `transform` value of an HTML element is not painted as a slot (record section 5.2), or
`none` when it is: `transform3d` (a function of CSS Transforms 2: `translate3d`, `rotateX`,
`perspective`, ...), `unresolvedLength` (a length that the slot frame does not resolve: `em`,
`rem`, a viewport or font unit, `var()`, `env()`, `calc()`), `unsupportedValue` (another token).
Numbers, `px`, `%` and angles are painted (`%` against the box, `slotMatrix`). -/
def htmlValueRefusal (v : Animation.Value) : Option String :=
  let threeD := ["translate3d","translatez","scale3d","scalez","rotate3d","rotatex","rotatey","rotatez",
    "perspective","matrix3d"]
  if v.any (fun t => match t with | .op name => threeD.contains name | _ => false) then some "transform3d"
  else if v.any (fun t => match t with
      | .op name => ["var","env","calc","min","max","clamp"].contains name
      | .dim _ u => !(absoluteUnits.contains u || u == "%")
      | .lp _ _ => true
      | _ => false) then some "unresolvedLength"
  else if v.all (fun t => match t with
      | .num _ | .close | .comma | .dim _ _ => true
      | .op name => cssTransformFunctions.contains name
      | .ident i => i == "none"
      | _ => false) then none
  else some "unsupportedValue"

#guard htmlValueRefusal (Animation.Value.parse "translate(10%, 2px) rotate(30deg)") == none
#guard htmlValueRefusal (Animation.Value.parse "none") == none
#guard htmlValueRefusal (Animation.Value.parse "translate3d(1px, 2px, 3px)") == some "transform3d"
#guard htmlValueRefusal (Animation.Value.parse "rotateX(10deg)") == some "transform3d"
#guard htmlValueRefusal (Animation.Value.parse "translate(var(--x), 0px)") == some "unresolvedLength"
#guard htmlValueRefusal (Animation.Value.parse "translate(2em, 0px)") == some "unresolvedLength"
#guard htmlValueRefusal (Animation.Value.parse "translate(calc(10% + 2px), 0px)") == some "unresolvedLength"

private def animatedTransformItem (j : JSON.Json) : Option (Nat × String × Bool) := match j with
  | .array [.number n, .string "transform", .string v, .bool t] => n.toNat?.map (·,v,t)
  | _ => none

/-- The `animated` items with each slot's value replaced by `slotMark`, and the slots'
matrices by node (see the section doc). -/
def animatedSlots (items : List JSON.Json) : List JSON.Json × Std.TreeMap Nat String := Id.run do
  -- per node: the transition flags of its `transform` items, and whether all are slots
  let mut flags : Std.TreeMap Nat (List Bool) := {}
  let mut plain : Std.TreeMap Nat Bool := {}
  for j in items do
    if let some (n,v,t) := animatedTransformItem j then
      flags := flags.insert n (t :: flags.getD n [])
      plain := plain.insert n (plain.getD n true && (animatedTransformMatrix v).isSome)
  let slot := fun (n : Nat) =>
    let fs := flags.getD n []
    plain.getD n false && !(fs.contains true && fs.contains false)
  let mut out : Array JSON.Json := #[]
  let mut values : Std.TreeMap Nat String := {}
  for j in items do
    match animatedTransformItem j with
    | some (n,v,t) =>
      match (if slot n then animatedTransformMatrix v else none) with
      | some m =>
        values := values.insert n m
        out := out.push (.array [.number (toString n), .string "transform", .string slotMark, .bool t])
      | none => out := out.push j
    | none => out := out.push j
  return (out.toList,values)

/-- The layout request with the slot values out (`slots`, `animatedSlots`), and those
values. A CSS slot's value is put after a script's: the animation's value is above the
attribute in the cascade (and such an element is laid out with its values anyway). -/
def slotKey (request : JSON.Json) : JSON.Json × Slots :=
  match request with
  | .object fields =>
    let (fields,values) := match fields.find? (·.1 == "commands") with
      | some (_,.array commands) =>
        let (cs,values) := slots commands
        if values.isEmpty then (fields,({} : Slots)) else
        (fields.map fun (k,v) => if k == "commands" then (k,.array cs) else (k,v),values)
      | _ => (fields,{})
    match fields.find? (·.1 == "animated") with
    | some (_,.array items) =>
      let (items,css) := animatedSlots items
      if css.isEmpty then (.object fields,values) else
      (.object (fields.map fun (k,v) => if k == "animated" then (k,.array items) else (k,v)),
        {values with transforms := css.foldl (fun m n v => m.insert n v) values.transforms})
    | _ => (.object fields,values)
  | _ => (request,{})

private def animatedItemOf (property : String) (j : JSON.Json) : Option (Nat × String × Bool) := match j with
  | .array [.number n, .string p, .string v, .bool t] => if p == property then n.toNat?.map (·,v,t) else none
  | _ => none

/-- The request of a layout with its `animated` items of `property` whose value is `mark`
taken out, and those items' nodes with their transition flags. -/
def unmarkItems (property mark : String) (request : JSON.Json) : JSON.Json × List (Nat × Bool) :=
  match request with
  | .object fields =>
    match fields.find? (·.1 == "animated") with
    | some (_,.array items) =>
      let marked := items.filterMap fun j => match animatedItemOf property j with
        | some (n,v,t) => if v == mark then some (n,t) else none
        | none => none
      if marked.isEmpty then (request,[]) else
      let rest := items.filter fun j => match animatedItemOf property j with
        | some (_,v,_) => v != mark
        | none => true
      (.object (fields.map fun (k,x) => if k == "animated" then (k,.array rest) else (k,x)),marked.eraseDups)
    | _ => (request,[])
  | _ => (request,[])

/-- The request of a layout with its `animated` slots (`slotMark`) taken out, and the
slots' nodes with their transition flags. -/
def unmarkAnimated (request : JSON.Json) : JSON.Json × List (Nat × Bool) :=
  unmarkItems "transform" slotMark request

/-- The request of a layout with its `animated` `opacity` slots (`opacityMark`, which the
compositor puts for an SVG element, `WebDocument.compositedFrame`) taken out, and the slots'
nodes with their transition flags. -/
def unmarkOpacity (request : JSON.Json) : JSON.Json × List (Nat × Bool) :=
  unmarkItems "opacity" opacityMark request

/-- The elements whose CSS `opacity` the compositor gives to the paint as a number: SVG
elements that `paintable` can take (a `g`, a `text`, a shape or an image). The layout makes
the others `Plan.unpaintable`. -/
def fadeTag (n : DOM.Node) : Bool :=
  svgElement n && (groupTags.contains n.lname || shapeTags.contains n.lname)

/-- The opacity that the SVG reader draws for the text `text` of an `opacity` value: the
number as `NativeSVG.number` reads it, between 0 and 1 (the reader's clamp). None for text that
is not a number. -/
def animatedOpacity (text : String) : Option Float :=
  match NativeSVG.number text with
  | .ok x => if x.isFinite then some (max 0 (min 1 x)) else none
  | .error _ => none

#guard animatedTransformMatrix "translate(0px, 340px)" == some "matrix(1, 0, 0, 1, 0, 340)"
#guard animatedTransformMatrix "none" == some "none"
#guard animatedTransformMatrix "translate(10%, 0px)" == none
#guard animatedTransformMatrix "translate(var(--x), 0px)" == none
#guard animatedTransformMatrix "translate(2em, 0px)" == none
-- the numbers agree with the text path's matrix (to its six significant digits)
private def nearText (value : String) : Bool :=
  match animatedTransformAffine (Animation.Value.parse value), animatedTransformMatrix value with
  | some t, some m =>
    match NativeSVG.transformOf (if m == "none" then "" else m) with
    | .ok u => [t.a-u.a,t.b-u.b,t.c-u.c,t.d-u.d,t.e-u.e,t.f-u.f].all fun d => d.abs < 0.001
    | .error _ => false
  | none, none => true
  | _, _ => false
#guard ["translate(0px, 340px)", "none", "translate(10%, 0px)", "translate(2em, 0px)",
  "translate(0px, -523.123456px) rotate(-10.5deg)", "scale(3.4)", "translatex(520px)",
  "matrix(0.98, 0.17, -0.17, 0.98, 12.5, -3)", "rotate(33deg) skewx(10deg) scale(1.2, 0.8)",
  "translate3d(1px, 2px, 3px)", "rotate(1turn)"].all nearText
#guard (animatedTransformAffine (Animation.Value.parse "translate(10%, 0px)")).isNone
#guard (animatedSlots [.array [.number "3", .string "transform", .string "translate(0px, 5px)", .bool false],
    .array [.number "4", .string "opacity", .string "0.5", .bool false]]).2.toList
  == [(3, "matrix(1, 0, 0, 1, 0, 5)")]
-- a node with a value that is not a slot keeps all its items
#guard (animatedSlots [.array [.number "3", .string "transform", .string "translate(0px, 5px)", .bool false],
    .array [.number "3", .string "transform", .string "translate(1em, 5px)", .bool false]]).2.isEmpty
-- an animation and a transition on one node: the cascade orders them
#guard (animatedSlots [.array [.number "3", .string "transform", .string "translate(0px, 5px)", .bool false],
    .array [.number "3", .string "transform", .string "translate(0px, 6px)", .bool true]]).2.isEmpty
#guard (unmarkAnimated (slotKey (.object [("animated", .array [.array [.number "3", .string "transform",
    .string "translate(0px, 5px)", .bool false]])])).1).2 == [(3,false)]
#guard (unmarkOpacity (.object [("animated", .array [.array [.number "4", .string "opacity", .string opacityMark, .bool false],
    .array [.number "5", .string "opacity", .string "0.5", .bool false]])])).2 == [(4,false)]
#guard animatedOpacity "0.25" == some 0.25 && animatedOpacity "1.5" == some 1 && animatedOpacity "a" == none

/-- The arena of a layout with slots: each `transform` that holds `slotMark` is made
empty (the identity), each `opacity` that holds `opacityMark` is taken out (opacity 1),
and their elements are slots. -/
def unmark (dom : DOM.Dom) : DOM.Dom × List Nat := Id.run do
  let mut out := dom
  let mut found : List Nat := []
  for id in [:dom.size] do
    let n := dom.get id
    if n.type != .element then continue
    let t := n.attrs.any (fun a => a.ns.isNone && a.lname == "transform" && a.value == slotMark)
    let o := n.attrs.any (fun a => a.ns.isNone && a.lname == "opacity" && a.value == opacityMark)
    if t || o then
      let n := if t then setAttr n "transform" "" else n
      let n := if o then {n with attrs := n.attrs.filter (fun a => !(a.ns.isNone && a.lname == "opacity"))} else n
      out := {out with nodes := out.nodes.set! id n}
      found := id :: found
  return (out,found.reverse)

/-! ### Curves off the canvas

A zoomed group (scale 40) puts most of each glyph far outside the canvas, and every
curve of it would be cut into lines finer than a sixty-fourth of a pixel by the backend
(`NativeSVGCurves.flatten`), which costs time and edges for ink that is never seen.
`cull` replaces each quadratic or cubic segment whose control points lie, in canvas
pixels, all outside the canvas widened by a margin, by the line to its end point, and
cuts a long curve that crosses the canvas so that the same holds for its pieces. The
region between a curve and its chord lies in the hull of its control points, so no
winding number changes inside the widened canvas: the pixels drawn are the same. The
margin holds the anti-aliasing reach (2 pixels) and, for a stroke, half the stroke
width times the miter limit. A primitive with dashes, a `pathLength`, or paint other
than a colour (a gradient or an image reads the geometry's box) is left as it is. -/

private def segmentEnd : PathSegment → Point
  | .line p | .quadratic _ p | .cubic _ _ p => p
  | .arc _ _ _ _ _ p => p

private def apply (t : Transform) (p : Point) : Point := ⟨t.a*p.x+t.c*p.y+t.e,t.b*p.x+t.d*p.y+t.f⟩

/-- All of `points`, in canvas pixels by `t`, lie outside `[x0,x1]×[y0,y1]` on one side. -/
def outside (t : Transform) (x0 y0 x1 y1 : Float) (points : List Point) : Bool :=
  let ps := points.map (apply t)
  ps.all (·.x < x0) || ps.all (·.x > x1) || ps.all (·.y < y0) || ps.all (·.y > y1)

/-- Most steps of the work on one curve. -/
def maxPieces : Nat := 4096

private def solidPaint : Paint → Bool
  | .none | .solid _ | .current => true
  | _ => false

private def mid (a b : Point) : Point := ⟨(a.x+b.x)/2,(a.y+b.y)/2⟩

private def controls (start : Point) : PathSegment → List Point
  | .quadratic c p => [start,c,p]
  | .cubic a b p => [start,a,b,p]
  | .line p | .arc _ _ _ _ _ p => [start,p]

/-- A curve cut in two at its middle, by de Casteljau: the same curve in two pieces. -/
private def halves (start : Point) : PathSegment → Option ((PathSegment × Point) × PathSegment)
  | .quadratic c p =>
    let l := mid start c; let r := mid c p; let m := mid l r
    some ((.quadratic l m,m),.quadratic r p)
  | .cubic a b p =>
    let ab := mid start a; let bc := mid a b; let cd := mid b p
    let abc := mid ab bc; let bcd := mid bc cd; let m := mid abc bcd
    some ((.cubic ab abc m,m),.cubic bcd cd p)
  | _ => none

/-- The pieces of one curve, in order: a piece whose points are all off the canvas is the
line to its end; a piece larger than half the canvas that crosses it is cut in two, so that
only what is on the canvas keeps its curves (a glyph at scale 200 has one curve as long as
thousands of pixels: flattened whole, it passes the backend's limit of points). At most
12 cuts deep, and at most `maxPieces` steps; the rest stays as it is. -/
def cullCurve (t : Transform) (x0 y0 x1 y1 : Float) (start : Point) (seg : PathSegment) : Array PathSegment := Id.run do
  let reach := max (x1-x0) (y1-y0)/2
  let mut pending : List (Point × PathSegment × Nat) := [(start,seg,0)]
  let mut out : Array PathSegment := #[]
  for _ in [:maxPieces] do
    match pending with
    | [] => return out
    | (a,piece,depth)::rest =>
      let points := controls a piece
      if outside t x0 y0 x1 y1 points then
        out := out.push (.line (segmentEnd piece))
        pending := rest
      else
        let first := apply t a
        let (lx,hx,ly,hy) := points.foldl (fun (b : Float × Float × Float × Float) q =>
          let p := apply t q
          (min b.1 p.x,max b.2.1 p.x,min b.2.2.1 p.y,max b.2.2.2 p.y)) (first.x,first.x,first.y,first.y)
        let span := max (hx-lx) (hy-ly)
        match (if span > reach && depth < 12 then halves a piece else none) with
        | some ((l,m),r) => pending := (a,l,depth+1)::(m,r,depth+1)::rest
        | none =>
          out := out.push piece
          pending := rest
  return out ++ (pending.map (·.2.1)).toArray

/-- One contour with its off-canvas curves made lines. -/
def cullContour (t : Transform) (x0 y0 x1 y1 : Float) : Contour → Contour
  | .empty closed => .empty closed
  | .path start segments closed => Id.run do
    let mut current := start
    let mut out : Array PathSegment := #[]
    for seg in segments do
      match seg with
      | .quadratic .. | .cubic .. => out := out ++ cullCurve t x0 y0 x1 y1 current seg
      | other => out := out.push other
      current := segmentEnd seg
    return .path start out.toList closed

/-! ### Primitives that paint no pixel (frame path finding 4.1)

A primitive paints no pixel when its effective opacity is 0 (opacity 0 or not visible), when
an enclosing opacity scope has opacity 0, or when all of its geometry, widened by what its
stroke and the backend's widening can add, lies outside the cull box. The shader blends a
record as `rgb = element.rgb*opacity + rgb*(1 - element.a*opacity)`, and a group's result is
multiplied by its scope's opacity (`NativeSVG` scene shader, `closeGroupShader`): with a
finite colour, opacity 0 leaves the pixel as it was. Such a primitive is compiled as
`skipRecord`: an empty rectangle with no paint and no stroke pieces, at its place in the list
(the retained compile is by index), with its opacity scopes (the group ids of the records
after it stay the same); `NativeSVG.Primitive.tileListing` lists it in no tile. No curve is
flattened, no stroke piece is made, no geometry row is written for it. -/

private def pi : Float := 3.141592653589793

/-- A box in the primitive's own space that holds every point of the elliptical arc from
`start` to `endPoint` that `NativeSVGCurves.flatten` makes, or `none` (no bound: the caller
does not skip). The radii and the centre are computed as `flattenArc` computes them (SVG 2
§9.5.3, the same Float operations in the same order). Each point it makes between the ends is
`centre + (ax cos θ + bx sin θ, ay cos θ + by sin θ)`, with `(ax,ay)` and `(bx,by)` the
corrected axes, so its offset from the centre is at most `|ax|+|bx|` across and `|ay|+|by|`
down. The box is that, widened by a millionth of the radii and of the coordinates, with the
two ends. A zero radius is the line to the end point; where `flattenArc` refuses the arc (a
radius or the centre not finite) there is no bound. -/
def arcBox (start endPoint : Point) (rx0 ry0 rotation : Float) : Option (Float × Float × Float × Float) :=
  let chord := (min start.x endPoint.x,min start.y endPoint.y,max start.x endPoint.x,max start.y endPoint.y)
  let rx := rx0.abs
  let ry := ry0.abs
  if start.x == endPoint.x && start.y == endPoint.y then some chord
  else if rx == 0 || ry == 0 then some chord
  else
    let angle := (rotation-(rotation/360).floor*360)*pi/180
    let cos := angle.cos; let sin := angle.sin
    let dx := (start.x-endPoint.x)/2; let dy := (start.y-endPoint.y)/2
    let x := cos*dx+sin*dy; let y := -sin*dx+cos*dy
    let scale := x*x/(rx*rx)+y*y/(ry*ry)
    let (rx,ry) := if scale > 1 then (rx*scale.sqrt,ry*scale.sqrt) else (rx,ry)
    let numerator := max 0 (rx*rx*ry*ry-rx*rx*y*y-ry*ry*x*x)
    let denominator := rx*rx*y*y+ry*ry*x*x
    let factor := (numerator/denominator).sqrt
    -- Either sign of the factor (the flags choose it): both centres are in the box.
    let cx := factor*rx*y/ry
    let cy := -factor*ry*x/rx
    let ox := cos*cx-sin*cy; let oy := sin*cx+cos*cy
    let mx := (start.x+endPoint.x)/2; let my := (start.y+endPoint.y)/2
    let reachX := (cos*rx).abs+(sin*ry).abs
    let reachY := (sin*rx).abs+(cos*ry).abs
    let pad := 1e-6*(rx+ry)+1e-9*(1+max (max start.x.abs start.y.abs) (max endPoint.x.abs endPoint.y.abs))
    let box := (min chord.1 (mx-ox.abs-reachX-pad),min chord.2.1 (my-oy.abs-reachY-pad),
      max chord.2.2.1 (mx+ox.abs+reachX+pad),max chord.2.2.2 (my+oy.abs+reachY+pad))
    if !scale.isFinite || denominator <= 0 || !denominator.isFinite ||
        ![box.1,box.2.1,box.2.2.1,box.2.2.2].all (·.isFinite) then none else some box

/-- Points in the primitive's own space whose hull holds all of its geometry: the corners
of a rectangle, circle or ellipse box, the points of a line or polygon, and for a path each
start, end and control point, with the corners of `arcBox` for an arc. `none` when an arc has
no bound. -/
def geometryHull : Geometry → Option (List Point)
  | .rect x y w h => some [⟨x,y⟩,⟨x+w,y⟩,⟨x,y+h⟩,⟨x+w,y+h⟩]
  | .circle cx cy r => let r := r.abs; some [⟨cx-r,cy-r⟩,⟨cx+r,cy+r⟩,⟨cx-r,cy+r⟩,⟨cx+r,cy-r⟩]
  | .ellipse cx cy rx ry =>
    let rx := rx.abs; let ry := ry.abs
    some [⟨cx-rx,cy-ry⟩,⟨cx+rx,cy+ry⟩,⟨cx-rx,cy+ry⟩,⟨cx+rx,cy-ry⟩]
  | .line a b c d => some [⟨a,b⟩,⟨c,d⟩]
  | .polygon points => some points
  | .path contours => contours.foldlM (init := []) fun acc contour =>
    match contour with
    | .empty _ => some acc
    | .path start segments _ => do
      let mut out := start :: acc
      let mut current := start
      for seg in segments do
        match seg with
        | .line p => out := p :: out
        | .quadratic c p => out := c :: p :: out
        | .cubic a b p => out := a :: b :: p :: out
        | .arc rx ry rotation _ _ p =>
          let (a0,b0,a1,b1) ← arcBox current p rx ry rotation
          out := ⟨a0,b0⟩ :: ⟨a1,b1⟩ :: ⟨a0,b1⟩ :: ⟨a1,b0⟩ :: p :: out
        current := segmentEnd seg
      return out

/-- How far a stroke reaches from its path, in stroke widths, along one axis: a miter join at most
the miter limit times half the width; a square cap on a diagonal path half the width times
`|cos|+|sin|`, at most `sqrt 2` (1.5 covers it); a butt cap or a round join or cap half the
width. -/
def strokeReachFactor (p : Primitive) : Float := max 1.5 p.style.miterLimit

/-- All of the primitive, in canvas pixels by `t`, lies outside `[x0,x1]×[y0,y1]` widened by
a margin: 2 pixels of anti-aliasing reach, `minDeviceWidth` (the backend widens a thin
rectangle to it, `widenThinRect`), and half the stroke width times `strokeReachFactor` (a miter
join or a square cap reaches at most that far), where the stroke width is at least
`minDeviceWidth/scale` (`widenThinStroke`). A local offset of length `r` moves a canvas
coordinate by at most `r` times the larger row sum of `t`. False when a point or the margin is
not finite, and for a primitive with stroke pieces given in its source (their reach is not
the stroke's). -/
def offCanvas (x0 y0 x1 y1 : Float) (t : Transform) (p : Primitive) : Bool :=
  if p.dashParts.isSome then false else
  match geometryHull p.geometry with
  | none => false
  | some points =>
    let norm := max (t.a.abs+t.c.abs) (t.b.abs+t.d.abs)
    let scale := Float.sqrt (t.a*t.d-t.b*t.c).abs
    let width := match p.style.stroke with
      | .none => 0
      | _ =>
        let w := p.style.strokeWidth.abs
        if scale > 0 then max w (NativeGraphics.minDeviceWidth/scale) else w
    let m := 2+NativeGraphics.minDeviceWidth+width*norm*strokeReachFactor p/2
    m.isFinite && !points.isEmpty &&
      points.all (fun q => let r := apply t q; r.x.isFinite && r.y.isFinite) &&
      outside t (x0-m) (y0-m) (x1+m) (y1+m) points

/-- The primitive paints no pixel inside the cull box `[x0,x1]×[y0,y1]` under the canvas
transform `t` (see above). -/
def paintsNothing (x0 y0 x1 y1 : Float) (t : Transform) (p : Primitive) : Bool :=
  !p.style.visible || p.opacity == 0 || p.opacityScopes.any (·.opacity == 0) ||
    offCanvas x0 y0 x1 y1 t p

/-- The record of a primitive that paints nothing: an empty rectangle with no fill, no
stroke, no stroke pieces and opacity 0, not visible, with the primitive's opacity scopes,
group path and source element. -/
def skipRecord (p : Primitive) : Primitive :=
  {geometry := .rect 0 0 0 0, style := {fill := .none, stroke := .none, visible := false},
   opacity := 0, groupPath := p.groupPath, element := p.element, opacityScopes := p.opacityScopes}

private def cullPrimitive (x0 y0 x1 y1 : Float) (t : Transform) (p : Primitive) : Primitive :=
  if paintsNothing x0 y0 x1 y1 t p then skipRecord p else
  if p.dashParts.isSome || p.pathLength.isSome || !p.style.dashArray.isEmpty ||
      !solidPaint p.style.fill || !solidPaint p.style.stroke then p else
  match p.geometry with
  | .path contours =>
    let norm := max (t.a.abs+t.c.abs) (t.b.abs+t.d.abs)
    let stroke := match p.style.stroke with
      | .none => 0
      | _ => p.style.strokeWidth*norm*strokeReachFactor p/2
    let m := 2+stroke
    if !m.isFinite then p else
    {p with geometry := .path (contours.map (cullContour t (x0-m) (y0-m) (x1+m) (y1+m)))}
  | _ => p

/-- The box on the canvas of a clip under `t`, cut by the box `(x0,y0,x1,y1)`; the box as it
was when the clip is turned or skewed there. Nothing is drawn outside a clip, so what lies
outside it counts as off the canvas: an `svg` in a large window flattens only its own box. -/
private def clipBox (t : Transform) (clip : ClipRect) (x0 y0 x1 y1 : Float) : Float × Float × Float × Float :=
  let m := Math.Affine2.compose .float t clip.transform
  if m.b != 0 || m.c != 0 then (x0,y0,x1,y1) else
  let (ax,bx) := (m.a*clip.x+m.e,m.a*(clip.x+clip.width)+m.e)
  let (ay,by_) := (m.d*clip.y+m.f,m.d*(clip.y+clip.height)+m.f)
  (max x0 (min ax bx),max y0 (min ay by_),min x1 (max ax bx),min y1 (max ay by_))

private def cullNodes : Nat → Float → Float → Float → Float → Transform → List Node → List Node
  | 0, _, _, _, _, _, nodes => nodes
  | fuel+1, x0, y0, x1, y1, t, nodes => nodes.map fun
    | .paint item =>
      .paint {item with primitive := cullPrimitive x0 y0 x1 y1 (Math.Affine2.compose .float t item.primitive.transform) item.primitive}
    | .group id g children => .group id g (cullNodes fuel x0 y0 x1 y1 (Math.Affine2.compose .float t g) children)
    | .clipped id c clip children =>
      let (a,b,e,f) := clipBox t clip x0 y0 x1 y1
      .clipped id c clip (cullNodes fuel a b e f (Math.Affine2.compose .float t c) children)

/-- The scene with its off-canvas curves made lines (see above). The canvas is the
scene's `width` by `height` after its mapping, cut by the clips around each primitive. -/
def cull (scene : Scene) : Scene :=
  let m := scene.mapping
  let root : Transform := ⟨m.sx,0,0,m.sy,m.tx-m.minX*m.sx,m.ty-m.minY*m.sy⟩
  {scene with tree := cullNodes 64 0 0 (Float.ofNat scene.width) (Float.ofNat scene.height) root scene.tree}

/-- Definition theorem. Says: a primitive that `paintsNothing` in its cull box is compiled from
`skipRecord`: an empty rectangle with no fill, no stroke, no stroke pieces, opacity 0, not
visible. So no curve of it is flattened and no stroke piece of it is made.
Does not say: that it paints no pixel (that rests on Float arithmetic, see the guards below),
nor anything of a primitive that does not skip. -/
theorem cullPrimitive_skip {x0 y0 x1 y1 : Float} {t : Transform} {p : Primitive}
    (h : paintsNothing x0 y0 x1 y1 t p = true) : cullPrimitive x0 y0 x1 y1 t p = skipRecord p := by
  simp [cullPrimitive, h]

/-- Says: opacity 0, or an enclosing scope of opacity 0, makes a primitive skip whatever its
geometry and cull box. Does not say: that opacity near 0 does. -/
theorem paintsNothing_of_opacity {x0 y0 x1 y1 : Float} {t : Transform} {p : Primitive}
    (h : (p.opacity == 0 || p.opacityScopes.any (·.opacity == 0)) = true) :
    paintsNothing x0 y0 x1 y1 t p = true := by
  simp only [paintsNothing, Bool.or_eq_true] at h ⊢
  rcases h with h | h <;> simp [h]

/-! Tests (`#guard`, not proofs). `arcBox` holds every point that `NativeSVGCurves.flatten`
makes of an arc, radii that need the correction included; the reference sampler with every
record at every pixel (`rasterAll`, no tile lists) gives the same bytes with and without
`cull`, for shapes of opacity 0, in a group of opacity 0, wholly and partly off the canvas;
and the tiled reference (`rasterSpec`) gives those bytes too. -/

private def arcHolds (start endPoint : Point) (rx ry rotation : Float) (large sweep : Bool) : Bool :=
  match arcBox start endPoint rx ry rotation,
      NativeSVGCurves.flatten identity [.path start [.arc rx ry rotation large sweep endPoint] false] with
  | some (a0,b0,a1,b1),.ok contours =>
    let points := contours.flatMap (·.points)
    points.length ≥ 2 && points.all fun q => a0 ≤ q.x && q.x ≤ a1 && b0 ≤ q.y && q.y ≤ b1
  | _,_ => false

-- Half circles and quarter arcs, no correction.
#guard arcHolds ⟨0,0⟩ ⟨10,0⟩ 5 5 0 false true && arcHolds ⟨0,0⟩ ⟨10,0⟩ 5 5 0 false false
#guard arcHolds ⟨3,4⟩ ⟨13,-2⟩ 20 9 30 true true && arcHolds ⟨3,4⟩ ⟨13,-2⟩ 20 9 30 false true
#guard arcHolds ⟨-5,7⟩ ⟨5,7⟩ 3 7 200 true false && arcHolds ⟨1,1⟩ ⟨2,9⟩ 4 2 (-45) true true
-- Radii too small for the chord: corrected (scaled up) as `flattenArc` does.
#guard arcHolds ⟨0,0⟩ ⟨10,0⟩ 1 1 0 false true && arcHolds ⟨0,0⟩ ⟨10,0⟩ 1 1 0 true false
#guard arcHolds ⟨0,0⟩ ⟨0,2⟩ 1000 1 0 false true && arcHolds ⟨0,0⟩ ⟨0,2⟩ 1000 1 0 true true
#guard arcHolds ⟨0,0⟩ ⟨3,4⟩ 0.5 0.01 75 true false && arcHolds ⟨100,-50⟩ ⟨-20,30⟩ 2 30 120 false false
-- A zero radius is the line to the end point.
#guard arcHolds ⟨0,0⟩ ⟨10,5⟩ 0 4 0 false true
-- The corrected radius is in the bound: an arc of radii 1000 and 1 through a chord of 2 across
-- its short axis reaches about 1000 from its ends.
#guard (arcBox ⟨0,0⟩ ⟨0,2⟩ 1000 1 0).map (fun (a0,_,a1,_) => a1-a0 > 1999) == some true

private def leafCount : Nat → List Node → Nat × Nat
  | 0, _ => (0,0)
  | fuel+1, nodes => nodes.foldl (fun (n,k) node => match node with
    | .paint item => (n+1,if item.primitive.opacity == 0 && !item.primitive.style.visible then k+1 else k)
    | .group _ _ children | .clipped _ _ _ children =>
      let (a,b) := leafCount fuel children
      (n+a,k+b)) (0,0)

/-- The scene of `xml` at 48 x 40, before and after `cull`: the counts of leaves and of
skipped leaves after `cull`; whether the raster of every record at every pixel after `cull`
(`rasterAll`) is the tiled raster before it (`rasterSpec`); and whether the tiled raster after is
that raster too. (`rasterAll` of the scene before `cull` is left out: in the interpreter it costs
minutes for a stroked ring; the tiles of the records that `cull` skips are checked in `SVGRaster`.)
`zoom` puts the parsed tree in a group with that transform after the parse (the parse compiles
its scene, and a ring zoomed 166 times is thousands of edges, more than the interpreter flattens
in a test); with `before := false` only the scene after `cull` is made. -/
private def cullPixels (xml : String) (before : Bool := true) (zoom : Option Transform := none) : Option (Nat × Nat × Bool × Bool) := do
  let native ← (NativeSVG.parse xml 48 40).toOption
  let scene := WebRenderSVG.fromScene native
  let scene := match zoom with
    | some z => {scene with tree := [.group none z scene.tree]}
    | none => scene
  let after ← (WebRenderSVG.toScene (cull scene)).toOption
  let all := (after.rasterAll 0 40).data
  let reference ← if before then (WebRenderSVG.toScene scene).toOption.map (fun s => (s.rasterSpec 0 40).data) else some all
  let (n,k) := leafCount 64 (cull scene).tree
  return (n,k,all == reference,(after.rasterSpec 0 40).data == all)

private def svgHead : String := "<svg xmlns='http://www.w3.org/2000/svg' width='48' height='40'>"

-- Opacity 0 (a stroked path of arcs, a filled circle), hidden, and a stroked ellipse of arcs
-- wholly off the canvas: four skipped; one visible rectangle kept.
#guard cullPixels (svgHead ++ "<rect x='2' y='3' width='20' height='10' fill='teal'/>" ++
  "<path d='M10 20 A14 8 0 1 0 38 20 A14 8 0 1 0 10 20 Z' fill='none' stroke='red' stroke-width='3' opacity='0'/>" ++
  "<circle cx='30' cy='12' r='9' fill='navy' opacity='0'/>" ++
  "<rect x='4' y='20' width='9' height='9' fill='orange' visibility='hidden'/>" ++
  "<path d='M70 20 A14 8 0 1 0 98 20 A14 8 0 1 0 70 20 Z' fill='none' stroke='red' stroke-width='3'/></svg>") ==
  some (5,4,true,true)
-- A stroke that reaches the canvas only by its width, and one past the left edge by less than its
-- miter: neither is skipped.
#guard cullPixels (svgHead ++ "<path d='M-6 5 L-6 30' stroke='black' stroke-width='14' fill='none'/>" ++
  "<path d='M-10 10 L-3 20 L-10 30' stroke='green' stroke-width='6' fill='none' stroke-miterlimit='10'/></svg>") ==
  some (2,0,true,true)
-- A wide square-capped diagonal stroke, miter limit 1, that reaches the canvas only with the
-- corner of its cap (28.3 pixels past its end along x, more than half its width): not skipped.
#guard cullPixels (svgHead ++ "<path d='M-46 -10 L-26 10' stroke='purple' stroke-width='40' fill='none' " ++
  "stroke-linecap='square' stroke-miterlimit='1'/></svg>") == some (1,0,true,true)
-- A zoom of 166 that puts a stroked ring of arcs far off the canvas: skipped; the rectangle kept.
#guard cullPixels (svgHead ++ "<path d='M10 20 A14 8 0 1 0 38 20 A14 8 0 1 0 10 20 Z' fill='none' stroke='red' stroke-width='3'/>" ++
  "<rect x='59.9' y='19.9' width='0.2' height='0.2' fill='maroon'/></svg>") false (some ⟨166,0,0,166,24-60*166,20-20*166⟩) ==
  some (2,1,true,true)

/-- The pixels of `xml` with `g#f` drawn at opacity `x` by the SVG reader, and those of `xml`
with `g#f` at no opacity put on by `patch` at `x` (the slot of a `g`): equal, for a `g#f` with
overlapping children inside a group of opacity 0.5. The scope path is the one the reader gives
`g#f` (read from its scene at 0.25). -/
private def groupSlotPixels (x : Float) : Option Bool := do
  let body := fun (o : String) => svgHead ++ "<g opacity='0.5'><rect x='0' y='0' width='30' height='30' fill='gray'/>" ++
    "<g id='f'" ++ o ++ "><circle cx='18' cy='20' r='12' fill='red'/><circle cx='28' cy='20' r='12' fill='blue'/></g></g></svg>"
  let probe ← (NativeSVG.parse (body " opacity='0.25'") 48 40).toOption
  let read := fun (o : String) => (NativeSVG.parse (body o) 48 40).toOption
  let reader ← read (if x == 1 then "" else s!" opacity='{x}'")
  let plain ← read ""
  let scopePath ← probe.compiled.findSome? fun p => (p.opacityScopes.find? (·.opacity == 0.25)).map (·.path)
  let target : Target := {node := 0, group := some "f", path := [], base := "", scope := some scopePath}
  let plan : Plan := {targets := ({} : Std.TreeMap Nat Target).insert 0 target}
  let patched := patch plan (({} : Std.TreeMap Nat (Transform × Option Float)).insert 0 (identity,some x))
    (WebRenderSVG.fromScene plain)
  let after ← (WebRenderSVG.toScene patched).toOption
  return after.rgba.data == reader.rgba.data &&
    after.compiled.map (·.opacityScopes) == reader.compiled.map (·.opacityScopes)
#guard [0, 0.25, 0.5, 1].all fun x => groupSlotPixels x == some true

-- A group of opacity 0 (its scope): its shapes are skipped, and the grouped raster is the same.
#guard ((NativeSVG.parse (svgHead ++ "<rect x='2' y='3' width='20' height='10' fill='teal'/>" ++
    "<g opacity='0'><rect x='0' y='0' width='48' height='40' fill='red'/><circle cx='20' cy='20' r='9' fill='blue'/></g>" ++
    "<g opacity='0.5'><rect x='10' y='10' width='20' height='20' fill='green'/></g></svg>") 48 40).toOption.bind fun native =>
  let scene := WebRenderSVG.fromScene native
  match WebRenderSVG.toScene scene,WebRenderSVG.toScene (cull scene) with
  | .ok before,.ok after => some ((leafCount 64 (cull scene).tree).2,after.rgba.data == before.rgba.data)
  | _,_ => none) == some (2,true)

/-! ### Retained compile of a layer (`NativeSVG.Retained`)

A frame in which few primitives changed: the rest keep their compile. A leaf of the layer's
tree is the leaf of the last frame at the same place when it is the same object of the
layout's scene (`WebDocument` compares the address) in the same context: the transforms
down to it, the cull box and the clips around it. So `cull`, `toScene` and the lowering, which
are pure maps over the leaves, give the same primitive for it. The tree here is walked in the
order of `lowerFromRootList` and with the same `cullNodes` arithmetic; the bytes are checked
against the plain path (`partial_frame_test.ts`). -/

/-- The source of a primitive of a layer and its context. -/
structure LeafKey where
  primitive : Rendering.Primitive
  cull : Float × Float × Float × Float
  t : Transform
  parent : Transform
  clips : List NativeSVG.ClipRect

/-- A leaf: its key, and how to make the primitive that it compiles (`cullPrimitive`, `toPrimitive`,
the lowering of `lower`), as `leavesOf` found it. -/
abbrev Leaf := LeafKey × (Unit → Except String NativeSVG.Primitive)

private def sameFloat (a b : Float) : Bool := a.toBits == b.toBits
private def sameTransform (a b : Transform) : Bool :=
  sameFloat a.a b.a && sameFloat a.b b.b && sameFloat a.c b.c && sameFloat a.d b.d && sameFloat a.e b.e && sameFloat a.f b.f
private def sameClip (a b : NativeSVG.ClipRect) : Bool :=
  sameFloat a.x b.x && sameFloat a.y b.y && sameFloat a.width b.width && sameFloat a.height b.height && sameTransform a.transform b.transform
/-- The context of the two keys is the same (their source object is compared apart). -/
def LeafKey.sameContext (a b : LeafKey) : Bool :=
  sameFloat a.cull.1 b.cull.1 && sameFloat a.cull.2.1 b.cull.2.1 && sameFloat a.cull.2.2.1 b.cull.2.2.1 && sameFloat a.cull.2.2.2 b.cull.2.2.2 &&
  sameTransform a.t b.t && sameTransform a.parent b.parent &&
  a.clips.length == b.clips.length && (a.clips.zip b.clips).all fun (x,y) => sameClip x y

/-! Structural equality of primitives (issue 450). A layout makes every primitive a new
object, so the address test of the retained compile kept none of them; these compare the
values, floats by their bits, and are proved to say `true` only of equal values. -/

deriving instance DecidableEq for Math.Affine2
deriving instance DecidableEq for Rendering.Point, Rendering.PathSegment, Rendering.Contour, Rendering.Color,
  Rendering.Geometry, Rendering.GradientStop, Rendering.GradientShape, Rendering.FallbackPaint, Rendering.Gradient,
  Rendering.GradientRecord, Rendering.Length, Rendering.StrokePiece, Rendering.ClipRect
deriving instance DecidableEq for Rendering.FillRule, Rendering.LineCap, Rendering.LineJoin

/-- Image records: same map, id, repeat axes and bitmap (compared by `bm`). -/
def sameImage (bm : Rendering.Bitmap → Rendering.Bitmap → Bool) (a b : Rendering.ImageRecord) : Bool :=
  decide (a.map = b.map) && a.id == b.id && a.repeatX == b.repeatX && a.repeatY == b.repeatY &&
  bm a.bitmap b.bitmap
def samePaint (bm : Rendering.Bitmap → Rendering.Bitmap → Bool) : Rendering.Paint → Rendering.Paint → Bool
  | .none,.none | .current,.current => true
  | .solid a,.solid b => decide (a = b)
  | .gradient a,.gradient b => decide (a = b)
  | .gradientRecord c a,.gradientRecord d b => c == d && decide (a = b)
  | .image a,.image b => sameImage bm a b
  | .imageRecord c a,.imageRecord d b => c == d && sameImage bm a b
  | _,_ => false
def sameStyle (bm : Rendering.Bitmap → Rendering.Bitmap → Bool) (a b : Rendering.Style) : Bool :=
  samePaint bm a.fill b.fill && samePaint bm a.stroke b.stroke && decide (a.currentColor = b.currentColor) &&
  decide (a.strokeWidth = b.strokeWidth) && decide (a.dashArray = b.dashArray) && decide (a.dashOffset = b.dashOffset) &&
  decide (a.fillOpacity = b.fillOpacity) && decide (a.strokeOpacity = b.strokeOpacity) && a.visible == b.visible &&
  decide (a.rule = b.rule) && decide (a.lineCap = b.lineCap) && decide (a.lineJoin = b.lineJoin) &&
  decide (a.miterLimit = b.miterLimit) && a.pointerEvents == b.pointerEvents
deriving instance DecidableEq for Rendering.OpacityScope

/-- Primitives equal in every field, bitmaps compared by `bm`. -/
def samePrimitive (bm : Rendering.Bitmap → Rendering.Bitmap → Bool) (a b : Rendering.Primitive) : Bool :=
  decide (a.geometry = b.geometry) && sameStyle bm a.style b.style && decide (a.opacity = b.opacity) &&
  decide (a.transform = b.transform) && decide (a.dashParts = b.dashParts) && decide (a.groupPath = b.groupPath) &&
  decide (a.clips = b.clips) && decide (a.pathLength = b.pathLength) && decide (a.element = b.element) &&
  decide (a.opacityScopes = b.opacityScopes)

section
variable {bm : Rendering.Bitmap → Rendering.Bitmap → Bool} (hbm : ∀ x y, bm x y = true → x = y)
include hbm

theorem sameImage_eq {a b : Rendering.ImageRecord} (h : sameImage bm a b = true) : a = b := by
  rcases a with ⟨m,i,x,ax,ay⟩; rcases b with ⟨n,j,y,bx,by_⟩
  simp only [sameImage, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rx⟩,ry⟩,hb⟩ := h
  rw [hbm _ _ hb, rx, ry]

theorem samePaint_eq {a b : Rendering.Paint} (h : samePaint bm a b = true) : a = b := by
  cases a <;> cases b <;> simp only [samePaint, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, reduceCtorEq] at h ⊢
  all_goals first
    | exact h | rfl | exact absurd h (by decide)
    | (rw [sameImage_eq hbm h])
    | (rw [h.1, sameImage_eq hbm h.2])
    | (rw [h.1, h.2])
    | (subst h; rfl)

theorem sameStyle_eq {a b : Rendering.Style} (h : sameStyle bm a b = true) : a = b := by
  rcases a; rcases b
  simp only [sameStyle, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,h12⟩,h13⟩,h14⟩ := h
  cases samePaint_eq hbm h1; cases samePaint_eq hbm h2; subst_vars; rfl

/-- Reuse after a layout is sound: `samePrimitive` says `true` only of equal primitives. -/
theorem samePrimitive_eq {a b : Rendering.Primitive} (h : samePrimitive bm a b = true) : a = b := by
  rcases a; rcases b
  simp only [samePrimitive, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩ := h
  cases sameStyle_eq hbm h2; subst_vars; rfl
end

/-- With bitmaps compared by value, the comparison is reflexive: equal primitives are
reused. -/
theorem samePrimitive_refl (bm : Rendering.Bitmap → Rendering.Bitmap → Bool) (hrefl : ∀ x, bm x x = true) (a : Rendering.Primitive) :
    samePrimitive bm a a = true := by
  rcases a with ⟨g,s,o,t,d,gp,c,pl,e,scopes⟩
  rcases s with ⟨f,st,_,_,_,_,_,_,_,_,_,_,_,_⟩
  have hp : ∀ p, samePaint bm p p = true := by
    intro p; cases p <;> simp [samePaint, sameImage, hrefl]
  simp [samePrimitive, sameStyle, hp]

private theorem sameFloat_eq {a b : Float} (h : sameFloat a b = true) : a = b := by
  rcases a with ⟨⟨x,hx⟩⟩; rcases b with ⟨⟨y,hy⟩⟩
  have : x = y := by simpa [sameFloat, Float.toBits] using h
  subst this; rfl
private theorem sameTransform_eq {a b : Transform} (h : sameTransform a b = true) : a = b := by
  rcases a; rcases b
  simp only [sameTransform, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩ := h
  rw [sameFloat_eq h1,sameFloat_eq h2,sameFloat_eq h3,sameFloat_eq h4,sameFloat_eq h5,sameFloat_eq h6]
private theorem sameClip_eq {a b : NativeSVG.ClipRect} (h : sameClip a b = true) : a = b := by
  rcases a; rcases b
  simp only [sameClip, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := h
  rw [sameFloat_eq h1,sameFloat_eq h2,sameFloat_eq h3,sameFloat_eq h4,sameTransform_eq h5]
private theorem sameClips_eq : ∀ {a b : List NativeSVG.ClipRect}, a.length = b.length →
    ((a.zip b).all fun (x,y) => sameClip x y) = true → a = b
  | [],[],_,_ => rfl
  | x::a,y::b,hl,h => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    rw [sameClip_eq h.1, sameClips_eq (by simpa using hl) h.2]
  | [],_::_,hl,_ | _::_,[],hl,_ => by simp at hl

/-- `sameContext` says `true` only of keys with equal cull box, transforms and clips. -/
theorem LeafKey.sameContext_eq {a b : LeafKey} (h : a.sameContext b = true) :
    a.cull = b.cull ∧ a.t = b.t ∧ a.parent = b.parent ∧ a.clips = b.clips := by
  rcases a with ⟨p,⟨c1,c2,c3,c4⟩,t,pa,cl⟩; rcases b with ⟨q,⟨d1,d2,d3,d4⟩,u,pb,dl⟩
  simp only [LeafKey.sameContext, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩ := h
  refine ⟨?_,sameTransform_eq h5,sameTransform_eq h6,sameClips_eq h7 h8⟩
  rw [sameFloat_eq h1,sameFloat_eq h2,sameFloat_eq h3,sameFloat_eq h4]

/-- The reuse rule of the retained compile, by value (the engine tries addresses first). -/
def reuseByValue (bm : Rendering.Bitmap → Rendering.Bitmap → Bool) (a b : LeafKey) : Bool :=
  WebPaint.samePrimitive bm a.primitive b.primitive && a.sameContext b

/-- Reuse implies equal keys: a kept record is one compiled from an equal leaf. -/
theorem reuseByValue_eq {bm : Rendering.Bitmap → Rendering.Bitmap → Bool} (hbm : ∀ x y, bm x y = true → x = y) {a b : LeafKey}
    (h : reuseByValue bm a b = true) : a = b := by
  simp only [reuseByValue, Bool.and_eq_true] at h
  have hp := WebPaint.samePrimitive_eq hbm h.1
  obtain ⟨h1,h2,h3,h4⟩ := LeafKey.sameContext_eq h.2
  rcases a; rcases b; simp_all


/-- `cullPrimitive` gives this primitive back with its geometry as it was: no curve is off the
canvas on one side, or long enough for `cullCurve` to cut. Then the flattened geometry of one
transform serves another with the same linear part. -/
private def cullFree (k : LeafKey) : Bool :=
  let p := k.primitive
  if p.dashParts.isSome || p.pathLength.isSome || !p.style.dashArray.isEmpty ||
      !solidPaint p.style.fill || !solidPaint p.style.stroke then true else
  match p.geometry with
  | .path contours =>
    let t := Math.Affine2.compose .float k.t p.transform
    let norm := max (t.a.abs+t.c.abs) (t.b.abs+t.d.abs)
    let stroke := match p.style.stroke with
      | .none => 0
      | _ => p.style.strokeWidth*norm*strokeReachFactor p/2
    let m := 2+stroke
    if !m.isFinite then true else
    let (x0,y0,x1,y1) := (k.cull.1-m,k.cull.2.1-m,k.cull.2.2.1+m,k.cull.2.2.2+m)
    let reach := max (x1-x0) (y1-y0)/2
    contours.all fun
      | .empty _ => true
      | .path start segments _ => Id.run do
        let mut current := start
        for seg in segments do
          match seg with
          | .quadratic .. | .cubic .. =>
            let points := controls current seg
            if outside t x0 y0 x1 y1 points then return false
            let first := apply t current
            let (lx,hx,ly,hy) := points.foldl (fun (b : Float × Float × Float × Float) q =>
              let p := apply t q
              (min b.1 p.x,max b.2.1 p.x,min b.2.2.1 p.y,max b.2.2.2 p.y)) (first.x,first.x,first.y,first.y)
            if max (hx-lx) (hy-ly) > reach then return false
          | _ => pure ()
          current := segmentEnd seg
        return true
  | _ => true

/-- The leaf is compiled as `skipRecord` (`paintsNothing`, with the arithmetic of `leavesGo`):
its record has no geometry, so it is never kept under a new transform or opacity. -/
def LeafKey.skips (k : LeafKey) : Bool :=
  paintsNothing k.cull.1 k.cull.2.1 k.cull.2.2.1 k.cull.2.2.2 (Math.Affine2.compose .float k.t k.primitive.transform) k.primitive

/-- Same geometry and style objects (the caller compares their addresses; this is the rest):
the record of `a` serves `b` with `b`'s transform when both have no clips of their own, no
dashes kept in the source, the same clips around and cull box, the same linear part of the
screen transform (so `flatten` and the stroke widening do the same), and `cull` changes
neither. A leaf that `skips` (opacity 0, a scope of opacity 0, off the cull box) in either
frame is `different`: last frame's empty record must not serve a visible primitive, nor a
visible record a skipped one (finding 4.1 of `docs/designissues/2026-12-03-bubblepopview-frame-path.md`). -/
def LeafKey.movedOf (a b : LeafKey) : NativeSVG.Reuse :=
  let ta := Math.Affine2.compose .float a.t a.primitive.transform
  let tb := Math.Affine2.compose .float b.t b.primitive.transform
  let linear := sameFloat ta.a tb.a && sameFloat ta.b tb.b && sameFloat ta.c tb.c && sameFloat ta.d tb.d
  if a.skips || b.skips then .different else
  if linear && decide (a.primitive.opacityScopes = b.primitive.opacityScopes) &&
      a.primitive.clips.isEmpty && b.primitive.clips.isEmpty &&
      a.primitive.dashParts.isNone && b.primitive.dashParts.isNone &&
      a.primitive.pathLength.isNone && b.primitive.pathLength.isNone &&
      sameFloat a.cull.1 b.cull.1 && sameFloat a.cull.2.1 b.cull.2.1 && sameFloat a.cull.2.2.1 b.cull.2.2.1 && sameFloat a.cull.2.2.2 b.cull.2.2.2 &&
      a.clips.length == b.clips.length && (a.clips.zip b.clips).all (fun (x,y) => sameClip x y) &&
      cullFree a && cullFree b then
    .moved (Math.Affine2.compose .float b.parent b.primitive.transform) b.primitive.opacity
  else .different

/-- Cost and soundness theorem of the retained compile. Says: when the leaf skips in either
frame (`LeafKey.skips`: compiled as `skipRecord`), `movedOf` answers `different`, so the record
is compiled again from this frame's primitive: an empty record never serves a visible primitive,
and a visible record never serves one that skips. Does not say: anything of `Reuse.same`, which
needs equal keys (`reuseByValue_eq`), and so an equal skip decision. -/
theorem LeafKey.movedOf_skips {a b : LeafKey} (h : (a.skips || b.skips) = true) :
    a.movedOf b = .different := by
  simp only [LeafKey.movedOf]
  rw [if_pos h]

/-- The leaves of `nodes` in paint order, from the same arguments as `cullNodes` and
`lowerList`: the cull box and transform, the transform from the root, the clips around. -/
private def leavesGo : Nat → Float → Float → Float → Float → Transform → Transform →
    List NativeSVG.ClipRect → List Node → Array Leaf → Except String (Array Leaf)
  | 0, _, _, _, _, _, _, _, _, _ => .error "retained compile: tree too deep"
  | fuel+1, x0, y0, x1, y1, t, parent, clips, nodes, acc =>
    nodes.foldlM (m := Except String) (fun acc node =>
      match node with
      | .paint item =>
        let prim := item.primitive
        pure (acc.push (⟨prim,(x0,y0,x1,y1),t,parent,clips⟩, fun (_ : Unit) =>
          let culled := cullPrimitive x0 y0 x1 y1 (Math.Affine2.compose .float t prim.transform) prim
          let lowered := NativeSVG.Primitive.lowerUnder parent [] (WebRenderSVG.toPrimitive culled)
          .ok {lowered with clips := clips ++ lowered.clips}))
      | .group _ g children =>
        leavesGo fuel x0 y0 x1 y1 (Math.Affine2.compose .float t g) (Math.Affine2.compose .float parent g) clips children acc
      | .clipped _ c clip children =>
        let (a,b,e,f) := clipBox t clip x0 y0 x1 y1
        let lowered := NativeSVG.ClipRect.lowerUnder parent (WebRenderSVG.toClip clip)
        leavesGo fuel a b e f (Math.Affine2.compose .float t c) (Math.Affine2.compose .float parent c) (clips ++ [lowered]) children acc) acc

/-- The leaves of a layer's tree (`cull` then `toScene` then `lowerFromRootList`). -/
def leavesOf (scene : Scene) : Except String (Array Leaf) :=
  let m := scene.mapping
  let root : Transform := ⟨m.sx,0,0,m.sy,m.tx-m.minX*m.sx,m.ty-m.minY*m.sy⟩
  leavesGo 64 0 0 (Float.ofNat scene.width) (Float.ofNat scene.height) root Rendering.identity [] scene.tree #[]

abbrev RetainedLayer := NativeSVG.Retained LeafKey

/-- A layer's answer with the compile of the last frame kept where it serves: the new
retained compile, the rectangles of damage (`none`: draw the whole layer), the JSON of the
answer and its sections. `layoutText` is `WebRender.layoutJSON` of the layer when the
caller knows it is the one of the last frame. -/
def retainedAnswer (reuse : LeafKey → LeafKey → NativeSVG.Reuse) (prev : Option RetainedLayer) (layer : Scene)
    (boxes : Array Rendering.Layout.Box) (face : Option Rendering.FontProvider.Face) (first : Nat)
    (layoutText : Option String) : Except String (RetainedLayer × Option (Array NativeSVG.DamageRect) × String × Array ByteArray × String × Nat × Nat) := do
  let leaves ← leavesOf layer
  let (retained,changed,moved) ← NativeSVG.compileRetained reuse prev layer.width layer.height (WebRenderSVG.toMapping layer.mapping) leaves
  let tiles := retained.tileWords
  if tiles.back! > NativeSVG.maxPaintTableWords then throw s!"paint table exceeds {NativeSVG.maxPaintTableWords} words"
  let (head,sections) ← retained.json first tiles
  let layout := layoutText.getD (WebRender.layoutJSON layer boxes face)
  let value := (head.dropEnd 1).toString ++ ",\"webRender\":" ++ layout ++ "}"
  let damage := match changed,prev with
    | some idx,some p => NativeSVG.damageRects p.items retained.items idx layer.width layer.height
    | _,_ => none
  return (retained,damage,value,sections,layout,(changed.map (·.size)).getD retained.items.size-moved,moved)

end WebPaint
