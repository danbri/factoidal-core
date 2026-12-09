import L4Factoidal.Rendering.Fragment

/-! Orthogonal flows (CSS Writing Modes 4 §7.3): a box whose writing mode is vertical
(`vertical-rl`, `vertical-lr`) in a horizontal parent, or horizontal in a vertical one.

Stage 1 of https://github.com/danbri/factoidal-core/issues/1602 (vertical writing modes in
block layout). The layout lays the subtree of such a box out in a logical space where its
inline axis is horizontal: each style of the subtree has its physical box properties turned
(`toLogical`), the box is laid out by the horizontal layout, and the result is mapped back to
the page by a transform (`Layout.layoutTask`, `ortho`). This module holds the style mapping.

For `vertical-lr` the logical box is the physical box mirrored on its diagonal: logical top is
physical left (block start), logical left is physical top (inline start). For `vertical-rl`
logical top is physical right. -/
namespace L4Factoidal.Rendering.Orthogonal
open DOM CSS

/-- A vertical writing mode (CSS Writing Modes 4 §3.1). -/
def isVertical (s : Computed) : Bool := s.pos.writingMode != .horizontalTb

/-- Physical sides in the logical box of a vertical box: `rl` for `vertical-rl`. -/
def turnSides {α : Type} (rl : Bool) (s : Sides α) : Sides α :=
  if rl then ⟨s.right, s.bottom, s.left, s.top⟩ else ⟨s.left, s.bottom, s.right, s.top⟩

def turnEdges (rl : Bool) (e : Edges) : Edges :=
  if rl then ⟨e.right, e.bottom, e.left, e.top⟩ else ⟨e.left, e.bottom, e.right, e.top⟩

/-- A style as seen in the logical space of an orthogonal box: width and height exchanged
(with their limits), margins, padding, borders and insets turned, and the writing mode
exchanged, so that a box with the orientation of the orthogonal root is horizontal and a box
of the other orientation is vertical (an orthogonal box of its own, laid out the same way). -/
def toLogical (rl : Bool) (s : Computed) : Computed :=
  let p := s.pos
  let insets := turnSides rl ⟨p.top, p.right, p.bottom, p.left⟩
  let autos := turnSides rl ⟨s.autoMarginTop, s.autoMarginRight, s.autoMarginBottom, s.autoMarginLeft⟩
  {s with width := s.height, height := s.width, minWidth := s.minHeight, minHeight := s.minWidth,
          maxWidth := s.maxHeight, maxHeight := s.maxWidth,
          margin := turnEdges rl s.margin, padding := turnEdges rl s.padding,
          borderWidth := turnEdges rl s.borderWidth, borderStyles := turnSides rl s.borderStyles,
          borderColors := turnSides rl s.borderColors,
          autoMarginTop := autos.top, autoMarginRight := autos.right,
          autoMarginBottom := autos.bottom, autoMarginLeft := autos.left,
          pos := {p with top := insets.top, right := insets.right, bottom := insets.bottom, left := insets.left,
                         writingMode := if isVertical s then .horizontalTb else .verticalLr}}

/-- Whether a descendant of `root` is absolutely positioned. A loop over an explicit stack,
at most `dom.nodes.size` steps. -/
def hasAbsoluteDescendant (dom : Dom) (styles : Array Computed) (root : Nat) : Bool := Id.run do
  let mut stack : List Nat := (dom.get root).kids.toList
  for _ in [0:dom.nodes.size + 1] do
    match stack with
    | [] => break
    | id :: rest =>
      if (styles[id]?.map (·.pos.isAbsolute)).getD false then return true
      stack := (dom.get id).kids.toList ++ rest
  return false

/-- Whether `id` is the root of an orthogonal flow that stage 1 lays out: its orientation
differs from its parent element's (the initial containing block is horizontal), it is not a
flex or grid container, and its parent is not one. Flex and grid layout read the writing mode
themselves (`FlexLayout`, `GridLayout`); routing their containers or items through the logical
space lost 280 flexbox subtests (2026-12-09, `position-absolute-013.html`: 216), so they are
stage 4 of issue 1602. -/
def isRoot (dom : Dom) (styles : Array Computed) (id : Nat) : Bool :=
  match styles[id]? with
  | none => false
  | some s =>
    let parent : Option Computed := match (dom.get id).parent with
      | some p => if (dom.get p).type == .element then styles[p]? else none
      | none => none
    let parentVertical := (parent.map isVertical).getD false
    let flexOrGrid := fun (c : Computed) => c.display.isFlex || c.display.isGrid
    -- An absolutely positioned descendant is placed (anchor(), position-area, insets) against
    -- the writing mode of its containing block, which the logical space changes: 50 subtests
    -- of css-anchor-position were lost (2026-12-09, anchor-position-writing-modes-002.html: 32).
    -- Stage 4 of issue 1602.
    isVertical s != parentVertical && !flexOrGrid s && !((parent.map flexOrGrid).getD false)
      && !hasAbsoluteDescendant dom styles id

/-- The styles with the subtree of `root` in the logical space of `root` (`toLogical`). A
loop over an explicit stack: each node of the subtree once, at most `dom.nodes.size` steps. -/
def logicalStyles (dom : Dom) (styles : Array Computed) (root : Nat) : Array Computed := Id.run do
  let rl := (styles[root]?.map (·.pos.writingMode == .verticalRl)).getD false
  let mut out := styles
  let mut stack : List Nat := [root]
  for _ in [0:dom.nodes.size + 1] do
    match stack with
    | [] => break
    | id :: rest =>
      stack := rest
      if h : id < out.size then
        out := out.set id (toLogical rl out[id])
      stack := (dom.get id).kids.toList ++ stack
  return out

end L4Factoidal.Rendering.Orthogonal
