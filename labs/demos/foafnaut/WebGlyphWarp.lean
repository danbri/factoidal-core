import L4Factoidal.Rendering.Scene
import L4Factoidal.Prim.FloatOfNat

/-! Glyph warp: every glyph outline of a page's text is pulled towards a point, after layout
(issue https://github.com/danbri/factoidal-core/issues/1562, owner, 2026-12-09: "imaging a point
flying around a page and all the letter forms in each char of each word are pulled towards it
like a black hole"). A demonstration that the browser draws each glyph from its outline in its
own engine: web content in another browser cannot change how that browser draws its text.

The warp moves the outline points of each glyph in page coordinates and maps them back into the
glyph's own frame, so the glyph keeps its transform (the band filter and the layer bounds read
the transform) and its style. Layout, hit testing, links and selection do not change: only the
picture moves.

A glyph here is an HTML paint item (no SVG element path) with a source node, a path geometry and
a transform that scales by less than `glyphScaleLimit` (the scale of a glyph is
font size / units per em). SVG text and colour (bitmap) glyphs are not moved. -/
namespace WebGlyphWarp
open L4Factoidal L4Factoidal.Rendering

/-- The warp: the centre (`x`, `y`, page coordinates of the scene), the pull at the centre
(`strength`, 0 to 1) and the distance (`radius`) at which the pull is half as strong. -/
structure Warp where
  x : Float
  y : Float
  strength : Float
  radius : Float
  deriving Repr, BEq

/-- No point passes the centre: the pull is at most this share of the distance. -/
def maxPull : Float := 0.95

/-- A transform with a larger scale is not a glyph of HTML text. -/
def glyphScaleLimit : Float := 0.25

/-- The point `(x, y)` moved towards the centre by
`min maxPull (strength / (1 + (distance / radius)²))` of its distance. -/
def Warp.point (w : Warp) (x y : Float) : Float × Float :=
  let dx := w.x - x
  let dy := w.y - y
  let r := if w.radius > 0 then w.radius else 1
  let k := min maxPull (max 0 (w.strength / (1 + (dx * dx + dy * dy) / (r * r))))
  (x + dx * k, y + dy * k)

/-- A point of a glyph's own frame moved: to the page by `full`, warped, and back by `inv`. -/
def Warp.local (w : Warp) (full inv : Transform) (p : Point) : Point :=
  let (qx, qy) := Math.Affine2.applyPoint .float full p.x p.y
  let (wx, wy) := w.point qx qy
  let (x, y) := Math.Affine2.applyPoint .float inv wx wy
  ⟨x, y⟩

def mapSegment (f : Point → Point) : PathSegment → PathSegment
  | .line e => .line (f e)
  | .quadratic c e => .quadratic (f c) (f e)
  | .cubic a b e => .cubic (f a) (f b) (f e)
  | .arc rx ry rot large sweep e => .arc rx ry rot large sweep (f e)

def mapContour (f : Point → Point) : Contour → Contour
  | .empty closed => .empty closed
  | .path start segments closed => .path (f start) (segments.map (mapSegment f)) closed

/-- A paint item that is a glyph of HTML text (see the module note). -/
def isGlyph (item : PaintItem) : Bool :=
  let p := item.primitive
  item.source.isSome && p.element.isEmpty &&
    (match p.geometry with | .path _ => true | _ => false) &&
    p.transform.a.abs < glyphScaleLimit && p.transform.d.abs < glyphScaleLimit

/-- The item with its outline warped, under the page transform `parent` of its group. -/
def warpItem (w : Warp) (parent : Transform) (item : PaintItem) : PaintItem :=
  if !isGlyph item then item else
  let p := item.primitive
  let full := Math.Affine2.compose .float parent p.transform
  match Math.Affine2.inverse? .float full, p.geometry with
  | some inv, .path contours =>
    {item with primitive := {p with geometry := .path (contours.map (mapContour (w.local full inv)))}}
  | _, _ => item

/-- The tree with every glyph warped. Sibling lists go through `List.map` (no stack frame for
each sibling); the depth of the recursion is the depth of the groups. -/
def warpNode (w : Warp) (parent : Transform) : Node → Node
  | .paint item => .paint (warpItem w parent item)
  | .group id t children =>
    .group id t (children.attach.map fun ⟨c, _⟩ => warpNode w (Math.Affine2.compose .float parent t) c)
  | .clipped id t clip children =>
    .clipped id t clip (children.attach.map fun ⟨c, _⟩ => warpNode w (Math.Affine2.compose .float parent t) c)
termination_by node => sizeOf node
decreasing_by
  all_goals (simp_wf; have := List.sizeOf_lt_of_mem ‹_ ∈ children›; omega)

/-- The scene with every glyph of its HTML text warped by `w`. A warp with no pull gives the
scene back unchanged. -/
def scene (w : Warp) (s : Scene) : Scene :=
  if w.strength <= 0 then s else {s with tree := s.tree.map (warpNode w identity)}

-- A point at the centre stays; a point far away moves little; no point passes the centre.
#guard (Warp.point ⟨100, 100, 1, 50⟩ 100 100) == (100, 100)
#guard let (x, _) := Warp.point ⟨0, 0, 1, 10⟩ 1000 0; x > 990 && x < 1000
#guard let (x, _) := Warp.point ⟨0, 0, 5, 10⟩ 1 0; x > 0 && x < 1

end WebGlyphWarp
