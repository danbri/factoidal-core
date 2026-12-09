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

/-- No point passes the centre: the pull is at most this share of the distance. -/
def maxPull : Float := 0.95

/-- A transform with a larger scale is not a glyph of HTML text. -/
def glyphScaleLimit : Float := 0.25

/-- The warp: the centre (`x`, `y`, page coordinates of the scene), the distance `radius` at
which each term is half as strong, and the terms, each 0 when absent:
`strength` (pull towards the centre, 0 to 1), `swirl` (rotation around the centre, radians at the
centre), `waves`, `waveAmp`, `waveSpeed` (a radial offset `waveAmp * sin(waves * θ + waveSpeed *
t)` around the clock from the centre), `noiseAmp`, `noiseScale`, `noiseSpeed` (an offset of 2D
gradient noise), and the time `t` in seconds that the page passes. -/
structure Warp where
  x : Float
  y : Float
  strength : Float
  radius : Float
  swirl : Float := 0
  waves : Float := 0
  waveAmp : Float := 0
  waveSpeed : Float := 0
  noiseAmp : Float := 0
  noiseScale : Float := 40
  noiseSpeed : Float := 0
  t : Float := 0
  deriving Repr, BEq


/-- Integer lattice coordinate of `v`, offset so that negative coordinates stay apart. -/
def lattice (v : Float) : UInt64 := (Float.floor v + 1048576).toUInt64

/-- A hash of a lattice corner and a channel (a 64-bit mix of three words). -/
def hash (ix iy seed : UInt64) : UInt64 :=
  let h := ix * 0x9E3779B97F4A7C15 + iy * 0xC2B2AE3D27D4EB4F + seed * 0x165667B19E3779F9
  let h := (h ^^^ (h >>> 31)) * 0xBF58476D1CE4E5B9
  h ^^^ (h >>> 29)

/-- The gradient of a corner: one of 8 directions. -/
def gradient (h : UInt64) (dx dy : Float) : Float :=
  let k := (h % 8).toNat
  if k == 0 then dx + dy else if k == 1 then dx - dy else if k == 2 then dy - dx
  else if k == 3 then -dx - dy else if k == 4 then dx else if k == 5 then -dx
  else if k == 6 then dy else -dy

def fade (v : Float) : Float := v * v * v * (v * (v * 6 - 15) + 10)

/-- 2D gradient noise (Perlin, 2002 fade), about -1 to 1, of channel `seed`. -/
def noise (x y : Float) (seed : UInt64) : Float :=
  let fx := Float.floor x
  let fy := Float.floor y
  let (ix, iy) := (lattice x, lattice y)
  let (dx, dy) := (x - fx, y - fy)
  let (u, v) := (fade dx, fade dy)
  let n00 := gradient (hash ix iy seed) dx dy
  let n10 := gradient (hash (ix + 1) iy seed) (dx - 1) dy
  let n01 := gradient (hash ix (iy + 1) seed) dx (dy - 1)
  let n11 := gradient (hash (ix + 1) (iy + 1) seed) (dx - 1) (dy - 1)
  let a := n00 + u * (n10 - n00)
  let b := n01 + u * (n11 - n01)
  a + v * (b - a)

/-- The point `(x, y)` moved by the field. Pull first (`min maxPull (strength / (1 + (r /
radius)²))` of the distance to the centre), then swirl and waves around the centre, then noise. -/
def Warp.point (w : Warp) (x y : Float) : Float × Float :=
  let dx := w.x - x
  let dy := w.y - y
  let r := if w.radius > 0 then w.radius else 1
  let fall := 1 / (1 + (dx * dx + dy * dy) / (r * r))
  let k := min maxPull (max 0 (w.strength * fall))
  let (px, py) := (x + dx * k, y + dy * k)
  -- from the centre to the pulled point, in polar form
  let (ox, oy) := (px - w.x, py - w.y)
  let dist := Float.sqrt (ox * ox + oy * oy)
  let θ := Float.atan2 oy ox
  let turn := w.swirl * fall
  let radial := if w.waveAmp == 0 then 0 else w.waveAmp * fall * Float.sin (w.waves * θ + w.waveSpeed * w.t)
  let d2 := max 0 (dist + radial)
  let (qx, qy) := (w.x + d2 * Float.cos (θ + turn), w.y + d2 * Float.sin (θ + turn))
  if w.noiseAmp == 0 then (qx, qy) else
  let s := if w.noiseScale > 0 then w.noiseScale else 40
  let z := w.t * w.noiseSpeed
  (qx + w.noiseAmp * noise (x / s + z) (y / s) 1, qy + w.noiseAmp * noise (x / s) (y / s + z) 2)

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
  if w.strength <= 0 && w.swirl == 0 && w.waveAmp == 0 && w.noiseAmp == 0 then s else {s with tree := s.tree.map (warpNode w identity)}

-- A point at the centre stays; a point far away moves little; no point passes the centre.
#guard (Warp.point {x := 100, y := 100, strength := 1, radius := 50} 100 100) == (100, 100)
#guard let (x, _) := Warp.point {x := 0, y := 0, strength := 1, radius := 10} 1000 0; x > 990 && x < 1000
#guard let (x, _) := Warp.point {x := 0, y := 0, strength := 5, radius := 10} 1 0; x > 0 && x < 1
-- The noise is about -1 to 1 and is 0 at each lattice corner.
#guard noise 3 4 1 == 0
#guard let n := noise 3.37 4.81 1; n > -1.5 && n < 1.5
-- A swirl of π/2 at the centre turns a point near the centre by nearly a quarter turn.
#guard let (_, y) := Warp.point {x := 0, y := 0, strength := 0, radius := 1000, swirl := 1.5707963} 10 0; y > 9.9

end WebGlyphWarp
