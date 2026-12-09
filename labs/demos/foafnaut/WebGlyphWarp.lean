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
  /-- 0: the point field above moves outline points. 1 (contours): each closed contour of a glyph
  moves and turns around its own centre. 2 (segments): each line or curve segment of the outline
  is drawn as its own stroked piece, and moves across its own direction. -/
  mode : Nat := 0
  /-- Distance in page units that a piece moves at the centre (modes 1 and 2). -/
  spread : Float := 0
  /-- Turn in radians of a piece at the centre (modes 1 and 2). -/
  spin : Float := 0
  /-- Above 0: each piece gets a colour of `palette` (modes 1 and 2). -/
  hue : Float := 0
  /-- Added stroke width in page units: bolder pieces (mode 1), or the width of the segment
  strokes (mode 2, at least 1). -/
  weight : Float := 0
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
radius)⁴))` of the distance to the centre), then swirl and waves around the centre, then noise. -/
def Warp.point (w : Warp) (x y : Float) : Float × Float :=
  let dx := w.x - x
  let dy := w.y - y
  let r := if w.radius > 0 then w.radius else 1
  let q := (dx * dx + dy * dy) / (r * r)
  let fall := 1 / (1 + q * q)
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

/-- The colours of the pieces (modes 1 and 2): the four FOAF colours of the ident page and two more. -/
def palette : Array Color :=
  #[⟨0.988, 0.408, 0.4⟩, ⟨0.6, 0.6, 0.796⟩, ⟨0.243, 0.62, 0.373⟩, ⟨0.851, 0.6, 0.1⟩,
    ⟨0.1, 0.45, 0.75⟩, ⟨0.62, 0.25, 0.62⟩]

/-- The points of a contour (start, controls and ends). -/
def contourPoints : Contour → List Point
  | .empty _ => []
  | .path start segments _ => start :: segments.flatMap fun
    | .line e => [e] | .quadratic c e => [c, e] | .cubic a b e => [a, b, e] | .arc _ _ _ _ _ e => [e]

def toPage (full : Transform) (p : Point) : Point :=
  let (x, y) := Math.Affine2.applyPoint .float full p.x p.y; ⟨x, y⟩

/-- The mean of the points, in page coordinates. -/
def centroid (full : Transform) (ps : List Point) : Point :=
  let n := Float.ofNat (max 1 ps.length)
  let (sx, sy) := ps.foldl (fun (ax, ay) p => let q := toPage full p; (ax + q.x, ay + q.y)) (0, 0)
  ⟨sx / n, sy / n⟩

/-- A phase from 0 to 2π for piece `k` of the glyph at page position `(e, f)`. -/
def phase (e f : Float) (k : Nat) : Float :=
  Float.ofNat ((hash (lattice e) (lattice f) (UInt64.ofNat k + 7)) % 1000).toNat / 1000 * 6.2831853

/-- The pull of the field at page point `c`: 1 at the centre, 1/2 at `radius`, 1/17 at twice
`radius` (`1 / (1 + (d / radius)⁴)`: the bend stays near the point). -/
def Warp.fall (w : Warp) (c : Point) : Float :=
  let dx := c.x - w.x
  let dy := c.y - w.y
  let r := if w.radius > 0 then w.radius else 1
  let q := (dx * dx + dy * dy) / (r * r)
  1 / (1 + q * q)

/-- A piece of a glyph (contour or segment) with page centre `c` and phase `ph` moved: a turn
`spin * fall * sin(1.7 t + ph)` around `c`, then an offset of `spread * fall` along the angle
from the warp centre plus the phase and time, then the point field. Answers the page point of `q`. -/
def Warp.piece (w : Warp) (c : Point) (ph : Float) (across : Option (Float × Float)) (q : Point) : Point :=
  let fall := w.fall c
  let θ := Float.atan2 (c.y - w.y) (c.x - w.x)
  let a := w.spin * fall * Float.sin (1.7 * w.t + ph)
  let (rx, ry) := (q.x - c.x, q.y - c.y)
  let (tx, ty) := (rx * Float.cos a - ry * Float.sin a, rx * Float.sin a + ry * Float.cos a)
  let wave := Float.sin (2 * w.t + ph)
  -- a segment moves across its own direction (unit normal `across`); a contour along the angle
  let (ox, oy) := match across with
    | some (nx, ny) => (nx * w.spread * fall * wave, ny * w.spread * fall * wave)
    | none => (w.spread * fall * Float.cos (θ + ph + w.t), w.spread * fall * Float.sin (θ + ph + w.t))
  let (nx, ny) := if w.noiseAmp == 0 then (0, 0) else
    let s := if w.noiseScale > 0 then w.noiseScale else 40
    let z := w.t * w.noiseSpeed
    (w.noiseAmp * noise (c.x / s + z) (c.y / s) 1, w.noiseAmp * noise (c.x / s) (c.y / s + z) 2)
  let (px, py) := w.point (c.x + tx + ox + nx) (c.y + ty + oy + ny)
  ⟨px, py⟩

/-- Below this pull a glyph is drawn whole (modes 1 and 2): far from the centre nothing moves,
and the scene keeps one primitive for each such glyph. -/
def pieceFloor : Float := 0.05

/-- The colour of piece `k`, else the glyph's own fill. -/
def Warp.colourOf (w : Warp) (own : Paint) (e f : Float) (k : Nat) : Paint :=
  if w.hue > 0 then .solid (palette.getD ((hash (lattice e) (lattice f) (UInt64.ofNat k + 101)) % 6).toNat ⟨0, 0, 0⟩) else own

/-- The glyph as pieces (modes 1 and 2), each a primitive in the glyph's own frame. -/
def Warp.pieces (w : Warp) (full inv : Transform) (item : PaintItem) (contours : List Contour) : List PaintItem :=
  let p := item.primitive
  let back := fun (q : Point) => let (x, y) := Math.Affine2.applyPoint .float inv q.x q.y; (⟨x, y⟩ : Point)
  let scale := max 0.000001 full.a.abs
  let (e, f) := (full.e, full.f)
  if w.mode == 1 then
    let moved := (contours.zipIdx).map fun (c, k) =>
      let ctr := centroid full (contourPoints c)
      (mapContour (fun q => back (w.piece ctr (phase e f k) none (toPage full q))) c, k)
    let style := fun (paint : Paint) =>
      if w.weight > 0 then {p.style with fill := paint, stroke := paint, strokeWidth := w.weight / scale}
      else {p.style with fill := paint}
    if w.hue > 0 then
      moved.map fun (c, k) =>
        {item with primitive := {p with geometry := .path [c], style := style (w.colourOf p.style.fill e f k)}}
    else [{item with primitive := {p with geometry := .path (moved.map (·.1)), style := style p.style.fill}}]
  else
    let width := max 1 w.weight / scale
    let segs := contours.flatMap fun
      | .empty _ => []
      | .path start segments closed =>
        let ends := segments.map fun
          | .line e => e | .quadratic _ e => e | .cubic _ _ e => e | .arc _ _ _ _ _ e => e
        let starts := start :: ends
        let pieces := segments.zip starts
        -- the closing line of a closed contour is a segment too
        let last := ends.getLast?.getD start
        let closing := if closed && (last.x != start.x || last.y != start.y) then [(PathSegment.line start, last)] else []
        pieces ++ closing
    (segs.zipIdx).map fun ((seg, from_), k) =>
      let piece := Contour.path from_ [seg] false
      let pts := contourPoints piece
      let a := toPage full from_
      let b := toPage full (pts.getLast?.getD from_)
      let (dx, dy) := (b.x - a.x, b.y - a.y)
      let len := Float.sqrt (dx * dx + dy * dy)
      let normal := if len > 0 then some (-dy / len, dx / len) else none
      let ctr := centroid full pts
      let moved := mapContour (fun q => back (w.piece ctr (phase e f k) normal (toPage full q))) piece
      let paint := w.colourOf p.style.fill e f k
      let st : Style := {p.style with fill := .none, stroke := paint, strokeWidth := width, lineCap := .round, lineJoin := .round}
      {item with primitive := {p with geometry := .path [moved], style := st}}

/-- The item warped, under the page transform `parent` of its group: one item in mode 0, or the
glyph's pieces in modes 1 and 2 near the centre. -/
def warpItem (w : Warp) (parent : Transform) (item : PaintItem) : List PaintItem :=
  if !isGlyph item then [item] else
  let p := item.primitive
  let full := Math.Affine2.compose .float parent p.transform
  match Math.Affine2.inverse? .float full, p.geometry with
  | some inv, .path contours =>
    if w.mode == 0 then
      [{item with primitive := {p with geometry := .path (contours.map (mapContour (w.local full inv)))}}]
    else if w.fall (centroid full (contours.flatMap contourPoints)) < pieceFloor then [item]
    else w.pieces full inv item contours
  | _, _ => [item]

/-- The tree with every glyph warped. Sibling lists go through `List.map` (no stack frame for
each sibling); the depth of the recursion is the depth of the groups. -/
def warpNode (w : Warp) (parent : Transform) : Node → Node
  | .paint item => match warpItem w parent item with
    | [one] => .paint one
    | many => .group none identity (many.map .paint)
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
  if w.mode == 0 && w.strength <= 0 && w.swirl == 0 && w.waveAmp == 0 && w.noiseAmp == 0 then s else {s with tree := s.tree.map (warpNode w identity)}

-- A point at the centre stays; a point far away moves little; no point passes the centre.
#guard (Warp.point {x := 100, y := 100, strength := 1, radius := 50} 100 100) == (100, 100)
#guard let (x, _) := Warp.point {x := 0, y := 0, strength := 1, radius := 10} 1000 0; x > 990 && x < 1000
#guard let (x, _) := Warp.point {x := 0, y := 0, strength := 5, radius := 10} 1 0; x > 0 && x < 1
-- The noise is about -1 to 1 and is 0 at each lattice corner.
#guard noise 3 4 1 == 0
#guard let n := noise 3.37 4.81 1; n > -1.5 && n < 1.5
-- A swirl of π/2 at the centre turns a point near the centre by nearly a quarter turn.
#guard let (_, y) := Warp.point {x := 0, y := 0, strength := 0, radius := 1000, swirl := 1.5707963} 10 0; y > 9.9

-- Mode 1 splits a two-contour glyph into two coloured pieces; mode 2 makes one stroked piece for
-- each segment, the closing line included.
private def square (x : Float) : Contour :=
  .path ⟨x, 0⟩ [.line ⟨x + 1, 0⟩, .line ⟨x + 1, 1⟩, .line ⟨x, 1⟩] true
private def twoPart : PaintItem :=
  { source := some 1, primitive := { geometry := .path [square 0, square 3], transform := ⟨0.01, 0, 0, 0.01, 50, 50⟩ } }
#guard (warpItem {x := 50, y := 50, strength := 0, radius := 100, mode := 1, spread := 5, hue := 1} identity twoPart).length == 2
#guard (warpItem {x := 50, y := 50, strength := 0, radius := 100, mode := 2, spread := 5} identity twoPart).length == 8
#guard (warpItem {x := 5000, y := 5000, strength := 0, radius := 1, mode := 2, spread := 5} identity twoPart).length == 1

/-- The built-in page `foafnaut://warp` (`WebRoute.builtinPages`): text in three scripts and
controls for the modes; its script calls `foafnaut.glyphWarp` (`WebApi` op 230), which only a
top-level `foafnaut://` page has. The engine serves it (op `builtinPage`); no site page is copied. -/
def pageSource : String := include_str "builtin/warp.html"

/-- The canonical address of the page. -/
def pageURL : String := "foafnaut://warp"

#guard (pageSource.splitOn "foafnaut.glyphWarp").length > 1 || (pageSource.splitOn "api.glyphWarp").length > 1
-- the page's script reads nothing of its address or of other documents
#guard ["location", "document.cookie", "opener", "parent.", "top.", "postMessage", "innerHTML", "document.write"].all
  fun s => (pageSource.splitOn s).length == 1

end WebGlyphWarp
