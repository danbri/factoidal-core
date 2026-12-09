/-
L4Factoidal.PageCanvas.Canvas: the canvases of a page and the commands that draw on them
(HTML §4.12.5.1, CanvasRenderingContext2D; record docs/designissues/2026-11-08-canvas-2d.md).

A page's script records its Canvas 2D calls; at the end of a task (or before a call that
needs an answer) it sends them in one batch, which `Wire.decode` turns into a list of
`Cmd`: the display list of that batch. `Store.run` applies it: each drawing command is
rasterised by Lean into the canvas bitmap (premultiplied RGBA, `Raster.composite`), so
the bitmap is always current: `getImageData` reads it and draws nothing again.

Origin-clean flags (HTML §4.12.5.6, issue 524): `Taint` holds the canvases, image bitmaps and
patterns that are not origin-clean. A draw from a source that is not origin-clean (an image
of another origin, or a canvas, bitmap or pattern that is not origin-clean) marks the canvas
it draws on; `getImageData`, `toDataURL`, `toBlob` and `convertToBlob` of a marked canvas are
refused with a `SecurityError`, whatever its pixels (`Store.refuses`). The marks are kept
here, by the engine, not by the page's prelude, which runs in the page's realm.

Theorems (`Theorems.lean`): every command keeps a canvas's bitmap at `width × height × 4`
bytes; every draw visits only pixels inside the canvas (`Raster.boxOf_within`), and a
pixel outside the clip region keeps its value (`Raster.blendPixel_outside_clip`); the
host gets pixels of exactly the canvas's size; `save`/`restore` is a stack
(`State.Stack.restore_setters_save`).
-/
import L4Factoidal.PageCanvas.TextClusters
import L4Factoidal.PageCanvas.Resize
import L4Factoidal.PageCanvas.Text
import L4Factoidal.PageCanvas.Record
import L4Factoidal.PageCanvas.Png
import L4Factoidal.JS.Number
import L4Factoidal.Prim.Bytes
import Std.Data.HashSet

namespace L4Factoidal.PageCanvas
open L4Factoidal.Rendering

/-- What the engine gives the canvases of a page: the fonts it holds, the SVG path
parser (for `new Path2D(d)`), the decoded images of the page by URL key, and its image
decoders (encoded bytes to a bitmap: `ImageDecoder`, a bitmap of kind 5). -/
structure Env where
  fonts : Array SfntProfile.Font := #[]
  /-- The faces a `font` family list draws with before `fonts` (issue 1075,
  `Text.familyFaces`): the page's `@font-face` faces, the monospace and the serif face. -/
  familyFaces : String → Array SfntProfile.Font := fun _ => #[]
  svgPath : String → Option (List Rendering.Contour) := fun _ => none
  image : String → Option Bitmap := fun _ => none
  decode : ByteArray → Option Bitmap := fun _ => none
  /-- An image by key (its URL) is origin-clean for the page (HTML §4.12.5.1.14: its data
  is not CORS-cross-origin). The session that owns the canvases sets it from the page's
  origin (`Net.PageFetch.Page.imageClean`); with none set only a `data:` image is. -/
  imageClean : String → Bool := fun key => key.startsWith "data:"
  /-- An image by key whose answer was opaque although its URL is of the page's origin (a
  redirect to another origin): not origin-clean. The engine that fetched it records it. -/
  imageOpaque : String → Bool := fun _ => false

instance : Inhabited Env := ⟨{}⟩

/-- Largest canvas side and area; a larger canvas has no bitmap and draws nothing (as a
browser that cannot allocate it). -/
def maxSide : Nat := 8192
def maxArea : Nat := 16777216
/-- Most bytes of bitmaps (canvases, patterns, image bitmaps) a page holds. -/
def maxBytes : Nat := 268435456
/-- Most gradients, paths and patterns a page holds; past it the oldest go. -/
def maxObjects : Nat := 65536

structure Canvas where
  width : Nat
  height : Nat
  bitmap : ByteArray
  stack : Stack := {}
  path : Path := {}
  /-- Drawn since the host last had its pixels. -/
  dirty : Bool := true
  /-- The pixels that may have changed since the host last had them: the union of the boxes
  each draw visits (`Raster.Draw.visits`), inside the canvas. A box with no width or no height
  is no pixel. The host's texture is updated in this rectangle only (issue 1098). -/
  damage : Box := ⟨0, 0, 0, 0⟩
  /-- A `canvas` element of the page (its pixels are composited), not an OffscreenCanvas. -/
  element : Bool := true
  /-- Drawn by the host's GPU (`Record.lean`, issue 1502): draws are kept in `log` and not
  rastered; the picture is the bitmap with `log` drawn into it (`Canvas.realize`). -/
  gpu : Bool := false
  /-- The kept draws (empty when `gpu` is false). The first is `.base` (the bitmap), `.clear` or
  an op that covers the canvas (`GOp.covers`). -/
  log : Array GOp := #[]
  /-- The ops of `log` that the host has drawn into its texture (`Store.sent`). -/
  logSent : Nat := 0
  /-- The number of the next clip region (`DrawState.clipId`). -/
  nextClip : Nat := 1
  /-- Its pixels were read (`getImageData`, an image source): drawn by the CPU from then on. -/
  cpuOnly : Bool := false
  deriving Inhabited

def Canvas.make (w h : Nat) (element : Bool) : Canvas :=
  let (w', h') := if w ≤ maxSide && h ≤ maxSide && w * h ≤ maxArea then (w, h) else (0, 0)
  { width := w', height := h', bitmap := ByteArray.mk (Array.replicate (w' * h' * 4) 0), element,
    damage := ⟨0, 0, w', h'⟩ }

theorem Canvas.make_size (w h : Nat) (e : Bool) :
    (Canvas.make w h e).bitmap.size = (Canvas.make w h e).width * (Canvas.make w h e).height * 4 := by
  unfold Canvas.make
  split <;> exact Array.size_replicate

/-- The canvases (by id), image bitmaps and patterns whose origin-clean flag is false (HTML
§4.12.5.6). Every other one is origin-clean. -/
structure Taint where
  canvases : Std.HashSet Nat := {}
  bitmaps : Std.HashSet Nat := {}
  patterns : Std.HashSet Nat := {}
  deriving Inhabited

/-- The canvases and objects of a page. -/
structure Store where
  canvases : Std.HashMap Nat Canvas := {}
  paths : Std.HashMap Nat Path := {}
  gradients : Std.HashMap Nat Gradient := {}
  patterns : Std.HashMap Nat Pattern := {}
  bitmaps : Std.HashMap Nat Bitmap := {}
  /-- Shaped text, by font and text (a frame draws the same labels again). -/
  shaped : Std.HashMap String Text.Shaped := {}
  /-- The canvas sizes the host has textures for. -/
  textures : Std.HashMap Nat (Nat × Nat) := {}
  /-- Images of the page decoded for drawing, by URL key (decoded once). -/
  images : Std.HashMap String Bitmap := {}
  /-- What is not origin-clean (HTML §4.12.5.6). -/
  taint : Taint := {}
  /-- The host draws the page's element canvases on its GPU (`gpuCanvas`, issue 1502). -/
  gpu : Bool := false
  /-- Font faces that page scripts added (CSS Font Loading 3 §2.1 `FontFace`, loaded and added to
  `document.fonts`), by family key (`Text.familyKey`); a later face of a family replaces it. -/
  faces : Array (String × SfntProfile.Font) := #[]
  deriving Inhabited

/-- One command of a batch: the display list of a canvas. -/
inductive Cmd where
  | select (id : Nat)
  | init (id w h : Nat) (element : Bool)
  | save | restore | reset
  | setTransform (m : Matrix) | transform (m : Matrix) | resetTransform
  | translate (x y : Float) | scale (x y : Float) | rotate (t : Float)
  | alpha (v : Float) | composite (name : String)
  | fillColor (s : String) | strokeColor (s : String)
  | fillObj (kind id : Nat) | strokeObj (kind id : Nat)
  | lineWidth (v : Float) | lineCap (s : String) | lineJoin (s : String) | miterLimit (v : Float)
  | lineDash (v : Array Float) | dashOffset (v : Float)
  | shadowColor (s : String) | shadowBlur (v : Float) | shadowX (v : Float) | shadowY (v : Float)
  | font (s : String) | textAlign (s : String) | textBaseline (s : String) | direction (s : String)
  | smoothing (b : Bool) | smoothingQuality (s : String) | filter (s : String)
  | letterSpacing (s : String) | wordSpacing (s : String) | fontKerning (s : String)
  | fontStretch (s : String) | fontVariantCaps (s : String) | textRendering (s : String) | lang (s : String)
  /-- Path commands go to the context's path (0) or a `Path2D` (its id). -/
  | pathTarget (id : Nat)
  | beginPath | moveTo (x y : Float) | lineTo (x y : Float) | quadTo (cx cy x y : Float)
  | bezierTo (ax ay bx by_ x y : Float) | arc (x y r a0 a1 : Float) (ccw : Bool)
  | arcTo (x1 y1 x2 y2 r : Float) | ellipse (x y rx ry rot a0 a1 : Float) (ccw : Bool)
  | rect (x y w h : Float) | roundRect (x y w h : Float) (radii : Array (Float × Float)) | closePath
  | pathNew (id : Nat) (from_ : Nat) | pathSvg (id : Nat) (d : String) | addPath (id src : Nat) (m : Matrix)
  | fill (path : Nat) (rule : FillRule) | stroke (path : Nat) | clip (path : Nat) (rule : FillRule)
  | fillRect (x y w h : Float) | strokeRect (x y w h : Float) | clearRect (x y w h : Float)
  | fillText (s : String) (x y maxW : Float) | strokeText (s : String) (x y maxW : Float)
  | drawImage (kind : Nat) (src : Nat) (key : String) (sx sy sw sh dx dy dw dh : Float)
  | putImageData (data : ByteArray) (w h : Nat) (dx dy : Int) (rx ry rw rh : Int)
  | gradientNew (id : Nat) (kind : GradientKind)
  | patternTransform (id : Nat) (m : Matrix)
  /-- createImageBitmap's resizeWidth and resizeHeight (`NaN`: not present) and imageOrientation "flipY", HTML §8.10 -/
  | bitmapResize (id : Nat) (rw rh : Float) (flip : Bool)
  | bitmapNew (id : Nat) (kind src : Nat) (key : String) (data : ByteArray) (sx sy sw sh : Float)
  | release (kind id : Nat)
  /-- A font face of a page script (`FontFace` loaded, CSS Font Loading 3): its family and its
  font file. -/
  | faceAdd (family : String) (data : ByteArray)
  deriving Inhabited

/-! ### The current canvas while a batch runs

The canvas being drawn is held outside the map (`Run.cur`), so its bitmap has one owner
and each pixel write changes it in place. -/

structure Run where
  store : Store
  env : Env
  cur : Option (Nat × Canvas) := none
  /-- Where path commands go: 0 the context's path, else a `Path2D`. -/
  target : Nat := 0
  errors : Array String := #[]
  /-- The store's `taint` while the batch runs (kept here, so that its update is in place). -/
  taint : Taint := {}

def Run.put (r : Run) : Run :=
  match r.cur with
  | some (id, c) => { r with cur := none, store := { r.store with canvases := r.store.canvases.insert id c } }
  | none => r

def Run.take (r : Run) (id : Nat) : Run :=
  let r := r.put
  match r.store.canvases.get? id with
  | some c => { r with cur := some (id, c), store := { r.store with canvases := r.store.canvases.erase id } }
  | none => r

def Run.gradient (r : Run) (id : Nat) : Option Gradient := r.store.gradients.get? id
def Run.pattern (r : Run) (id : Nat) : Option Pattern := r.store.patterns.get? id

/-- `b` when it has `n` bytes, else `n` zero bytes. -/
def fitTo (n : Nat) (b : ByteArray) : ByteArray := if b.size == n then b else ByteArray.mk (Array.replicate n 0)

theorem zeros_size (n : Nat) : (ByteArray.mk (Array.replicate n 0)).size = n := by
  show (Array.replicate n (0 : UInt8)).size = n
  exact Array.size_replicate

theorem fitTo_size (n : Nat) (b : ByteArray) : (fitTo n b).size = n := by
  unfold fitTo
  split
  · next h => exact beq_iff_eq.mp h
  · exact zeros_size n

def zeros (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0)

/-- Every byte zero, in place. -/
def clearBytes (b : ByteArray) : ByteArray := Id.run do
  let mut b := b
  for i in [0:b.size] do b := b.set! i 0
  return b

/-- The smallest box holding both boxes; a box with no area adds nothing. -/
def Box.hull (a b : Box) : Box :=
  if a.w == 0 || a.h == 0 then b else if b.w == 0 || b.h == 0 then a else
  let x0 := min a.x b.x
  let y0 := min a.y b.y
  let x1 := max (a.x + a.w) (b.x + b.w)
  let y1 := max (a.y + a.h) (b.y + b.h)
  ⟨x0, y0, x1 - x0, y1 - y0⟩

/-- The part of a box inside a `W × H` canvas. -/
def Box.within (W H : Nat) (b : Box) : Box :=
  let x := min b.x W
  let y := min b.y H
  ⟨x, y, min b.w (W - x), min b.h (H - y)⟩

theorem Box.within_le (W H : Nat) (b : Box) :
    (b.within W H).x + (b.within W H).w ≤ W ∧ (b.within W H).y + (b.within W H).h ≤ H := by
  simp only [Box.within]; omega

/-- Run `f` on the bitmap with the canvas holding no reference to it (so `f` changes it in
place), and keep the result only at the same size. `f` changes only pixels of `box`, which
becomes part of the canvas's damage. -/
@[inline] def Canvas.onBitmapIn (c : Canvas) (box : Box) (f : ByteArray → ByteArray) : Canvas :=
  let n := c.bitmap.size
  let bm := c.bitmap
  let damage := c.damage.hull box
  let c := { c with bitmap := ByteArray.empty }
  { c with bitmap := fitTo n (f bm), dirty := true, damage }

/-- `onBitmapIn` for a change anywhere in the canvas. -/
@[inline] def Canvas.onBitmap (c : Canvas) (f : ByteArray → ByteArray) : Canvas :=
  c.onBitmapIn ⟨0, 0, c.width, c.height⟩ f

theorem Canvas.onBitmapIn_size (c : Canvas) (box : Box) (f : ByteArray → ByteArray) :
    (c.onBitmapIn box f).bitmap.size = c.bitmap.size := fitTo_size _ _

theorem Canvas.onBitmap_size (c : Canvas) (f : ByteArray → ByteArray) :
    (c.onBitmap f).bitmap.size = c.bitmap.size := fitTo_size _ _

/-- A canvas whose bitmap does not have `width × height × 4` bytes gets a blank one (a
final check; no command makes one). -/
def Canvas.fix (c : Canvas) : Canvas :=
  if c.bitmap.size == c.width * c.height * 4 then c
  else { c with bitmap := zeros (c.width * c.height * 4), dirty := true, damage := ⟨0, 0, c.width, c.height⟩ }

theorem Canvas.fix_size (c : Canvas) : c.fix.bitmap.size = c.fix.width * c.fix.height * 4 := by
  unfold Canvas.fix
  split
  · next h => exact beq_iff_eq.mp h
  · exact zeros_size _

/-! ### Drawing -/

/-- Shadows (HTML §4.12.5.1.16): drawn when the colour is not transparent and there is a
blur or an offset. The shape's alpha, moved by the offset (not transformed) and blurred
(three box blurs, for a Gaussian of σ = blur / 2), in the shadow colour. -/
def shadowOn (st : DrawState) : Bool :=
  st.shadowColor.a > 0 && (st.shadowBlur > 0 || st.shadowX != 0 || st.shadowY != 0)

/-- A box blur of radius `r` along rows (`horizontal`) or columns of a `w × h` alpha map. -/
def boxBlur (w h r : Nat) (src : FloatArray) (horizontal : Bool) : FloatArray := Id.run do
  if r == 0 then return src
  let mut out := fzeros (w * h)
  let (lines, len) := if horizontal then (h, w) else (w, h)
  let k := 1 / nf (2 * r + 1)
  for l in [0:lines] do
    let at_ := fun (i : Nat) => if horizontal then l * w + i else i * w + l
    let mut sum := 0.0
    for i in [0:min r len] do sum := sum + src[at_ i]!
    for i in [0:len] do
      if i + r < len then sum := sum + src[at_ (i + r)]!
      out := out.set! (at_ i) (sum * k)
      if i ≥ r then sum := sum - src[at_ (i - r)]!
  return out

/-- Edges moved by `(dx, dy)`. -/
def shiftEdges (es : Array Edge) (dx dy : Float) : Array Edge :=
  es.map fun e => { e with x0 := e.x0 + dx, y0 := e.y0 + dy, x1 := e.x1 + dx, y1 := e.y1 + dy }

/-- The shadow of a draw as a draw (HTML §4.12.5.1.16): the shape moved by the offset
(device pixels, not transformed), its alpha times the paint's alpha at the shape's own
place, blurred, in the shadow colour, over the whole canvas. The shape's edges are moved,
so a shape outside the canvas casts a shadow inside it. -/
def shadowDraw (W H : Nat) (st : DrawState) (d : Draw) (es : Array Edge) (rule : FillRule) : Draw := Id.run do
  let ox := st.shadowX
  let oy := st.shadowY
  let cov := coverage W H (shiftEdges es ox oy) rule
  let box := cov.box
  let mut a := fzeros (W * H)
  for j in [0:box.h] do
    for i in [0:box.w] do
      let c := cov.at j i
      if c <= 0 then continue
      let s := d.ready.atF (nf (box.x + i) + 0.5 - ox) (nf (box.y + j) + 0.5 - oy)
      a := a.set! ((box.y + j) * W + box.x + i) (c * s.a)
  let sigma := st.shadowBlur / 2
  let r := if sigma <= 0 then 0 else (sigma * 0.94).round.toUInt64.toNat   -- three boxes of 2r+1 ≈ σ√12/√3
  let r := min r 128
  let mut b := a
  for _ in [0:3] do
    b := boxBlur W H r (boxBlur W H r b true) false
  return { d with ready := .solid st.shadowColor.px, cov := { box := ⟨0, 0, W, H⟩, cov := b } }

/-! ### Draws kept for the host's GPU (`Record.lean`, issue 1502) -/

/-- The canvas with its kept ops drawn into the bitmap (`materialize`, the CPU raster): the
pixels of the picture. Its log is then the bitmap alone (`.base`), which the host takes again in
full. -/
def Canvas.realize (c : Canvas) : Canvas :=
  if c.log.isEmpty then c else
  if c.log.size == 1 && (match c.log[0]! with | .base => true | _ => false) then c else
  let bm := c.bitmap
  let log := c.log
  let c := { c with bitmap := ByteArray.empty, log := #[] }
  { c with bitmap := materialize c.width c.height bm log, log := if c.gpu then #[.base] else #[],
           logSent := 0, dirty := true, damage := ⟨0, 0, c.width, c.height⟩ }

/-- The state with its clip paths made into the clip mask (`maskOf`), for a draw on the CPU. -/
def DrawState.withMask (W H : Nat) (st : DrawState) : DrawState :=
  if st.clips.isEmpty then st else { st with clip := maskOf W H st.clip st.clips, clips := #[], clipId := 0 }

/-- A draw by the CPU (`f`) on a canvas: on a GPU canvas, the kept ops are drawn first, `f` draws
with the clip paths as a mask, and the bitmap is the log again (the host takes it in full). -/
def Canvas.cpuDraw (c : Canvas) (f : Canvas → Canvas) : Canvas :=
  if !c.gpu then f c else
  let c := c.realize
  let cur := c.stack.cur
  let c := { c with stack := { c.stack with cur := cur.withMask c.width c.height } }
  let c := f c
  { c with stack := { c.stack with cur }, log := #[.base], logSent := 0, dirty := true }

/-- Keep a draw. An op that covers the canvas (`GOp.covers`) starts the log again; a log past
`maxLog` ops is drawn into the bitmap. -/
def Canvas.record (c : Canvas) (g : GOp) : Canvas :=
  let cov := g.covers c.width c.height
  let log := c.log
  let c := { c with log := #[] }
  let log := if cov then #[g] else log.push g
  let c := { c with log, logSent := if cov then 0 else c.logSent, dirty := true }
  if c.log.size > maxLog then c.realize else c

/-- A draw on a GPU canvas: kept when the host's GPU takes it (no shadow, no clip mask,
`GOp.gpuOk`), else drawn by the CPU (`cpu`, `Canvas.cpuDraw`). -/
def Canvas.gpuDraw (c : Canvas) (st : DrawState) (g : GOp) (cpu : Canvas → Canvas) : Canvas :=
  if !shadowOn st && st.clip.isNone && g.gpuOk then c.record g else c.cpuDraw cpu

/-- The canvas drawn by the CPU from now on (its pixels are read): the kept ops drawn, the clip
paths of every saved state made into masks. -/
def Canvas.toCpu (c : Canvas) : Canvas :=
  if !c.gpu then c else
  let c := c.realize
  let W := c.width
  let H := c.height
  { c with gpu := false, log := #[], logSent := 0, cpuOnly := true, dirty := true,
           damage := ⟨0, 0, W, H⟩,
           stack := { cur := c.stack.cur.withMask W H, saved := c.stack.saved.map (·.withMask W H) } }

/-- The key of the image of a pattern style ("" for a colour or gradient). -/
def styleKey : Style → String
  | .pattern id => s!"p{id}"
  | _ => ""

/-- Composite a draw (with its shadow first) into the canvas. `shape` gives the draw's
edges and rule, asked for only when there is a shadow. -/
def Canvas.paint (c : Canvas) (st : DrawState) (d : Draw) (shape : Unit → Array Edge × FillRule) : Canvas :=
  let W := c.width
  let H := c.height
  -- A shadow is drawn over the whole canvas (`shadowDraw`).
  let box := if shadowOn st then ⟨0, 0, W, H⟩ else d.visits W H
  c.onBitmapIn box fun bm =>
    let bm := if shadowOn st then
        let (es, rule) := shape ()
        composite W H bm (shadowDraw W H st d es rule)
      else bm
    composite W H bm d

/-- Paint polygons with edges `es` (device space) under `rule`: with source-over and no shadow,
`fillOver` (row by row, no coverage array; the bytes of `paint` with `coverage`, `#guard`s of
`Tests.lean`), else `paint` with the coverage. -/
def Canvas.paintEdges (c : Canvas) (st : DrawState) (ready : Ready) (es : Array Edge) (rule : FillRule) : Canvas :=
  if !shadowOn st && st.op == .sourceOver then
    let box := edgeBox c.width c.height es
    c.onBitmapIn box fun bm =>
      fillOver c.width c.height bm es rule ⟨ready, { box, cov := .empty }, Color.clamp01 st.alpha, .sourceOver, st.clip⟩
  else
    let cov := coverage c.width c.height es rule
    c.paint st ⟨ready, cov, Color.clamp01 st.alpha, st.op, st.clip⟩ fun _ => (es, rule)

/-- Draw the coverage of polygons (device space) with a style. -/
def Run.drawPolys (r : Run) (c : Canvas) (polys : Array Poly) (rule : FillRule) (style : Style) : Canvas :=
  let st := c.stack.cur
  let es := edgesOf polys
  let ready := style.ready r.gradient r.pattern st.ctm st.smoothing
  if c.gpu then
    c.gpuDraw st (.edges es rule (.ready ready (styleKey style)) (Color.clamp01 st.alpha) st.op st.clipId st.clips)
      fun c => c.paintEdges c.stack.cur ready es rule
  else c.paintEdges st ready es rule

/-- Fill a path in device space. -/
def Run.fillDevice (r : Run) (c : Canvas) (p : Path) (rule : FillRule) : Canvas :=
  r.drawPolys c (p.flatten 0.1) rule c.stack.cur.fill

/-- Stroke a path given in user space (HTML: the line width and dashes are in the
coordinate space of the current transform). -/
def Run.strokeUser (r : Run) (c : Canvas) (p : Path) (style : Style) : Canvas :=
  let st := c.stack.cur
  let k := max 1e-9 st.ctm.stretch
  let tol := 0.1 / k
  -- A segment's end is square to its chord: finer curves for wide lines keep caps true.
  let hw := st.line.width * k / 2
  let polys := mapPolys st.ctm (strokePolys st.line (p.flatten (tol / max 1 (hw * hw))) tol)
  r.drawPolys c polys .nonzero style

/-- The path a fill, stroke or clip names, in device space: the context's path, or a
`Path2D` through the current transform. -/
def Run.devicePath (r : Run) (c : Canvas) (id : Nat) : Path :=
  if id == 0 then c.path else ((r.store.paths.get? id).getD {}).map c.stack.cur.ctm

/-- The same path in user space (for strokes). `none` when the transform is singular. -/
def Run.userPath (r : Run) (c : Canvas) (id : Nat) : Option Path :=
  if id == 0 then c.stack.cur.ctm.inverse?.map fun inv => c.path.map inv
  else if c.stack.cur.ctm.inverse?.isNone then none else some ((r.store.paths.get? id).getD {})

def rectPath (x y w h : Float) : Path :=
  (((({} : Path).moveTo x y).lineTo (x + w) y).lineTo (x + w) (y + h)).lineTo x (y + h) |>.close

def finite (xs : List Float) : Bool := xs.all Float.isFinite

/-- `fillRect` and `clearRect` on the CPU: an axis-aligned transform gives exact coverage. -/
def Run.rectDrawCpu (r : Run) (c : Canvas) (x y w h : Float) (style : Style) (clear : Bool) : Canvas :=
  let st := c.stack.cur
  if !finite [x, y, w, h] || w == 0 || h == 0 then c else
  let m := st.ctm
  let cov := if m.b == 0 && m.c == 0 then
      let (x0, y0) := m.apply x y
      let (x1, y1) := m.apply (x + w) (y + h)
      rectCoverage c.width c.height (min x0 x1) (min y0 y1) (max x0 x1) (max y0 y1)
    else coverage c.width c.height (edgesOf ((rectPath x y w h).map m |>.flatten)) .nonzero
  if clear then
    -- HTML: clearRect clears to transparent black, ignoring alpha, operator and shadow.
    let full := cov.box == ⟨0, 0, c.width, c.height⟩ && st.clip.isNone && m.b == 0 && m.c == 0 &&
      cov.full
    if full then c.onBitmap clearBytes
    else
      let d : Draw := ⟨.solid ⟨1, 1, 1, 1⟩, cov, 1, .destinationOut, st.clip⟩
      c.onBitmapIn (d.visits c.width c.height) fun bm => composite c.width c.height bm d
  else
    c.paint st ⟨style.ready r.gradient r.pattern m st.smoothing, cov, Color.clamp01 st.alpha, st.op, st.clip⟩
      fun _ => (edgesOf ((rectPath x y w h).map m |>.flatten), .nonzero)

/-- `fillRect` and `clearRect`: on a GPU canvas kept as an op (`.rect` for an axis-aligned
transform, `.clear` for a `clearRect` of the whole canvas with no clip, else `.edges`), with the
inputs of `rectDrawCpu`; else `rectDrawCpu`. -/
def Run.rectDraw (r : Run) (c : Canvas) (x y w h : Float) (style : Style) (clear : Bool) : Canvas :=
  if !c.gpu then r.rectDrawCpu c x y w h style clear else
  let st := c.stack.cur
  if !finite [x, y, w, h] || w == 0 || h == 0 then c else
  let m := st.ctm
  let cpu := fun (c : Canvas) => r.rectDrawCpu c x y w h style clear
  let (paint, alpha, op) : GPaint × Float × Op := if clear then (.ready (.solid ⟨1, 1, 1, 1⟩) "", 1, .destinationOut)
    else (.ready (style.ready r.gradient r.pattern m st.smoothing) (styleKey style), Color.clamp01 st.alpha, st.op)
  if m.b == 0 && m.c == 0 then
    let (ax, ay) := m.apply x y
    let (bx, by_) := m.apply (x + w) (y + h)
    let (x0, y0, x1, y1) := (min ax bx, min ay by_, max ax bx, max ay by_)
    if clear && st.clips.isEmpty && st.clip.isNone && x0 <= 0 && y0 <= 0 && x1 >= nf c.width && y1 >= nf c.height then
      c.record .clear
    else c.gpuDraw st (.rect x0 y0 x1 y1 paint alpha op st.clipId st.clips) cpu
  else
    c.gpuDraw st (.edges (edgesOf ((rectPath x y w h).map m |>.flatten)) .nonzero paint alpha op st.clipId st.clips) cpu

/-! ### Paths -/

/-- Apply a path command to a path whose points are mapped by `m` as they are added
(the context's path is in device space, HTML: "transformed by the current transform
when added"). -/
def pathCmd (m : Matrix) (p : Path) : Cmd → Path
  | .moveTo x y => if finite [x, y] then let (x, y) := m.apply x y; p.moveTo x y else p
  | .lineTo x y => if finite [x, y] then let (x, y) := m.apply x y; p.lineTo x y else p
  | .quadTo cx cy x y =>
    if !finite [cx, cy, x, y] then p else
    let (cx, cy) := m.apply cx cy; let (x, y) := m.apply x y; p.quadTo cx cy x y
  | .bezierTo ax ay bx by_ x y =>
    if !finite [ax, ay, bx, by_, x, y] then p else
    let (ax, ay) := m.apply ax ay; let (bx, by_) := m.apply bx by_; let (x, y) := m.apply x y
    p.cubicTo ax ay bx by_ x y
  | .closePath => p.close
  | .rect x y w h =>
    if !finite [x, y, w, h] then p else
    let pt := fun (a b : Float) => m.apply a b
    let (x0, y0) := pt x y
    let (x1, y1) := pt (x + w) y
    let (x2, y2) := pt (x + w) (y + h)
    let (x3, y3) := pt x (y + h)
    ((((p.moveTo x0 y0).lineTo x1 y1).lineTo x2 y2).lineTo x3 y3).close
  | .arc x y r a0 a1 ccw => ellipseInto m p x y r r 0 a0 a1 ccw
  | .ellipse x y rx ry rot a0 a1 ccw => ellipseInto m p x y rx ry rot a0 a1 ccw
  | .arcTo x1 y1 x2 y2 r => arcToInto m p x1 y1 x2 y2 r
  | .roundRect x y w h radii => roundRectInto m p x y w h radii
  | _ => p
where
  /-- HTML §4.12.5.1.9 `ellipse()`: a line to the arc's start (or a move when the path
  is empty), then the arc. -/
  ellipseInto (m : Matrix) (p : Path) (x y rx ry rot a0 a1 : Float) (ccw : Bool) : Path :=
    if !finite [x, y, rx, ry, rot, a0, a1] || rx < 0 || ry < 0 then p else
    let frame := m.mul ((Matrix.translate x y).mul ((Matrix.rotate rot).mul (Matrix.scale rx ry)))
    let (sx, sy) := frame.apply (Float.cos a0) (Float.sin a0)
    let p := if p.subpath then p.lineTo sx sy else p.moveTo sx sy
    let sweep := ellipseSweep a0 a1 ccw
    if sweep == 0 then p else
    (arcSegs frame a0 sweep).foldl (fun q s => match s with
      | .cubic ax ay bx by_ x y => q.cubicTo ax ay bx by_ x y
      | _ => q) p
  /-- HTML `arcTo()`, with the last point taken back to user space. -/
  arcToInto (m : Matrix) (p : Path) (x1 y1 x2 y2 r : Float) : Path :=
    if !finite [x1, y1, x2, y2, r] || r < 0 then p else
    let (dx1, dy1) := m.apply x1 y1
    if !p.subpath then p.moveTo dx1 dy1 else
    match m.inverse? with
    | none => p.lineTo dx1 dy1
    | some inv =>
      let (x0, y0) := inv.apply p.lastX p.lastY
      let collinear := ((x1 - x0) * (y2 - y1) - (y1 - y0) * (x2 - x1)).abs < 1e-12
      if (x0 == x1 && y0 == y1) || (x1 == x2 && y1 == y2) || r == 0 || collinear then p.lineTo dx1 dy1 else
      -- The circle of radius r tangent to both lines.
      let v1x := x0 - x1
      let v1y := y0 - y1
      let v2x := x2 - x1
      let v2y := y2 - y1
      let l1 := Float.sqrt (v1x * v1x + v1y * v1y)
      let l2 := Float.sqrt (v2x * v2x + v2y * v2y)
      let (u1x, u1y, u2x, u2y) := (v1x / l1, v1y / l1, v2x / l2, v2y / l2)
      let cosT := u1x * u2x + u1y * u2y
      let theta := Float.acos (max (-1) (min 1 cosT))
      let t := r / Float.tan (theta / 2)
      let (t1x, t1y) := (x1 + u1x * t, y1 + u1y * t)
      let (t2x, t2y) := (x1 + u2x * t, y1 + u2y * t)
      let bx := u1x + u2x
      let by_ := u1y + u2y
      let bl := Float.sqrt (bx * bx + by_ * by_)
      let d := r / Float.sin (theta / 2)
      let (cx, cy) := (x1 + bx / bl * d, y1 + by_ / bl * d)
      let a0 := Float.atan2 (t1y - cy) (t1x - cx)
      let a1 := Float.atan2 (t2y - cy) (t2x - cx)
      let (tx, ty) := m.apply t1x t1y
      let p := p.lineTo tx ty
      -- The arc between the two tangent points on the corner's side is less than half a turn.
      let sweep := let s := a1 - a0
        if s > pi then s - tau else if s < -pi then s + tau else s
      let frame := m.mul ((Matrix.translate cx cy).mul (Matrix.scale r r))
      (arcSegs frame a0 sweep).foldl (fun q s => match s with
        | .cubic ax ay bx by_ x y => q.cubicTo ax ay bx by_ x y
        | _ => q) p
  /-- HTML `roundRect()`: the radii already normalised to four corners (top-left,
  top-right, bottom-right, bottom-left), scaled down when they overlap. -/
  roundRectInto (m : Matrix) (p : Path) (x y w h : Float) (radii : Array (Float × Float)) : Path :=
    if !finite [x, y, w, h] || radii.size != 4 then p else
    -- A negative width or height draws the rectangle mirrored, so its direction turns
    -- (HTML: "flip"): the frame below mirrors it, and the corners swap with it.
    let m := m.mul ((Matrix.translate x y).mul (Matrix.scale (if w < 0 then -1 else 1) (if h < 0 then -1 else 1)))
    let (x, y, w, h) := (0.0, 0.0, w.abs, h.abs)
    let r := radii
    let (tl, tr, br, bl) := (r[0]!, r[1]!, r[2]!, r[3]!)
    let top := tl.1 + tr.1
    let right := tr.2 + br.2
    let bottom := br.1 + bl.1
    let left := tl.2 + bl.2
    let f := [if top > 0 then w / top else 1, if bottom > 0 then w / bottom else 1,
      if left > 0 then h / left else 1, if right > 0 then h / right else 1].foldl min 1
    let sc := fun (q : Float × Float) => (q.1 * f, q.2 * f)
    let (tl, tr, br, bl) := (sc tl, sc tr, sc br, sc bl)
    let corner := fun (q : Path) (cx cy rx ry a0 : Float) =>
      -- A corner of radius 0 is the corner point itself.
      if rx <= 0 || ry <= 0 then let (px, py) := m.apply cx cy; q.lineTo px py
      else
        let frame := m.mul ((Matrix.translate cx cy).mul (Matrix.scale rx ry))
        let (sx, sy) := frame.apply (Float.cos a0) (Float.sin a0)
        let q := q.lineTo sx sy
        (arcSegs frame a0 (pi / 2)).foldl (fun q s => match s with
          | .cubic ax ay bx by_ px py => q.cubicTo ax ay bx by_ px py
          | _ => q) q
    let (sx, sy) := m.apply (x + tl.1) y
    let q := p.moveTo sx sy
    let q := corner q (x + w - tr.1) (y + tr.2) tr.1 tr.2 (-pi / 2)
    let q := corner q (x + w - br.1) (y + h - br.2) br.1 br.2 0
    let q := corner q (x + bl.1) (y + h - bl.2) bl.1 bl.2 (pi / 2)
    let q := corner q (x + tl.1) (y + tl.2) tl.1 tl.2 pi
    let q := q.close
    let (mx, my) := m.apply x y
    q.moveTo mx my

/-! ### State -/

def capOf? : String → Option Cap
  | "butt" => some .butt | "round" => some .round | "square" => some .square | _ => none
def joinOf? : String → Option Join
  | "miter" => some .miter | "round" => some .round | "bevel" => some .bevel | _ => none
def alignOf? : String → Option Align
  | "start" => some .start | "end" => some .end_ | "left" => some .left | "right" => some .right
  | "center" => some .center | _ => none
def baselineOf? : String → Option Baseline
  | "top" => some .top | "hanging" => some .hanging | "middle" => some .middle
  | "alphabetic" => some .alphabetic | "ideographic" => some .ideographic | "bottom" => some .bottom | _ => none
def directionOf? : String → Option Direction
  | "ltr" => some .ltr | "rtl" => some .rtl | "inherit" => some .inherit | _ => none

/-- A setter of the drawing state, or `none` when the command is not one. Invalid values
leave the state as it is (HTML: "on setting, … ignore"). -/
def setterOf (r : Run) : Cmd → Option (DrawState → DrawState)
  | .setTransform m => some fun s => if m.finite then { s with ctm := m } else s
  | .transform m => some fun s => if m.finite then { s with ctm := s.ctm.mul m } else s
  | .resetTransform => some fun s => { s with ctm := {} }
  | .translate x y => some fun s => if finite [x, y] then { s with ctm := s.ctm.mul (Matrix.translate x y) } else s
  | .scale x y => some fun s => if finite [x, y] then { s with ctm := s.ctm.mul (Matrix.scale x y) } else s
  | .rotate t => some fun s => if t.isFinite then { s with ctm := s.ctm.mul (Matrix.rotate t) } else s
  | .alpha v => some fun s => if v.isFinite && v >= 0 && v <= 1 then { s with alpha := v } else s
  | .composite n => some fun s => match Op.ofName? n with | some o => { s with op := o } | none => s
  | .fillColor t => some fun s => match Color.parse? t with | some c => { s with fill := .color c } | none => s
  | .strokeColor t => some fun s => match Color.parse? t with | some c => { s with stroke := .color c } | none => s
  | .fillObj k id => some fun s => if k == 1 && r.store.gradients.contains id then { s with fill := .gradient id }
      else if k == 2 && r.store.patterns.contains id then { s with fill := .pattern id } else s
  | .strokeObj k id => some fun s => if k == 1 && r.store.gradients.contains id then { s with stroke := .gradient id }
      else if k == 2 && r.store.patterns.contains id then { s with stroke := .pattern id } else s
  | .lineWidth v => some fun s => if v.isFinite && v > 0 then { s with line := { s.line with width := v } } else s
  | .lineCap t => some fun s => match capOf? t with | some c => { s with line := { s.line with cap := c } } | none => s
  | .lineJoin t => some fun s => match joinOf? t with | some j => { s with line := { s.line with join := j } } | none => s
  | .miterLimit v => some fun s => if v.isFinite && v > 0 then { s with line := { s.line with miterLimit := v } } else s
  | .lineDash v => some fun s =>
      if v.any (fun x => !x.isFinite || x < 0) then s
      else { s with line := { s.line with dash := if v.size % 2 == 1 then v ++ v else v } }
  | .dashOffset v => some fun s => if v.isFinite then { s with line := { s.line with dashOffset := v } } else s
  | .shadowColor t => some fun s => match Color.parse? t with | some c => { s with shadowColor := c } | none => s
  | .shadowBlur v => some fun s => if v.isFinite && v >= 0 then { s with shadowBlur := v } else s
  | .shadowX v => some fun s => if v.isFinite then { s with shadowX := v } else s
  | .shadowY v => some fun s => if v.isFinite then { s with shadowY := v } else s
  | .font t => some fun s => match Text.parseFont? t with | some f => { s with font := f } | none => s
  | .textAlign t => some fun s => match alignOf? t with | some a => { s with align := a } | none => s
  | .textBaseline t => some fun s => match baselineOf? t with | some b => { s with baseline := b } | none => s
  | .direction t => some fun s => match directionOf? t with | some d => { s with direction := d } | none => s
  | .smoothing b => some fun s => { s with smoothing := b }
  | .smoothingQuality t => some fun s => if ["low", "medium", "high"].contains t then { s with smoothingQuality := t } else s
  | .filter t => some fun s => { s with filter := t }
  | .letterSpacing t => some fun s => match Text.sizePx? (Color.asciiLower (Color.trim t)) with
      | some v => { s with letterSpacing := v } | none => s
  | .wordSpacing t => some fun s => match Text.sizePx? (Color.asciiLower (Color.trim t)) with
      | some v => { s with wordSpacing := v } | none => s
  | .fontKerning t => some fun s => if ["auto", "normal", "none"].contains t then { s with fontKerning := t } else s
  | .fontStretch t => some fun s => if ["ultra-condensed", "extra-condensed", "condensed", "semi-condensed", "normal",
      "semi-expanded", "expanded", "extra-expanded", "ultra-expanded"].contains t then { s with fontStretch := t } else s
  | .fontVariantCaps t => some fun s => if ["normal", "small-caps", "all-small-caps", "petite-caps", "all-petite-caps",
      "unicase", "titling-caps"].contains t then { s with fontVariantCaps := t } else s
  | .textRendering t => some fun s => if ["auto", "optimizeSpeed", "optimizeLegibility", "geometricPrecision"].contains t
      then { s with textRendering := t } else s
  | .lang t => some fun s => { s with lang := t }
  | _ => none

/-- The faces of page scripts (`Store.faces`) for a canvas `font` family list, in the order of
the list (CSS Font Loading 3 §2.4: a FontFace in `document.fonts` is a font source of its family). -/
def scriptFaces {α : Type} (faces : Array (String × α)) (family : String) : Array α :=
  if faces.isEmpty then #[] else
  ((family.splitOn ",").map Text.familyKey).foldl (fun out n => out ++ (faces.filter (·.1 == n)).map (·.2)) #[]

-- a family list takes the script faces of its families, in its order; no face of another family
#guard scriptFaces #[("canvastest", 1), ("x", 2)] "\"CanvasTest\", serif" == #[1]
#guard scriptFaces #[("a", 1), ("b", 2)] "b, a" == #[2, 1]
#guard scriptFaces (#[] : Array (String × Nat)) "a" == #[]

/-- The text of `s` shaped with the state's font, kept for later frames. -/
def Run.shape (r : Run) (font : Font) (s : String) : Run × Option Text.Shaped :=
  let key := font.text ++ "\x00" ++ s
  match r.store.shaped.get? key with
  | some w => (r, some w)
  | none =>
    match Text.shape r.env.fonts font s (scriptFaces r.store.faces font.family ++ r.env.familyFaces font.family) with
    | some w =>
      let cache := if r.store.shaped.size ≥ 1024 then {} else r.store.shaped
      ({ r with store := { r.store with shaped := cache.insert key w } }, some w)
    | none => (r, none)

/-- The outline of text at `(x, y)` in user space, as HTML §4.12.5.1.13 places it. -/
def Run.textPath (r : Run) (st : DrawState) (s : String) (x y maxW : Float) : Run × Option Path :=
  -- HTML: a maxWidth that was given and is NaN or not above zero draws nothing; none given is +∞.
  if !finite [x, y] || maxW.isNaN || maxW <= 0 then (r, none) else
  let (r, sh) := r.shape st.font s
  match sh with
  | none => (r, none)
  | some sh =>
    let width := sh.word.advance * sh.scale
    let sx := if maxW.isFinite && width > maxW && width > 0 then maxW / width else 1
    let x0 := x + Text.alignShift st.align st.direction (width * sx)
    let y0 := y + Text.baselineShift st.baseline sh - sh.word.ascent * sh.scale
    (r, some (Text.outlinePath sh x0 y0 sx))

/-- The colour glyphs of text at `(x, y)`, placed as `textPath` places outlines. -/
def Run.textColour (r : Run) (st : DrawState) (s : String) (x y maxW : Float) :
    Run × Array (Bitmap × Float × Float × Float × Float) :=
  if !finite [x, y] || maxW.isNaN || maxW <= 0 then (r, #[]) else
  let (r, sh) := r.shape st.font s
  match sh with
  | none => (r, #[])
  | some sh =>
    let width := sh.word.advance * sh.scale
    let sx := if maxW.isFinite && width > maxW && width > 0 then maxW / width else 1
    let x0 := x + Text.alignShift st.align st.direction (width * sx)
    let y0 := y + Text.baselineShift st.baseline sh - sh.word.ascent * sh.scale
    (r, Text.colourImages sh x0 y0 sx)

/-! ### Images -/

/-- The bitmap of an image source: 1 a canvas, 2 an `ImageBitmap`, 3 an image by key. -/
def Run.source (r : Run) (kind src : Nat) (key : String) : Option Bitmap :=
  match kind with
  | 1 => match r.cur with
    | some (id, c) => if id == src then some ⟨c.width, c.height, c.realize.bitmap⟩
      else (r.store.canvases.get? src).map fun c => ⟨c.width, c.height, c.realize.bitmap⟩
    | none => (r.store.canvases.get? src).map fun c => ⟨c.width, c.height, c.realize.bitmap⟩
  | 2 => r.store.bitmaps.get? src
  | 3 => (r.store.images.get? key).orElse fun _ => r.env.image key
  | _ => none

/-- `source`, keeping a decoded image for later draws (at most 64 images). -/
def Run.sourceKept (r : Run) (kind src : Nat) (key : String) : Run × Option Bitmap :=
  let b := r.source kind src key
  if kind != 3 || r.store.images.contains key then (r, b) else
  match b with
  | some img =>
    let images := if r.store.images.size ≥ 64 then {} else r.store.images
    ({ r with store := { r.store with images := images.insert key img } }, b)
  | none => (r, none)


/-- HTML §4.12.5.1.14 `drawImage`: the source rectangle (default the whole image) clipped
to the image, the destination rectangle (default the source size) scaled with it. -/
def Run.drawImage (r : Run) (c : Canvas) (img : Bitmap) (sx sy sw sh dx dy dw dh : Float) (key : String := "") : Canvas :=
  let iw := nf img.width
  let ih := nf img.height
  let (sx, sy, sw, sh) := if sw.isNaN then (0, 0, iw, ih) else (sx, sy, sw, sh)
  let (dw, dh) := if dw.isNaN then (sw, sh) else (dw, dh)
  if !finite [sx, sy, sw, sh, dx, dy, dw, dh] || sw == 0 || sh == 0 || dw == 0 || dh == 0 || img.width == 0 || img.height == 0 then c else
  -- Negative widths and heights name the same rectangle the other way round.
  let (sx, sw) := if sw < 0 then (sx + sw, -sw) else (sx, sw)
  let (sy, sh) := if sh < 0 then (sy + sh, -sh) else (sy, sh)
  let (dx, dw) := if dw < 0 then (dx + dw, -dw) else (dx, dw)
  let (dy, dh) := if dh < 0 then (dy + dh, -dh) else (dy, dh)
  -- Clip the source rectangle to the image; the destination follows.
  let kx := dw / sw
  let ky := dh / sh
  let cx0 := max 0 sx
  let cy0 := max 0 sy
  let cx1 := min iw (sx + sw)
  let cy1 := min ih (sy + sh)
  if cx1 <= cx0 || cy1 <= cy0 then c else
  let dx := dx + (cx0 - sx) * kx
  let dy := dy + (cy0 - sy) * ky
  let dw := (cx1 - cx0) * kx
  let dh := (cy1 - cy0) * ky
  let px0 := cx0.floor.toUInt64.toNat
  let py0 := cy0.floor.toUInt64.toNat
  let px1 := min img.width cx1.ceil.toUInt64.toNat
  let py1 := min img.height cy1.ceil.toUInt64.toNat
  let ox := cx0 - nf px0
  let oy := cy0 - nf py0
  let toUser : Matrix := { a := kx, d := ky, e := dx - ox * kx, f := dy - oy * ky }
  let st := c.stack.cur
  let polys := ((rectPath dx dy dw dh).map st.ctm).flatten
  let es := edgesOf polys
  -- the same pattern as `GPaint.toReady` of the kept op
  let paint : GPaint := .image key img px0 py0 (px1 - px0) (py1 - py0) toUser st.ctm st.smoothing
  if c.gpu then
    c.gpuDraw st (.edges es .nonzero paint (Color.clamp01 st.alpha) st.op st.clipId st.clips)
      fun c => c.paintEdges c.stack.cur paint.toReady es .nonzero
  else c.paintEdges st paint.toReady es .nonzero

/-- HTML `putImageData`: the dirty rectangle of the image data, clipped to the data and
the canvas, written as it is (no transform, alpha, operator or clip). -/
def Canvas.putImageData (c : Canvas) (data : ByteArray) (w h : Nat) (dx dy : Int) (rx ry rw rh : Int) : Canvas :=
  if data.size != w * h * 4 then c else
  let (rx, rw) := if rw < 0 then (rx + rw, -rw) else (rx, rw)
  let (ry, rh) := if rh < 0 then (ry + rh, -rh) else (ry, rh)
  -- The dirty rectangle inside the data, then inside the canvas.
  let x0 := max (max 0 rx) (-dx)
  let y0 := max (max 0 ry) (-dy)
  let x1 := min (min (Int.ofNat w) (rx + rw)) (Int.ofNat c.width - dx)
  let y1 := min (min (Int.ofNat h) (ry + rh)) (Int.ofNat c.height - dy)
  if x1 <= x0 || y1 <= y0 then c else
  let W := c.width
  let box : Box := ⟨(x0 + dx).toNat, (y0 + dy).toNat, (x1 - x0).toNat, (y1 - y0).toNat⟩
  c.onBitmapIn box fun bm => Id.run do
    let mut bm := bm
    for j in [0:(y1 - y0).toNat] do
      let sy := (y0 + j).toNat
      let ty := (y0 + j + dy).toNat
      for i in [0:(x1 - x0).toNat] do
        let s := (sy * w + (x0 + i).toNat) * 4
        let t := (ty * W + (x0 + i + dx).toNat) * 4
        let a := data[s+3]!.toNat
        let k := fun (v : UInt8) => ((v.toNat * a + 127) / 255).toUInt8
        bm := bm.set! t (k data[s]!)
        bm := bm.set! (t+1) (k data[s+1]!)
        bm := bm.set! (t+2) (k data[s+2]!)
        bm := bm.set! (t+3) a.toUInt8
    return bm

/-! ### Running a batch -/

def Run.withCur (r : Run) (f : Canvas → Run → Canvas × Run) : Run :=
  match r.cur with
  | none => r
  | some (id, c) =>
    let r' := { r with cur := none }
    let (c, r') := f c r'
    { r' with cur := some (id, c) }

/-- Path commands on the target path. -/
def Run.onPath (r : Run) (cmd : Cmd) : Run :=
  if r.target == 0 then
    -- The path is taken out of the canvas first, so its segments are pushed in place.
    r.withCur fun c r =>
      let p := c.path
      let c := { c with path := {} }
      ({ c with path := pathCmd c.stack.cur.ctm p cmd }, r)
  else
    let p := (r.store.paths.get? r.target).getD {}
    let paths := r.store.paths.erase r.target
    { r with store := { r.store with paths := paths.insert r.target (pathCmd {} p cmd) } }

/-- A path from SVG path data (SVG 2 §9.3, parsed by the engine's SVG parser). -/
def pathOfContours (cs : List Rendering.Contour) : Path := Id.run do
  let mut p : Path := {}
  for c in cs do
    match c with
    | .empty _ => pure ()
    | .path st segs closed =>
      p := p.moveTo st.x st.y
      for s in segs do
        match s with
        | .line q => p := p.lineTo q.x q.y
        | .quadratic a q => p := p.quadTo a.x a.y q.x q.y
        | .cubic a b q => p := p.cubicTo a.x a.y b.x b.y q.x q.y
        | .arc rx ry rot large sweep q =>
          -- SVG 2 Appendix B.2.4: endpoint to centre parameterisation.
          let x1 := p.lastX
          let y1 := p.lastY
          if rx == 0 || ry == 0 then p := p.lineTo q.x q.y else
          let phi := rot * pi / 180
          let (cp, sp) := (Float.cos phi, Float.sin phi)
          let dx := (x1 - q.x) / 2
          let dy := (y1 - q.y) / 2
          let x1p := cp * dx + sp * dy
          let y1p := -sp * dx + cp * dy
          let rx := rx.abs
          let ry := ry.abs
          let lam := x1p * x1p / (rx * rx) + y1p * y1p / (ry * ry)
          let (rx, ry) := if lam > 1 then (rx * Float.sqrt lam, ry * Float.sqrt lam) else (rx, ry)
          let num := max 0 (rx * rx * ry * ry - rx * rx * y1p * y1p - ry * ry * x1p * x1p)
          let den := rx * rx * y1p * y1p + ry * ry * x1p * x1p
          let co := (if large == sweep then -1 else 1) * (if den == 0 then 0 else Float.sqrt (num / den))
          let cxp := co * rx * y1p / ry
          let cyp := -co * ry * x1p / rx
          let cx := cp * cxp - sp * cyp + (x1 + q.x) / 2
          let cy := sp * cxp + cp * cyp + (y1 + q.y) / 2
          let ang := fun (ux uy vx vy : Float) => Float.atan2 (ux * vy - uy * vx) (ux * vx + uy * vy)
          let t1 := ang 1 0 ((x1p - cxp) / rx) ((y1p - cyp) / ry)
          let dt := ang ((x1p - cxp) / rx) ((y1p - cyp) / ry) ((-x1p - cxp) / rx) ((-y1p - cyp) / ry)
          let dt := if !sweep && dt > 0 then dt - tau else if sweep && dt < 0 then dt + tau else dt
          let frame := (Matrix.translate cx cy).mul ((Matrix.rotate phi).mul (Matrix.scale rx ry))
          for sg in arcSegs frame t1 dt do
            match sg with
            | .cubic ax ay bx by_ x y => p := p.cubicTo ax ay bx by_ x y
            | _ => pure ()
      if closed then p := p.close
  return p

/-- Keep at most `maxObjects` entries: past it, the smallest ids (the oldest) go. -/
def bound {α} (m : Std.HashMap Nat α) : Std.HashMap Nat α :=
  if m.size < maxObjects then m else
  let keys := sortBy (fun k => nf k) (m.toArray.map (·.1))
  (keys.extract 0 (maxObjects / 4)).foldl (fun m k => m.erase k) m

/-- Apply one command. -/
def Run.step (r : Run) (cmd : Cmd) : Run :=
  match cmd with
  | .select id => { r.take id with target := 0 }
  | .init id w h el =>
    let r := r.put
    let c := Canvas.make w h el
    -- a new canvas is transparent black: the host's texture starts cleared
    let c := if r.store.gpu && el && c.width > 0 then { c with gpu := true, log := #[.clear] } else c
    { r with store := { r.store with canvases := r.store.canvases.insert id c } } |>.take id
  | .save => r.withCur fun c r => ({ c with stack := c.stack.save }, r)
  | .restore => r.withCur fun c r => ({ c with stack := c.stack.restore }, r)
  | .reset => r.withCur fun c r =>
      if c.gpu then ({ c with stack := {}, path := {} }.record .clear, r)
      else ({ c with stack := {}, path := {} }.onBitmap clearBytes, r)
  | .pathTarget id => { r with target := id }
  | .beginPath => if r.target == 0 then r.withCur (fun c r => ({ c with path := {} }, r))
      else { r with store := { r.store with paths := r.store.paths.insert r.target {} } }
  | .moveTo .. | .lineTo .. | .quadTo .. | .bezierTo .. | .arc .. | .arcTo .. | .ellipse .. | .rect ..
  | .roundRect .. | .closePath => r.onPath cmd
  | .pathNew id from_ =>
    let p := if from_ == 0 then {} else (r.store.paths.get? from_).getD {}
    { r with store := { r.store with paths := bound (r.store.paths.insert id p) } }
  | .pathSvg id d =>
    let p := match r.env.svgPath d with | some cs => pathOfContours cs | none => {}
    { r with store := { r.store with paths := bound (r.store.paths.insert id p) } }
  | .addPath id src m =>
    if !m.finite then r else
    let q := ((r.store.paths.get? src).getD {}).map m
    let p := (r.store.paths.get? id).getD {}
    { r with store := { r.store with paths := r.store.paths.insert id (p.append q) } }
  | .fill path rule => r.withCur fun c r => (r.fillDevice c (r.devicePath c path) rule, r)
  | .stroke path => r.withCur fun c r =>
      match r.userPath c path with
      | some p => (r.strokeUser c p c.stack.cur.stroke, r)
      | none => (c, r)
  | .clip path rule => r.withCur fun c r =>
      let es := edgesOf ((r.devicePath c path).flatten 0.1)
      -- a GPU canvas keeps its clip paths (made into a mask only for a draw on the CPU)
      if c.gpu then
        ({ c with stack := c.stack.set (fun s => { s with clips := s.clips.push (es, rule), clipId := c.nextClip }),
                  nextClip := c.nextClip + 1 }, r) else
      let mask := clipMaskEdges c.width c.height (c.width * c.height) es rule c.stack.cur.clip
      ({ c with stack := c.stack.set fun s => { s with clip := some mask } }, r)
  | .fillRect x y w h => r.withCur fun c r => (r.rectDraw c x y w h c.stack.cur.fill false, r)
  | .clearRect x y w h => r.withCur fun c r => (r.rectDraw c x y w h c.stack.cur.fill true, r)
  | .strokeRect x y w h => r.withCur fun c r =>
      if !finite [x, y, w, h] then (c, r) else
      -- HTML: with one side zero the path is the closed line (so joins, not caps, at its ends).
      let p := if w == 0 && h == 0 then {} else rectPath x y w h
      if c.stack.cur.ctm.inverse?.isNone then (c, r) else (r.strokeUser c p c.stack.cur.stroke, r)
  | .fillText s x y maxW => r.withCur fun c r =>
      let (r, p) := r.textPath c.stack.cur s x y maxW
      let c := match p with
        | some p => r.fillDevice c (p.map c.stack.cur.ctm) .nonzero
        | none => c
      -- Colour glyphs (emoji) have no outline: their images, as drawImage draws them.
      let (r, images) := r.textColour c.stack.cur s x y maxW
      (images.foldl (fun c (b, dx, dy, dw, dh) => r.drawImage c b 0 0 (nf b.width) (nf b.height) dx dy dw dh "") c, r)
  | .strokeText s x y maxW => r.withCur fun c r =>
      let (r, p) := r.textPath c.stack.cur s x y maxW
      match p with
      | some p => (r.strokeUser c p c.stack.cur.stroke, r)
      | none => (c, r)
  | .drawImage kind src key sx sy sw sh dx dy dw dh =>
    match r.sourceKept kind src key with
    | (r, none) => r
    | (r, some img) => r.withCur fun c r => (r.drawImage c img sx sy sw sh dx dy dw dh (if kind == 3 then "u" ++ key else ""), r)
  | .putImageData data w h dx dy rx ry rw rh => r.withCur fun c r => (c.cpuDraw (·.putImageData data w h dx dy rx ry rw rh), r)
  | .gradientNew id kind =>
    { r with store := { r.store with gradients := bound (r.store.gradients.insert id { kind }) } }
  | .patternTransform id m =>
    match r.store.patterns.get? id with
    | some p => if m.finite then { r with store := { r.store with patterns := r.store.patterns.insert id { p with transform := m } } } else r
    | none => r
  | .bitmapNew id kind src key data sx sy sw sh =>
    let b := if kind == 4 then
        let w := sw.toUInt64.toNat
        let h := sh.toUInt64.toNat
        if data.size == w * h * 4 then some (Bitmap.ofStraight w h data) else none
      else if kind == 5 then r.env.decode data
      else r.source kind src key
    let b := b.map fun b =>
      if sw.isNaN || kind == 4 then b else
      let x0 := clampNat sx b.width
      let y0 := clampNat sy b.height
      let x1 := clampNat (sx + sw) b.width
      let y1 := clampNat (sy + sh) b.height
      b.crop x0 y0 (x1 - x0) (y1 - y0)
    match b with
    | some b => { r with store := { r.store with bitmaps := bound (r.store.bitmaps.insert id b) } }
    | none => r
  | .bitmapResize id rw rh flip =>
    match r.store.bitmaps.get? id with
    | some b =>
      -- an output larger than a canvas may be (`maxSide`, `maxArea`) is not made: the bitmap
      -- goes, and the script's promise rejects with an InvalidStateError (HTML §8.10: the
      -- bitmap data cannot be allocated)
      let (w, h) := resizeSize b.width b.height (resizeMember rw) (resizeMember rh)
      if w == 0 || h == 0 || w > maxSide || h > maxSide || w * h > maxArea then
        { r with store := { r.store with bitmaps := r.store.bitmaps.erase id } }
      else { r with store := { r.store with bitmaps := r.store.bitmaps.insert id (b.resized rw rh flip) } }
    | none => r
  | .faceAdd family data =>
    -- the shaped text cache goes: a family may now draw with the new face
    let key := Text.familyKey family
    match SfntProfile.Font.read data family "" with
    | .ok f => { r with store := { r.store with faces := ((r.store.faces.filter (·.1 != key)).push (key, f)), shaped := {} } }
    | .error e => { r with errors := r.errors.push ("FontFace " ++ family ++ ": " ++ e) }
  | .release kind id =>
    match kind with
    | 1 => { r with store := { r.store with gradients := r.store.gradients.erase id } }
    | 2 => { r with store := { r.store with patterns := r.store.patterns.erase id } }
    | 3 => { r with store := { r.store with paths := r.store.paths.erase id } }
    | 4 => { r with store := { r.store with bitmaps := r.store.bitmaps.erase id } }
    | 5 => { r.put with store := { r.store with canvases := r.store.canvases.erase id } }
    | _ => r
  | _ =>
    match setterOf r cmd with
    | some f => r.withCur fun c r => ({ c with stack := c.stack.set f }, r)
    | none => r

/-! ### Origin-clean flags (HTML §4.12.5.6) -/

/-- An image source is not origin-clean (HTML §4.12.5.1.14, "is not origin-clean"): 1 a canvas
or `OffscreenCanvas`, 2 an `ImageBitmap`, each by its own flag; 3 an image by key, when its
URL is not one the page may read (`Env.imageClean`). Bytes the page gave (4, 5) are clean. -/
def Taint.unclean (t : Taint) (env : Env) (kind src : Nat) (key : String) : Bool :=
  match kind with
  | 1 => t.canvases.contains src
  | 2 => t.bitmaps.contains src
  | 3 => !env.imageClean key || env.imageOpaque key
  | _ => false

/-- Ids of a set kept to those of live objects, once it holds `maxObjects` (an object that
is gone has no pixels to protect: a new one of its id gets its own flag when it is made). -/
def keepLive {α} (ids : Std.HashSet Nat) (live : Std.HashMap Nat α) : Std.HashSet Nat :=
  if ids.size < maxObjects then ids else ids.filter live.contains

/-- The canvas whose bitmap a command clears with its origin-clean flag (HTML §4.12.5.6): new
bitmap dimensions (`init`: the width or height set, "the bitmap is cleared and its origin-clean
flag is reset"), `reset()` of the current canvas, and its release (it is gone). -/
def Taint.cleared (cur : Option (Nat × Canvas)) : Cmd → Option Nat
  | .init id .. => some id
  | .reset => cur.map (·.1)
  | .release k id => if k == 5 then some id else none
  | _ => none

/-- The current canvas's style for fills (`fill`) or strokes is a pattern that is not origin-clean. -/
def Taint.patternIn (t : Taint) (cur : Option (Nat × Canvas)) (fill : Bool) : Bool :=
  match cur with
  | some (_, c) =>
    match (if fill then c.stack.cur.fill else c.stack.cur.stroke) with
    | .pattern p => t.patterns.contains p
    | _ => false
  | none => false

/-- A command marks the canvas it draws on (HTML §4.12.5.1): `drawImage` of a source that is
not origin-clean; `fillStyle` or `strokeStyle` set to a pattern that is not; a fill or stroke
with one (whatever id the style named when it was set). -/
def Taint.marks (t : Taint) (env : Env) (cur : Option (Nat × Canvas)) : Cmd → Bool
  | .drawImage kind src key .. => t.unclean env kind src key
  | .fillObj k id | .strokeObj k id => k == 2 && t.patterns.contains id
  | .fill .. | .fillRect .. | .fillText .. => t.patternIn cur true
  | .stroke .. | .strokeRect .. | .strokeText .. => t.patternIn cur false
  | _ => false

/-- The flags of image bitmaps and patterns after a command: an `ImageBitmap` made from a
source that is not origin-clean is not; a released one is gone. (Patterns are marked when made,
by the query `createPattern`, `Store.answer`.) -/
def Taint.objects (t : Taint) (env : Env) (bitmaps : Std.HashMap Nat Bitmap) : Cmd → Std.HashSet Nat × Std.HashSet Nat
  | .bitmapNew id kind src key .. =>
    if t.unclean env kind src key then ((keepLive t.bitmaps bitmaps).insert id, t.patterns) else (t.bitmaps, t.patterns)
  | .release k id =>
    if k == 2 then (t.bitmaps, t.patterns.erase id) else if k == 4 then (t.bitmaps.erase id, t.patterns) else (t.bitmaps, t.patterns)
  | _ => (t.bitmaps, t.patterns)

/-- `cs` without the canvas `o` names. -/
def clearIn (cs : Std.HashSet Nat) : Option Nat → Std.HashSet Nat
  | some i => cs.erase i
  | none => cs

/-- `cs` with the current canvas, when `b`. -/
def markIn (cs : Std.HashSet Nat) (cur : Option (Nat × Canvas)) (b : Bool) : Std.HashSet Nat :=
  if b then (match cur with | some (j, _) => cs.insert j | none => cs) else cs

/-- The flags after one command, which draws on the current canvas `cur`. -/
def Taint.step (t : Taint) (env : Env) (cur : Option (Nat × Canvas)) (bitmaps : Std.HashMap Nat Bitmap) (cmd : Cmd) : Taint :=
  let (b, p) := t.objects env bitmaps cmd
  { canvases := markIn (clearIn t.canvases (Taint.cleared cur cmd)) cur (t.marks env cur cmd), bitmaps := b, patterns := p }

/-- One command with its flags: the flags are taken from the run before the command (whose
current canvas is the one it draws on), and the command applied. -/
def Run.stepT (r : Run) (cmd : Cmd) : Run :=
  let t := r.taint.step r.env r.cur r.store.bitmaps cmd
  { r.step cmd with taint := t }

/-- Run a display list on the page's canvases. -/
def Store.run (s : Store) (env : Env) (cmds : Array Cmd) : Store :=
  let r := (cmds.foldl Run.stepT { store := s, env, taint := s.taint }).put
  let s := { r.store with taint := r.taint }
  { s with canvases := s.canvases.map fun _ c => c.fix }

/-- The canvas `id` drawn by the CPU from now on (`Canvas.toCpu`): its pixels are read. -/
def Store.cpuCanvas (s : Store) (id : Nat) : Store :=
  match s.canvases.get? id with
  | some c => if c.gpu then { s with canvases := s.canvases.insert id c.toCpu } else s
  | none => s

/-- The canvases that a display list reads as an image source (`drawImage`, `ImageBitmap`),
drawn by the CPU from now on, before the list runs: so a sprite canvas is drawn into its bitmap
once, not at each use (`Run.source` draws a GPU canvas's kept ops for each read). -/
def Store.cpuSources (s : Store) (cmds : Array Cmd) : Store :=
  if !s.gpu then s else
  cmds.foldl (init := s) fun s cmd => match cmd with
    | .drawImage 1 src .. | .bitmapNew _ 1 src .. => s.cpuCanvas src
    | _ => s

/-- The store after the host asked for GPU canvases (`gpuCanvas`): each element canvas not read
before is drawn by the GPU from now on, from its bitmap (`.base`). -/
def Store.withGpu (s : Store) : Store :=
  if s.gpu then s else
  { s with gpu := true, canvases := s.canvases.map fun _ c =>
      if c.element && !c.cpuOnly && !c.gpu && c.width > 0 && c.height > 0 then
        { c with gpu := true, log := #[.base], logSent := 0, dirty := true } else c }

/-- The store with the kept ops of each canvas drawn into its bitmap (for a frame that takes
the bitmaps: a host with no GPU canvases, a plain frame). -/
def Store.realized (s : Store) : Store :=
  { s with canvases := s.canvases.map fun _ c => c.realize }

/-! ### Queries -/

/-- A number as JavaScript prints it (`Number::toString`, which reads back exactly). -/
def bits (x : Float) : String := JS.numToString x

/-- Bytes as a string of the characters U+0000..U+00FF (the page reads `charCodeAt`). -/
def latin1 (b : ByteArray) : String := b.foldl (fun s x => s.push (Char.ofNat x.toNat)) ""

/-- Straight (not premultiplied) RGBA of `x .. x+w`, `y .. y+h`; transparent outside. The
reference form, one pixel at a time; `Canvas.straight` gives the same bytes (`#guard`s in
`PageCanvas/Tests.lean`). -/
def Canvas.straightRef (c : Canvas) (x y : Int) (w h : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (w * h * 4)
  for j in [0:h] do
    let yy := y + j
    for i in [0:w] do
      let xx := x + i
      if xx < 0 || yy < 0 || xx >= c.width || yy >= c.height then
        out := (((out.push 0).push 0).push 0).push 0
      else
        let k := (yy.toNat * c.width + xx.toNat) * 4
        let a := c.bitmap[k+3]!.toNat
        let un := fun (v : UInt8) => if a == 0 then 0 else (min 255 ((v.toNat * 255 + a / 2) / a)).toUInt8
        out := (((out.push (un c.bitmap[k]!)).push (un c.bitmap[k+1]!)).push (un c.bitmap[k+2]!)).push a.toUInt8
  return out

/-- One premultiplied channel made straight with opacity `a` (0 < `a` < 255), as
`Canvas.straightRef` does it. -/
@[inline] def unpremultiply (v a : UInt8) : UInt8 :=
  (min 255 ((v.toNat * 255 + a.toNat / 2) / a.toNat)).toUInt8

/-- The pixels `i .. n` of premultiplied RGBA bytes made straight in place: a pixel of opacity
255 is the same in both forms (`(v * 255 + 127) / 255 = v` for `v ≤ 255`), one of opacity 0
is all zero, other pixels are divided by their opacity. One tail call per pixel. -/
def straightenFrom (n : Nat) (i : Nat) (out : ByteArray) : ByteArray :=
  if i < n then
    let k := 4 * i
    let a := out.get! (k + 3)
    if a == 255 then straightenFrom n (i + 1) out
    else if a == 0 then
      straightenFrom n (i + 1) ((((out.set! k 0).set! (k + 1) 0).set! (k + 2) 0).set! (k + 3) 0)
    else
      let r := unpremultiply (out.get! k) a
      let g := unpremultiply (out.get! (k + 1)) a
      let b := unpremultiply (out.get! (k + 2)) a
      straightenFrom n (i + 1) (((out.set! k r).set! (k + 1) g).set! (k + 2) b)
  else out
termination_by n - i

/-- Straight (not premultiplied) RGBA of `x .. x+w`, `y .. y+h`; transparent outside. When the
rectangle is inside the canvas: its rows copied (`copySlice`), then only the pixels with opacity
below 255 changed (`straightenFrom`). Otherwise `Canvas.straightRef`. Same bytes as
`Canvas.straightRef` (`#guard`s in `PageCanvas/Tests.lean`). Cost before, Particle Rex on the
iOS and Android host path (`WebDocument.canvasImageNodes`, the whole canvas, about 290,000 pixels, each frame):
30% of all instructions of the run, about 800 instructions a pixel (issue
https://github.com/danbri/factoidal-core/issues/1561). -/
def Canvas.straight (c : Canvas) (x y : Int) (w h : Nat) : ByteArray :=
  if 0 ≤ x && 0 ≤ y && x.toNat + w ≤ c.width && y.toNat + h ≤ c.height &&
      c.bitmap.size == c.width * c.height * 4 then Id.run do
    let x0 := x.toNat
    let y0 := y.toNat
    let mut out := ByteArray.emptyWithCapacity (w * h * 4)
    for j in [0:h] do
      out := c.bitmap.copySlice (((y0 + j) * c.width + x0) * 4) out out.size (w * 4)
    return straightenFrom (w * h) 0 out
  else c.straightRef x y w h

def styleText : Style → String
  | .color c => Color.serialize c
  | .gradient id => s!"\x01g{id}"
  | .pattern id => s!"\x01p{id}"

def capName : Cap → String | .butt => "butt" | .round => "round" | .square => "square"
def joinName : Join → String | .miter => "miter" | .round => "round" | .bevel => "bevel"
def alignName : Align → String
  | .start => "start" | .end_ => "end" | .left => "left" | .right => "right" | .center => "center"
def baselineName : Baseline → String
  | .top => "top" | .hanging => "hanging" | .middle => "middle" | .alphabetic => "alphabetic"
  | .ideographic => "ideographic" | .bottom => "bottom"
def directionName : Direction → String | .ltr => "ltr" | .rtl => "rtl" | .inherit => "inherit"

/-- A getter of the drawing state. -/
def attr (st : DrawState) : String → Option String
  | "fillStyle" => styleText st.fill
  | "strokeStyle" => styleText st.stroke
  | "globalAlpha" => bits st.alpha
  | "globalCompositeOperation" => st.op.name
  | "lineWidth" => bits st.line.width
  | "lineCap" => capName st.line.cap
  | "lineJoin" => joinName st.line.join
  | "miterLimit" => bits st.line.miterLimit
  | "lineDashOffset" => bits st.line.dashOffset
  | "shadowColor" => Color.serialize st.shadowColor
  | "shadowBlur" => bits st.shadowBlur
  | "shadowOffsetX" => bits st.shadowX
  | "shadowOffsetY" => bits st.shadowY
  | "font" => st.font.text
  | "textAlign" => alignName st.align
  | "textBaseline" => baselineName st.baseline
  | "direction" => directionName st.direction
  | "imageSmoothingEnabled" => if st.smoothing then "1" else "0"
  | "imageSmoothingQuality" => st.smoothingQuality
  | "filter" => st.filter
  | "letterSpacing" => Text.num st.letterSpacing ++ "px"
  | "wordSpacing" => Text.num st.wordSpacing ++ "px"
  | "fontKerning" => st.fontKerning
  | "fontStretch" => st.fontStretch
  | "fontVariantCaps" => st.fontVariantCaps
  | "textRendering" => st.textRendering
  | "lang" => st.lang
  | _ => none

/-- Winding of a point by flattened polygons. -/
def winding (polys : Array Poly) (x y : Float) : Int := Id.run do
  let mut w : Int := 0
  for e in edgesOf polys do
    if e.y0 <= y && y < e.y1 then
      let ex := e.x0 + (y - e.y0) * (e.x1 - e.x0) / (e.y1 - e.y0)
      if ex > x then w := w + e.dir
  return w

def inside (rule : FillRule) (w : Int) : Bool := if rule == .nonzero then w != 0 else w % 2 != 0

/-- The point is on an edge of the polygons (HTML: a point on the path is inside it). -/
def onEdge (polys : Array Poly) (x y : Float) : Bool := Id.run do
  for p in polys do
    let n := p.count
    for i in [0:n] do
      let j := if i + 1 == n then 0 else i + 1
      let ax := p.pts[2*i]!
      let ay := p.pts[2*i+1]!
      let bx := p.pts[2*j]!
      let by_ := p.pts[2*j+1]!
      let cross := (bx - ax) * (y - ay) - (by_ - ay) * (x - ax)
      let len := Float.sqrt ((bx - ax) ^ 2 + (by_ - ay) ^ 2)
      if cross.abs <= 1e-6 * max 1 len && min ax bx - 1e-9 <= x && x <= max ax bx + 1e-9 &&
          min ay by_ - 1e-9 <= y && y <= max ay by_ + 1e-9 then return true
  return false

/-- A query of a page script: its answer and the store after it. -/
inductive Query where
  | attr (canvas : Nat) (name : String)
  | imageData (canvas : Nat) (x y : Int) (w h : Nat)
  | measure (canvas : Nat) (text : String)
  /-- The enhanced TextMetrics methods (`TextClusters`) on text measured with the given font,
  textAlign, textBaseline and direction (those of the `measureText` call): `what` 1
  getIndexFromOffset(a), 2 getSelectionRects(a, b), 3 getActualBoundingBox(a, b). -/
  | textAt (canvas : Nat) (text font align baseline direction : String) (what : Nat) (a b : Float)
  | inPath (canvas path : Nat) (x y : Float) (rule : FillRule)
  | inStroke (canvas path : Nat) (x y : Float)
  | transform (canvas : Nat)
  | dataURL (canvas : Nat) (type : String)
  | lineDash (canvas : Nat)
  | addStop (gradient : Nat) (offset : Float) (color : String)
  | pattern (id kind src : Nat) (key : String) (repetition : String)
  | size (kind src : Nat) (key : String)

/-- A query that reads a canvas's pixels back (`getImageData`; `toDataURL`, `toBlob` and
`convertToBlob` encode them) of a canvas that is not origin-clean: refused (HTML §4.12.5.1.16,
§4.12.5: "SecurityError"). -/
def Store.refuses (s : Store) : Query → Bool
  | .imageData id .. | .dataURL id _ => s.taint.canvases.contains id
  | _ => false

def Store.answer (s : Store) (env : Env) (q : Query) : Store × String :=
  if s.refuses q then (s, "") else
  let canvas := fun (id : Nat) => s.canvases.get? id
  match q with
  | .attr id name => (s, ((canvas id).bind fun c => attr c.stack.cur name).getD "")
  | .imageData id x y w h =>
    match canvas id with
    | some c => (s, latin1 (c.realize.straight x y w h))
    | none => (s, latin1 (bzeros (w * h * 4)))
  | .measure id text =>
    match canvas id with
    | none => (s, "")
    | some c =>
      let st := c.stack.cur
      let r : Run := { store := s, env }
      let (r, sh) := r.shape st.font text
      match sh with
      | none => (r.store, "")
      | some sh =>
        let k := sh.scale
        let width := sh.word.advance * k
        let a := sh.word.ascent * k
        let d := sh.word.descent * k
        let base := Text.baselineShift st.baseline sh
        let x0 := Text.alignShift st.align st.direction width
        -- The ink box from the outline's control points (they hold the curves).
        let p := Text.outlinePath sh x0 (base - a) 1
        let pts := p.flatten 0.05
        let (minX, minY, maxX, maxY) := pts.foldl (init := (1e30, 1e30, -1e30, -1e30)) fun acc poly =>
          (List.range poly.count).foldl (fun (a, b, c, d) i =>
            (min a poly.pts[2*i]!, min b poly.pts[2*i+1]!, max c poly.pts[2*i]!, max d poly.pts[2*i+1]!)) acc
        let empty := minX > maxX
        let nums := [width, if empty then 0 else -minX, if empty then 0 else maxX,
          a - base, d + base, if empty then 0 else -minY, if empty then 0 else maxY,
          a - base, d + base, a * 0.8 - base, -base, -d - base]
        (r.store, " ".intercalate (nums.map bits))
  | .textAt id text font align baseline direction what a b =>
    match canvas id with
    | none => (s, "")
    | some c =>
      let st0 := c.stack.cur
      let fnt := (Text.parseFont? font).getD st0.font
      let al := (alignOf? align).getD st0.align
      let bl := (baselineOf? baseline).getD st0.baseline
      let dr := (directionOf? direction).getD st0.direction
      let st := { st0 with font := fnt, align := al, baseline := bl, direction := dr }
      let r : Run := { store := s, env }
      let (r, sh) := r.shape st.font text
      match sh with
      | none => (r.store, "")
      | some sh =>
        let k := sh.scale
        let width := sh.word.advance * k
        let asc := sh.word.ascent * k
        let desc := sh.word.descent * k
        let base := Text.baselineShift st.baseline sh
        let x0 := Text.alignShift st.align st.direction width
        -- a glyph's ink box: the control points of its outline, as `measure` takes them
        let ink := fun (g : Rendering.FontProvider.Glyph) (_ : Float) =>
          let one : Text.Shaped := { sh with word := { sh.word with glyphs := #[g] } }
          let pts := (Text.outlinePath one x0 (base - asc) 1).flatten 0.05
          let (mnX, mnY, mxX, mxY) := pts.foldl (init := (1e30, 1e30, -1e30, -1e30)) fun acc poly =>
            (List.range poly.count).foldl (fun (p, q, u, v) i =>
              (min p poly.pts[2*i]!, min q poly.pts[2*i+1]!, max u poly.pts[2*i]!, max v poly.pts[2*i+1]!)) acc
          if mnX > mxX then none else some (mnX, mnY, mxX, mxY)
        let offsets := TextClusters.utf16Offsets text
        let cs := TextClusters.ofGlyphs sh.word.glyphs k x0 offsets ink
        let len := offsets.back?.getD 0
        let ai := if a.isNaN || a < 0 then 0 else a.toUInt64.toNat
        let bi := if b.isNaN || b < 0 then 0 else b.toUInt64.toNat
        match what with
        | 1 => (r.store, toString (TextClusters.indexFromOffset cs len a))
        | 2 =>
          -- each rectangle: x, y (the top of the em box: the font's ascent above the
          -- baseline), width and height (ascent and descent)
          let spans := TextClusters.selectionSpans cs ai bi
          (r.store, " ".intercalate (spans.toList.flatMap fun (x, w) => [bits x, bits (-(asc - base) ), bits w, bits (asc + desc)]))
        | _ =>
          let (mnX, mnY, mxX, mxY) := TextClusters.inkBox cs ai bi
          (r.store, " ".intercalate ([mnX, mnY, mxX - mnX, mxY - mnY].map bits))
  | .inPath id path x y rule =>
    match canvas id with
    | none => (s, "0")
    | some c =>
      if !finite [x, y] then (s, "0") else
      let r : Run := { store := s, env }
      let polys := (r.devicePath c path).flatten 0.05
      (s, if inside rule (winding polys x y) || onEdge polys x y then "1" else "0")
  | .inStroke id path x y =>
    match canvas id with
    | none => (s, "0")
    | some c =>
      if !finite [x, y] then (s, "0") else
      let r : Run := { store := s, env }
      match r.userPath c path with
      | none => (s, "0")
      | some p =>
        let st := c.stack.cur
        let tol := 0.05 / max 1e-9 st.ctm.stretch
        let polys := mapPolys st.ctm (strokePolys st.line (p.flatten tol) tol)
        (s, if winding polys x y != 0 || onEdge polys x y then "1" else "0")
  | .transform id =>
    let m := ((canvas id).map (·.stack.cur.ctm)).getD {}
    (s, " ".intercalate ([m.a, m.b, m.c, m.d, m.e, m.f].map bits))
  | .dataURL id _ =>
    match canvas id with
    | none => (s, "data:,")
    | some c =>
      if c.width == 0 || c.height == 0 then (s, "data:,") else
      (s, "data:image/png;base64," ++ Png.base64 (Png.encode c.width c.height (c.realize.straight 0 0 c.width c.height)))
  | .lineDash id => (s, " ".intercalate ((((canvas id).map (·.stack.cur.line.dash)).getD #[]).toList.map bits))
  | .addStop id offset color =>
    if !offset.isFinite || offset < 0 || offset > 1 then (s, "IndexSizeError") else
    match Color.parse? color, s.gradients.get? id with
    | none, _ => (s, "SyntaxError")
    | some col, some g => ({ s with gradients := s.gradients.insert id { g with stops := g.stops.push ⟨offset, col⟩ } }, "")
    | some _, none => (s, "")
  | .pattern id kind src key rep =>
    -- HTML §4.12.5.1.10 createPattern: "If image is not origin-clean, then mark pattern as
    -- not origin-clean" (the flag of the source when the pattern is made).
    let s := if s.taint.unclean env kind src key then
        { s with taint := { s.taint with patterns := (keepLive s.taint.patterns s.patterns).insert id } } else s
    let repetition : Option Repeat := match rep with
      | "" | "repeat" => some {} | "repeat-x" => some { y := false } | "repeat-y" => some { x := false }
      | "no-repeat" => some { x := false, y := false } | _ => none
    match repetition with
    | none => (s, "SyntaxError")
    | some rp =>
      let r : Run := { store := s, env }
      match r.source kind src key with
      | none => (s, "null")
      | some b =>
        if b.width == 0 || b.height == 0 then (s, "InvalidStateError") else
        ({ s with patterns := bound (s.patterns.insert id { image := b, repetition := rp }) }, "")
  | .size kind src key =>
    let r : Run := { store := s, env }
    match r.source kind src key with
    | some b => (s, s!"{b.width} {b.height}")
    | none => (s, "")

/-! ### What the host gets -/

/-- A host command for the canvases of a page (beside `PageGpu.HostCmd`): a texture for
an element canvas, and its pixels (the whole premultiplied bitmap; the host gets them as
straight RGBA, run-length, `rle`). -/
inductive HostCmd where
  | texture (id node w h : Nat)
  | destroy (id : Nat)
  /-- The rectangle `x, y, w, h` of the bitmap `data` of a `width × height` canvas. -/
  | pixels (id width height x y w h : Nat) (data : ByteArray)

/-- Texture ids of 2D canvases, apart from the page's own GPU objects. -/
def textureBase : Nat := 1073741824

/-- The pixels command of the box `b` of a canvas, when it is inside the canvas, has area, and
the bitmap has `width × height × 4` bytes. -/
def pixelsIn (id : Nat) (c : Canvas) (b : Box) : List HostCmd :=
  if c.bitmap.size = c.width * c.height * 4 ∧ b.x + b.w ≤ c.width ∧ b.y + b.h ≤ c.height ∧ b.w ≠ 0 ∧ b.h ≠ 0
  then [.pixels (textureBase + id) c.width c.height b.x b.y b.w b.h c.bitmap] else []

theorem pixelsIn_mem (id : Nat) (c : Canvas) (b : Box) (t W H x y w h : Nat) (d : ByteArray)
    (mem : HostCmd.pixels t W H x y w h d ∈ pixelsIn id c b) :
    W = c.width ∧ H = c.height ∧ d.size = W * H * 4 ∧ x + w ≤ W ∧ y + h ≤ H := by
  unfold pixelsIn at mem
  split at mem
  · next hc =>
    simp only [List.mem_singleton, HostCmd.pixels.injEq] at mem
    obtain ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := mem
    exact ⟨rfl, rfl, hc.1, hc.2.1, hc.2.2.1⟩
  · simp at mem

/-- The host commands of one drawn canvas: a texture when the host has none of its size,
then its pixels (`pixelsIn`): the canvas's damage, or the whole canvas for a new texture.
No pixels when the damage is empty. The JSON form is straight RGBA of the rectangle (`rleRect`). -/
def emitOne (held : Option (Nat × Nat)) (id : Nat) (c : Canvas) : List HostCmd :=
  if c.width == 0 || c.height == 0 then [] else
  let fresh := held != some (c.width, c.height)
  let tex := if !fresh then []
    else (if held.isSome then [HostCmd.destroy (textureBase + id)] else []) ++ [.texture (textureBase + id) id c.width c.height]
  -- A new texture has no pixels yet: all of them go.
  let b := if fresh then (⟨0, 0, c.width, c.height⟩ : Box) else c.damage.within c.width c.height
  tex ++ pixelsIn id c b

/-- Every pixels command of `emitOne` is of the canvas's size, with that many bytes, and its
rectangle is inside the canvas. -/
theorem emitOne_pixels (held : Option (Nat × Nat)) (id : Nat) (c : Canvas) (t W H x y w h : Nat) (d : ByteArray)
    (mem : HostCmd.pixels t W H x y w h d ∈ emitOne held id c) :
    W = c.width ∧ H = c.height ∧ d.size = W * H * 4 ∧ x + w ≤ W ∧ y + h ≤ H := by
  unfold emitOne at mem
  split at mem
  · simp at mem
  · simp only [List.mem_append] at mem
    rcases mem with m | m
    · split at m
      · simp at m
      · split at m <;> simp at m
    · exact pixelsIn_mem _ _ _ _ _ _ _ _ _ _ _ m

def Store.drawn (s : Store) : List (Nat × Canvas) :=
  s.canvases.toList.filter fun (_, c) => c.dirty && c.element

/-- The host commands for the canvases drawn since the last turn. -/
def Store.hostCmds (s : Store) : List HostCmd :=
  s.drawn.flatMap fun (id, c) => emitOne (s.textures.get? id) id c

/-- The store once the host has the commands of `hostCmds`: none drawn, the textures known. -/
def Store.sent (s : Store) : Store :=
  let drawn := s.drawn
  if drawn.isEmpty then s else
  let textures := drawn.foldl (fun t (id, c) => if c.width == 0 || c.height == 0 then t else t.insert id (c.width, c.height)) s.textures
  let canvases := drawn.foldl (fun m (id, c) =>
    m.insert id { c with dirty := false, damage := ⟨0, 0, 0, 0⟩, logSent := c.log.size }) s.canvases
  { s with textures, canvases }

def Store.emit (s : Store) : Store × List HostCmd := (s.sent, s.hostCmds)

/-- The host gets pixels only of the size of a canvas of the page, in a rectangle inside it. -/
theorem emit_pixels (s : Store) (t W H x y w h : Nat) (d : ByteArray) (mem : HostCmd.pixels t W H x y w h d ∈ (s.emit).2) :
    ∃ id c, (id, c) ∈ s.drawn ∧ W = c.width ∧ H = c.height ∧ d.size = W * H * 4 ∧ x + w ≤ W ∧ y + h ≤ H := by
  simp only [Store.emit, Store.hostCmds, List.mem_flatMap] at mem
  obtain ⟨⟨id, c⟩, hm, hp⟩ := mem
  exact ⟨id, c, hm, emitOne_pixels _ _ _ _ _ _ _ _ _ _ _ hp⟩

/-- The pixel `i` of RGBA bytes as one word. -/
@[inline] def wordAt (d : ByteArray) (i : Nat) : UInt32 :=
  d[4*i]!.toUInt32 ||| (d[4*i+1]!.toUInt32 <<< 8) ||| (d[4*i+2]!.toUInt32 <<< 16) ||| (d[4*i+3]!.toUInt32 <<< 24)

def pushWord (b : ByteArray) (v : Nat) : ByteArray :=
  (((b.push (v % 256).toUInt8).push (v / 256 % 256).toUInt8).push (v / 65536 % 256).toUInt8).push (v / 16777216 % 256).toUInt8

/-- Pixel `i` of a premultiplied bitmap pushed as straight RGBA. -/
@[inline] def pushStraight (b : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :=
  let k := 4 * i
  let a := b[k+3]!.toNat
  if a == 255 then (((out.push b[k]!).push b[k+1]!).push b[k+2]!).push 255
  else if a == 0 then (((out.push 0).push 0).push 0).push 0
  else
    let un := fun (v : UInt8) => (min 255 ((v.toNat * 255 + a / 2) / a)).toUInt8
    (((out.push (un b[k]!)).push (un b[k+1]!)).push (un b[k+2]!)).push a.toUInt8

/-- Run-length form of a premultiplied bitmap's pixels for the host, as straight RGBA:
runs, each a little-endian word, then the pixels: with the high bit set, that many pixels
follow; without it, one pixel follows, repeated that many times. One pass; only the pixels
written are converted. A canvas is mostly runs (backgrounds, bars). -/
def rle (d : ByteArray) : ByteArray := Id.run do
  let n := d.size / 4
  let mut out := ByteArray.emptyWithCapacity (n / 4 + 16)
  let mut i := 0
  let mut lit := 0
  while i < n do
    let w := wordAt d i
    let mut j := i + 1
    while j < n && wordAt d j == w do j := j + 1
    if j - i >= 3 then
      if lit < i then
        out := pushWord out (2147483648 + (i - lit))
        for k in [lit:i] do out := pushStraight d k out
      out := pushWord out (j - i)
      out := pushStraight d i out
      lit := j
    i := j
  if lit < n then
    out := pushWord out (2147483648 + (n - lit))
    for k in [lit:n] do out := pushStraight d k out
  return out

/-- `rle` of the `n` pixels from pixel `start` of a bitmap, appended to `out`. -/
def rleRangeInto (out : ByteArray) (d : ByteArray) (start n : Nat) : ByteArray := Id.run do
  let stop := start + n
  let mut out := out
  let mut i := start
  let mut lit := start
  while i < stop do
    let v := wordAt d i
    let v2 : UInt64 := v.toUInt64 ||| (v.toUInt64 <<< 32)
    let mut j := i + 1
    -- the run's end: two pixels at a time (one 8-byte load, `Prim.Bytes.ldU64LE`), then one
    -- at a time; the same end as one at a time (a pair goes on only when both pixels are `v`)
    while j + 2 ≤ stop && L4Factoidal.Prim.Bytes.ldU64LE d (4 * j).toUSize == v2 do j := j + 2
    while j < stop && wordAt d j == v do j := j + 1
    if j - i >= 3 then
      if lit < i then
        out := pushWord out (2147483648 + (i - lit))
        for k in [lit:i] do out := pushStraight d k out
      out := pushWord out (j - i)
      out := pushStraight d i out
      lit := j
    i := j
  if lit < stop then
    out := pushWord out (2147483648 + (stop - lit))
    for k in [lit:stop] do out := pushStraight d k out
  return out

/-- `rle` of the rectangle `x, y, w, h` of a `W`-wide bitmap, row after row, read in place: one
range when the rectangle has the bitmap's width, else one range a row (a run ends at a row's end). -/
def rleRect (d : ByteArray) (W x y w h : Nat) : ByteArray := Id.run do
  let out := ByteArray.emptyWithCapacity (w * h / 4 + 16)
  if w == W then return rleRangeInto out d (y * W) (w * h)
  let mut out := out
  for j in [0:h] do out := rleRangeInto out d ((y + j) * W + x) w
  return out

def HostCmd.json (page : Nat) : HostCmd → String
  | .texture id node w h =>
    s!"\{\"k\":\"canvas\",\"g\":[{page},{id}],\"node\":{node},\"w\":{w},\"h\":{h},\"usage\":22,\"twoD\":true}"
  | .destroy id => s!"\{\"k\":\"destroy\",\"g\":[{page},{id}]}"
  | .pixels id W _ x y w h data =>
    s!"\{\"k\":\"pixels\",\"g\":[{page},{id}],\"x\":{x},\"y\":{y},\"w\":{w},\"h\":{h},\"rle\":1,\"data\":\"{Png.base64 (rleRect data W x y w h)}\"}"

end L4Factoidal.PageCanvas
