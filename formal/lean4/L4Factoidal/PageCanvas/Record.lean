/-
L4Factoidal.PageCanvas.Record: the draws of a canvas kept as a list for the host's GPU (issue
https://github.com/danbri/factoidal-core/issues/1502; record
docs/designissues/2026-12-03-gpu-compositor-layers.md, contract 9.12).

A canvas that a host draws on its GPU (`Canvas.gpu`) does not raster its draws on the CPU. Each
draw is kept as a `GOp`: its edges in device space (or an axis-aligned rectangle), its paint,
alpha, operator and clip paths, as the CPU raster would take them. The host gets the ops and
draws them into the canvas texture that it keeps; the engine keeps the ops since the bitmap was
last current (`Canvas.log`).

The CPU raster stays the reference: `materialize` draws the ops into the bitmap with the
functions of `Raster.lean` that the CPU path calls, with the same inputs and in the same order,
so the bytes are those of the CPU path (`#guard`s of `Tests.lean`). It runs when the pixels are
read (`getImageData`, `toDataURL`, the canvas as an image source, a frame with no GPU canvas)
and for a draw that the GPU path does not take (`GOp.gpuOk` is false, a shadow, `putImageData`).
-/
import L4Factoidal.PageCanvas.State

namespace L4Factoidal.PageCanvas

/-- A clip path in device space with its rule (HTML §4.12.5.1.15). -/
abbrev ClipPath := Array Edge × FillRule

/-- The pixels `x .. x+w`, `y .. y+h` of a bitmap (whole pixels inside it). -/
def Bitmap.crop (b : Bitmap) (x y w h : Nat) : Bitmap := Id.run do
  let mut out := ByteArray.emptyWithCapacity (w * h * 4)
  for j in [0:h] do
    let i := ((y + j) * b.width + x) * 4
    out := out ++ b.data.extract i (i + w * 4)
  return ⟨w, h, out⟩

/-- The paint of a kept draw. -/
inductive GPaint where
  /-- A style made ready (`Style.ready`). `key` names the image of a pattern ("" for none). -/
  | ready (r : Ready) (key : String)
  /-- `drawImage`: the source image `img` (named by `key`), the part of it that is drawn
  (`x, y, w, h`, whole pixels), the matrix from that part's pixels to user space, the current
  transform and image smoothing (`Run.drawImage`). -/
  | image (key : String) (img : Bitmap) (x y w h : Nat) (toUser ctm : Matrix) (smooth : Bool)
  deriving Inhabited

/-- The paint as the CPU raster takes it: for an image, the pattern of `Run.drawImage`. -/
def GPaint.toReady : GPaint → Ready
  | .ready r _ => r
  | .image _ img x y w h toUser ctm smooth =>
    Ready.ofPattern ⟨img.crop x y w h, ⟨false, false⟩, toUser, true⟩ ctm smooth

/-- One kept draw. -/
inductive GOp where
  /-- The bitmap of the canvas, as it is when the ops are drawn (only as the first op). -/
  | base
  /-- Every pixel transparent black (`reset()`, `clearRect` of the whole canvas). -/
  | clear
  /-- A fill of polygons with edges `es` (device space) under `rule`. -/
  | edges (es : Array Edge) (rule : FillRule) (paint : GPaint) (alpha : Float) (op : Op)
      (clipId : Nat) (clips : Array ClipPath)
  /-- An axis-aligned rectangle `x0 .. x1`, `y0 .. y1` (device space, exact coverage,
  `rectCoverage`). -/
  | rect (x0 y0 x1 y1 : Float) (paint : GPaint) (alpha : Float) (op : Op)
      (clipId : Nat) (clips : Array ClipPath)
  deriving Inhabited

/-- The clip of an op: its number (0: none) and its paths. -/
def GOp.clipOf : GOp → Nat × Array ClipPath
  | .edges _ _ _ _ _ id cs | .rect _ _ _ _ _ _ _ id cs => (id, cs)
  | _ => (0, #[])

/-- The clip mask of clip paths, each intersected with the ones before it as `.clip` does
(`clipMaskEdges`), from the mask `old`. -/
def maskOf (W H : Nat) (old : Mask) (clips : Array ClipPath) : Mask :=
  clips.foldl (fun m (es, rule) => some (clipMaskEdges W H (W * H) es rule m)) old

/-- `f b` when it has `n` bytes, else `b`'s replacement of `n` zero bytes (as `Canvas.onBitmapIn`
keeps the size). -/
@[inline] def keepSize (n : Nat) (b : ByteArray) : ByteArray :=
  if b.size == n then b else ByteArray.mk (Array.replicate n 0)

/-- Every byte zero, in place. -/
def zeroBytes (b : ByteArray) : ByteArray := Id.run do
  let mut b := b
  for i in [0:b.size] do b := b.set! i 0
  return b

/-- One op drawn into `bm` (`W × H`) with the clip mask `mask`, as the CPU path draws it:
`Canvas.paintEdges` for edges (`fillOver` for source-over with no shadow, else `coverage` and
`composite`), `Run.rectDraw` for a rectangle (`rectCoverage` and `composite`). -/
def GOp.apply (W H : Nat) (bm : ByteArray) (mask : Mask) : GOp → ByteArray
  | .base => bm
  | .clear => zeroBytes bm
  | .edges es rule paint alpha op _ _ =>
    let ready := paint.toReady
    if op == .sourceOver then
      let box := edgeBox W H es
      fillOver W H bm es rule ⟨ready, { box, cov := .empty }, alpha, .sourceOver, mask⟩
    else
      composite W H bm ⟨ready, coverage W H es rule, alpha, op, mask⟩
  | .rect x0 y0 x1 y1 paint alpha op _ _ =>
    composite W H bm ⟨paint.toReady, rectCoverage W H x0 y0 x1 y1, alpha, op, mask⟩

/-- The ops drawn into `bm` in order. The clip mask of a clip number is made once while the
ops that follow have that number. -/
def materialize (W H : Nat) (bm : ByteArray) (log : Array GOp) : ByteArray := Id.run do
  let n := bm.size
  let mut bm := bm
  let mut maskId := 0
  let mut mask : Mask := none
  for g in log do
    let (cid, clips) := g.clipOf
    if cid != maskId then
      mask := maskOf W H none clips
      maskId := cid
    bm := keepSize n (g.apply W H bm mask)
  return bm

/-- The operators that the host's GPU draws with a fixed blend (the source scaled by coverage,
clip and alpha; Compositing and Blending §9.1). The others are drawn by the CPU. -/
def Op.gpuBlend? : Op → Option Nat
  | .sourceOver => some 0 | .lighter => some 1 | .destinationOut => some 2
  | .sourceAtop => some 3 | .destinationOver => some 4 | .xor => some 5
  | _ => none

/-- A clip path that is one axis-aligned rectangle: its `x0, y0, x1, y1` (two vertical edges
of the same rows, the horizontal ones left out by `edgesOf`). -/
def ClipPath.rect? (c : ClipPath) : Option (Float × Float × Float × Float) :=
  let (es, _) := c
  if es.size != 2 then none else
  let a := es[0]!
  let b := es[1]!
  if a.x0 == a.x1 && b.x0 == b.x1 && a.y0 == b.y0 && a.y1 == b.y1 && a.dir != b.dir then
    some (min a.x0 b.x0, a.y0, max a.x0 b.x0, a.y1)
  else none

/-- The intersection of the rectangle clips (none: no clip); `none` inside `some` when a clip
is not a rectangle. -/
def clipRect? (clips : Array ClipPath) : Option (Option (Float × Float × Float × Float)) :=
  clips.foldl (init := some none) fun acc c =>
    match acc, c.rect? with
    | some none, some r => some (some r)
    | some (some (a, b, cc, d)), some (e, f, g, h) => some (some (max a e, max b f, min cc g, min d h))
    | _, _ => none

/-- The paint is one the host's shader draws: a colour, a linear or radial gradient, or an image
(a pattern with a key, or `drawImage`). -/
def GPaint.gpuOk : GPaint → Bool
  | .ready (.solid _) _ | .ready (.linear ..) _ | .ready (.radial ..) _ | .ready .blank _ => true
  | .ready (.pattern ..) key => key != ""
  | .ready _ _ => false
  | .image .. => true

/-- The host's GPU draws the op. -/
def GOp.gpuOk : GOp → Bool
  | .base | .clear => true
  | .edges _ _ paint _ op _ clips | .rect _ _ _ _ paint _ op _ clips =>
    paint.gpuOk && (Op.gpuBlend? op).isSome && (clipRect? clips).isSome

/-- The op covers the whole `W × H` canvas with opaque paint and source-over, with no clip: the
picture after it does not depend on the pixels before it. -/
def GOp.covers (W H : Nat) : GOp → Bool
  | .clear => true
  | .rect x0 y0 x1 y1 (.ready (.solid p) _) alpha .sourceOver _ clips =>
    clips.isEmpty && p.a >= 1 && alpha >= 1 && x0 <= 0 && y0 <= 0 && x1 >= nf W && y1 >= nf H
  | _ => false

/-- Most ops a canvas keeps before they are drawn into the bitmap (a bound on memory; a page that
draws a cover in each frame never reaches it). -/
def maxLog : Nat := 8192

end L4Factoidal.PageCanvas
