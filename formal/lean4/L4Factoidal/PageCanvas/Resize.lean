import L4Factoidal.Rendering.Scene

/-!
# createImageBitmap's resize options (HTML §8.10)

HTML §8.10 "ImageBitmap rendering": "If the resizeWidth member of options is not present,
but the resizeHeight member is present, then let resizeWidth be the integer that is the
smallest integer greater than or equal to sourceRectangle's width × resizeHeight ÷
sourceRectangle's height … If the resizeHeight member of options is not present, but the
resizeWidth member is present, … resizeHeight … the smallest integer greater than or equal to
sourceRectangle's height × resizeWidth ÷ sourceRectangle's width". The output bitmap has that
size; "the user agent may use any interpolation algorithm" for `resizeQuality` "low"; this one
samples the nearest pixel, and "pixelated" asks for exactly that.
-/

namespace L4Factoidal.PageCanvas
open L4Factoidal.Rendering (Bitmap)

/-- A resize member: `NaN` when it is not present, else its value (the caller has refused 0). -/
def resizeMember (v : Float) : Option Nat :=
  if v.isNaN || v ≤ 0 then none else some v.toUInt64.toNat

/-- The smallest integer greater than or equal to `a * b / c` (`c > 0`), else `b`. -/
def ceilDiv (a b c : Nat) : Nat := if c == 0 then b else (a * b + c - 1) / c

/-- The output size for a source of `sw` by `sh` and the two members (HTML §8.10). -/
def resizeSize (sw sh : Nat) (rw rh : Option Nat) : Nat × Nat :=
  match rw, rh with
  | some w, some h => (w, h)
  | none, some h => (ceilDiv sw h sh, h)
  | some w, none => (w, ceilDiv sh w sw)
  | none, none => (sw, sh)

theorem resizeSize_none (sw sh : Nat) : resizeSize sw sh none none = (sw, sh) := rfl
theorem resizeSize_both (sw sh w h : Nat) : resizeSize sw sh (some w) (some h) = (w, h) := rfl

#guard resizeSize 20 20 (some 10) none == (10, 10)
#guard resizeSize 20 40 none (some 10) == (5, 10)
#guard resizeSize 3 7 (some 2) none == (2, 5)

/-- `b` at `w` by `h`: each output pixel takes the source pixel under its centre. A loop over
the output rows and columns. -/
def _root_.L4Factoidal.Rendering.Bitmap.scaleNearest (b : Bitmap) (w h : Nat) : Bitmap := Id.run do
  if b.width == 0 || b.height == 0 || (w == b.width && h == b.height) then
    return if w == b.width && h == b.height then b else { width := w, height := h, rgba := ByteArray.mk (Array.replicate (w*h*4) 0) }
  let mut out := ByteArray.emptyWithCapacity (w*h*4)
  for j in [0:h] do
    let sy := min (b.height - 1) ((2*j + 1) * b.height / (2*h))
    for i in [0:w] do
      let sx := min (b.width - 1) ((2*i + 1) * b.width / (2*w))
      let o := (sy * b.width + sx) * 4
      out := out.push (b.rgba.get! o) |>.push (b.rgba.get! (o+1)) |>.push (b.rgba.get! (o+2)) |>.push (b.rgba.get! (o+3))
  return { width := w, height := h, rgba := out }

#guard let b : Bitmap := ⟨2,1,⟨#[1,1,1,1, 2,2,2,2]⟩⟩
  let c := b.scaleNearest 4 1
  c.width == 4 && c.rgba.toList == [1,1,1,1, 1,1,1,1, 2,2,2,2, 2,2,2,2]
#guard let b : Bitmap := ⟨4,1,⟨#[1,1,1,1, 2,2,2,2, 3,3,3,3, 4,4,4,4]⟩⟩
  (b.scaleNearest 2 1).rgba.toList == [2,2,2,2, 4,4,4,4]

/-- `b` upside down: row `j` is row `height - 1 - j` (imageOrientation "flipY"). -/
def _root_.L4Factoidal.Rendering.Bitmap.flipY (b : Bitmap) : Bitmap := Id.run do
  let row := b.width * 4
  let mut out := ByteArray.emptyWithCapacity (row * b.height)
  for j in [0:b.height] do
    out := b.rgba.copySlice ((b.height - 1 - j) * row) out out.size row
  return { b with rgba := out }

#guard let b : Bitmap := ⟨1,2,⟨#[1,1,1,1, 2,2,2,2]⟩⟩
  b.flipY.rgba.toList == [2,2,2,2, 1,1,1,1]

/-- A bitmap after its resize members and its orientation (HTML §8.10 "ImageBitmap
rendering": the source rectangle is scaled, then "If image orientation is flipY, the output
bitmap is flipped vertically"). -/
def _root_.L4Factoidal.Rendering.Bitmap.resized (b : Bitmap) (rw rh : Float) (flip : Bool := false) : Bitmap :=
  let (w, h) := resizeSize b.width b.height (resizeMember rw) (resizeMember rh)
  let s := b.scaleNearest w h
  if flip then s.flipY else s

end L4Factoidal.PageCanvas
