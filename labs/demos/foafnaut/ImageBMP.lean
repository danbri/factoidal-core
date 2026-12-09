import ImagePNG

/- BMP decoder (Microsoft Windows bitmap: BITMAPFILEHEADER, then BITMAPCOREHEADER,
   BITMAPINFOHEADER or the V2 to V5 headers) for raster paint. WHATWG MIME Sniffing §6.1
   names the pattern "BM" for `image/bmp`; every browser decodes it.

   Supported: 1, 4 and 8 bits with a palette, 24 bits, and 16 and 32 bits (BI_RGB, or
   BI_BITFIELDS / BI_ALPHABITFIELDS with masks). Run-length compression (BI_RLE4, BI_RLE8) and
   embedded JPEG or PNG are refusals.

   The rules of `ImagePNG` apply: `maxImagePixels` is checked from the header before any
   allocation; every loop is over checked dimensions, with no recursion; a read past the end is a
   refusal. -/
namespace NativeImage

open L4Factoidal
open L4Factoidal.Rendering (Bitmap)

private def bmpLe16 (b : ByteArray) (i : Nat) : Nat := (b.get! i).toNat+(b.get! (i+1)).toNat*256
private def bmpLe32 (b : ByteArray) (i : Nat) : Nat := bmpLe16 b i+bmpLe16 b (i+2)*65536

/-- A 32-bit field read as a signed integer (two's complement). -/
private def bmpSigned32 (v : Nat) : Int := if v ≥ 2147483648 then (v : Int)-4294967296 else v

/-- The file starts with the "BM" signature (WHATWG MIME Sniffing §6.1). -/
def isBMP (bytes : ByteArray) : Bool :=
  bytes.size ≥ 26 && bytes.get! 0 == 66 && bytes.get! 1 == 77

/-- Width and height from the header, with no decoding. -/
def bmpNaturalSize (bytes : ByteArray) : Option (Nat × Nat) :=
  if !isBMP bytes then none
  else
    let header := bmpLe32 bytes 14
    if header == 12 then some (bmpLe16 bytes 18, bmpLe16 bytes 20)
    else if bytes.size ≥ 26 && header ≥ 40 then
      some ((bmpSigned32 (bmpLe32 bytes 18)).natAbs, (bmpSigned32 (bmpLe32 bytes 22)).natAbs)
    else none

/-- The lowest set bit of a mask and the number of bits from it (masks of BI_BITFIELDS). -/
private def maskShape (mask : Nat) : Nat × Nat := Id.run do
  if mask == 0 then return (0, 0)
  let mut shift := 0
  for _ in [0:32] do
    if (mask >>> shift) % 2 == 1 then break
    shift := shift+1
  let mut bits := 0
  for _ in [0:32] do
    if (mask >>> (shift+bits)) % 2 == 0 then break
    bits := bits+1
  return (shift, bits)

/-- One channel from a pixel value by its mask, scaled to 0..255. -/
private def channel (value mask : Nat) (shape : Nat × Nat) : Nat :=
  let (shift, bits) := shape
  if bits == 0 then 0
  else
    let v := (value &&& mask) >>> shift
    let top := 2^bits-1
    if bits ≥ 8 then v >>> (bits-8) else (v*255+top/2)/top

/-- Decode a BMP file to RGBA pixels (not premultiplied). A refusal names what is wrong. -/
def decodeBMP (bytes : ByteArray) : Except String Bitmap := do
  if !isBMP bytes then throw "BMP signature missing"
  let dataAt := bmpLe32 bytes 10
  let header := bmpLe32 bytes 14
  let core := header == 12
  if !core && header < 40 then throw s!"BMP header of {header} bytes is not supported"
  if 14+header > bytes.size then throw "BMP header runs past the end"
  let width : Int := if core then bmpLe16 bytes 18 else bmpSigned32 (bmpLe32 bytes 18)
  let heightField : Int := if core then bmpLe16 bytes 20 else bmpSigned32 (bmpLe32 bytes 22)
  let depth := if core then bmpLe16 bytes 24 else bmpLe16 bytes 28
  let compression := if core then 0 else bmpLe32 bytes 30
  if width ≤ 0 || heightField == 0 then throw "BMP has no pixels"
  let w := width.toNat
  let h := heightField.natAbs
  let topDown := heightField < 0
  if w > maxImagePixels || h > maxImagePixels || w*h > maxImagePixels then
    throw s!"BMP exceeds {maxImagePixels} pixels"
  if compression == 1 || compression == 2 then throw "BMP run-length compression is not supported"
  if compression == 4 || compression == 5 then throw "BMP with embedded JPEG or PNG is not supported"
  let bitfields := compression == 3 || compression == 6
  if compression != 0 && !bitfields then throw s!"BMP compression {compression} is not supported"
  if !(depth == 1 || depth == 4 || depth == 8 || depth == 16 || depth == 24 || depth == 32) then
    throw s!"BMP depth {depth} is not supported"
  if bitfields && !(depth == 16 || depth == 32) then throw "BMP bit fields need 16 or 32 bits"
  -- Masks: in the V2 and later headers, else after a 40-byte header (BI_BITFIELDS: 3, with
  -- BI_ALPHABITFIELDS: 4), else the defaults of BI_RGB.
  let maskAt := 14+40
  let masksInline := header ≥ 52
  let maskCount := if compression == 6 then 4 else 3
  if bitfields && !masksInline && maskAt+4*maskCount > bytes.size then throw "BMP masks run past the end"
  let (rMask, gMask, bMask, aMask) :=
    if bitfields then
      (bmpLe32 bytes maskAt, bmpLe32 bytes (maskAt+4), bmpLe32 bytes (maskAt+8),
       if header ≥ 56 || compression == 6 then bmpLe32 bytes (maskAt+12) else 0)
    else if depth == 16 then (0x7C00, 0x03E0, 0x001F, 0)
    else (0xFF0000, 0xFF00, 0xFF, 0)
  let rs := maskShape rMask; let gs := maskShape gMask; let bs := maskShape bMask; let as_ := maskShape aMask
  -- The palette follows the header (and the masks when they are not in the header).
  let paletteAt := 14+header+(if bitfields && !masksInline then 4*maskCount else 0)
  let entry := if core then 3 else 4
  let used := if core then 0 else bmpLe32 bytes 46
  let colours := if depth ≤ 8 then (if used == 0 || used > 2^depth then 2^depth else used) else 0
  let rowBytes := (w*depth+31)/32*4
  if dataAt+rowBytes*h > bytes.size then throw "BMP pixel data runs past the end"
  let mut out := zeroBytes (w*h*4)
  for y in [0:h] do
    let line := dataAt+(if topDown then y else h-1-y)*rowBytes
    for x in [0:w] do
      let (r, g, b, a) : Nat × Nat × Nat × Nat :=
        if depth ≤ 8 then
          let bitAt := x*depth
          let byte := (bytes.get! (line+bitAt/8)).toNat
          let index := (byte >>> (8-depth-bitAt%8)) % (2^depth)
          if index ≥ colours then (0, 0, 0, 255)
          else
            let at_ := paletteAt+index*entry
            if at_+2 >= bytes.size then (0, 0, 0, 255)
            else ((bytes.get! (at_+2)).toNat, (bytes.get! (at_+1)).toNat, (bytes.get! at_).toNat, 255)
        else if depth == 24 then
          let at_ := line+x*3
          ((bytes.get! (at_+2)).toNat, (bytes.get! (at_+1)).toNat, (bytes.get! at_).toNat, 255)
        else
          let value := if depth == 16 then bmpLe16 bytes (line+x*2) else bmpLe32 bytes (line+x*4)
          (channel value rMask rs, channel value gMask gs, channel value bMask bs,
           if aMask == 0 then 255 else channel value aMask as_)
      let target := (y*w+x)*4
      out := ((((out.set! target r.toUInt8).set! (target+1) g.toUInt8).set! (target+2) b.toUInt8).set! (target+3) a.toUInt8)
  return {width := w, height := h, rgba := out}

end NativeImage
