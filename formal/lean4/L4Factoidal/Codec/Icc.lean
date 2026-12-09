import L4Factoidal.Prim.FloatOfNat

/-!
# ICC colour profiles: matrix/TRC RGB profiles to sRGB

An image file can carry the colour profile of its samples (PNG §11.3.3.3 `iCCP`: "the
embedded ICC profile"). HTML §4.12.5.1.10 ("Colour spaces and colour space conversion"):
when an image is drawn on a canvas, "the image must be converted from its color space to the
canvas's color space"; and a page's images are shown in the display's space. This module reads
the profiles that cameras, editors and the WPT `wide-gamut-canvas` files use: RGB profiles with
the matrix/TRC model (ICC.1:2010 §F.3, "Three-component matrix-based input profiles"): three
colourant tags `rXYZ`, `gXYZ`, `bXYZ` (PCS XYZ, D50) and three tone curves `rTRC`, `gTRC`,
`bTRC` (`curv` §10.6 or `para` §10.18). A profile of another model (LUT-based, CMYK, grey) is
not read: `parse` gives `none`, and the samples are used as sRGB, as before.

The conversion: a device value is made linear by its tone curve, the colourant matrix gives PCS
XYZ (D50), the Bradford-adapted D50 sRGB matrix gives linear sRGB, and the sRGB transfer
function (IEC 61966-2-1) encodes it. A value outside the sRGB gamut is clipped.

The profile is hostile input: every read is bounds-checked (`ByteArray.get!` of a checked
offset), a tag past the end is a refusal, a table has at most 65,536 entries, and there is no
recursion over the input.
-/

namespace L4Factoidal.Codec.Icc

private def u8 (b : ByteArray) (i : Nat) : Nat := (b.get! i).toNat
private def u16 (b : ByteArray) (i : Nat) : Nat := u8 b i * 256 + u8 b (i+1)
private def u32 (b : ByteArray) (i : Nat) : Nat := u16 b i * 65536 + u16 b (i+2)
private def sig (b : ByteArray) (i : Nat) : String :=
  String.ofList ((List.range 4).map fun k => Char.ofNat (u8 b (i+k)))
/-- `s15Fixed16Number` (ICC.1:2010 §4.6). -/
private def s15f16 (b : ByteArray) (i : Nat) : Float :=
  let v := u32 b i
  (if v ≥ 2147483648 then Float.ofInt (Int.ofNat v - 4294967296) else v.toFloat) / 65536.0

/-- A tone curve (§10.6 `curv`, §10.18 `para`): device value in [0,1] to linear. -/
inductive Curve where
  | identity
  | gamma (g : Float)
  | table (t : Array Float)
  /-- `para`: function type 0 to 4 and its parameters g, a, b, c, d, e, f (§10.18 Table 68). -/
  | param (kind : Nat) (p : Array Float)

/-- The value of a tone curve at `x` in [0,1]. -/
def Curve.eval : Curve → Float → Float
  | .identity, x => x
  | .gamma g, x => Float.pow x g
  | .table t, x =>
    if t.size == 0 then x else
    let pos := x * (t.size - 1).toFloat
    let i := pos.floor.toUInt64.toNat
    let j := min (i+1) (t.size - 1)
    let f := pos - i.toFloat
    t.getD i 0 * (1 - f) + t.getD j 0 * f
  | .param kind p, x =>
    let q := fun k => p.getD k 0
    let (g, a, b, c, d, e, f) := (q 0, q 1, q 2, q 3, q 4, q 5, q 6)
    let pw := fun (v : Float) => if v ≤ 0 then 0 else Float.pow v g
    match kind with
    | 0 => pw x
    | 1 => if x ≥ -b / a then pw (a*x + b) else 0
    | 2 => if x ≥ -b / a then pw (a*x + b) + c else c
    | 3 => if x ≥ d then pw (a*x + b) else c*x
    | _ => if x ≥ d then pw (a*x + b) + e else c*x + f

/-- A matrix/TRC RGB profile: the colourants (columns of device-linear to PCS XYZ D50) and
the three tone curves. -/
structure Profile where
  /-- rXYZ, gXYZ, bXYZ: each an XYZ triple. -/
  colourants : Array (Float × Float × Float)
  curves : Array Curve

/-- The curve at `off` (`curv` or `para`), with `size` bytes in the profile. -/
private def readCurve (b : ByteArray) (off size : Nat) : Option Curve :=
  if off + 12 > b.size || size < 12 then none else
  match sig b off with
  | "curv" =>
    let n := u32 b (off+8)
    if n > 65536 || off + 12 + 2*n > b.size then none
    else if n == 0 then some .identity
    else if n == 1 then some (.gamma ((u16 b (off+12)).toFloat / 256.0))
    else some (.table ((Array.range n).map fun k => (u16 b (off+12+2*k)).toFloat / 65535.0))
  | "para" =>
    let kind := u16 b (off+8)
    let count := match kind with | 0 => 1 | 1 => 3 | 2 => 4 | 3 => 5 | _ => 7
    if kind > 4 || off + 12 + 4*count > b.size then none
    else some (.param kind ((Array.range count).map fun k => s15f16 b (off+12+4*k)))
  | _ => none

/-- Read a profile (ICC.1:2010 §7: header, tag table, tags). `none` for a profile that is not
an RGB matrix/TRC profile with PCS XYZ, or that is cut short. -/
def parse (b : ByteArray) : Option Profile :=
  if b.size < 132 then none else
  -- §7.2.9 profile file signature 'acsp'; §7.2.6 data colour space 'RGB '; §7.2.7 PCS 'XYZ '
  if sig b 36 != "acsp" || sig b 16 != "RGB " || sig b 20 != "XYZ " then none else
  let count := u32 b 128
  if count > 1000 || 132 + 12*count > b.size then none else
  let tags := (List.range count).map fun k => (sig b (132+12*k), u32 b (136+12*k), u32 b (140+12*k))
  let find := fun (name : String) => tags.find? (·.1 == name)
  let xyz := fun (name : String) => (find name).bind fun (_, off, size) =>
    if size < 20 || off + 20 > b.size || sig b off != "XYZ " then none
    else some (s15f16 b (off+8), s15f16 b (off+12), s15f16 b (off+16))
  let trc := fun (name : String) => (find name).bind fun (_, off, size) => readCurve b off size
  match xyz "rXYZ", xyz "gXYZ", xyz "bXYZ", trc "rTRC", trc "gTRC", trc "bTRC" with
  | some r, some g, some bl, some cr, some cg, some cb => some { colourants := #[r, g, bl], curves := #[cr, cg, cb] }
  | _, _, _, _, _, _ => none

/-- PCS XYZ (D50) to linear sRGB: the inverse of the Bradford-adapted sRGB colourants
(IEC 61966-2-1 primaries, D65 white adapted to D50). -/
def xyzD50ToSrgb : Array Float :=
  #[3.1338561, -1.6168667, -0.4906146, -0.9787684, 1.9161415, 0.0334540, 0.0719453, -0.2289914, 1.4052427]

/-- The sRGB transfer function (IEC 61966-2-1 §5.2), clipped to [0,1], as an 8-bit value. -/
def encodeSrgb (x : Float) : Nat :=
  let x := if x < 0 then 0 else if x > 1 then 1 else x
  let v := if x ≤ 0.0031308 then 12.92 * x else 1.055 * Float.pow x (1/2.4) - 0.055
  let n := (v * 255 + 0.5).floor.toUInt64.toNat
  min n 255

/-- A conversion for 8-bit samples: one linear table per channel and the device-to-sRGB
matrix (row-major). -/
structure Transform where
  linear : Array (Array Float)
  matrix : Array Float

/-- The conversion of a profile to sRGB. -/
def Profile.toSrgb (p : Profile) : Transform :=
  let col := fun k => p.colourants.getD k (0, 0, 0)
  let (rx, ry, rz) := col 0
  let (gx, gy, gz) := col 1
  let (bx, by_, bz) := col 2
  let dev := #[rx, gx, bx, ry, gy, by_, rz, gz, bz]
  let m := xyzD50ToSrgb
  let mul := fun i j => m.getD (3*i) 0 * dev.getD j 0 + m.getD (3*i+1) 0 * dev.getD (3+j) 0 + m.getD (3*i+2) 0 * dev.getD (6+j) 0
  { linear := (Array.range 3).map fun c => (Array.range 256).map fun v => (p.curves.getD c .identity).eval (v.toFloat / 255.0),
    matrix := (Array.range 9).map fun k => mul (k / 3) (k % 3) }

/-- One pixel through a transform. -/
def Transform.pixel (t : Transform) (r g b : Nat) : Nat × Nat × Nat :=
  let lr := (t.linear.getD 0 #[]).getD r 0
  let lg := (t.linear.getD 1 #[]).getD g 0
  let lb := (t.linear.getD 2 #[]).getD b 0
  let row := fun i => t.matrix.getD (3*i) 0 * lr + t.matrix.getD (3*i+1) 0 * lg + t.matrix.getD (3*i+2) 0 * lb
  (encodeSrgb (row 0), encodeSrgb (row 1), encodeSrgb (row 2))

/-- Samples whose conversion decides whether a transform changes anything. -/
def probes : List (Nat × Nat × Nat) :=
  [(255,0,0), (0,255,0), (0,0,255), (255,255,255), (128,128,128), (64,64,64), (200,100,50), (20,200,120)]

/-- A transform that moves no probe by more than 1 is the sRGB profile (or one equal to it at
8 bits): the samples are used as they are, so a page's sRGB-tagged images draw exactly as
untagged ones. -/
def Transform.isIdentity (t : Transform) : Bool :=
  probes.all fun (r, g, b) =>
    let (r', g', b') := t.pixel r g b
    let near := fun (x y : Nat) => x + 1 ≥ y && y + 1 ≥ x
    near r r' && near g g' && near b b'

/-- The conversion of an embedded profile to sRGB, or `none` when there is nothing to do (no
profile of the matrix/TRC model, or one equal to sRGB). -/
def srgbTransform? (profile : ByteArray) : Option Transform :=
  (parse profile).bind fun p => let t := p.toSrgb; if t.isIdentity then none else some t

/-- Straight RGBA pixels through a transform; alpha unchanged. A loop over the pixels. -/
def Transform.applyRgba (t : Transform) (rgba : ByteArray) : ByteArray := Id.run do
  let mut out := rgba
  for i in [0:rgba.size / 4] do
    let o := 4*i
    let (r, g, b) := t.pixel (rgba.get! o).toNat (rgba.get! (o+1)).toNat (rgba.get! (o+2)).toNat
    out := ((out.set! o r.toUInt8).set! (o+1) g.toUInt8).set! (o+2) b.toUInt8
  return out

theorem parse_short (b : ByteArray) (h : b.size < 132) : parse b = none := by
  simp [parse, h]

theorem encodeSrgb_le (x : Float) : encodeSrgb x ≤ 255 := by
  unfold encodeSrgb; simp only; exact Nat.min_le_right _ _

theorem applyRgba_empty (t : Transform) : t.applyRgba .empty = .empty := by
  simp [Transform.applyRgba]

/-! Checks: a profile built here with the Display P3 colourants (Bradford-adapted to D50, as
Apple's "Display P3" profile has them) and the sRGB tone curve as `para` type 3. -/

private def be32 (v : Nat) : List UInt8 := [(v / 16777216 % 256).toUInt8, (v / 65536 % 256).toUInt8, (v / 256 % 256).toUInt8, (v % 256).toUInt8]
private def fixed (x : Float) : List UInt8 :=
  let v := (x * 65536 + 0.5).floor
  be32 (if v < 0 then (4294967296 + v).toUInt64.toNat else v.toUInt64.toNat)
private def ascii (s : String) : List UInt8 := s.toList.map (·.toNat.toUInt8)
private def xyzTag (x y z : Float) : List UInt8 := ascii "XYZ " ++ be32 0 ++ fixed x ++ fixed y ++ fixed z
private def paraSrgb : List UInt8 :=
  ascii "para" ++ be32 0 ++ [0, 3, 0, 0] ++ fixed 2.4 ++ fixed (1/1.055) ++ fixed (0.055/1.055) ++ fixed (1/12.92) ++ fixed 0.04045
private def testProfile (r g b : Float × Float × Float) : ByteArray := Id.run do
  let tags : List (String × List UInt8) :=
    [("rXYZ", xyzTag r.1 r.2.1 r.2.2), ("gXYZ", xyzTag g.1 g.2.1 g.2.2), ("bXYZ", xyzTag b.1 b.2.1 b.2.2),
     ("rTRC", paraSrgb), ("gTRC", paraSrgb), ("bTRC", paraSrgb)]
  let start := 132 + 12 * tags.length
  let mut table : List UInt8 := []
  let mut body : List UInt8 := []
  for (name, data) in tags do
    table := table ++ ascii name ++ be32 (start + body.length) ++ be32 data.length
    body := body ++ data
  let header := (List.replicate 16 (0 : UInt8)) ++ ascii "RGB " ++ ascii "XYZ " ++ List.replicate 12 0 ++ ascii "acsp" ++ List.replicate 88 0
  return ⟨(header ++ be32 tags.length ++ table ++ body).toArray⟩
private def p3 : ByteArray := testProfile (0.5151, 0.2412, -0.0011) (0.2920, 0.6922, 0.0419) (0.1571, 0.0666, 0.7841)
private def srgb : ByteArray := testProfile (0.4360747, 0.2225045, 0.0139322) (0.3850649, 0.7168786, 0.0971045) (0.1430804, 0.0606169, 0.7141733)

#guard (parse p3).isSome
#guard (parse (ByteArray.mk #[1, 2, 3])).isNone
-- the sRGB profile changes nothing
#guard (srgbTransform? srgb).isNone
-- Display P3 red is outside sRGB: it clips to sRGB red
#guard (srgbTransform? p3).map (·.pixel 255 0 0) == some (255, 0, 0)
-- Display P3 (187, 0, 0) is sRGB (205, 0, 0) after clipping (the WPT wide-gamut files' value)
#guard (srgbTransform? p3).map (fun t => let (r, g, b) := t.pixel 187 0 0; (r ≥ 203 && r ≤ 207, g, b)) == some (true, 0, 0)
-- grey stays grey
#guard (srgbTransform? p3).map (·.pixel 128 128 128) == some (128, 128, 128)

end L4Factoidal.Codec.Icc
