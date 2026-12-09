import Graphics
import GraphicsPrepared
import SVGPath
import SVGCurves
import SVGReferences
import SVGCSS
import SVGDash
import SVGDashUnits
import SVGStroke
import ImageData
import L4Factoidal.WHATWG.URL.PercentDecode
import L4Factoidal.WHATWG.Encoding.Core
-- The `csimp` theorems of `Prim.FloatOfNat` make this module's `Float.ofNat`, `Float.ofInt` and
-- `n.toFloat` calls the fast twins (no decimal parse of 2^53 at each call, Lean 4.33.1): keep
-- this import.
import L4Factoidal.Prim.FloatOfNat
import L4Factoidal.Math.Affine
import L4Factoidal.Tdb2.Format
import L4Factoidal.Rendering.FloatFormat
import L4Factoidal.Rendering.Scene
import L4Factoidal.XML.NamespaceView
import L4Factoidal.Par.Chunked

/- Isolated strict SVG document reader, not SVG Tiny/full conformance.
   XML and expanded names come from the current Factoidal XML implementation.
   Geometry, paint inheritance, viewBox mapping, shader generation and reference
   sampling are Lean computations; hosts only transfer artifacts and pixels. -/
namespace NativeSVG

-- Bounded storage-backed profile, sized from generated 8/16-person scenes.
def maxInputChars : Nat := 1048576
def maxPrimitives : Nat := 49152
/-- Storage floats of one scene: 16 MiB of binary32. A page frame or band holds only the
glyphs near its rows (`WebDocument.nearNodes`), so its data grows with the rows drawn and
the text zoom, not with the page. The writing-systems page on a 3x phone needs at most
1.04 million floats in a band at text zoom 300 and 0.76 million at 450; a band of dense
small text on a 4096-pixel square window, by the same density, about 3 million.
WebGPU guarantees 128 MiB of storage binding and 256 MiB of buffer; the hosts allocate
buffers to size. `RenderPlan.maxSceneFloats` is the same number. -/
def maxDataFloats : Nat := 4194304
def maxInspectorNodes : Nat := 16384
open NativeGraphics
open L4Factoidal.XML
private def svgURI := "http://www.w3.org/2000/svg"
/-- Namespace of the attribute that names a glyph outline in a `GlyphTable`. Only
    `NativeSVGText.lowerDocumentGlyphs` writes it; `WebRender.documentNamespaceTree`
    removes it from page content, and the reader reads it only with a non-empty table. -/
def glyphNS := "urn:x-factoidal:foafnaut:svg-glyph"
/-- Glyph outlines in user units about the glyph origin, as numbers: SVG text lowered
    by `NativeSVGText.lowerDocumentGlyphs` gives its path elements as indexes here,
    and the reader takes the contours with no path data text. -/
abbrev GlyphTable := Array (List L4Factoidal.Rendering.Contour)
/-- The attribute that names entry `i` of the glyph table. -/
def glyphAttribute (i : Nat) : NamespaceAttribute :=
  {name:={namespace_:=some glyphNS,localPart:="glyph"},value:=toString i}
/-- The contours that a path element names in `glyphs`; none with an empty table, with
    no glyph attribute, or with an index outside the table. -/
def glyphOf (glyphs : GlyphTable) (attrs : List NamespaceAttribute) :
    Option (List L4Factoidal.Rendering.Contour) :=
  if glyphs.isEmpty then none else
  match attrs.find? (fun a => a.name.namespace_ == some glyphNS && a.name.localPart == "glyph") with
  | none => none
  | some a => a.value.toNat?.bind (glyphs[·]?)
private def trim (s : String) : String := s.trimAscii.toString
private def error (s : String) : Except String α := .error s
private def need (value : Option α) (message : String) : Except String α :=
  match value with | some x => pure x | none => error message
/-- The JSON string of `s` by five passes of `String.replace`: the reference of `quote`. -/
def quoteRef (s : String) : String :=
  "\"" ++ (s.replace "\\" "\\\\" |>.replace "\"" "\\\"" |>.replace "\n" "\\n" |>.replace "\r" "\\r" |>.replace "\t" "\\t") ++ "\""
/-- The JSON string of `s` in one pass (`quoteRef` is five passes; issue 1398: 772 M
instructions to quote the shader texts at process start). The #guards after `groupedShaderJSON`
compare the two on every shader text. -/
def quote (s : String) : String :=
  (s.foldl (fun acc c =>
    match c with
    | '\\' => acc ++ "\\\\"
    | '"' => acc ++ "\\\""
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | '\t' => acc ++ "\\t"
    | c => acc.push c) (String.push "" '"')).push '"'

#guard ["", "a", "\"", "\\", "a\nb\r\tc", "\\\"\\n", "é😀\n", "\x01x"].all
  fun s => quote s == quoteRef s
private def jsonArray (xs : List String) : String := "[" ++ String.intercalate "," xs ++ "]"
private def pow10 (n : Nat) : Float := (List.range n).foldl (fun x _ => x*10) 1

/-- The same products with no list: `pow10` ran twice for each number read. -/
private def pow10Fast (n : Nat) : Float := Nat.repeat (· * 10) n 1

private theorem pow10_foldl (n : Nat) (x : Float) :
    (List.range n).foldl (fun x _ => x*10) x = Nat.repeat (· * 10) n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih]; rfl

@[csimp] private theorem pow10_eq_fast : @pow10 = @pow10Fast := by
  funext n; exact pow10_foldl n 1

/-- The exponents the number reader takes: any negative exponent of at most two digits (the
reader's digit bound), and positive ones up to 12; a larger positive exponent is past the
magnitude bound of 1,000,000 for every mantissa that is not 0. -/
def exponentAllowed (negative : Bool) (exponent : Nat) : Bool := negative || exponent ≤ 12

/-- Kind: bound. Says: a positive exponent is taken only up to 12. -/
theorem exponentAllowed_positive (e : Nat) : exponentAllowed false e = true ↔ e ≤ 12 := by
  simp [exponentAllowed]

/-- Kind: property. Says: every negative exponent is taken (the round-off numbers that
drawing programs write, `1.13686838e-13`). Does not say: anything about the digit bound,
which the reader checks first (at most two exponent digits). -/
theorem exponentAllowed_negative (e : Nat) : exponentAllowed true e = true := by
  simp [exponentAllowed]

/-- Strict signed decimal/exponent lexer. Relative units and non-finite values
are errors; bounded magnitudes keep this profile within useful f32 precision. -/
def numberReference (input : String) : Except String Float := do
  let s := trim input
  if s.length > 48 then error "numeric token exceeds 48 characters" else do
    let chars := s.toList
    let (negative, chars) := match chars with
      | '-'::rest => (true,rest) | '+'::rest => (false,rest) | _ => (false,chars)
    let (whole,rest) := chars.span Char.isDigit
    let (fraction,rest) := match rest with
      | '.'::tail => tail.span Char.isDigit | _ => ([],rest)
    if whole.isEmpty && fraction.isEmpty then throw s!"invalid SVG number: {s}"
    let (expNegative,expDigits,rest) := match rest with
      | 'e'::tail | 'E'::tail =>
        let (negative,tail) := match tail with
          | '-'::xs => (true,xs) | '+'::xs => (false,xs) | _ => (false,tail)
        let (digits,remaining) := tail.span Char.isDigit
        (negative,digits,remaining)
      | _ => (false,[],rest)
    if !rest.isEmpty then throw s!"invalid SVG number or unsupported unit: {s}"
    if (s.contains 'e' || s.contains 'E') && expDigits.isEmpty then throw "exponent requires digits"
    if whole.length+fraction.length > 24 || expDigits.length > 2 then throw "numeric precision exceeds profile bound"
    let exponent := (String.ofList expDigits).toNat?.getD 0
    -- A positive exponent above 12 is past the magnitude bound anyway. A negative one is
    -- read up to the two digits allowed above: drawing programs write the round-off of
    -- their arithmetic as numbers such as `1.13686838e-13` (BBC News' logo), which are 0
    -- to any pixel; refusing them refused the whole drawing.
    if !exponentAllowed expNegative exponent then throw "numeric exponent exceeds profile bound"
    let integer := Float.ofNat ((String.ofList whole).toNat?.getD 0)
    let decimal := Float.ofNat ((String.ofList fraction).toNat?.getD 0) / pow10 fraction.length
    let unsigned := (integer+decimal) * (if expNegative then 1/pow10 exponent else pow10 exponent)
    let value := if negative then -unsigned else unsigned
    if !value.isFinite || value.abs > 1000000 then throw "numeric magnitude exceeds profile bound"
    return value

/-- `numberReference` for the form `[+-]?digits[.digits]` with at most 24 digits and a
    result in the profile bound, read from the bytes with no list of characters. Any
    other text, including every text that `numberReference` refuses, gives `none`.
    The value is the same expression of the same digit values. Checked against the
    reference by the differential guards below, not by a proof. -/
private def numberSimple? (s : String) : Option Float := Id.run do
  let bytes := s.toUTF8
  if bytes.size == 0 || bytes.size > 26 then return none
  let mut i := 0
  let negative := bytes[0]! == 45
  if bytes[0]! == 45 || bytes[0]! == 43 then i := 1
  let mut whole := 0
  let mut wholeDigits := 0
  for _ in [:bytes.size] do
    unless i < bytes.size && 48 <= bytes[i]! && bytes[i]! <= 57 do break
    whole := whole*10+(bytes[i]!-48).toNat
    wholeDigits := wholeDigits+1
    i := i+1
  let mut fraction := 0
  let mut fractionDigits := 0
  if i < bytes.size && bytes[i]! == 46 then
    i := i+1
    for _ in [:bytes.size] do
      unless i < bytes.size && 48 <= bytes[i]! && bytes[i]! <= 57 do break
      fraction := fraction*10+(bytes[i]!-48).toNat
      fractionDigits := fractionDigits+1
      i := i+1
  if i != bytes.size || wholeDigits+fractionDigits == 0 || wholeDigits+fractionDigits > 24 then return none
  let integer := Float.ofNat whole
  let decimal := Float.ofNat fraction / pow10 fractionDigits
  let unsigned := (integer+decimal) * pow10 0
  let value := if negative then -unsigned else unsigned
  if !value.isFinite || value.abs > 1000000 then return none
  return some value

def number (input : String) : Except String Float :=
  match numberSimple? input with
  | some value => .ok value
  | none => numberReference input

private def sameNumber (text : String) : Bool :=
  match number text,numberReference text with
  | .ok a,.ok b => a.toBits == b.toBits
  | .error a,.error b => a == b
  | _,_ => false
#guard ["0","1","-1","+1","1.","-.5",".5","12.25","-0","+0.0","007","123456789012","0.1","3.14159265358979",
  "999999.9999","1000000","1000000.0001","-1000000","1e3","1E-2","1.5px"," 1","1 ","","-","+",".","-.",
  "1.2.3","12345678901234567890123.4","123456789012345678901234","1234567890123456789012345","--1","1-",
  "0.000000000000000000000001","5.5e","٣"].all sameNumber
#guard (List.range 4000).all fun n =>
  let t := toString n
  sameNumber t && sameNumber ("-" ++ t) && sameNumber ("0." ++ t) && sameNumber (t ++ "." ++ toString (n*7919 % 100000))
-- the round-off of drawing programs is read (as about 0); a large positive exponent is not
#guard ((number "1.13686838e-13").toOption.map fun v => decide (v.abs < 1e-12)) == some true
#guard ((number "-3.55271368e-15").toOption.map fun v => decide (v.abs < 1e-12)) == some true
#guard (number "1e13").toOption.isNone
#guard (number "4.4e-05").toOption.isSome
private def lengthNumber (input : String) : Except String Float :=
  let s := trim input
  number (if s.endsWith "px" then String.ofList (s.toList.take (s.length-2)) else s)
private def numbers (input : String) : Except String (List Float) := do
  let groups := input.splitOn ","
  if groups.any (fun g => (trim g).isEmpty) then throw "empty or trailing numeric list item"
  let parts := groups.flatMap fun g =>
    ((g.replace "\t" " " |>.replace "\n" " " |>.replace "\r" " ").splitOn " ").filter (· != "")
  parts.mapM number

/- Column-vector affine matrices: parent.compose local applies local first.
   Sampling uses the inverse CTM, so nonuniform scale/shear also transform
   local stroke outlines rather than merely scaling a stroke-width scalar. -/
abbrev Transform := L4Factoidal.Math.Affine2 Float
private def floatOps : L4Factoidal.Math.AffineScalarOps Float :=
  .float
private def identityTransform : Transform := L4Factoidal.Math.Affine2.identity floatOps
private def Transform.compose (p q : Transform) : Transform := L4Factoidal.Math.Affine2.compose floatOps p q
private def Transform.det (t : Transform) : Float := L4Factoidal.Math.Affine2.determinant floatOps t
private def Transform.inverse (t : Transform) : Transform :=
  -- A singular CTM paints nothing; its harmless identity record is never painted.
  (L4Factoidal.Math.Affine2.inverse? floatOps t).getD identityTransform
private def Transform.identity (t : Transform) : Bool :=
  t.a == 1 && t.b == 0 && t.c == 0 && t.d == 1 && t.e == 0 && t.f == 0
private def Transform.apply (t : Transform) (x y : Float) : Float × Float :=
  L4Factoidal.Math.Affine2.applyPoint floatOps t x y
/-- `Transform.apply` with the Float operations written out, in the same order: no
    scalar-operations record and no boxed closure per operation. Every sample of the
    CPU raster maps its point into each primitive's space with it. -/
private def Transform.applyFast (t : Transform) (x y : Float) : Float × Float :=
  (t.a*x+t.c*y+t.e,t.b*x+t.d*y+t.f)
@[csimp] private theorem Transform.apply_eq_fast : @Transform.apply = @Transform.applyFast := by
  funext t x y
  rfl
private def checkedTransform (t : Transform) : Except String Transform := do
  let values (m : Transform) := [m.a,m.b,m.c,m.d,m.e,m.f]
  if !(values t).all (fun x => x.isFinite && x.abs <= 1000000000) || !t.det.isFinite then
    throw "transform matrix exceeds finite profile bound"
  if t.det != 0 && !(values t.inverse).all (fun x => x.isFinite && x.abs <= 1000000000) then
    throw "inverse transform exceeds finite profile bound"
  return t
private def transformFunction (name : String) (values : List Float) : Except String Transform := do
  let translate (x y : Float) : Transform := ⟨1,0,0,1,x,y⟩
  let rotate (degrees : Float) : Transform :=
    let angle := degrees*3.141592653589793/180
    ⟨angle.cos,angle.sin,-angle.sin,angle.cos,0,0⟩
  let result ← match name, values with
    | "matrix",[a,b,c,d,e,f] => pure (⟨a,b,c,d,e,f⟩ : Transform)
    | "translate",[x] => pure (translate x 0)
    | "translate",[x,y] => pure (translate x y)
    | "scale",[x] => pure (⟨x,0,0,x,0,0⟩ : Transform)
    | "scale",[x,y] => pure (⟨x,0,0,y,0,0⟩ : Transform)
    | "rotate",[a] => pure (rotate a)
    | "rotate",[a,x,y] => pure ((translate x y).compose (rotate a) |>.compose (translate (-x) (-y)))
    | "skewX",[a] => pure (⟨1,0,(a*3.141592653589793/180).tan,1,0,0⟩ : Transform)
    | "skewY",[a] => pure (⟨1,(a*3.141592653589793/180).tan,0,1,0,0⟩ : Transform)
    | _,_ => throw s!"unsupported transform function/arity: {name}"
  checkedTransform result
private def transformList (source : String) : Except String Transform := do
  let source := trim source
  if source.isEmpty then return identityTransform
  let parts := source.splitOn ")"
  if trim (parts.getLast!) != "" then throw "unterminated/invalid transform list"
  if parts.length > 33 then throw "transform list exceeds 32 functions"
  let mut result : Transform := identityTransform
  for (part,i) in parts.dropLast.zipIdx do
    let part := trim part
    let part := if i > 0 && part.startsWith "," then trim (String.ofList (part.toList.drop 1)) else part
    let [name,args] := part.splitOn "(" | throw "invalid transform syntax"
    let nextTransform ← transformFunction (trim name) (← numbers args)
    result ← checkedTransform (result.compose nextTransform)
  return result

/-- A `transform` attribute value as a matrix; the empty value is the identity.
    `SVGText` reads the transform of the path of a `textPath` with it. -/
def transformOf (source : String) : Except String Transform := transformList source

/-- The transform of an element under `parent`, its CTM below the root mapping.
    SVG Tiny 1.2 §7.7.5: `ref(svg)` and `ref(svg, x, y)` are the whole value. The
    CTM of the element is then the root `viewBox` mapping and the translation by
    x and y, so the local transform is the inverse of `parent` and that
    translation. No user agent transform exists here, so the only effect is to
    leave the transforms of the ancestors out. -/
private def elementTransform (parent : Transform) (source : String) : Except String Transform := do
  let s := trim source
  if !s.startsWith "ref" then return ← transformList s
  let open_ := trim (s.drop 3).toString
  if !open_.startsWith "(" || !open_.endsWith ")" then throw "invalid ref transform syntax"
  let inner := trim ((open_.drop 1).toString.dropEnd 1).toString
  if !inner.startsWith "svg" then throw s!"unsupported ref transform: {source}"
  let rest := trim (inner.drop 3).toString
  let rest := if rest.startsWith "," then (rest.drop 1).toString else rest
  let offset : Transform ← match ← (if (trim rest).isEmpty then pure [] else numbers rest) with
    | [] => pure identityTransform
    | [x,y] => pure ⟨1,0,0,1,x,y⟩
    | _ => throw "ref(svg) takes no number or two numbers"
  if parent.det == 0 then throw "ref(svg) needs an invertible parent transform"
  checkedTransform (parent.inverse.compose offset)

abbrev Color := NativeGraphics.FloatRGB
private def rgb (r g b : Nat) : Color := ⟨Float.ofNat r/255,Float.ofNat g/255,Float.ofNat b/255⟩
private def hex (c : Char) : Option Nat :=
  if c >= '0' && c <= '9' then some (c.toNat-'0'.toNat)
  else if c >= 'a' && c <= 'f' then some (c.toNat-'a'.toNat+10) else none
private def named : List (String × (Nat × Nat × Nat)) := [
  ("black",(0,0,0)),("silver",(192,192,192)),("gray",(128,128,128)),("white",(255,255,255)),
  ("maroon",(128,0,0)),("red",(255,0,0)),("purple",(128,0,128)),("fuchsia",(255,0,255)),
  ("green",(0,128,0)),("lime",(0,255,0)),("olive",(128,128,0)),("yellow",(255,255,0)),
  ("navy",(0,0,128)),("blue",(0,0,255)),("teal",(0,128,128)),("aqua",(0,255,255)),("orange",(255,165,0)),
  ("aliceblue",(240,248,255)),("antiquewhite",(250,235,215)),("aquamarine",(127,255,212)),("azure",(240,255,255)),
  ("beige",(245,245,220)),("bisque",(255,228,196)),("blanchedalmond",(255,235,205)),("blueviolet",(138,43,226)),
  ("brown",(165,42,42)),("burlywood",(222,184,135)),("cadetblue",(95,158,160)),("chartreuse",(127,255,0)),
  ("chocolate",(210,105,30)),("coral",(255,127,80)),("cornflowerblue",(100,149,237)),("cornsilk",(255,248,220)),
  ("crimson",(220,20,60)),("cyan",(0,255,255)),("darkblue",(0,0,139)),("darkcyan",(0,139,139)),
  ("darkgoldenrod",(184,134,11)),("darkgray",(169,169,169)),("darkgreen",(0,100,0)),("darkgrey",(169,169,169)),
  ("darkkhaki",(189,183,107)),("darkmagenta",(139,0,139)),("darkolivegreen",(85,107,47)),("darkorange",(255,140,0)),
  ("darkorchid",(153,50,204)),("darkred",(139,0,0)),("darksalmon",(233,150,122)),("darkseagreen",(143,188,143)),
  ("darkslateblue",(72,61,139)),("darkslategray",(47,79,79)),("darkslategrey",(47,79,79)),("darkturquoise",(0,206,209)),
  ("darkviolet",(148,0,211)),("deeppink",(255,20,147)),("deepskyblue",(0,191,255)),("dimgray",(105,105,105)),
  ("dimgrey",(105,105,105)),("dodgerblue",(30,144,255)),("firebrick",(178,34,34)),("floralwhite",(255,250,240)),
  ("forestgreen",(34,139,34)),("gainsboro",(220,220,220)),("ghostwhite",(248,248,255)),("gold",(255,215,0)),
  ("goldenrod",(218,165,32)),("greenyellow",(173,255,47)),("grey",(128,128,128)),("honeydew",(240,255,240)),
  ("hotpink",(255,105,180)),("indianred",(205,92,92)),("indigo",(75,0,130)),("ivory",(255,255,240)),
  ("khaki",(240,230,140)),("lavender",(230,230,250)),("lavenderblush",(255,240,245)),("lawngreen",(124,252,0)),
  ("lemonchiffon",(255,250,205)),("lightblue",(173,216,230)),("lightcoral",(240,128,128)),("lightcyan",(224,255,255)),
  ("lightgoldenrodyellow",(250,250,210)),("lightgray",(211,211,211)),("lightgreen",(144,238,144)),("lightgrey",(211,211,211)),
  ("lightpink",(255,182,193)),("lightsalmon",(255,160,122)),("lightseagreen",(32,178,170)),("lightskyblue",(135,206,250)),
  ("lightslategray",(119,136,153)),("lightslategrey",(119,136,153)),("lightsteelblue",(176,196,222)),("lightyellow",(255,255,224)),
  ("limegreen",(50,205,50)),("linen",(250,240,230)),("magenta",(255,0,255)),("mediumaquamarine",(102,205,170)),
  ("mediumblue",(0,0,205)),("mediumorchid",(186,85,211)),("mediumpurple",(147,112,219)),("mediumseagreen",(60,179,113)),
  ("mediumslateblue",(123,104,238)),("mediumspringgreen",(0,250,154)),("mediumturquoise",(72,209,204)),("mediumvioletred",(199,21,133)),
  ("midnightblue",(25,25,112)),("mintcream",(245,255,250)),("mistyrose",(255,228,225)),("moccasin",(255,228,181)),
  ("navajowhite",(255,222,173)),("oldlace",(253,245,230)),("olivedrab",(107,142,35)),("orangered",(255,69,0)),
  ("orchid",(218,112,214)),("palegoldenrod",(238,232,170)),("palegreen",(152,251,152)),("paleturquoise",(175,238,238)),
  ("palevioletred",(219,112,147)),("papayawhip",(255,239,213)),("peachpuff",(255,218,185)),("peru",(205,133,63)),
  ("pink",(255,192,203)),("plum",(221,160,221)),("powderblue",(176,224,230)),("rosybrown",(188,143,143)),
  ("royalblue",(65,105,225)),("saddlebrown",(139,69,19)),("salmon",(250,128,114)),("sandybrown",(244,164,96)),
  ("seagreen",(46,139,87)),("seashell",(255,245,238)),("sienna",(160,82,45)),("skyblue",(135,206,235)),
  ("slateblue",(106,90,205)),("slategray",(112,128,144)),("slategrey",(112,128,144)),("snow",(255,250,250)),
  ("springgreen",(0,255,127)),("steelblue",(70,130,180)),("tan",(210,180,140)),("thistle",(216,191,216)),
  ("tomato",(255,99,71)),("turquoise",(64,224,208)),("violet",(238,130,238)),("wheat",(245,222,179)),
  ("whitesmoke",(245,245,245)),("yellowgreen",(154,205,50))]
/-- CSS 2 §18.2 system colours, the system paint of SVG Tiny 1.2 §11.14.1. The values belong
    to the user agent. These are the classic desktop colours. -/
private def systemColors : List (String × Nat × Nat × Nat) :=
  [("activeborder",(212,208,200)),("activecaption",(10,36,106)),("appworkspace",(128,128,128)),
   ("background",(58,110,165)),("buttonface",(212,208,200)),("buttonhighlight",(255,255,255)),
   ("buttonshadow",(128,128,128)),("buttontext",(0,0,0)),("captiontext",(255,255,255)),
   ("graytext",(128,128,128)),("highlight",(10,36,106)),("highlighttext",(255,255,255)),
   ("inactiveborder",(212,208,200)),("inactivecaption",(128,128,128)),
   ("inactivecaptiontext",(212,208,200)),("infobackground",(255,255,225)),("infotext",(0,0,0)),
   ("menu",(212,208,200)),("menutext",(0,0,0)),("scrollbar",(212,208,200)),
   ("threeddarkshadow",(64,64,64)),("threedface",(212,208,200)),("threedhighlight",(255,255,255)),
   ("threedlightshadow",(212,208,200)),("threedshadow",(128,128,128)),("window",(255,255,255)),
   ("windowframe",(0,0,0)),("windowtext",(0,0,0))]

/-- A colour of this reader: hex, comma `rgb()`, named and system colours. The page path
    rewrites the rest of CSS Color 4 to hex before the reader sees it (`SVGCssColour`). -/
private def color (input : String) : Except String Color := do
  let s := (trim input).toLower
  if s.startsWith "#" then
    let digits ← need ((s.toList.drop 1).mapM hex) "invalid hex color"
    match digits with
    | [a,b,c] => return rgb (a*17) (b*17) (c*17)
    | [a,b,c,d,e,f] => return rgb (a*16+b) (c*16+d) (e*16+f)
    | _ => throw "hex colors require 3 or 6 digits"
  else if s.startsWith "rgb(" && s.endsWith ")" then
    let inside := String.ofList (s.toList.drop 4 |>.take (s.length-5))
    let parts := inside.splitOn "," |>.map trim
    if parts.length != 3 then throw "rgb() requires three comma-separated components"
    let percentages := parts.map (·.endsWith "%")
    if percentages.any id && !percentages.all id then throw "mixed rgb() component units unsupported"
    let components ← parts.mapM fun p => do
      let percent := p.endsWith "%"
      let value ← number (if percent then String.ofList (p.toList.take (p.length-1)) else p)
      pure (max 0 (min 1 (value/(if percent then 100 else 255))))
    match components with
    | [r,g,b] => return ⟨r,g,b⟩
    | _ => throw "rgb() component count"
  else
    match (named.find? (fun item => item.1 == s)).orElse
        (fun _ => systemColors.find? (fun item => item.1 == s.toLower)) with
    | some (_,r,g,b) => return rgb r g b
    | none => throw s!"unsupported color: {input}"
abbrev Gradient := L4Factoidal.Rendering.Gradient
abbrev GradientStop := L4Factoidal.Rendering.GradientStop
abbrev GradientRecord := L4Factoidal.Rendering.GradientRecord
inductive Paint where
  | none | solid (color : Color) | current
  /-- A paint server as read from the document, for any primitive. -/
  | gradient (source : Gradient)
  /-- The server lowered for this primitive, at a word offset of the paint table. -/
  | gradientRecord (cursor : Nat) (record : GradientRecord)
  /-- A raster image, as the `image` element gives it. -/
  | image (record : L4Factoidal.Rendering.ImageRecord)
  /-- The image with the word offset of its header in the paint table. -/
  | imageRecord (cursor : Nat) (record : L4Factoidal.Rendering.ImageRecord)
  deriving Repr
inductive FillRule where | nonzero | evenodd
  deriving Repr, BEq
/-- A line has pieces whenever it has a stroke, so only a round cap needs a mark. -/
def LineCap.headerModeBit : LineCap → Nat
  | .round => 1
  | _ => 0
structure Style where
  fill : Paint := .solid (rgb 0 0 0)
  stroke : Paint := .none
  currentColor : Color := rgb 0 0 0
  strokeWidth : Float := 1
  dashArray : List NativeSVGDash.Length := []
  dashOffset : NativeSVGDash.Length := ⟨0,false⟩
  fillOpacity : Float := 1
  strokeOpacity : Float := 1
  visible : Bool := true
  rule : FillRule := .nonzero
  lineCap : LineCap := .butt
  lineJoin : LineJoin := .miter
  miterLimit : Float := 4
  /-- SVG 2 §15.6 `pointer-events` (inherited): which parts of a shape a pointer hits.
      It changes no pixel; `Scene.hitTestWith` reads it. -/
  pointerEvents : String := "visiblePainted"
  deriving Repr
private def attr (attrs : List NamespaceAttribute) (key : String) : Option String :=
  (attrs.find? (fun a => a.name.namespace_.isNone && a.name.localPart == key)).map (·.value)
/-- SVG 2 §8.9: percentage bases belong to the viewport's user space. -/
private structure LengthContext where
  width : Float
  height : Float
private def LengthContext.diagonal (c : LengthContext) : Float :=
  Float.sqrt ((c.width*c.width+c.height*c.height)/2)
private def relativeLength (source : String) (base : Float) : Except String Float := do
  let s := trim source
  if s.endsWith "%" then
    pure ((← number (String.ofList (s.toList.take (s.length-1))))/100*base)
  else lengthNumber s

/-- SVG Tiny 1.2 §10.10 to §10.12 and §10.11.4 (property index, appendix C): the text and font
properties. They are inherited, and only `text` and `textArea` read them. This reader draws
neither (both are refused as unsupported elements), so on any other element these properties
change no pixel: they are read past. The W3C Tiny suite writes them on the `g` around each test's
label text. -/
private def textProperties := ["font-family","font-size","font-style","font-variant","font-weight",
  "text-anchor","display-align","line-increment","text-align"]
/-- The presentation attributes every drawing element may carry. `clip-rule` (SVG 2 §14.3.7)
matters only for a shape inside a `clipPath`; this reader takes it and clips with the
nonzero rule. Icon sets write it on every path (`fill-rule="evenodd" clip-rule="evenodd"`:
GitHub's icons), and refusing it refused the whole drawing. -/
private def common := ["id","fill","stroke","color","fill-opacity","stroke-opacity","stroke-width",
  "stroke-linecap","stroke-linejoin","stroke-miterlimit","fill-rule","stroke-dasharray","stroke-dashoffset",
  "display","visibility","stop-color","stop-opacity","solid-color","solid-opacity","pointer-events","clip-rule"] ++
  textProperties
/-- SVG Tiny 1.2 §11.13 and §11.16: elements that define a paint and draw nothing. -/
private def paintServers := ["linearGradient","radialGradient","solidColor"]
/-- Attributes that say nothing about what is drawn, and that HTML pages put on inline SVG:
accessibility and scripting metadata (WAI-ARIA `role` and `aria-*`; `tabindex` of SVG 2 §8.2;
`focusable` of SVG Tiny 1.2 §13.12.1; `data-*` of SVG 2 §5.9; `lang`; `alt`, which is no SVG
attribute and which pages write on an `svg` as they would on an `img`: lean-lang.org), and
`class`, which only names the element for selectors. The reader reads past them. Before 2026-11-14 each refused
its whole `svg`: every icon of gov.uk (`focusable`), of developer.mozilla.org (`class`) and of
BBC News (`class`, `focusable`, `aria-hidden`). -/
def inertAttribute (name : String) : Bool :=
  name.startsWith "aria-" || name.startsWith "data-" || ["focusable","role","tabindex","lang","class","alt"].contains name ||
  eventHandler name
where
  /-- An event handler content attribute (HTML §8.1.8.1; SVG 2 §15.10: `onload`, `onclick`,
  `onbegin`, ...): the page's scripts read it, and it draws nothing. Before 2026-11-15 an
  `onload` on an `svg` refused the whole drawing (11 WPT reftests drew a blank page). -/
  eventHandler (name : String) : Bool :=
    name.length > 2 && name.startsWith "on" && name.toList.all fun c => c.isLower

private def skipAttribute (tag : String) (a : NamespaceAttribute) : Bool :=
  a.name.namespace_.isNone &&
    ((tag == "svg" && ["category", "icon"].contains a.name.localPart) || inertAttribute a.name.localPart)

private def validateAttrs (tag : String) (attrs : List NamespaceAttribute) (extra : List String) : Except String Unit := do
  for a in attrs do
    -- Inline icons may carry application metadata on the svg element (BBC News).
    if skipAttribute tag a then continue
    if let some uri := a.name.namespace_ then
      if uri == svgURI || (uri == "http://www.w3.org/1999/xlink" && !(["use","linearGradient","radialGradient","image"].contains tag && a.name.localPart == "href")) ||
          (uri == "http://www.w3.org/XML/1998/namespace" && !["lang","space","base","id"].contains a.name.localPart) then
        throw s!"qualified attribute unsupported on {tag}: {a.name.localPart}"
    else if !(common++extra).contains a.name.localPart then throw s!"unsupported attribute on {tag}: {a.name.localPart}"
/-- Namespaces whose elements act or draw in an SVG document (SVG Tiny 1.2: XML Events §15.3
for `listener`; XHTML and MathML content of `foreignObject`). An element in one of them is
refused, not passed over as private data (§23.1). XHTML `link` and `meta` are read before. -/
def behaviourNamespaces : List String :=
  ["http://www.w3.org/2001/xml-events","http://www.w3.org/1999/xhtml","http://www.w3.org/1998/Math/MathML"]

/-- SVG Tiny 1.2 §5.1.2 (`zoomAndPan`): `magnify`, the lacuna value, lets the user zoom and
pan, which the viewer does; the drawing is the same. `disable` asks the viewer to turn zoom and
pan off, which this viewer does not do, so it is refused. The attribute is removed after the
check. -/
def zoomAndPanChecked (attrs : List NamespaceAttribute) : Except String (List NamespaceAttribute) := do
  if let some value := attr attrs "zoomAndPan" then
    if trim value != "magnify" then throw s!"zoomAndPan {trim value}: the viewer does not turn off zoom and pan"
  pure (attrs.filter fun a => !(a.name.namespace_.isNone && a.name.localPart == "zoomAndPan"))

/-- SVG Tiny 1.2 §16 (animation), §15 (scripting and `handler`), §12 (`audio`, `video`,
`animation`): elements whose effect is in time or in script. -/
def timedElements : List String :=
  ["set","animate","animateColor","animateMotion","animateTransform","discard","script","handler",
   "audio","video","animation","listener"]

/-- The first timed or scripted element at or under `node` (SVG namespace, or the XML Events
`listener`), to a depth of `fuel`; a deeper subtree counts as one. -/
def timedElementIn : Nat → NamespaceNode → Option String
  | 0,_ => some "nesting deeper than the check reads"
  | _,.other _ => none
  | fuel+1,.element name _ children =>
    if (name.namespace_ == some svgURI || name.namespace_ == some "http://www.w3.org/2001/xml-events") &&
        timedElements.contains name.localPart then some name.localPart
    else children.findSome? (timedElementIn fuel)

/-- SVG Tiny 1.2 §5.1.2 (and SVG 1.1 §5.1.2): `version` and `baseProfile` on an `svg`
element name the language version and the profile the author wrote for. They do not change
how the content is drawn. A known label is checked and then removed, so no later step can
read it; an unknown label is refused with a named reason.
Values: `version` 1.0, 1.1, 1.2 (SVG 1.x) and 2.0; `baseProfile` none, tiny, basic, full. -/
def profileLabel (a : NamespaceAttribute) : Bool :=
  a.name.namespace_.isNone && (a.name.localPart == "version" || a.name.localPart == "baseProfile")

def profileLabelsChecked (attrs : List NamespaceAttribute) : Except String Unit := do
  if let some version := attr attrs "version" then
    if !["1.0","1.1","1.2","2.0"].contains (trim version) then throw "unsupported SVG version label"
  if let some profile := attr attrs "baseProfile" then
    if !["none","tiny","basic","full"].contains (trim profile) then throw "unsupported SVG baseProfile label"

def profileLabelsRemoved (attrs : List NamespaceAttribute) : Except String (List NamespaceAttribute) := do
  profileLabelsChecked attrs
  pure (attrs.filter fun a => !profileLabel a)

/-- An admitted root keeps exactly its other attributes: the later steps read the same list as
for the same element written without `version` and `baseProfile`. -/
theorem profileLabelsRemoved_ok (attrs rest : List NamespaceAttribute)
    (h : profileLabelsRemoved attrs = .ok rest) : rest = attrs.filter fun a => !profileLabel a := by
  unfold profileLabelsRemoved at h
  cases hc : profileLabelsChecked attrs with
  | error e => simp [hc, bind, Except.bind] at h
  | ok u => simp [hc, bind, Except.bind, pure, Except.pure] at h; exact h.symm

/-- Removal is complete: no label is left. -/
theorem profileLabelsRemoved_none (attrs rest : List NamespaceAttribute)
    (h : profileLabelsRemoved attrs = .ok rest) : ∀ a ∈ rest, profileLabel a = false := by
  intro a ha
  rw [profileLabelsRemoved_ok attrs rest h, List.mem_filter] at ha
  simpa using ha.2

/-- Adding a label to an element changes nothing but the check: with a known value, the list
that the drawing steps read is the list of the element without it. -/
theorem profileLabelsRemoved_cons (label : NamespaceAttribute) (attrs rest : List NamespaceAttribute)
    (hl : profileLabel label = true) (h : profileLabelsRemoved (label :: attrs) = .ok rest) :
    rest = attrs.filter fun a => !profileLabel a := by
  rw [profileLabelsRemoved_ok _ _ h, List.filter_cons]
  simp [hl]

#print axioms profileLabelsRemoved_cons

/-- An unqualified application metadata attribute on an SVG viewport leaves the
validation of every other attribute unchanged, including any rejection. -/
private theorem validateAttrs_svg_metadata (key value : String) (attrs : List NamespaceAttribute)
    (extra : List String) (metadata : key = "category" ∨ key = "icon") :
    validateAttrs "svg" ({ name := { namespace_ := none, localPart := key }, value } :: attrs)
      extra = validateAttrs "svg" attrs extra := by
  have skip : skipAttribute "svg" { name := { namespace_ := none, localPart := key }, value } = true := by
    rcases metadata with rfl | rfl <;> simp [skipAttribute]
  simp [validateAttrs, List.forIn_cons, skip]

#print axioms validateAttrs_svg_metadata

private def cssProperties := (common.filter (· != "id")) ++ ["opacity","overflow"]
/-- SVG 2 §9.2 geometry properties of this reader's shapes: presentation attributes that a
    style sheet or `style` may set. Each is checked where it applies (the element's own
    attribute list), so a rule naming `r` for every element does not refuse a `rect`. -/
private def geometryProperties := ["cx","cy","r","rx","ry","x","y"]
private def sheetProperties := cssProperties ++ ["width","height"] ++ geometryProperties
private def displaySuppressed (attrs : List NamespaceAttribute) : Bool :=
  (attr attrs "display").any (fun value => (trim value).toLower == "none")
private def cssAttribute (d : NativeSVGCSS.Declaration) : NamespaceAttribute :=
  {name:={namespace_:=none,localPart:=d.property},value:=d.value}
private def applyCSSWith (validate : NativeSVGCSS.Declaration → Except String Unit) (rules : List NativeSVGCSS.Rule)
    (tag : String) (attrs : List NamespaceAttribute) (nested : Bool := false) : Except String (List NamespaceAttribute) := do
  -- geometry properties cascade only on the element types that support them
  let geometry := match tag with
    | "rect" => ["x","y","width","height","rx","ry"]
    | "circle" => ["cx","cy","r"]
    | "ellipse" => ["cx","cy","rx","ry"]
    | _ => []
  let cascaded := fun (name : String) => cssProperties.contains name || geometry.contains name
  let presentation := attrs.filterMap fun a =>
    if a.name.namespace_.isNone && cascaded a.name.localPart then
      some ({property:=a.name.localPart,value:=a.value} : NativeSVGCSS.Declaration) else none
  let inlineStyle ← NativeSVGCSS.parseDeclarations sheetProperties ((attr attrs "style").getD "")
  let ignoredDimension := fun (d : NativeSVGCSS.Declaration) =>
    (["use","symbol"].contains tag || (tag == "svg" && nested)) && ["width","height"].contains d.property
  -- a geometry property of another element (`r` on a `rect`) does not apply here
  let otherGeometry := fun (d : NativeSVGCSS.Declaration) => geometryProperties.contains d.property && !geometry.contains d.property
  let inlineStyle := inlineStyle.filter (fun d => !ignoredDimension d && !otherGeometry d)
  let rules := rules.map fun rule => {rule with declarations:=rule.declarations.filter (fun d => !ignoredDimension d && !otherGeometry d)}
  -- the words of `class`, split at ASCII white space (DOM §4.9 "ordered set parser")
  let classes := (((attr attrs "class").getD "").map fun c => if c.isWhitespace then ' ' else c).splitOn " " |>.filter (!·.isEmpty)
  let winning ← NativeSVGCSS.cascade validate tag presentation rules inlineStyle classes (NativeSVGReferences.elementId attrs)
  -- `rx: auto` and `ry: auto` (SVG 2 §10.2, §10.4): as if the attribute were absent, so the
  -- radius takes the other one
  let winning := winning.filter fun d => !(["rx","ry"].contains d.property && (trim d.value).toLower == "auto")
  pure (attrs.filter (fun a => !(a.name.namespace_.isNone && (cascaded a.name.localPart || a.name.localPart=="style"))) ++ winning.map cssAttribute)

/-- Document data that a paint reference needs. -/
private structure PaintContext where
  references : NativeSVGReferences.Index
  rules : List NativeSVGCSS.Rule
  document : NamespaceNode
  images : NativeImage.Store := {}
  /-- Glyph outlines that path elements name (`glyphOf`); empty for author SVG. -/
  glyphs : GlyphTable := #[]

/-- Attributes of an element that a paint server depends on, after the cascade.
    Values are checked where they are read, so that an unrelated property of an
    ancestor does not refuse the paint. -/
private def serverAttrs (paints : PaintContext) (tag : String) (attrs : List NamespaceAttribute) :
    Except String (List NamespaceAttribute) :=
  applyCSSWith (fun _ => pure ()) paints.rules tag attrs

/-- Attributes of the SVG ancestors of the element at `path`, nearest first. A
    paint server takes inherited values from where it stands, not from where it
    is used (SVG Tiny 1.2 §6.7). -/
private def ancestorAttrs (paints : PaintContext) (path : List Nat) :
    Except String (List (List NamespaceAttribute)) := do
  let mut node := paints.document
  let mut chain : List (List NamespaceAttribute) := []
  for index in path do
    match node with
    | .other _ => throw "paint server path enters a non-element"
    | .element name attrs children =>
      if name.namespace_ == some svgURI then
        chain := (← serverAttrs paints name.localPart attrs) :: chain
      else chain := []
      let some child := children[index]? | throw "paint server path is outside the document"
      node := child
  return chain

/-- The `color` property: inherited, with black as this reader's initial value. -/
private def computedColor : List (List NamespaceAttribute) → Except String Color
  | [] => pure (rgb 0 0 0)
  | attrs::rest =>
    match attr attrs "color" with
    | none => computedColor rest
    | some value =>
      if ["inherit","currentcolor"].contains (trim value).toLower then computedColor rest
      else color value

/-- A property that does not inherit unless its value is `inherit`. -/
private def computedProperty (key : String) (initial : α)
    (read : String → List (List NamespaceAttribute) → Except String α) :
    List (List NamespaceAttribute) → Except String α
  | [] => pure initial
  | attrs::rest =>
    match attr attrs key with
    | none => pure initial
    | some value =>
      if trim value == "inherit" then computedProperty key initial read rest
      else read value (attrs::rest)

private def paintColor (source : String) (chain : List (List NamespaceAttribute)) : Except String Color :=
  if (trim source).toLower == "currentcolor" then computedColor chain else color source
private def paintOpacity (source : String) (_ : List (List NamespaceAttribute)) : Except String Float := do
  return max 0 (min 1 (← number source))
private def renderingColor (c : Color) : L4Factoidal.Rendering.Color := ⟨c.r,c.g,c.b⟩

/-- SVG Tiny 1.2 §11.16: a number or a percentage; clamping is in `normalizeStops`. -/
private def stopOffset (source : Option String) : Except String Float := do
  let some source := source | return 0
  let s := trim source
  if s.endsWith "%" then
    return (← number (String.ofList (s.toList.take (s.length-1))))/100
  number s

private def readStops (paints : PaintContext) (chain : List (List NamespaceAttribute))
    (children : List NamespaceNode) : Except String (List GradientStop) := do
  let mut stops : Array GradientStop := #[]
  for child in children do
    let .element name raw _ := child | continue
    if name.namespace_ != some svgURI || name.localPart != "stop" then continue
    if stops.size >= L4Factoidal.Rendering.maxGradientStops then
      throw s!"gradient stop count exceeds {L4Factoidal.Rendering.maxGradientStops}"
    let attrs ← serverAttrs paints "stop" raw
    let own := attrs::chain
    stops := stops.push {
      offset := ← stopOffset (attr attrs "offset")
      color := renderingColor (← computedProperty "stop-color" (rgb 0 0 0) paintColor own)
      opacity := ← computedProperty "stop-opacity" 1 paintOpacity own }
  return L4Factoidal.Rendering.normalizeStops stops.toList

private structure ServerLink where
  entry : NativeSVGReferences.Entry
  tag : String
  attrs : List NamespaceAttribute
  children : List NamespaceNode

/-- SVG Tiny 1.2 §11.15: the gradient, then the gradients its `xlink:href` chain
    names. A target that is not a gradient ends the chain; a cycle is refused. -/
private def gradientChain (paints : PaintContext) (start : String) : Except String (List ServerLink) := do
  let mut links : Array ServerLink := #[]
  let mut seen : List String := []
  let mut next := some start
  for _ in [:33] do
    let some id := next | return links.toList
    if seen.contains id then throw s!"gradient xlink:href cycle at {id}"
    seen := id::seen
    let some entry := paints.references.get? id | return links.toList
    let .element name raw children := entry.node | return links.toList
    if name.namespace_ != some svgURI || !["linearGradient","radialGradient"].contains name.localPart then
      return links.toList
    let attrs ← serverAttrs paints name.localPart raw
    let extra := ["x1","y1","x2","y2","cx","cy","r","gradientUnits","gradientTransform","href"] ++
      (if (attr attrs "spreadMethod").any (trim · == "pad") then ["spreadMethod"] else [])
    validateAttrs name.localPart attrs extra
    links := links.push {entry,tag:=name.localPart,attrs,children}
    next := match NativeSVGReferences.href attrs with
      | none => none
      | some source => (NativeSVGReferences.fragment source paints.references.documentURL entry.parentBase).toOption.join
  throw "gradient xlink:href chain exceeds 32"

/-- SVG Tiny 1.2 §11.15: a percentage is of the viewport in user space, and of
    the bounding box (where 100% is 1) in bounding box units. -/
private def gradientLength (lengths : LengthContext) (boundingBox : Bool) (key source : String) : Except String Float := do
  let base := if ["x1","x2","cx"].contains key then lengths.width
    else if ["y1","y2","cy"].contains key then lengths.height else lengths.diagonal
  relativeLength source (if boundingBox then 1 else base)

private def readGradient (lengths : LengthContext) (paints : PaintContext)
    (fallback : L4Factoidal.Rendering.FallbackPaint) (id : String) : Except String Gradient := do
  let links ← gradientChain paints id
  let some first := links.head? | throw "paint server is not a gradient"
  let value := fun (key : String) => links.findSome? (attr ·.attrs key)
  let units := (value "gradientUnits").map trim |>.getD "objectBoundingBox"
  if !["objectBoundingBox","userSpaceOnUse"].contains units then
    throw s!"unsupported attribute on {first.tag}: gradientUnits"
  let boundingBox := units == "objectBoundingBox"
  -- A coordinate comes only from a gradient of the same kind.
  let coordinate := fun (key fallback : String) =>
    gradientLength lengths boundingBox key
      ((links.filter (·.tag == first.tag) |>.findSome? (attr ·.attrs key)).getD fallback)
  let shape ← if first.tag == "linearGradient" then
      pure (L4Factoidal.Rendering.GradientShape.linear (← coordinate "x1" "0%") (← coordinate "y1" "0%")
        (← coordinate "x2" "100%") (← coordinate "y2" "0%"))
    else do
      let r ← coordinate "r" "50%"
      if r < 0 then throw "negative radialGradient r"
      pure (.radial (← coordinate "cx" "50%") (← coordinate "cy" "50%") r)
  let transform ← checkedTransform (← transformList ((value "gradientTransform").getD ""))
  -- The first gradient of the chain that has stops gives all of them.
  let holder := links.find? fun link => link.children.any fun
    | .element name _ _ => name.namespace_ == some svgURI && name.localPart == "stop"
    | _ => false
  let stops ← match holder with
    | none => pure []
    | some link => do
      let ancestors ← ancestorAttrs paints link.entry.path
      readStops paints (link.attrs::ancestors) link.children
  return {shape,boundingBoxUnits:=boundingBox,transform,stops,fallback}

/-- SVG Tiny 1.2 §11.13: a solid colour is a one-stop gradient in user space. -/
private def readSolidColor (paints : PaintContext) (entry : NativeSVGReferences.Entry)
    (raw : List NamespaceAttribute) : Except String Gradient := do
  let attrs ← serverAttrs paints "solidColor" raw
  let own := attrs :: (← ancestorAttrs paints entry.path)
  return {shape:=.linear 0 0 1 0,boundingBoxUnits:=false,stops:=[{
    offset:=0
    color:=renderingColor (← computedProperty "solid-color" (rgb 0 0 0) paintColor own)
    opacity:=← computedProperty "solid-opacity" 1 paintOpacity own}]}

/-- CSS Color 4 §6.2 `transparent` as a paint: a one-stop gradient of opacity 0 in user
    space (as `solidColor` is read). It draws nothing and, unlike `none`, it is a paint: a
    shape painted with it takes pointer events under `painted` (SVG 2 §15.6). -/
private def transparentPaint : Gradient :=
  {shape:=.linear 0 0 1 0,boundingBoxUnits:=false,stops:=[{offset:=0,color:=renderingColor (rgb 0 0 0),opacity:=0}]}

/-- Percent-decode fragment bytes exactly once, then UTF-8 decode without BOM (URL Standard
§1.3 "percent-decode", Encoding Standard §6 "UTF-8 decode without BOM"): malformed percent
escapes stay literal, `+` is not a space, and UTF-8 errors become U+FFFD. -/
private def paintFragmentId (fragment : String) : String :=
  L4Factoidal.WHATWG.Encoding.utf8DecodeWithoutBOM (L4Factoidal.WHATWG.URL.percentDecode fragment.toUTF8)

#guard paintFragmentId "%66%6f%6f" == "foo"
#guard paintFragmentId "%C3%A9" == "é"
#guard paintFragmentId "%25ZZ" == "%ZZ"
#guard paintFragmentId "%ZZ" == "%ZZ"
#guard paintFragmentId "a+b" == "a+b"
#guard paintFragmentId "%E2%82" == "�"
#guard paintFragmentId "%E2%82A" == "�A"
#guard paintFragmentId "%E0%80%80" == "���"
#guard paintFragmentId "%EF%BB%BF" == "\ufeff"

/-- Raw fragment syntax supported by this CSS URL reader. Validate before percent
decoding so encoded spaces may identify an element without admitting whitespace,
quotes, parentheses or backslashes into an unquoted CSS URL token. Quoted targets
retain the same restricted profile. -/
private def paintFragmentSyntax (fragment : String) : Bool :=
  fragment.toList.all fun c =>
    (c.isAlphanum && c.toNat < 128) || ['_','-',':','.','%'].contains c ||
      (c.toNat >= 128 && !c.isWhitespace)

#guard paintFragmentSyntax "foo%20bar"
#guard paintFragmentSyntax "%C3%A9"
#guard !paintFragmentSyntax "foo bar"
#guard !paintFragmentSyntax "foo\"bar"
#guard !paintFragmentSyntax "foo'bar"
#guard !paintFragmentSyntax "foo\\bar"
#guard !paintFragmentSyntax "foo(bar"

private def readPaint (lengths : LengthContext) (paints : PaintContext) (source : String) : Except String Paint := do
  let s := trim source
  if s.startsWith "url(" then
    let pieces := s.splitOn ")"
    let [target, fallback] := pieces | throw "unsupported paint URL syntax"
    let target := trim (String.ofList (target.toList.drop 4))
    let target := if (target.startsWith "\"" && target.endsWith "\"") ||
        (target.startsWith "'" && target.endsWith "'") then
        String.ofList (target.toList.drop 1 |>.take (target.length-2)) else target
    if !target.startsWith "#" || target.length < 2 then throw "external/unsupported paint URL"
    let rawId := String.ofList (target.toList.drop 1)
    if !paintFragmentSyntax rawId then throw "unsupported paint fragment syntax/encoding"
    let id := paintFragmentId rawId
    let fallback := trim fallback
    let fallbackPaint : Paint ←
      if fallback.isEmpty || fallback.toLower == "none" then pure .none
      else if fallback.toLower == "currentcolor" then pure .current
      else Paint.solid <$> color fallback
    let rendered : L4Factoidal.Rendering.FallbackPaint := match fallbackPaint with
      | .current => .current
      | .solid c => .solid (renderingColor c)
      | _ => .none
    -- §11.3: a target that is not a paint server gives the fallback.
    match paints.references.get? id with
    | some entry =>
      match entry.node with
      | .element name raw _ =>
        if name.namespace_ != some svgURI || !paintServers.contains name.localPart then pure fallbackPaint
        else if name.localPart == "solidColor" then
          pure (.gradient {← readSolidColor paints entry raw with fallback:=rendered})
        else pure (.gradient (← readGradient lengths paints rendered id))
      | _ => pure fallbackPaint
    | none => pure fallbackPaint
  else if s.toLower == "none" then pure .none
  else if s.toLower == "currentcolor" then pure .current
  else if s.toLower == "transparent" then pure (.gradient transparentPaint)
  else Paint.solid <$> color s
private def inheritedNumber (lengths : LengthContext) (attrs : List NamespaceAttribute) (key : String) (old : Float) : Except String Float :=
  match attr attrs key with
  | none => pure old
  | some value => if trim value == "inherit" then pure old else
      if key == "stroke-width" then relativeLength value lengths.diagonal else number value
private def dashArray (lengths : LengthContext) (source : String) : Except String (List NativeSVGDash.Length) := do
  if trim source == "none" then return []
  let groups := source.splitOn ","
  if groups.any (fun g => (trim g).isEmpty) then throw "empty dash list item"
  let tokens := groups.flatMap (fun g => (g.splitOn " " |>.flatMap (·.splitOn "\t") |>.flatMap (·.splitOn "\n") |>.flatMap (·.splitOn "\r")).filter (· != ""))
  if tokens.isEmpty then throw "empty dash list"
  if tokens.length > 64 then throw "dash pattern exceeds 64 entries"
  NativeSVGDash.normalizeLengths (← tokens.mapM fun token => do
    pure {value:= ← relativeLength token lengths.diagonal,percentage:=(trim token).endsWith "%"})
/-- SVG 2 §15.6: the values of `pointer-events` for SVG elements. -/
def pointerEventsValues : List String :=
  ["auto","bounding-box","visiblePainted","visibleFill","visibleStroke","visible","painted","fill","stroke","all","none"]
private def readStyle (lengths : LengthContext) (paints : PaintContext) (attrs : List NamespaceAttribute) (parent : Style) : Except String Style := do
  let mut style := parent
  if let some value := attr attrs "color" then
    if !["inherit","currentcolor"].contains (trim value).toLower then style := {style with currentColor:= ← color value}
  if let some value := attr attrs "fill" then
    if trim value != "inherit" then style := {style with fill:= ← readPaint lengths paints value}
  if let some value := attr attrs "stroke" then
    if trim value != "inherit" then style := {style with stroke:= ← readPaint lengths paints value}
  if let some value := attr attrs "stroke-dasharray" then
    if trim value != "inherit" then
      style := {style with dashArray:= ← dashArray lengths value}
  if let some value := attr attrs "stroke-dashoffset" then
    if trim value != "inherit" then
      match relativeLength value lengths.diagonal with
      | .ok offset => style := {style with dashOffset:={value:=offset,percentage:=(trim value).endsWith "%"}}
      | .error _ => throw s!"unsupported stroke-dashoffset: {value}"
  if let some value := attr attrs "visibility" then
    match (trim value).toLower with
    | "inherit" => pure ()
    | "visible" => style := {style with visible:=true}
    | "hidden" | "collapse" => style := {style with visible:=false}
    | _ => throw s!"unsupported visibility: {value}"
  if let some value := attr attrs "pointer-events" then
    let v := trim value
    if v != "inherit" then
      match pointerEventsValues.find? (·.toLower == v.toLower) with
      | some known => style := {style with pointerEvents:=known}
      | none => throw s!"unsupported pointer-events: {value}"
  let width ← inheritedNumber lengths attrs "stroke-width" parent.strokeWidth
  if width < 0 then throw "negative stroke-width"
  let fillOpacity ← inheritedNumber lengths attrs "fill-opacity" parent.fillOpacity
  let strokeOpacity ← inheritedNumber lengths attrs "stroke-opacity" parent.strokeOpacity
  style := {style with strokeWidth:=width,fillOpacity:=max 0 (min 1 fillOpacity),strokeOpacity:=max 0 (min 1 strokeOpacity)}
  if let some value := attr attrs "fill-rule" then
    match trim value with
    | "inherit" => pure () | "nonzero" => style := {style with rule:=.nonzero}
    | "evenodd" => style := {style with rule:=.evenodd} | _ => throw "unsupported fill-rule"
  if let some value := attr attrs "stroke-linecap" then
    match trim value with
    | "inherit" => pure () | "butt" => style := {style with lineCap:=.butt}
    | "round" => style := {style with lineCap:=.round}
    | "square" => style := {style with lineCap:=.square}
    | _ => throw s!"unsupported stroke-linecap: {value}"
  if let some value := attr attrs "stroke-linejoin" then
    match trim value with
    | "inherit" => pure () | "miter" => style := {style with lineJoin:=.miter}
    | "round" => style := {style with lineJoin:=.round}
    | "bevel" => style := {style with lineJoin:=.bevel}
    | _ => throw s!"unsupported stroke-linejoin: {value}"
  if let some value := attr attrs "stroke-miterlimit" then
    if trim value != "inherit" then
      -- SVG Tiny 1.2 §11.4: the value is a number of at least 1.
      match number value with
      | .ok limit => if limit >= 1 then style := {style with miterLimit:=limit}
                     else throw s!"unsupported stroke-miterlimit: {value}"
      | .error _ => throw s!"unsupported stroke-miterlimit: {value}"
  return style
private def applyCSS (lengths : LengthContext) (paints : PaintContext) (rules : List NativeSVGCSS.Rule)
    (tag : String) (attrs : List NamespaceAttribute) (nested : Bool := false) : Except String (List NamespaceAttribute) :=
  let validate := fun (d : NativeSVGCSS.Declaration) => do
    if d.property == "opacity" then let _ ← number d.value; pure ()
    else if d.property == "overflow" then
      if !["hidden","visible","scroll","auto"].contains (trim d.value) then throw "unsupported overflow"
    else if ["width","height"].contains d.property then
      if tag == "rect" then
        let value ← relativeLength d.value 1
        if value < 0 then throw "negative rectangle dimensions"
      else throw "unsupported CSS geometry property"
    else if geometryProperties.contains d.property then
      if ["rx","ry"].contains d.property && (trim d.value).toLower == "auto" then pure ()
      else let _ ← relativeLength d.value 1; pure ()
    else let _ ← readStyle lengths paints [cssAttribute d] {}; pure ()
  applyCSSWith validate rules tag attrs nested

private def geometryNumber (lengths : LengthContext) (attrs : List NamespaceAttribute) (key : String) (fallback : Float := 0) : Except String Float :=
  match attr attrs key with | none => pure fallback | some s => relativeLength s (if ["x","x1","x2","cx","width","rx"].contains key then lengths.width
    else if ["y","y1","y2","cy","height","ry"].contains key then lengths.height else lengths.diagonal)
inductive Geometry (contourType : Type := NativeSVGPath.Contour) where
  | rect (x y width height : Float)
  | circle (cx cy radius : Float)
  | ellipse (cx cy rx ry : Float)
  | line (x1 y1 x2 y2 : Float)
  | polygon (points : List Point)
  | path (contours : List contourType)
  deriving Repr
abbrev BackendGeometry := Geometry NativeSVGPath.LinearContour

def Geometry.rectRecordTag : Nat := 1
def Geometry.circleRecordTag : Nat := 2
def Geometry.ellipseRecordTag : Nat := 3
def Geometry.lineRecordTag : Nat := 4
def Geometry.polygonRecordTag : Nat := 5
def Geometry.pathRecordTag : Nat := 6
def Geometry.recordTagCount : BackendGeometry → Nat × Nat
  | .rect .. => (rectRecordTag,0)
  | .circle .. => (circleRecordTag,0)
  | .ellipse .. => (ellipseRecordTag,0)
  | .line .. => (lineRecordTag,0)
  | .polygon points => (polygonRecordTag,points.length)
  | .path contours => (pathRecordTag,(NativeSVGPath.edges contours).length)

/-- Count of fill edges, with no list of edges: each contour closes, so it has one
edge for each point. -/
def edgeCount (contours : List NativeSVGPath.LinearContour) : Nat :=
  contours.foldl (fun n c => n + c.points.length) 0

private theorem edgeCount_go (contours : List NativeSVGPath.LinearContour) (k : Nat) :
    contours.foldl (fun n c => n + c.points.length) k = k + (NativeSVGPath.edges contours).length := by
  induction contours generalizing k with
  | nil => simp [NativeSVGPath.edges]
  | cons c cs ih =>
    simp only [List.foldl_cons]
    rw [ih]
    simp only [NativeSVGPath.edges, List.flatMap_cons, List.length_append, List.length_zip,
      List.length_drop, List.length_take]
    simp only [NativeSVGPath.edges] at ih
    have : min c.points.length (c.points.length - 1 + min 1 c.points.length) = c.points.length := by
      cases c.points.length <;> omega
    omega

theorem edges_length (contours : List NativeSVGPath.LinearContour) :
    (NativeSVGPath.edges contours).length = edgeCount contours := by
  simp only [edgeCount]; rw [edgeCount_go]; omega

private def Geometry.recordTagCountFast : BackendGeometry → Nat × Nat
  | .rect .. => (Geometry.rectRecordTag,0)
  | .circle .. => (Geometry.circleRecordTag,0)
  | .ellipse .. => (Geometry.ellipseRecordTag,0)
  | .line .. => (Geometry.lineRecordTag,0)
  | .polygon points => (Geometry.polygonRecordTag,points.length)
  | .path contours => (Geometry.pathRecordTag,edgeCount contours)

@[csimp] private theorem Geometry.recordTagCount_eq_fast :
    @Geometry.recordTagCount = @Geometry.recordTagCountFast := by
  funext g; cases g <;> simp [Geometry.recordTagCount, Geometry.recordTagCountFast, edges_length]

/-- An exact rectangular clip in its own Float coordinate frame. SVG 2 §8
    viewport clipping is tested through the inverse CTM, never a world AABB. -/
structure ClipRect where
  x : Float
  y : Float
  width : Float
  height : Float
  transform : Transform := identityTransform
  deriving Repr

def ClipRect.lowerUnder (parent : Transform) (clip : ClipRect) : ClipRect :=
  {clip with transform:=parent.compose clip.transform}

/-- Zero-area or singular clips have empty coverage. Invalid numeric values
    also cannot produce coverage or a divide by zero. -/
def ClipRect.valid (clip : ClipRect) : Bool :=
  let inverse := clip.transform.inverse
  [clip.x,clip.y,clip.width,clip.height,clip.transform.a,clip.transform.b,
    clip.transform.c,clip.transform.d,clip.transform.e,clip.transform.f].all
      (fun value => value.isFinite && value.abs <= 1000000000) &&
    clip.width > 0 && clip.height > 0 && clip.transform.det != 0 &&
    [inverse.a,inverse.b,inverse.c,inverse.d,inverse.e,inverse.f].all
      (fun value => value.isFinite && value.abs <= 1000000000)

def ClipRect.contains (clip : ClipRect) (x y : Float) : Bool :=
  if !clip.valid then false else
    let point := clip.transform.inverse.apply x y
    clip.x <= point.1 && point.1 <= clip.x+clip.width &&
      clip.y <= point.2 && point.2 <= clip.y+clip.height

structure Primitive (contourType : Type := NativeSVGPath.Contour) where
  geometry : Geometry contourType
  style : Style
  opacity : Float := 1
  transform : Transform := identityTransform
  dashParts : Option (List NativeSVGStroke.Piece) := none
  /-- Ordered enclosing SVG group IDs; `none` records an anonymous group.
      Geometry and transforms are still lowered to painter-ordered leaves. -/
  groupPath : List (Option String) := []
  clips : List ClipRect := []
  pathLength : Option Float := none
  /-- The source path of the SVG element that painted it (child indices from the root
      of the document the reader was given), for hit testing: a `use` instance is its
      `use` element. Not drawn. -/
  element : List Nat := []
  opacityScopes : List L4Factoidal.Rendering.OpacityScope := []
  deriving Repr

abbrev BackendPrimitive := Primitive NativeSVGPath.LinearContour

def Primitive.lowerUnder (parent : Transform) (groups : List (Option String))
    (primitive : Primitive) : Primitive := Id.run do
  let transformed := {primitive with
    transform := parent.compose primitive.transform
    clips := primitive.clips.map (ClipRect.lowerUnder parent)}
  return {transformed with groupPath := groups ++ primitive.groupPath}

theorem Primitive.lowerUnder_preserves_rendering_data (parent : Transform)
    (groups : List (Option String)) (items : List Primitive) :
    (items.map (Primitive.lowerUnder parent groups)).map
      (fun p => (p.geometry, p.style, p.opacity, p.transform, p.dashParts)) =
    items.map (fun p =>
      (p.geometry, p.style, p.opacity, parent.compose p.transform, p.dashParts)) := by
  simp [Primitive.lowerUnder]

theorem Primitive.lowerUnder_records_group_path (parent : Transform)
    (groups : List (Option String)) (primitive : Primitive) :
    (Primitive.lowerUnder parent groups primitive).groupPath = groups ++ primitive.groupPath := by
  simp [Primitive.lowerUnder]

def Primitive.addClip (clip : ClipRect) (primitive : Primitive) : Primitive :=
  {primitive with clips:=clip :: primitive.clips}

theorem Primitive.lowerUnder_clip_frames (parent : Transform)
    (groups : List (Option String)) (primitive : Primitive) :
    (primitive.lowerUnder parent groups).clips =
      primitive.clips.map (ClipRect.lowerUnder parent) := by
  simp [Primitive.lowerUnder]

/- Retained SVG tree. Transforms remain local here and are composed only in the
   compatibility lowering used by the current flat renderer. -/
inductive DisplayNode where
  | paint (primitive : Primitive)
  | group (id : Option String) (transform : Transform) (children : List DisplayNode)
  | clipped (id : Option String) (contentTransform : Transform) (clip : ClipRect) (children : List DisplayNode)
  deriving Repr

/-- Every painted leaf belongs to the element at `owner` (the `use` element of an
    instance). Nothing drawn changes. -/
def DisplayNode.ownedBy (owner : List Nat) : DisplayNode → DisplayNode
  | .paint p =>
    let scopes := p.opacityScopes.map fun scope => {scope with instances := owner :: scope.instances}
    .paint {p with element := owner, opacityScopes := scopes}
  | .group id t children => .group id t (children.map (DisplayNode.ownedBy owner))
  | .clipped id t clip children => .clipped id t clip (children.map (DisplayNode.ownedBy owner))
termination_by n => sizeOf n

/-- Add an enclosing group to each primitive, preserving painter order and
the existing transform and clip hierarchy. An opaque group needs no scope. -/
def DisplayNode.withOpacityScope (scope : L4Factoidal.Rendering.OpacityScope) :
    DisplayNode → DisplayNode
  | .paint p => .paint {p with opacityScopes := scope :: p.opacityScopes}
  | .group id t children => .group id t (children.map (DisplayNode.withOpacityScope scope))
  | .clipped id t clip children => .clipped id t clip (children.map (DisplayNode.withOpacityScope scope))
termination_by node => sizeOf node

mutual
  def DisplayNode.paintCount : DisplayNode → Nat
    | .paint _ => 1
    | .group _ _ children | .clipped _ _ _ children => DisplayNode.paintCountList children
  termination_by node => sizeOf node

  def DisplayNode.paintCountList : List DisplayNode → Nat
    | [] => 0
    | node :: rest => node.paintCount + DisplayNode.paintCountList rest
  termination_by nodes => sizeOf nodes
end

mutual
  def DisplayNode.nodeCount : DisplayNode → Nat
    | .paint _ => 1
    | .group _ _ children | .clipped _ _ _ children => 1 + DisplayNode.listNodeCount children
  termination_by node => sizeOf node

  def DisplayNode.listNodeCount : List DisplayNode → Nat
    | [] => 0
    | node :: rest => node.nodeCount + DisplayNode.listNodeCount rest
  termination_by nodes => sizeOf nodes
end

mutual
  def DisplayNode.lower (parent : Transform) (groups : List (Option String)) :
      DisplayNode → List Primitive
    | .paint primitive => [primitive.lowerUnder parent groups]
    | .group id transform children =>
        DisplayNode.lowerList (parent.compose transform) (groups ++ [id]) children
    | .clipped id contentTransform clip children =>
        (DisplayNode.lowerList (parent.compose contentTransform) (groups ++ [id]) children).map
          (Primitive.addClip (clip.lowerUnder parent))
  termination_by node => sizeOf node

  def DisplayNode.lowerList (parent : Transform) (groups : List (Option String)) :
      List DisplayNode → List Primitive
    | [] => []
    | node :: rest => node.lower parent groups ++ DisplayNode.lowerList parent groups rest
  termination_by nodes => sizeOf nodes
end


/-- Same painter-ordered primitives as `lower`; sibling traversal uses a reverse
    accumulator. Recursive calls follow group depth, bounded by the parser at 32. -/
def DisplayNode.lowerTR (parent : Transform) (groups : List (Option String))
    (node : DisplayNode) : List Primitive :=
  match node with
  | .paint primitive => [primitive.lowerUnder parent groups]
  | .group id transform children =>
      (children.foldl (fun acc child =>
        (child.lowerTR (parent.compose transform) (groups ++ [id])).reverse ++ acc) []).reverse
  | .clipped id contentTransform clip children =>
      ((children.foldl (fun acc child =>
        (child.lowerTR (parent.compose contentTransform) (groups ++ [id])).reverse ++ acc) []).reverse).map
          (Primitive.addClip (clip.lowerUnder parent))
termination_by sizeOf node

/-- Exact paint count with a sibling fold; `paintCountTR_eq` retains the reference meaning. -/
def DisplayNode.paintCountTR (node : DisplayNode) : Nat :=
  match node with
  | .paint _ => 1
  | .group _ _ children | .clipped _ _ _ children => children.foldl (fun acc child => acc + child.paintCountTR) 0
termination_by sizeOf node

/-- Exact inspector node count with sibling folds, including each group itself. -/
def DisplayNode.nodeCountTR (node : DisplayNode) : Nat :=
  match node with
  | .paint _ => 1
  | .group _ _ children | .clipped _ _ _ children => children.foldl (fun acc child => acc + child.nodeCountTR) 1
termination_by sizeOf node

theorem DisplayNode.paintCountTR_eq (node : DisplayNode) :
    node.paintCountTR = node.paintCount := by
  refine DisplayNode.rec
    (motive_1 := fun node => node.paintCountTR = node.paintCount)
    (motive_2 := fun nodes => ∀ acc,
      nodes.foldl (fun acc child => acc + child.paintCountTR) acc =
        acc + DisplayNode.paintCountList nodes)
    ?_ ?_ ?_ ?_ ?_ node
  · intro primitive
    simp [DisplayNode.paintCountTR, DisplayNode.paintCount]
  · intro id transform children ih
    simpa [DisplayNode.paintCountTR, DisplayNode.paintCount] using ih 0
  · intro id transform clip children ih
    simpa [DisplayNode.paintCountTR, DisplayNode.paintCount] using ih 0
  · intro acc
    simp [DisplayNode.paintCountList]
  · intro head tail ihHead ihTail acc
    simp [List.foldl_cons, ihHead, ihTail, DisplayNode.paintCountList, Nat.add_assoc]

theorem DisplayNode.nodeCountTR_eq (node : DisplayNode) :
    node.nodeCountTR = node.nodeCount := by
  refine DisplayNode.rec
    (motive_1 := fun node => node.nodeCountTR = node.nodeCount)
    (motive_2 := fun nodes => ∀ acc,
      nodes.foldl (fun acc child => acc + child.nodeCountTR) acc =
        acc + DisplayNode.listNodeCount nodes)
    ?_ ?_ ?_ ?_ ?_ node
  · intro primitive
    simp [DisplayNode.nodeCountTR, DisplayNode.nodeCount]
  · intro id transform children ih
    simpa [DisplayNode.nodeCountTR, DisplayNode.nodeCount] using ih 1
  · intro id transform clip children ih
    simpa [DisplayNode.nodeCountTR, DisplayNode.nodeCount] using ih 1
  · intro acc
    simp [DisplayNode.listNodeCount]
  · intro head tail ihHead ihTail acc
    simp [List.foldl_cons, ihHead, ihTail, DisplayNode.listNodeCount, Nat.add_assoc]

theorem DisplayNode.lowerTR_eq (node : DisplayNode) :
    ∀ parent groups, node.lowerTR parent groups = node.lower parent groups := by
  refine DisplayNode.rec
    (motive_1 := fun node => ∀ parent groups,
      node.lowerTR parent groups = node.lower parent groups)
    (motive_2 := fun (nodes : List DisplayNode) => ∀ (parent : Transform) (groups : List (Option String)) (acc : List Primitive),
      (nodes.foldl (fun acc child => (child.lowerTR parent groups).reverse ++ acc) acc).reverse =
        acc.reverse ++ DisplayNode.lowerList parent groups nodes)
    ?_ ?_ ?_ ?_ ?_ node
  · intro primitive parent groups
    simp [DisplayNode.lowerTR, DisplayNode.lower]
  · intro id transform children ih parent groups
    simpa [DisplayNode.lowerTR, DisplayNode.lower] using
      ih (parent.compose transform) (groups ++ [id]) []
  · intro id transform clip children ih parent groups
    simpa only [DisplayNode.lowerTR, DisplayNode.lower, List.reverse_nil, List.nil_append] using
      congrArg (List.map (Primitive.addClip (clip.lowerUnder parent)))
        (ih (parent.compose transform) (groups ++ [id]) [])
  · intro parent groups acc
    simp [DisplayNode.lowerList]
  · intro head tail ihHead ihTail parent groups acc
    simp only [List.foldl_cons]
    rw [ihTail, List.reverse_append, List.reverse_reverse, ihHead]
    simp only [DisplayNode.lowerList, List.append_assoc]

/-- Reverse-accumulator sibling lowering using the fast recursive group twin. -/
def DisplayNode.lowerListTR (parent : Transform) (groups : List (Option String))
    (nodes : List DisplayNode) : List Primitive :=
  (nodes.foldl (fun acc node => (node.lowerTR parent groups).reverse ++ acc) []).reverse

private theorem lowerFold_eq (nodes : List DisplayNode) (parent : Transform)
    (groups : List (Option String)) (acc : List Primitive) :
    (nodes.foldl (fun acc node => (node.lowerTR parent groups).reverse ++ acc) acc).reverse =
      acc.reverse ++ DisplayNode.lowerList parent groups nodes := by
  induction nodes generalizing acc with
  | nil => simp [DisplayNode.lowerList]
  | cons head tail ih =>
      simp only [List.foldl_cons]
      rw [ih, List.reverse_append, List.reverse_reverse, DisplayNode.lowerTR_eq]
      simp only [DisplayNode.lowerList, List.append_assoc]

/-- Exact total paint count over arbitrarily wide sibling lists. -/
def DisplayNode.paintCountListTR (nodes : List DisplayNode) : Nat :=
  nodes.foldl (fun acc node => acc + node.paintCountTR) 0

private theorem paintCountFold_eq (nodes : List DisplayNode) (acc : Nat) :
    nodes.foldl (fun acc node => acc + node.paintCountTR) acc =
      acc + DisplayNode.paintCountList nodes := by
  induction nodes generalizing acc with
  | nil => simp [DisplayNode.paintCountList]
  | cons head tail ih =>
      simp only [List.foldl_cons]
      rw [ih, DisplayNode.paintCountTR_eq]
      simp only [DisplayNode.paintCountList, Nat.add_assoc]

/-- Exact total inspector count over arbitrarily wide sibling lists. -/
def DisplayNode.listNodeCountTR (nodes : List DisplayNode) : Nat :=
  nodes.foldl (fun acc node => acc + node.nodeCountTR) 0

private theorem nodeCountFold_eq (nodes : List DisplayNode) (acc : Nat) :
    nodes.foldl (fun acc node => acc + node.nodeCountTR) acc =
      acc + DisplayNode.listNodeCount nodes := by
  induction nodes generalizing acc with
  | nil => simp [DisplayNode.listNodeCount]
  | cons head tail ih =>
      simp only [List.foldl_cons]
      rw [ih, DisplayNode.nodeCountTR_eq]
      simp only [DisplayNode.listNodeCount, Nat.add_assoc]

@[csimp] theorem DisplayNode.lower_eq_lowerTR : DisplayNode.lower = DisplayNode.lowerTR := by
  funext parent groups node
  exact (DisplayNode.lowerTR_eq node parent groups).symm

@[csimp] theorem DisplayNode.lowerList_eq_lowerListTR : DisplayNode.lowerList = DisplayNode.lowerListTR := by
  funext parent groups nodes
  exact (show DisplayNode.lowerListTR parent groups nodes = DisplayNode.lowerList parent groups nodes by
    simpa only [DisplayNode.lowerListTR, List.reverse_nil, List.nil_append] using
      lowerFold_eq nodes parent groups []).symm

@[csimp] theorem DisplayNode.paintCount_eq_paintCountTR : DisplayNode.paintCount = DisplayNode.paintCountTR := by
  funext node
  exact (DisplayNode.paintCountTR_eq node).symm

@[csimp] theorem DisplayNode.paintCountList_eq_paintCountListTR : DisplayNode.paintCountList = DisplayNode.paintCountListTR := by
  funext nodes
  exact (show DisplayNode.paintCountListTR nodes = DisplayNode.paintCountList nodes by
    simpa only [DisplayNode.paintCountListTR, Nat.zero_add] using paintCountFold_eq nodes 0).symm

@[csimp] theorem DisplayNode.nodeCount_eq_nodeCountTR : DisplayNode.nodeCount = DisplayNode.nodeCountTR := by
  funext node
  exact (DisplayNode.nodeCountTR_eq node).symm

@[csimp] theorem DisplayNode.listNodeCount_eq_listNodeCountTR : DisplayNode.listNodeCount = DisplayNode.listNodeCountTR := by
  funext nodes
  exact (show DisplayNode.listNodeCountTR nodes = DisplayNode.listNodeCount nodes by
    simpa only [DisplayNode.listNodeCountTR, Nat.zero_add] using nodeCountFold_eq nodes 0).symm


def DisplayNode.lowerFromRoot (node : DisplayNode) : List Primitive :=
  node.lower identityTransform []

def DisplayNode.lowerFromRootList (nodes : List DisplayNode) : List Primitive :=
  DisplayNode.lowerList identityTransform [] nodes

theorem DisplayNode.paintCount_eq_lowerLength (node : DisplayNode)
    (parent : Transform) (groups : List (Option String)) :
    node.paintCount = (node.lower parent groups).length := by
  refine DisplayNode.rec
    (motive_1 := fun node => ∀ parent groups,
      node.paintCount = (node.lower parent groups).length)
    (motive_2 := fun nodes => ∀ parent groups,
      DisplayNode.paintCountList nodes = (DisplayNode.lowerList parent groups nodes).length)
    ?_ ?_ ?_ ?_ ?_ node parent groups
  · intro primitive parent groups
    simp [DisplayNode.paintCount, DisplayNode.lower]
  · intro id transform children childrenCount parent groups
    simpa [DisplayNode.paintCount, DisplayNode.lower] using
      childrenCount (parent.compose transform) (groups ++ [id])
  · intro id transform clip children childrenCount parent groups
    simpa [DisplayNode.paintCount, DisplayNode.lower] using
      childrenCount (parent.compose transform) (groups ++ [id])
  · intro parent groups
    simp [DisplayNode.paintCountList, DisplayNode.lowerList]
  · intro node rest nodeCount restCount parent groups
    simp [DisplayNode.paintCountList, DisplayNode.lowerList,
      nodeCount parent groups, restCount parent groups, List.length_append]

theorem DisplayNode.paintCountList_eq_lowerLength (nodes : List DisplayNode)
    (parent : Transform) (groups : List (Option String)) :
    DisplayNode.paintCountList nodes = (DisplayNode.lowerList parent groups nodes).length := by
  induction nodes with
  | nil => simp [DisplayNode.paintCountList, DisplayNode.lowerList]
  | cons node rest ih =>
      simp [DisplayNode.paintCountList, DisplayNode.lowerList,
        DisplayNode.paintCount_eq_lowerLength node parent groups, ih, List.length_append]

theorem DisplayNode.lowerList_append (parent : Transform) (groups : List (Option String))
    (before after : List DisplayNode) :
    DisplayNode.lowerList parent groups (before ++ after) =
      DisplayNode.lowerList parent groups before ++ DisplayNode.lowerList parent groups after := by
  induction before with
  | nil => simp [DisplayNode.lowerList]
  | cons head tail ih => simp [DisplayNode.lowerList, ih, List.append_assoc]

theorem DisplayNode.lowerList_singletons (parent : Transform) (groups : List (Option String))
    (nodes : List DisplayNode) :
    List.flatten (nodes.map (fun node => node.lower parent groups)) =
      DisplayNode.lowerList parent groups nodes := by
  induction nodes with
  | nil => simp [DisplayNode.lowerList]
  | cons node rest ih => simp [DisplayNode.lowerList, ih]

theorem DisplayNode.lowerFromRootList_flatten (nodes : List DisplayNode) :
    List.flatten (nodes.map DisplayNode.lowerFromRoot) = DisplayNode.lowerFromRootList nodes := by
  change List.flatten (nodes.map (fun node => node.lower identityTransform [])) =
    DisplayNode.lowerList identityTransform [] nodes
  exact DisplayNode.lowerList_singletons identityTransform [] nodes

theorem DisplayNode.lower_group (parent : Transform) (groups : List (Option String))
    (id : Option String) (transform : Transform) (children : List DisplayNode) :
    DisplayNode.lower parent groups (.group id transform children) =
      DisplayNode.lowerList (parent.compose transform) (groups ++ [id]) children := by
  simp [DisplayNode.lower]

theorem DisplayNode.lower_clipped (parent : Transform) (groups : List (Option String))
    (id : Option String) (content : Transform) (clip : ClipRect) (children : List DisplayNode) :
    DisplayNode.lower parent groups (.clipped id content clip children) =
      (DisplayNode.lowerList (parent.compose content) (groups ++ [id]) children).map
        (Primitive.addClip (clip.lowerUnder parent)) := by
  simp [DisplayNode.lower]

private def strokeEnabled (style : Style) : Bool :=
  match style.stroke with | .none => false | _ => style.strokeWidth > 0

/-- SVG Tiny 1.2 §9.3 and §9.4: the outline of a circle or an ellipse starts at
    the 3 o'clock point and goes towards the 9 o'clock point through 6 o'clock.
    Dashes start there. -/
private def arcOutline (x y rx ry : Float) : String :=
  let n := fun (v : Float) => toString v
  let arc := fun (ex : Float) => s!"A{n rx} {n ry} 0 1 1 {n ex} {n y}"
  s!"M{n (x+rx)} {n y}" ++ arc (x-rx) ++ arc (x+rx) ++ "Z"

private def readGeometry (lengths : LengthContext) (tag : String) (attrs : List NamespaceAttribute) (style : Style)
    (glyphs : GlyphTable := #[]) : Except String (Option Geometry) := do
  if tag == "rect" then
    let x ← geometryNumber lengths attrs "x"; let y ← geometryNumber lengths attrs "y"
    let w ← geometryNumber lengths attrs "width"; let h ← geometryNumber lengths attrs "height"
    if w < 0 || h < 0 then throw "negative rectangle dimensions"
    if w == 0 || h == 0 then return none
    -- SVG 2 §10.2: one missing radius takes the other; both clamp to half the box.
    let rx := match attr attrs "rx",attr attrs "ry" with
      | none,none => pure 0 | none,some _ => geometryNumber lengths attrs "ry"
      | _,_ => geometryNumber lengths attrs "rx"
    let ry := match attr attrs "ry",attr attrs "rx" with
      | none,none => pure 0 | none,some _ => geometryNumber lengths attrs "rx"
      | _,_ => geometryNumber lengths attrs "ry"
    let rx := min (max 0 (← rx)) (w/2); let ry := min (max 0 (← ry)) (h/2)
    if rx == 0 || ry == 0 then return some (.rect x y w h)
    let n := fun (v : Float) => toString v
    let arc := fun (ex ey : Float) => s!"A{n rx} {n ry} 0 0 1 {n ex} {n ey}"
    let source := s!"M{n (x+rx)} {n y}H{n (x+w-rx)}" ++ arc (x+w) (y+ry) ++ s!"V{n (y+h-ry)}" ++
      arc (x+w-rx) (y+h) ++ s!"H{n (x+rx)}" ++ arc x (y+h-ry) ++ s!"V{n (y+ry)}" ++ arc (x+rx) y ++ "Z"
    return some (.path (← NativeSVGPath.parse number source))
  else if tag == "circle" then
    let x ← geometryNumber lengths attrs "cx"; let y ← geometryNumber lengths attrs "cy"; let r ← geometryNumber lengths attrs "r"
    -- SVG 2 §10.3: an invalid negative r presentation value is ignored;
    -- the admitted attribute-only geometry cascade has initial r = 0.
    if r <= 0 then return none
    if strokeEnabled style && !style.dashArray.isEmpty then
      -- The circle primitive has no dashes; a path of two arcs does.
      return some (.path (← NativeSVGPath.parse number (arcOutline x y r r)))
    return some (.circle x y r)
  else if tag == "ellipse" then
    if (attr attrs "rx").isNone && (attr attrs "ry").isNone then throw "ellipse requires explicit numeric rx and ry; auto radii unsupported"
    let x ← geometryNumber lengths attrs "cx"; let y ← geometryNumber lengths attrs "cy"
    -- SVG 2 §10.4: an `auto` (absent) radius is the other one
    let rx ← geometryNumber lengths attrs (if (attr attrs "rx").isNone then "ry" else "rx")
    let ry ← geometryNumber lengths attrs (if (attr attrs "ry").isNone then "rx" else "ry")
    if rx < 0 || ry < 0 then throw "negative ellipse radius"
    if rx == 0 || ry == 0 then return none
    if strokeEnabled style then
      -- The ellipse primitive has no stroke; a path of two arcs does.
      return some (.path (← NativeSVGPath.parse number (arcOutline x y rx ry)))
    return some (.ellipse x y rx ry)
  else if tag == "line" then
    let x1 ← geometryNumber lengths attrs "x1"; let y1 ← geometryNumber lengths attrs "y1"
    let x2 ← geometryNumber lengths attrs "x2"; let y2 ← geometryNumber lengths attrs "y2"
    return some (.line x1 y1 x2 y2)
  else if tag == "polygon" || tag == "polyline" then
    -- SVG Tiny 1.2 §9.6 and §9.7: the lacuna value of `points` is the empty list, which
    -- disables rendering of the element; an odd number of coordinates is treated as if the
    -- attribute were not specified.
    let source := (attr attrs "points").getD ""
    if (trim source).isEmpty then return none
    let values ← numbers source
    if values.length%2 != 0 then return none
    if values.length < (if tag=="polygon" then 6 else 4) || values.length > 128 then throw "polygon/polyline requires 2–64 pairs (polygon at least 3)"
    let pairs := (List.range (values.length/2)).map fun i => Point.mk values[i*2]! values[i*2+1]!
    return if tag=="polygon" then some (.polygon pairs) else some (.path [NativeSVGPath.ofLinear ⟨pairs,false⟩])
  else if tag == "path" then
    -- A glyph of lowered SVG text: its contours as numbers, with no path data text.
    if let some contours := glyphOf glyphs attrs then
      return if contours.isEmpty then none else some (.path contours)
    let source := (attr attrs "d").getD ""
    if source.length > 65536 then throw "path data exceeds 65536 characters"
    if (trim source).toLower == "none" then return none
    let contours ← NativeSVGPath.parse number source
    return if contours.isEmpty then none else some (.path contours)
  else throw s!"unsupported SVG element: {tag}"
/-- One retained stroke union across all linear contours. Closedness and
    per-subpath dash phase are distinct from implicit fill closure. -/
private def Geometry.compile (screen : Transform) : Geometry → Except String BackendGeometry
  | .rect x y w h => pure (.rect x y w h)
  | .circle x y r => pure (.circle x y r)
  | .ellipse x y rx ry => pure (.ellipse x y rx ry)
  | .line x y u v => pure (.line x y u v)
  | .polygon points => pure (.polygon points)
  | .path contours => (fun result => (Geometry.path result : BackendGeometry)) <$> NativeSVGCurves.flatten screen contours

private def dashedParts (g : BackendGeometry) (style : Style) (authorLength : Option Float) : Except String (Option (List NativeSVGStroke.Piece)) := do
  if !strokeEnabled style then return none
  let contours ← match g with
    | .line x y u v => pure [NativeSVGPath.LinearContour.mk [Point.mk x y,Point.mk u v] false]
    | .rect x y w h => pure [NativeSVGPath.LinearContour.mk [Point.mk x y,Point.mk (x+w) y,Point.mk (x+w) (y+h),Point.mk x (y+h)] true]
    | .polygon points => pure [NativeSVGPath.LinearContour.mk points true]
    | .path contours => pure contours
    | _ => if style.dashArray.isEmpty then return none else throw "dashed curved strokes unsupported"
  let total : Float := contours.foldl (fun n c => n+NativeSVGStroke.length c) 0
  -- SVG 2 §9.6.1: percentage distances are exempt from pathLength calibration.
  let (pattern,offset) ← match authorLength with
    | none => pure (style.dashArray.map (·.value),style.dashOffset.value)
    | some author => do
      if style.dashArray.isEmpty then pure ([],0)
      else if author==0 then
        if style.dashArray.any (fun length => length.value != 0 && !length.percentage) ||
            (style.dashOffset.value != 0 && !style.dashOffset.percentage) then
          throw "zero pathLength infinite dash calibration unsupported"
        pure (style.dashArray.map (·.value),style.dashOffset.value)
      else
        let scale := total/author
        if !scale.isFinite then throw "pathLength calibration exceeds finite range"
        let pattern := style.dashArray.map (·.calibrated scale)
        pure (pattern,style.dashOffset.calibrated scale)
  return some (← NativeSVGStroke.retain contours pattern offset style.strokeWidth style.lineCap style.miterLimit style.lineJoin)

private def extraAttrs (tag : String) : List String :=
  match tag with
  | "rect" => ["x","y","width","height","rx","ry","opacity","transform","pathLength"]
  | "circle" => ["cx","cy","r","opacity","transform"]
  | "ellipse" => ["cx","cy","rx","ry","opacity","transform"]
  | "line" => ["x1","y1","x2","y2","opacity","transform","pathLength"]
  | "polygon" | "polyline" => ["points","opacity","transform","pathLength"]
  | "path" => ["d","opacity","transform","pathLength"]
  | _ => []
private def whitespace (s : String) : Bool := s.toList.all isXmlSpace
structure Mapping where
  sx : Float
  sy : Float
  tx : Float
  ty : Float
  minX : Float
  minY : Float
  viewportWidth : Float
  viewportHeight : Float
  deriving Repr

/-- SVG 2 §8.6: a negative viewBox extent invalidates the attribute;
    a zero extent is valid and disables rendering at its viewport boundary. -/
private def viewBoxValues (attrs : List NamespaceAttribute) : Except String (Option (Float × Float × Float × Float)) := do
  let some source := attr attrs "viewBox" | return none
  let [x,y,w,h] ← numbers source | throw "viewBox requires four numbers"
  return if w < 0 || h < 0 then none else some (x,y,w,h)

private def viewportMapping (w h : Float) (attrs : List NamespaceAttribute) : Except String Mapping := do
  let view ← viewBoxValues attrs
  let (x,y,vw,vh) := view.getD (0,0,w,h)
  if vw == 0 || vh == 0 then throw "zero viewBox must suppress its viewport before mapping"
  let preserve := (attr attrs "preserveAspectRatio").getD "xMidYMid meet" |>.splitOn " " |>.filter (· != "")
  let (align,mode) ← match preserve with
    | [a] => pure (a,"meet") | [a,m] => pure (a,m) | _ => throw "unsupported preserveAspectRatio syntax"
  if !["meet","slice"].contains mode then throw "unsupported viewBox fit mode"
  if align == "none" then return ⟨w/vw,h/vh,0,0,x,y,w,h⟩
  let alignments := [("xMinYMin",(0,0)),("xMidYMin",(1,0)),("xMaxYMin",(2,0)),
    ("xMinYMid",(0,1)),("xMidYMid",(1,1)),("xMaxYMid",(2,1)),
    ("xMinYMax",(0,2)),("xMidYMax",(1,2)),("xMaxYMax",(2,2))]
  let some (_,ax,ay) := alignments.find? (fun item => item.1 == align) | throw "unsupported viewBox alignment"
  let scale := if mode == "meet" then min (w/vw) (h/vh) else max (w/vw) (h/vh)
  return ⟨scale,scale,(w-vw*scale)*Float.ofNat ax/2,(h-vh*scale)*Float.ofNat ay/2,x,y,w,h⟩


private def metadata (node : NamespaceNode) : Except String Unit := do
  match node with
  | .other (.text _) | .other (.cdata _) | .other (.comment _) => pure ()
  | _ => throw "descriptive metadata only supports text/comments"

private structure ReadContext where
  lengths : LengthContext
  parent : Transform
  style : Style
  path : List Nat
  ancestors : List (List Nat)
  instanceRoot : Bool := false
  baseURL : Option String := none

private def readListWith (read : NamespaceNode → Nat → Except String (List DisplayNode))
    (nodes : List NamespaceNode) : Except String (List DisplayNode) := do
  let mut out : Array DisplayNode := #[]
  let mut count := 0
  for (node,index) in nodes.zipIdx do
    let chunk ← read node index
    count := count + DisplayNode.paintCountList chunk
    if count > maxPrimitives then throw "painted primitive count exceeds 49152"
    out := out ++ chunk.toArray
  return out.toList

private def replaceAttr (attrs : List NamespaceAttribute) (key value : String) : List NamespaceAttribute :=
  attrs.filter (fun a => !(a.name.namespace_.isNone && a.name.localPart == key)) ++
    [{name:={namespace_:=none,localPart:=key},value}]

/-- Non-inherited container opacity requires an offscreen group surface for
    values strictly between zero and one; do not approximate it per leaf. -/
private def containerVisible (attrs : List NamespaceAttribute) : Except String Bool := do
  let opacity ← match attr attrs "opacity" with | none => pure 1 | some value => number value
  if opacity > 0 && opacity < 1 then throw "container opacity requires compositing surface"
  return !displaySuppressed attrs && opacity > 0

/-- The tokens of a path's data for `rectPathData?`: command letters and numbers, split at
spaces, commas, letters and a sign that follows a digit. -/
private def pathTokens (d : String) : List String :=
  let spaced := d.toList.foldl (fun (acc : List Char) c =>
    if c.isAlpha && c != 'e' && c != 'E' then ' ' :: c :: ' ' :: acc
    else if c == ',' then ' ' :: acc
    else if c == '-' && (acc.head?.map (fun p => p.isDigit || p == '.')).getD false then c :: ' ' :: acc
    else c :: acc) []
  ((String.ofList spaced.reverse).splitOn " ").filter (· != "")

/-- A path `d` that is an axis-aligned rectangle, in the forms drawing programs export for
the clip of a frame (`M0 0h140v21.42H0z`, `M x y H x2 V y2 H x Z`): its x, y, width and
height. Any other path is `none`. -/
def rectPathData? (d : String) : Option (Float × Float × Float × Float) :=
  let num := fun (t : String) => (number t).toOption
  match pathTokens d with
  | ["M",x,y,"h",w,"v",h,"H",x2,z] => do
    let (x,y,w,h,x2) := (← num x,← num y,← num w,← num h,← num x2)
    if x2 == x && (z == "z" || z == "Z") then some (x,y,w,h) else none
  | ["M",x,y,"H",x2,"V",y2,"H",x3,z] => do
    let (x,y,x2,y2,x3) := (← num x,← num y,← num x2,← num y2,← num x3)
    if x3 == x && (z == "z" || z == "Z") then some (min x x2,min y y2,(x2-x).abs,(y2-y).abs) else none
  | _ => none

#guard rectPathData? "M0 0h140v22H0z" == some (0,0,140,22)
#guard rectPathData? "M 0,0 H 24 V 24 H 0 Z" == some (0,0,24,24)
#guard rectPathData? "M0 0h140v22H1z" == none
#guard (rectPathData? "M0 0h140v21.42H0z").isSome
#guard rectPathData? "M0 0l10 10z" == none

/-- CSS Masking 1 §6: `clip-path` naming a `clipPath` of one untransformed
    `rect`, or of one `path` that is such a rectangle (`rectPathData?`). Any other clip
    shape stays a named refusal. -/
private def rectClip (lengths : LengthContext) (references : NativeSVGReferences.Index) (source : String) :
    Except String (Float × Float × Float × Float) := do
  if !(source.startsWith "url(#" && source.endsWith ")") then throw "unsupported clip-path syntax"
  let id := ((source.drop 5).toString.dropEnd 1).toString
  let some target := references.get? id | throw "clip-path target not found"
  let .element name attrs children := target.node | throw "clip-path target is not an element"
  if name.namespace_ != some svgURI || name.localPart != "clipPath" then throw "clip-path target is not clipPath"
  if (attr attrs "clipPathUnits").getD "userSpaceOnUse" != "userSpaceOnUse" || (attr attrs "transform").isSome then
    throw "unsupported clipPath attributes"
  let shapes := children.filter fun | .element .. => true | _ => false
  let [.element shapeName shape _] := shapes | throw "unsupported clipPath: one rect required"
  if shapeName.localPart == "path" && (attr shape "transform").isNone then
    if let some r := rectPathData? ((attr shape "d").getD "") then return r
  if shapeName.localPart != "rect" || (attr shape "transform").isSome then throw "unsupported clipPath: one rect required"
  return (← geometryNumber lengths shape "x",← geometryNumber lengths shape "y",
    ← geometryNumber lengths shape "width",← geometryNumber lengths shape "height")

/-- Namespace of an attribute that the forgiving pass writes on a glyph path. -/
def internalURI := "urn:factoidal:svg-internal"
/-- Attribute with the bounding box of the whole text: x, y, width and height. -/
def textBoxAttribute := "text-box"

/-- SVG Tiny 1.2 §11.13 and §7.11: a glyph path paints in the user space of its
    text and with the bounding box of its text. -/
private def Paint.ofText (frame : Transform) (box : Float × Float × Float × Float) : Paint → Paint
  | .gradient g => .gradient {g with frame,box:=some box}
  | paint => paint

private def textFrame (attrs : List NamespaceAttribute) (transform : Transform) (style : Style) : Except String Style := do
  let some mark := attrs.find? (fun a => a.name.namespace_ == some internalURI && a.name.localPart == textBoxAttribute)
    | return style
  let [x,y,w,h] ← numbers mark.value | throw "text box requires four numbers"
  return {style with fill:=style.fill.ofText transform (x,y,w,h),stroke:=style.stroke.ofText transform (x,y,w,h)}

/-- The key of an image reference in the store: a `data:` URI as it stands, and
    another reference resolved against the base in force. -/
def imageKey (base : Option String) (href : String) : String :=
  let href := trim href
  if href.toLower.startsWith "data:" then href
  else L4Factoidal.Syntax.resolveAgainst? base href

/-- The `image` references of a document, with the base in force at each one. -/
private def imageKeysAt : Nat → Option String → NamespaceNode → List String
  | 0,_,_ => []
  | _,_,.other _ => []
  | fuel+1,base,.element name attrs children =>
    let base := NativeSVGReferences.elementBase attrs base
    let own := if name.namespace_ == some svgURI && name.localPart == "image"
      then ((NativeSVGReferences.href attrs).map (imageKey base)).toList else []
    own ++ children.flatMap (imageKeysAt fuel base)

/-- Keys of all images in a tree, each one once. -/
def imageKeys (root : NamespaceNode) (base : Option String := none) : List String :=
  (imageKeysAt 64 base root).eraseDups

/-- As `imageStoreOf`, with the bytes of each image read by `dec` (`NativeImage.decodeWith`
of a vector reader, or a decoder that gives what it gave before for the same bytes:
`WebRender.memoDecode`). -/
def imageStoreOfWith (dec : ByteArray → NativeImage.Decoded) (keys : List String)
    (supplied : List (String × ByteArray) := [])
    (view : String → Option (ByteArray → NativeImage.Decoded) := fun _ => none) : NativeImage.Store :=
  let keys := keys.eraseDups
  let sizes := keys.filterMap fun key =>
    if key.toLower.startsWith "data:" then (NativeImage.dataBytes key).toOption.bind NativeImage.naturalSize
    else (supplied.find? (·.1 == key)).bind fun (_,bytes) => NativeImage.naturalSize bytes
  let k := NativeImage.factorFor sizes
  (keys.foldl (fun (state : NativeImage.Store × Nat) key =>
    if key.toLower.startsWith "data:" then
      match NativeImage.dataBytes key with
      | .error message => (state.1.insert key (.error message),state.2)
      | .ok bytes => state.1.addDecoded state.2 key (dec bytes) k
    else match supplied.find? (·.1 == key) with
      | some (_,bytes) => state.1.addDecoded state.2 key ((view key).getD dec bytes) k
      | none => (state.1.insert key (.error s!"image resource not supplied: {key}"),state.2))
    (({} : NativeImage.Store),0)).1

/-- Kind: equality. Says: a store made with a decoder that answers as `decodeWith vector`
does, on every input, is the store of `imageStoreOfWith (decodeWith vector)`. -/
theorem imageStoreOfWith_congr (dec : ByteArray → NativeImage.Decoded) (vector : NativeImage.VectorReader)
    (h : ∀ b, dec b = NativeImage.decodeWith vector b) (keys : List String) (supplied : List (String × ByteArray))
    (view : String → Option (ByteArray → NativeImage.Decoded) := fun _ => none) :
    imageStoreOfWith dec keys supplied view = imageStoreOfWith (NativeImage.decodeWith vector) keys supplied view := by
  have : dec = NativeImage.decodeWith vector := funext h
  subst this; rfl

/-- As `imageStore`, for the keys `keys` (SVG `image` and HTML `img` references): the factor
at which the document's images fit its pixel budget (`NativeImage.factorFor`), from the
sizes that the files' headers give (1 when they fit as they are), then each image decoded
(`NativeImage.decodeWith vector`) and held at it (`imageStoreOfWith`). -/
def imageStoreOf (keys : List String) (supplied : List (String × ByteArray) := [])
    (vector : NativeImage.VectorReader := fun _ => none)
    (view : String → Option (ByteArray → NativeImage.Decoded) := fun _ => none) : NativeImage.Store :=
  imageStoreOfWith (NativeImage.decodeWith vector) keys supplied view

/-- Decode each image of a tree once. `supplied` holds the bytes that the host
    fetched, by key; a `data:` URI needs no host. A reference with no bytes, and an
    image past the budget of the document, stay in the store as a refusal. -/
def imageStore (root : NamespaceNode) (base : Option String := none)
    (supplied : List (String × ByteArray) := []) : NativeImage.Store :=
  imageStoreOf (imageKeys root base) supplied

/-- SVG Tiny 1.2 §5.7 and §7.8: where the pixels go in the viewport x, y, w, h. The
    result is the rectangle to fill and the map from the user space to pixels. With
    `slice` the rectangle is the viewport, which clips the image. -/
private def imagePlacement (x y w h : Float) (bitmap : L4Factoidal.Rendering.Bitmap) (source : Option String) :
    Except String ((Float × Float × Float × Float) × L4Factoidal.Rendering.Transform) := do
  let iw := Float.ofNat bitmap.width
  let ih := Float.ofNat bitmap.height
  let words := ((source.getD "xMidYMid meet").splitOn " ").filter (· != "")
  let words := if words.head? == some "defer" then words.drop 1 else words
  let (align,mode) ← match words with
    | [a] => pure (a,"meet") | [a,m] => pure (a,m)
    | _ => throw "unsupported attribute on image: preserveAspectRatio"
  let alignments := [("xMinYMin",(0,0)),("xMidYMin",(1,0)),("xMaxYMin",(2,0)),
    ("xMinYMid",(0,1)),("xMidYMid",(1,1)),("xMaxYMid",(2,1)),
    ("xMinYMax",(0,2)),("xMidYMax",(1,2)),("xMaxYMax",(2,2))]
  if !["meet","slice"].contains mode then throw "unsupported attribute on image: preserveAspectRatio"
  if align == "none" then
    return ((x,y,w,h),⟨iw/w,0,0,ih/h,-x*iw/w,-y*ih/h⟩)
  let some (_,ax,ay) := alignments.find? (fun (item : String × Nat × Nat) => item.1 == align)
    | throw "unsupported attribute on image: preserveAspectRatio"
  let scale := if mode == "meet" then min (w/iw) (h/ih) else max (w/iw) (h/ih)
  let dx := x+(w-iw*scale)*Float.ofNat ax/2
  let dy := y+(h-ih*scale)*Float.ofNat ay/2
  let area := if mode == "meet" then (dx,dy,iw*scale,ih*scale) else (x,y,w,h)
  return (area,⟨1/scale,0,0,1/scale,-dx/scale,-dy/scale⟩)

private def readNode (references : NativeSVGReferences.Index) (rules : List NativeSVGCSS.Rule)
    (paints : PaintContext) : Nat → ReadContext → NamespaceNode → Except String (List DisplayNode)
  | 0,_,_ => throw "SVG group/instance nesting exceeds 32"
  | fuel+1,context,node => do
    let context := match node with
      | .element _ attrs _ => {context with baseURL:=NativeSVGReferences.elementBase attrs context.baseURL}
      | _ => context
    let {lengths,parent,style,path,ancestors,instanceRoot,baseURL} := context
    let active := path :: ancestors
    let readChildren := fun (lengths : LengthContext) (parent : Transform) (style : Style)
        (children : List NamespaceNode) =>
      readListWith (fun child i => readNode references rules paints fuel
        {lengths,parent,style,path:=path++[i],ancestors:=active,baseURL} child) children
    match node with
    | .other (.comment _) => pure []
    | .other (.text text) | .other (.cdata text) =>
      if whitespace text then pure [] else throw "text painting unsupported"
    | .other _ => throw "processing instructions/other XML nodes unsupported"
    | .element name rawAttrs children =>
      if name.namespace_ == some "http://www.w3.org/1999/xhtml" && name.localPart == "link" then
        if ![some "match",some "help",some "author"].contains (attr rawAttrs "rel") then
          throw "unsupported HTML link relation"
        if !children.isEmpty then throw "HTML metadata link must be empty"
        return []
      if name.namespace_ == some "http://www.w3.org/1999/xhtml" && name.localPart == "meta" then
        if (attr rawAttrs "http-equiv").isSome then throw "active HTML metadata unsupported"
        if !children.isEmpty then throw "HTML metadata must be empty"
        return []
      if name.namespace_ != some svgURI then
        -- SVG Tiny 1.2 §23.1 (foreign namespaces and private data): an element in a namespace
        -- the user agent does not know is kept in the document and not rendered, with its
        -- subtree. Refused instead: no namespace (an SVG element written without one), and
        -- namespaces that have behaviour or rendering this reader does not implement
        -- (`behaviourNamespaces`).
        if name.namespace_.isNone || behaviourNamespaces.contains (name.namespace_.getD "") then
          throw s!"foreign/non-SVG element: {name.localPart}"
        return []
      let tag := name.localPart
      -- Content that is not drawn where it stands. A timed or scripted element in it still
      -- acts on the document (SVG Tiny 1.2 §16.2: an animation targets any element by
      -- `xlink:href`), and this reader runs neither, so it refuses it as it does elsewhere.
      if tag == "defs" then
        if let some timed := timedElementIn 32 node then throw s!"element in defs unsupported: {timed}"
      if ["style","metadata","defs","stop"].contains tag || paintServers.contains tag ||
          (tag == "symbol" && !instanceRoot) then return []
      let attrs ← applyCSS lengths paints rules tag rawAttrs true
      if tag == "title" || tag == "desc" then
        validateAttrs tag attrs ["id"]
        for child in children do metadata child
        return []
      else if tag == "use" then
        validateAttrs tag attrs ["href","x","y","width","height","transform","opacity"]
        if !(← containerVisible attrs) then return []
        let inherited ← readStyle lengths paints attrs style
        let x ← geometryNumber lengths attrs "x"
        let y ← geometryNumber lengths attrs "y"
        let transform ← checkedTransform ((← elementTransform parent ((attr attrs "transform").getD "")).compose ⟨1,0,0,1,x,y⟩)
        let cumulative ← checkedTransform (parent.compose transform)
        let some source := NativeSVGReferences.href attrs | return []
        let some id ← NativeSVGReferences.fragment source references.documentURL baseURL | return []
        let some target := references.get? id | return []
        if active.contains target.path then return []
        let .element targetName targetAttrs targetChildren := target.node | return []
        if targetName.namespace_ != some svgURI then return []
        let mut targetAttrs := targetAttrs
        if ["svg","symbol"].contains targetName.localPart then
          for key in ["width","height"] do
            if let some value := attr attrs key then
              if trim value != "auto" then
                let size ← relativeLength value (if key == "width" then lengths.width else lengths.height)
                if size < 0 then throw "negative use viewport dimensions unsupported"
                targetAttrs := replaceAttr targetAttrs key value
        let targetTree ← readNode references rules paints fuel
          {lengths,parent:=cumulative,style:=inherited,path:=target.path,ancestors:=active,instanceRoot:=true,baseURL:=target.parentBase}
          (.element targetName targetAttrs targetChildren)
        -- SVG 2 §5.6.3: a pointer on the instance hits the `use` element.
        return [.group (NativeSVGReferences.elementId attrs) transform (targetTree.map (DisplayNode.ownedBy path))]
      else if tag == "svg" || tag == "symbol" then
        validateAttrs tag (← profileLabelsRemoved attrs) ["x","y","width","height","viewBox","preserveAspectRatio","overflow","transform","opacity"]
        if !(← containerVisible attrs) then return []
        let x ← geometryNumber lengths attrs "x"
        let y ← geometryNumber lengths attrs "y"
        let dimension := fun key base => do
          let value := (attr attrs key).getD "100%"
          if trim value == "auto" then pure base else relativeLength value base
        let w ← dimension "width" lengths.width
        let h ← dimension "height" lengths.height
        if w < 0 || h < 0 then throw "negative nested viewport dimensions"
        if w == 0 || h == 0 then return []
        let view ← viewBoxValues attrs
        if let some (_,_,vw,vh) := view then
          if vw == 0 || vh == 0 then return []
        let mapping ← viewportMapping w h attrs
        let viewportTransform ← checkedTransform ((← elementTransform parent ((attr attrs "transform").getD "")).compose ⟨1,0,0,1,x,y⟩)
        let contentTransform ← checkedTransform (viewportTransform.compose
          ⟨mapping.sx,0,0,mapping.sy,mapping.tx-mapping.minX*mapping.sx,mapping.ty-mapping.minY*mapping.sy⟩)
        let cumulative ← checkedTransform (parent.compose contentTransform)
        let childLengths : LengthContext := match view with
          | none => {width:=w,height:=h}
          | some (_,_,vw,vh) => {width:=vw,height:=vh}
        let inherited ← readStyle childLengths paints attrs style
        let retainedChildren ← readChildren childLengths cumulative inherited children
        let overflow := trim ((attr attrs "overflow").getD "hidden")
        if overflow == "visible" then
          return [.group (NativeSVGReferences.elementId attrs) contentTransform retainedChildren]
        if !["hidden","scroll","auto"].contains overflow then throw "unsupported viewport overflow"
        return [.clipped (NativeSVGReferences.elementId attrs) contentTransform ⟨0,0,w,h,viewportTransform⟩ retainedChildren]
      else if tag == "image" then
        validateAttrs tag attrs ["href","x","y","width","height","preserveAspectRatio","opacity","transform","type"]
        let transform ← checkedTransform (← elementTransform parent ((attr attrs "transform").getD ""))
        let inherited ← readStyle lengths paints attrs style
        let x ← geometryNumber lengths attrs "x"
        let y ← geometryNumber lengths attrs "y"
        let w ← geometryNumber lengths attrs "width"
        let h ← geometryNumber lengths attrs "height"
        if w < 0 || h < 0 then throw "negative image size"
        let opacity ← match attr attrs "opacity" with | none => pure 1 | some value => number value
        -- §5.7: a width or a height of zero disables rendering of the element.
        if displaySuppressed attrs || w == 0 || h == 0 then return []
        let some source := NativeSVGReferences.href attrs | return []
        let key := imageKey baseURL source
        let (id,bitmap) ← match paints.images.get? key with
          | some entry => entry
          | none => .error s!"image resource not supplied: {key}"
        let ((ax,ay,aw,ah),map) ← imagePlacement x y w h bitmap (attr attrs "preserveAspectRatio")
        -- fill-opacity is not a property of an image; `opacity` is.
        let painted := {inherited with fill:=.image {map,id,bitmap},stroke:=.none,fillOpacity:=1}
        return [.paint {geometry:=.rect ax ay aw ah,style:=painted,opacity:=max 0 (min 1 opacity),transform,element:=path}]
      else if tag == "g" then
        validateAttrs tag attrs ["transform","clip-path","opacity"]
        let transform ← checkedTransform (← elementTransform parent ((attr attrs "transform").getD ""))
        let cumulative ← checkedTransform (parent.compose transform)
        let inherited ← readStyle lengths paints attrs style
        let opacity ← match attr attrs "opacity" with | none => pure 1 | some value => number value
        let opacity := max 0 (min 1 opacity)
        let retainedChildren ← readChildren lengths cumulative inherited children
        if displaySuppressed attrs then return []
        let retainedChildren := if opacity == 1 then retainedChildren else
          retainedChildren.map (DisplayNode.withOpacityScope {path, opacity})
        match attr attrs "clip-path" with
        | none => return [.group (NativeSVGReferences.elementId attrs) transform retainedChildren]
        | some source =>
          let (x,y,w,h) ← rectClip lengths references (trim source)
          return [.clipped (NativeSVGReferences.elementId attrs) transform ⟨x,y,w,h,transform⟩ retainedChildren]
      else
        validateAttrs tag attrs (extraAttrs tag)
        let transform ← checkedTransform (← elementTransform parent ((attr attrs "transform").getD ""))
        let cumulative ← checkedTransform (parent.compose transform)
        let inherited ← textFrame attrs transform (← readStyle lengths paints attrs style)
        let authorLength ← match attr attrs "pathLength" with
          | none => pure none
          | some source => do
            let value ← number source
            if value < 0 then throw "negative pathLength"
            pure (some value)
        let geometry ← readGeometry lengths tag attrs inherited paints.glyphs
        for child in children do
          match child with
          | .element n _ _ =>
            if n.namespace_ == some svgURI && ["title","desc","metadata"].contains n.localPart then
              let _ ← readNode references rules paints fuel
                {lengths,parent:=cumulative,style:=inherited,path,ancestors:=active,baseURL} child
              pure ()
            -- Named, so a refusal says what is missing (SVG Tiny 1.2 §16: animation elements
            -- such as `set` and `animate` are children of the shape they animate).
            else throw s!"graphics child unsupported: {n.localPart}"
          | .other (.comment _) => pure ()
          | .other (.text text) | .other (.cdata text) => if !whitespace text then throw "text painting unsupported"
          | _ => throw "processing instruction unsupported"
        let opacity ← match attr attrs "opacity" with | none => pure 1 | some value => number value
        let painted ← geometry.toList.mapM fun g => do
          let dashParts ← match g with
            | .path _ => pure none
            | _ => do dashedParts (← g.compile identityTransform) inherited authorLength
          pure (.paint {geometry:=g,style:=inherited,opacity:=max 0 (min 1 opacity),transform,dashParts,pathLength:=authorLength,element:=path})
        if displaySuppressed attrs then return []
        return painted

/-- Rows admitted before allocating a scene buffer. It matches the packed
    backend record size; each primitive is counted cumulatively during compile. -/
def BackendPrimitive.storageRows (p : BackendPrimitive) : Nat :=
  let shapeRows := match p.geometry with
    | .polygon points => (points.length+1)/2
    | .path contours => (NativeSVGPath.edges contours).length
    | _ => 0
  5+shapeRows+(p.dashParts.getD []).length*5+
    (if p.transform.identity then 0 else 2)+p.clips.length*3

private def BackendPrimitive.storageRowsFast (p : BackendPrimitive) : Nat :=
  let shapeRows := match p.geometry with
    | .polygon points => (points.length+1)/2
    | .path contours => edgeCount contours
    | _ => 0
  5+shapeRows+(p.dashParts.getD []).length*5+
    (if p.transform.identity then 0 else 2)+p.clips.length*3

@[csimp] private theorem BackendPrimitive.storageRows_eq_fast :
    @BackendPrimitive.storageRows = @BackendPrimitive.storageRowsFast := by
  funext p
  simp only [BackendPrimitive.storageRows, BackendPrimitive.storageRowsFast]
  cases p.geometry <;> simp [edges_length]

/-- Largest paint table of a scene, in 32-bit words (16 MiB). An HTML page has two image
stores, each held within `NativeImage.maxDocumentPixels` (one word a pixel): the `img`
pictures and the background images. SVG images drawn again at their size add at most 16
pictures of at most 65536 pixels (`WebDocument.maxVectorRedraws`,
`NativeSVGForgiving.maxImagePixels`). The paint table holds them all, with room for the
other paints. Until 2026-11-23 the limit was one store's budget, and a page with large photos
in both stores (live BBC News) was refused whole (issue 833). WebGPU guarantees storage
bindings of 128 MiB (`maxStorageBufferBindingSize`). -/
def maxPaintTableWords : Nat := 4*NativeImage.maxDocumentPixels

/-- Kind: bound. Says: two stores of images and 16 redrawn pictures of 65536 pixels fit the
paint table with a quarter of `maxDocumentPixels` left for other paints. Does not say: the
other paints of a page fit in what is left. -/
theorem imageStores_fit_paintTable :
    2*NativeImage.maxDocumentPixels + 16*65536 + NativeImage.maxDocumentPixels/4 ≤ maxPaintTableWords := by
  decide

private def pointBox (points : List Point) : Float × Float × Float × Float :=
  match points with
  | [] => (0,0,0,0)
  | p::rest =>
    let (x0,y0,x1,y1) := rest.foldl (fun (b : Float × Float × Float × Float) p =>
      (min b.1 p.x,min b.2.1 p.y,max b.2.2.1 p.x,max b.2.2.2 p.y)) (p.x,p.y,p.x,p.y)
    (x0,y0,x1-x0,y1-y0)

/-- The running box of a fold over points. Its fields are stored as unboxed floats,
    and a fold updates it in place: the tuple form above makes four boxed floats and
    three pairs for each point, which was 13% of a frame of the status page. -/
private structure BoxFold where
  x0 : Float
  y0 : Float
  x1 : Float
  y1 : Float

private def BoxFold.add (b : BoxFold) (p : Point) : BoxFold :=
  ⟨min b.x0 p.x,min b.y0 p.y,max b.x1 p.x,max b.y1 p.y⟩

private theorem boxFold_eq (points : List Point) (b : BoxFold) :
    points.foldl (fun (t : Float × Float × Float × Float) p =>
      (min t.1 p.x,min t.2.1 p.y,max t.2.2.1 p.x,max t.2.2.2 p.y)) (b.x0,b.y0,b.x1,b.y1) =
    let r := points.foldl BoxFold.add b
    (r.x0,r.y0,r.x1,r.y1) := by
  induction points generalizing b with
  | nil => rfl
  | cons p ps ih => exact ih (b.add p)

private def pointBoxFast (points : List Point) : Float × Float × Float × Float :=
  match points with
  | [] => (0,0,0,0)
  | p::rest =>
    let r := rest.foldl BoxFold.add ⟨p.x,p.y,p.x,p.y⟩
    (r.x0,r.y0,r.x1-r.x0,r.y1-r.y0)

@[csimp] private theorem pointBox_eq_fast : @pointBox = @pointBoxFast := by
  funext points
  cases points with
  | nil => rfl
  | cons p rest =>
    simp only [pointBox,pointBoxFast]
    rw [boxFold_eq rest ⟨p.x,p.y,p.x,p.y⟩]

/-- Object bounding box of the geometry, in its local frame: x, y, width, height.
    Stroke width takes no part in it (SVG Tiny 1.2 §7.11). -/
private def Geometry.box : BackendGeometry → Float × Float × Float × Float
  | .rect x y w h => (x,y,w,h)
  | .circle cx cy r => (cx-r,cy-r,2*r,2*r)
  | .ellipse cx cy rx ry => (cx-rx,cy-ry,2*rx,2*ry)
  | .line x1 y1 x2 y2 => (min x1 x2,min y1 y2,(x2-x1).abs,(y2-y1).abs)
  | .polygon points => pointBox points
  | .path contours => pointBox (contours.flatMap (·.points))

private def fallbackPaint : L4Factoidal.Rendering.FallbackPaint → Paint
  | .none => .none
  | .current => .current
  | .solid c => .solid ⟨c.r,c.g,c.b⟩

/-- Lower a server for one primitive. No stops paint as `none` (§11.16); a server
    that paints nothing for this geometry gives its fallback paint. -/
private def lowerPaint (box : Unit → Float × Float × Float × Float) (cursor : Nat) : Paint → Except String Paint
  | .gradient g =>
    if g.stops.isEmpty then pure .none else
    match g.lower (box ()) with
    | none => pure (fallbackPaint g.fallback)
    | some record =>
      if !record.words.all (fun word => word.isFinite && word.toFloat32.isFinite) then
        throw "gradient map exceeds finite binary32 range"
      else pure (.gradientRecord cursor record)
  | .image record =>
    if !(record.words 0).all (fun word => word.isFinite && word.toFloat32.isFinite) then
      throw "image map exceeds finite binary32 range"
    else pure (.imageRecord cursor record)
  | paint => pure paint

def Paint.tableWords : Paint → List Float
  | .gradientRecord _ record => record.words
  | .imageRecord _ record => record.words 0
  | _ => []

/-- Words of this primitive in the scene's paint table: fill, then stroke. -/
def Primitive.paintWords (p : BackendPrimitive) : List Float :=
  p.style.fill.tableWords ++ p.style.stroke.tableWords

/-- A stroke narrower than `minDeviceWidth` device pixels gets that width, and its
    opacity falls in the same ratio: the area of the stroke times its opacity stays
    the same, so the samples see the coverage that the geometry has. The scale of a
    non-uniform transform is its geometric mean. -/
private def widenThinStroke (screen : Transform) (style : Style) : Style :=
  let scale := Float.sqrt (screen.a*screen.d-screen.b*screen.c).abs
  let width := style.strokeWidth*scale
  if strokeEnabled style && scale > 0 && scale.isFinite && width < minDeviceWidth then
    {style with strokeWidth:=minDeviceWidth/scale,strokeOpacity:=style.strokeOpacity*width/minDeviceWidth}
  else style

/-- The same for a filled rectangle with no stroke, along each of its axes. A
    rectangle with image paint keeps its size: its geometry places the image. -/
private def widenThinRect (screen : Transform) (style : Style) : BackendGeometry → BackendGeometry × Style
  | .rect x y w h =>
    let sx := Float.sqrt (screen.a*screen.a+screen.b*screen.b)
    let sy := Float.sqrt (screen.c*screen.c+screen.d*screen.d)
    let thin := fun (size scale : Float) => scale > 0 && scale.isFinite && size*scale < minDeviceWidth
    let image := match style.fill with | .imageRecord .. => true | _ => false
    if strokeEnabled style || image || !(thin w sx || thin h sy) then (.rect x y w h,style) else
    let w' := if thin w sx then minDeviceWidth/sx else w
    let h' := if thin h sy then minDeviceWidth/sy else h
    (.rect (x-(w'-w)/2) (y-(h'-h)/2) w' h',{style with fillOpacity:=style.fillOpacity*(w/w')*(h/h')})
  | geometry => (geometry,style)

private def compilePrimitive (mapping : Mapping) (cursor : Nat) (p : Primitive) : Except String BackendPrimitive := do
  let root : Transform := ⟨mapping.sx,0,0,mapping.sy,
    mapping.tx-mapping.minX*mapping.sx,mapping.ty-mapping.minY*mapping.sy⟩
  let screen := root.compose p.transform
  let geometry ← p.geometry.compile screen
  -- Only a gradient reads the box, so it is not made for other paint.
  let box := fun (_ : Unit) => geometry.box
  let fill ← lowerPaint box cursor p.style.fill
  let stroke ← lowerPaint box (cursor+fill.tableWords.length) p.style.stroke
  let widened := widenThinStroke screen {p.style with fill,stroke}
  let (geometry,style) := widenThinRect screen widened geometry
  if cursor+fill.tableWords.length+stroke.tableWords.length > maxPaintTableWords then
    throw s!"paint table exceeds {maxPaintTableWords} words"
  let dashParts ← match p.dashParts,p.geometry with
    | some parts,_ =>
      if style.strokeWidth != p.style.strokeWidth then dashedParts geometry style p.pathLength
      else pure (some parts)
    | none,.path _ => dashedParts geometry style p.pathLength
    | none,_ => pure none
  return {geometry,style,opacity:=p.opacity,transform:=p.transform,dashParts,groupPath:=p.groupPath,clips:=p.clips,pathLength:=p.pathLength,opacityScopes:=p.opacityScopes}

/-- `compilePrimitive`, for the retained compile of a layer (`Retained`). -/
def compileOne (mapping : Mapping) (cursor : Nat) (p : Primitive) : Except String BackendPrimitive :=
  compilePrimitive mapping cursor p

private def compilePrimitivesLoop (mapping : Mapping) : List Primitive →
    List BackendPrimitive → Nat → Nat → Except String (List BackendPrimitive)
  | [],acc,_,_ => pure acc.reverse
  | primitive::rest,acc,rows,cursor => do
    let compiled ← compilePrimitive mapping cursor primitive
    let rows := rows+compiled.storageRows
    if rows*4 > maxDataFloats then throw s!"storage data exceeds {maxDataFloats} floats"
    compilePrimitivesLoop mapping rest (compiled::acc) rows (cursor+compiled.paintWords.length)

/-- Canonical Float path geometry becomes checked linear backend geometry once,
    using the full viewport/primitive CTM and the existing cumulative budget.
    A non-flat or over-budget curve is an error, never a substituted chord. -/
def compilePrimitives (mapping : Mapping) (primitives : List Primitive) : Except String (List BackendPrimitive) :=
  compilePrimitivesLoop mapping primitives [] 2 0

private theorem compilePrimitivesLoop_length (mapping : Mapping) (source : List Primitive) :
    ∀ acc rows cursor compiled, compilePrimitivesLoop mapping source acc rows cursor = .ok compiled →
      compiled.length = source.length+acc.length := by
  induction source with
  | nil =>
    intro acc rows cursor compiled found
    have same : acc.reverse = compiled := Except.ok.inj found
    rw [← same,List.length_reverse]
    simp
  | cons primitive rest ih =>
    intro acc rows cursor compiled found
    cases one : compilePrimitive mapping cursor primitive with
    | error message => simp [compilePrimitivesLoop,one,bind,Except.bind] at found
    | ok value =>
      by_cases over : (rows+value.storageRows)*4 > maxDataFloats
      · simp [compilePrimitivesLoop,one,over,bind,Except.bind] at found
      · have tail : compilePrimitivesLoop mapping rest (value::acc) (rows+value.storageRows)
            (cursor+value.paintWords.length) = .ok compiled := by
          simpa [compilePrimitivesLoop,one,over,bind,pure,Except.bind,Except.pure] using found
        have count := ih (value::acc) (rows+value.storageRows) _ compiled tail
        simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using count

theorem compilePrimitives_length (mapping : Mapping) (source : List Primitive)
    (compiled : List BackendPrimitive) (found : compilePrimitives mapping source = .ok compiled) :
    compiled.length = source.length := by
  simpa [compilePrimitives] using compilePrimitivesLoop_length mapping source [] 2 0 compiled found

private theorem compilePrimitivesLoop_budget (mapping : Mapping) (source : List Primitive) :
    ∀ acc rows cursor compiled, rows = 2+(acc.map BackendPrimitive.storageRows).sum →
      rows*4 ≤ maxDataFloats → compilePrimitivesLoop mapping source acc rows cursor = .ok compiled →
      (2+(compiled.map BackendPrimitive.storageRows).sum)*4 ≤ maxDataFloats := by
  induction source with
  | nil =>
    intro acc rows cursor compiled invariant bounded found
    have same : acc.reverse = compiled := Except.ok.inj found
    subst compiled
    rw [invariant] at bounded
    simpa [List.map_reverse,List.sum_reverse] using bounded
  | cons primitive rest ih =>
    intro acc rows cursor compiled invariant bounded found
    cases one : compilePrimitive mapping cursor primitive with
    | error message => simp [compilePrimitivesLoop,one,bind,Except.bind] at found
    | ok value =>
      by_cases over : (rows+value.storageRows)*4 > maxDataFloats
      · simp [compilePrimitivesLoop,one,over,bind,Except.bind] at found
      · have tail : compilePrimitivesLoop mapping rest (value::acc) (rows+value.storageRows)
            (cursor+value.paintWords.length) = .ok compiled := by
          simpa [compilePrimitivesLoop,one,over,bind,pure,Except.bind,Except.pure] using found
        apply ih (value::acc) (rows+value.storageRows) (cursor+value.paintWords.length) compiled
        · simp only [List.map_cons,List.sum_cons]
          omega
        · omega
        · exact tail

theorem compilePrimitives_budget (mapping : Mapping) (source : List Primitive)
    (compiled : List BackendPrimitive) (found : compilePrimitives mapping source = .ok compiled) :
    (2+(compiled.map BackendPrimitive.storageRows).sum)*4 ≤ maxDataFloats := by
  exact compilePrimitivesLoop_budget mapping source [] 2 0 compiled rfl (by decide) found

structure Scene where
  width : Nat
  height : Nat
  mapping : Mapping
  tree : List DisplayNode
  /-- Painter-order lowering preserves the canonical geometry and all controls. -/
  primitives : List Primitive
  loweringCorrect : primitives = DisplayNode.lowerFromRootList tree
  /-- Explicitly admitted backend cache, separate from retained curve geometry. -/
  compiled : List BackendPrimitive
  compilationCorrect : compilePrimitives mapping primitives = .ok compiled
  deriving Repr

/-- All public sampling runs on an admitted scene. Failed geometry compilation
    propagates before an artifact, image, or successful scene can be returned. -/
def Scene.make (width height : Nat) (mapping : Mapping) (tree : List DisplayNode) : Except String Scene :=
  let primitives := DisplayNode.lowerFromRootList tree
  match found : compilePrimitives mapping primitives with
  | .error message => .error message
  | .ok compiled => .ok {width,height,mapping,tree,primitives,loweringCorrect:=rfl,compiled,compilationCorrect:=found}

theorem Scene.compiled_length (s : Scene) : s.compiled.length = s.primitives.length :=
  compilePrimitives_length s.mapping s.primitives s.compiled s.compilationCorrect

theorem Scene.make_existing (s : Scene) : Scene.make s.width s.height s.mapping s.tree = .ok s := by
  rcases s with ⟨width,height,mapping,tree,primitives,lowering,compiled,compilation⟩
  subst primitives
  simp only [Scene.make]
  split
  · rename_i message found
    rw [compilation] at found
    cases found
  · rename_i result found
    have same : result = compiled := Except.ok.inj (found.symm.trans compilation)
    subst result
    rfl

private def nodeIds (root : NamespaceNode) : Except String (List String) := do
  let mut pending := [(root,0)]
  let mut ids : Array String := #[]
  for _ in [:maxInputChars+1] do
    match pending with
    | [] => return ids.toList
    | (node,depth)::rest =>
      -- deeper than the identifier index reads (`NativeSVGReferences.maxIndexDepth`): not
      -- read, as the index does not read it; never a refusal of the document
      if depth > NativeSVGReferences.maxIndexDepth then pending := rest
      else
        match node with
        | .other _ => pending := rest
        | .element _ attrs children =>
          if let some id := NativeSVGReferences.elementId attrs then ids := ids.push id
          pending := children.map (fun child => (child,depth+1)) ++ rest
  throw "SVG identifier node count exceeds input bound"

/-- Collect inert author style elements in document order, with explicit profile
    refusals for non-CSS type or conditional media. No external resources. -/
private def styleRules (root : NamespaceNode) : Except String (List NativeSVGCSS.Rule) := do
  let mut pending := [root]
  let mut out : Array NativeSVGCSS.Rule := #[]
  for _ in [:maxInputChars+1] do
    match pending with
    | [] => return out.toList
    | node::rest =>
      pending := rest
      match node with
      | .other _ => pure ()
      | .element name attrs children =>
        if name.namespace_ == some svgURI && name.localPart == "style" then
          for a in attrs do
            if a.name.namespace_.isSome || !["id","type","media"].contains a.name.localPart then throw "unsupported style element attribute"
          let typ := trim ((attr attrs "type").getD "text/css") |>.toLower
          if !["","text/css"].contains typ then throw "unsupported stylesheet type"
          let media := trim ((attr attrs "media").getD "all") |>.toLower
          if !["","all"].contains media then throw "conditional stylesheet media unsupported"
          let mut text : Array String := #[]
          for child in children do
            match child with
            | .other (.text value) | .other (.cdata value) => text := text.push value
            | .other (.comment _) => pure ()
            | _ => throw "style requires text/CDATA"
          let parsed ← NativeSVGCSS.parseSheet sheetProperties (String.join text.toList)
          if out.size+parsed.length > 256 then throw "document CSS rule count exceeds 256"
          out := out ++ parsed.toArray
        else if !(name.namespace_ == some svgURI && ["metadata","title","desc"].contains name.localPart) then
          pending := children ++ pending
  throw "stylesheet traversal exceeds input bound"

/-- One source-bound, bounded document index shared by all SVG roots in an
    HTML document. Cached errors remain errors when a painting root needs them;
    a zero viewport can still suppress its subtree without style interpretation. -/
structure ReferenceContext where
  document : NamespaceNode
  documentURL : Option String
  initialBaseURL : Option String
  references : NativeSVGReferences.Index
  indexingCorrect : NativeSVGReferences.collect document (maxInputChars+1) documentURL initialBaseURL = .ok references
  idsResult : Except String (List String)
  idsCorrect : idsResult = nodeIds document
  rulesResult : Except String (List NativeSVGCSS.Rule)
  rulesCorrect : rulesResult = styleRules document

/-- The initial document base may come from the Lean HTML frontend. Retrieval
    URL identity remains separate for same-document IRI comparisons. -/
def ReferenceContext.create (document : NamespaceNode) (documentURL : Option String := none)
    (initialBaseURL : Option String := none) : Except String ReferenceContext :=
  match indexed : NativeSVGReferences.collect document (maxInputChars+1) documentURL initialBaseURL with
  | .error message => .error message
  | .ok references => .ok {
      document := document
      documentURL := documentURL
      initialBaseURL := initialBaseURL
      references := references
      indexingCorrect := indexed
      idsResult := nodeIds document
      idsCorrect := rfl
      rulesResult := styleRules document
      rulesCorrect := rfl }

theorem ReferenceContext.create_existing (context : ReferenceContext) :
    ReferenceContext.create context.document context.documentURL context.initialBaseURL = .ok context := by
  rcases context with ⟨document,url,base,references,indexed,ids,idsCorrect,rules,rulesCorrect⟩
  subst ids
  subst rules
  simp only [ReferenceContext.create]
  split
  · rename_i message found
    rw [indexed] at found
    cases found
  · rename_i cached found
    have same : cached = references := Except.ok.inj (found.symm.trans indexed)
    subst cached
    rfl

#print axioms ReferenceContext.create_existing

/-- SVG Tiny 1.2 §11.11 (`viewport-fill`, `viewport-fill-opacity` on the root `svg`): the whole
viewport is painted with the colour first. Read as a `rect` with no stroke whose box is the
viewport in the root's user units: the output pixel (d) of user coordinate (u) is
(u - minX)·sx + tx, so the viewport [0, viewportWidth] is [minX - tx/sx, minX + (viewportWidth - tx)/sx].
`none`, and `inherit` (the root inherits the initial value, `none`), paint nothing. -/
private def viewportFillRect (mapping : Mapping) (attrs : List NamespaceAttribute) : Option NamespaceNode :=
  match attr attrs "viewport-fill" with
  | none => none
  | some fill =>
    if ["none","inherit"].contains (trim fill) then none else
    let plain := fun (key value : String) => ({name:={namespace_:=none,localPart:=key},value} : NamespaceAttribute)
    let opacity := match attr attrs "viewport-fill-opacity" with
      | none => []
      | some value => if trim value == "inherit" then [] else [plain "fill-opacity" value]
    let x := mapping.minX - mapping.tx/mapping.sx
    let y := mapping.minY - mapping.ty/mapping.sy
    some (.element {namespace_:=some svgURI,localPart:="rect"}
      ([plain "x" (toString x),plain "y" (toString y),plain "width" (toString (mapping.viewportWidth/mapping.sx)),
        plain "height" (toString (mapping.viewportHeight/mapping.sy)),plain "fill" fill,
        plain "stroke" "none",plain "visibility" "visible"] ++ opacity) [])

/-- SVG 2 §5.1: render an already namespace-expanded SVG fragment, including
    one supplied by an HTML foreign-content parser. The caller owns DOM parsing;
    root validation, SVG style, geometry and viewport semantics remain here. -/
private def parseRootWithContext (root : NamespaceNode) (outputWidth outputHeight : Float)
    (inheritedStyle : Style) (images : Option NativeImage.Store)
    (referenceSource : Unit → Except String (ReferenceContext × List Nat × Option String))
    (glyphs : GlyphTable := #[]) : Except String Scene := do
  let .element name attrs children := root | throw "SVG root must be an element"
  if name.namespace_ != some svgURI || name.localPart != "svg" then throw "root must be svg in the SVG namespace"
  let attrs ← profileLabelsRemoved attrs
  let attrs ← zoomAndPanChecked attrs
  validateAttrs "svg" attrs ["width","height","viewBox","preserveAspectRatio","style","viewport-fill","viewport-fill-opacity"]
  for key in ["width","height"] do
    if let some source := attr attrs key then
      -- `em` and `rem` (BBC News: `width="7em"`) are, like the viewport units, lengths that the
      -- host's layout computed (`CSS.computedFrom`): the output size holds their value.
      let viewportUnit := (trim source).endsWith "vw" || (trim source).endsWith "vh" || (trim source).endsWith "em"
      let size ← if (trim source).endsWith "%" || viewportUnit then
        if outputWidth <= 0 || outputHeight <= 0 then throw "percentage root dimensions require explicit host output viewport"
        -- The host output size already holds the viewport unit's computed value.
        else if viewportUnit then pure 0
        else relativeLength source (if key == "width" then outputWidth else outputHeight)
      else lengthNumber source
      if size < 0 then throw "negative root dimensions"
  let (w,h) ← if outputWidth > 0 && outputHeight > 0 then pure (outputWidth,outputHeight)
    else if outputWidth != 0 || outputHeight != 0 then throw "both output dimensions are required"
    else do
      let rw ← need (attr attrs "width") "root width required unless explicit output viewport is supplied"
      let rh ← need (attr attrs "height") "root height required unless explicit output viewport is supplied"
      pure (← lengthNumber rw,← lengthNumber rh)
  if w <= 0 || h <= 0 || w > 4096 || h > 4096 then throw "output viewport must be positive and at most 4096 pixels"
  let view ← viewBoxValues attrs
  if let some (_,_,vw,vh) := view then
    if vw == 0 || vh == 0 then
      -- Keep a finite identity mapping and the actual backing viewport;
      -- no zero-divisor or hidden subtree is sent to the backend compiler.
      return ← Scene.make w.ceil.toUInt32.toNat h.ceil.toUInt32.toNat (← viewportMapping w h []) []
  let mapping ← viewportMapping w h attrs
  let lengths : LengthContext := match view with
    | none => {width:=w,height:=h}
    | some (_,_,vw,vh) => {width:=vw,height:=vh}
  let (context,sourcePath,rootBase) ← referenceSource ()
  let _ ← context.idsResult
  let rules ← context.rulesResult
  let store := images.getD (imageStore context.document (context.initialBaseURL.orElse fun _ => context.documentURL))
  let paints : PaintContext := {references:=context.references,rules,document:=context.document,images:=store,glyphs}
  let attrs ← applyCSS lengths paints rules "svg" attrs
  validateAttrs "svg" attrs ["width","height","viewBox","preserveAspectRatio","viewport-fill","viewport-fill-opacity"]
  let inherited ← readStyle lengths paints attrs inheritedStyle
  let ancestors := (List.range (sourcePath.length+1)).map (fun depth => sourcePath.take depth)
  let parsedTree ← readListWith (fun child i => readNode context.references rules paints 33
    {lengths,parent:=identityTransform,style:=inherited,path:=sourcePath ++ [i],ancestors,baseURL:=rootBase} child) children
  -- The viewport fill is drawn before the content, as the root's own paint (source path of
  -- the root), so the source paths of the children do not change.
  let background ← match viewportFillRect mapping attrs with
    | none => pure []
    | some rect =>
      let rootContext : ReadContext :=
        {lengths,parent:=identityTransform,style:=inherited,path:=sourcePath,ancestors,baseURL:=rootBase}
      readNode context.references rules paints 33 rootContext rect
  let tree := if displaySuppressed attrs then [] else background ++ parsedTree
  Scene.make w.ceil.toUInt32.toNat h.ceil.toUInt32.toNat mapping tree

/-- Standalone SVG keeps a local original document and the existing public API.
    Context creation is delayed until after zero-viewport suppression. -/
def parseRoot (root : NamespaceNode) (outputWidth outputHeight : Nat := 0)
    (inheritedStyle : Style := {}) (documentURL : Option String := none)
    (images : Option NativeImage.Store := none) : Except String Scene :=
  parseRootWithContext root (Float.ofNat outputWidth) (Float.ofNat outputHeight) inheritedStyle images fun _ => do
    let context ← ReferenceContext.create root documentURL
    let base := match root with
      | .element _ attrs _ => NativeSVGReferences.elementBase attrs documentURL
      | _ => documentURL
    pure (context,[],base)

/-- Select an SVG root from the indexed original document in Lean. The caller
    may normalize only root attributes after its own Lean HTML/CSS computation;
    original children, reference targets, source identity and bases are retained.
    The output viewport may be fractional (CSS pixels of an HTML layout): the viewBox
    maps onto it exactly, and the backing raster is the next whole pixel. -/
def parseRootInContextSized (context : ReferenceContext) (rootSourcePath : List Nat)
    (outputWidth outputHeight : Float := 0) (inheritedStyle : Style := {})
    (rootAttributeNormalizer : List NamespaceAttribute → Except String (List NamespaceAttribute) := fun attrs => .ok attrs)
    (images : Option NativeImage.Store := none) (glyphs : GlyphTable := #[]) : Except String Scene := do
  let initialBase := context.initialBaseURL.orElse (fun _ => context.documentURL)
  let entry ← NativeSVGReferences.locate context.document rootSourcePath initialBase
  let .element name originalAttrs children := entry.node | throw "SVG root source path must select an element"
  let base := NativeSVGReferences.elementBase originalAttrs entry.parentBase
  let attrs ← rootAttributeNormalizer originalAttrs
  parseRootWithContext (.element name attrs children) outputWidth outputHeight inheritedStyle images
    (fun _ => .ok (context,entry.path,base)) glyphs

/-- `parseRootInContextSized` at a viewport of whole pixels. -/
def parseRootInContext (context : ReferenceContext) (rootSourcePath : List Nat)
    (outputWidth outputHeight : Nat := 0) (inheritedStyle : Style := {})
    (rootAttributeNormalizer : List NamespaceAttribute → Except String (List NamespaceAttribute) := fun attrs => .ok attrs)
    (images : Option NativeImage.Store := none) : Except String Scene :=
  parseRootInContextSized context rootSourcePath (Float.ofNat outputWidth) (Float.ofNat outputHeight)
    inheritedStyle rootAttributeNormalizer images

/-- The checks of a standalone SVG document before its tree is read (UTF-8, no DTD, no
processing instruction), and its namespace tree. -/
def checkedRoot (xml : String) : Except String NamespaceNode := do
  if xml.length > maxInputChars then throw "SVG input exceeds 1048576 characters"
  let document ← (parseXML xml).mapError (fun e => s!"XML: {e.message} at {e.position}")
  if let some encoding := document.decl.bind (·.encoding) then
    if encoding.toLower != "utf-8" then throw "SVG host accepts UTF-8 input only"
  if document.doctype.isSome then throw "DOCTYPE/DTD unsupported in SVG profile"
  for node in document.prolog ++ document.epilog do
    match node with | .pi .. => throw "processing instruction unsupported" | _ => pure ()
  parseNamespaceView xml

def parse (xml : String) (outputWidth outputHeight : Nat := 0)
    (documentURL : Option String := none) : Except String Scene := do
  parseRoot (← checkedRoot xml) outputWidth outputHeight {} documentURL

/-! ### A scene given as values, with no SVG text

An app that holds its picture as values (the FOAF graph) can give the elements here
and skip the SVG text, the XML parse and the attribute parse. `directScene` makes what
`parseRootInContext` makes of a root `svg` with `viewBox="0 0 viewWidth viewHeight"`
and these elements. That is not proved: `WebGraph` checks it with differential guards
against the SVG text, and the host test compares the frames. -/

/-- One painted element as values: what `readNode` makes of a `rect`, `circle`,
`line` or `path` element with no `transform`, `opacity`, `pathLength`, `id` or `style`,
whose paint attributes are only `fill`, `stroke`, `stroke-width` and `stroke-linecap`. -/
structure DirectPaint where
  geometry : Geometry
  fill : Paint
  stroke : Paint := .none
  strokeWidth : Float := 1
  lineCap : LineCap := .butt

/-- The colour of `rgb(r,g,b)` with whole components, as the attribute parser reads it. -/
def rgbColor (r g b : Nat) : Color := rgb r g b
/-- The colour reader of this module, for the animation pass (`SVGAnimate`). -/
def colourOf (input : String) : Except String Color := color input

def directScene (width height viewWidth viewHeight : Nat) (inherited : Style) (items : List DirectPaint) :
    Except String Scene := do
  let w := Float.ofNat width
  let h := Float.ofNat height
  if w <= 0 || h <= 0 || w > 4096 || h > 4096 then throw "output viewport must be positive and at most 4096 pixels"
  if viewWidth == 0 || viewHeight == 0 then
    return ← Scene.make width height (← viewportMapping w h []) []
  let viewBox : NamespaceAttribute := ⟨⟨none,"viewBox"⟩,s!"0 0 {viewWidth} {viewHeight}"⟩
  let mapping ← viewportMapping w h [viewBox]
  let mut tree : Array DisplayNode := Array.emptyWithCapacity items.length
  for item in items do
    let style : Style :=
      {inherited with fill := item.fill, stroke := item.stroke, strokeWidth := item.strokeWidth, lineCap := item.lineCap}
    let dashParts ← match item.geometry with
      | .path _ => pure none
      | g => do dashedParts (← g.compile identityTransform) style none
    let primitive : Primitive := {geometry := item.geometry, style, opacity := max 0 (min 1 1), transform := identityTransform, dashParts}
    tree := tree.push (.paint primitive)
  Scene.make width height mapping tree.toList

/- Typed conditions reuse Graphics.Expr's CPU interpreter and WGSL lowering.
   The float scene is separate from the integer-only demo Shape representation. -/
inductive Test where
  | expr (expression : Expr .boolean)
  | not (a : Test)
  | both (a b : Test)
  | either (a b : Test)
private def Test.eval (env : Env) : Test → Bool
  | .expr e => e.eval env | .not a => !(a.eval env)
  | .both a b => a.eval env && b.eval env | .either a b => a.eval env || b.eval env
private def Test.prepare (data : Array Float) : Test → Prepared Bool
  | .expr e => e.prepare data
  | .not a => (a.prepare data).map Bool.not
  | .both a b => (a.prepare data).andThen (fun _ => b.prepare data)
  | .either a b => (a.prepare data).or (b.prepare data)
private theorem Test.prepare_correct (data : Array Float) (test : Test) (env : Env) :
    (test.prepare data).eval env = test.eval {env with data := data} := by
  induction test with
  | expr e => exact Expr.prepare_correct data e env
  | _ => simp_all only [Test.prepare,Test.eval,Prepared.eval_map,
      Prepared.eval_and,Prepared.eval_or,Prepared.eval_andThen]
private def Test.wgsl : Test → String
  | .expr e => e.wgsl | .not a => "!(" ++ a.wgsl ++ ")"
  | .both a b => "(" ++ a.wgsl ++ "&&" ++ b.wgsl ++ ")"
  | .either a b => "(" ++ a.wgsl ++ "||" ++ b.wgsl ++ ")"
private def scalar (base offset : Nat) : Expr .scalar := .param (base+offset)
private def point (base offset : Nat) : Expr .vec2 := .vec (scalar base offset) (scalar base (offset+1))
private def px : Expr .scalar := .dot (.var .position) (.vec (.lit 1) (.lit 0))
private def py : Expr .scalar := .dot (.var .position) (.vec (.lit 0) (.lit 1))
private def squared (e : Expr .vec2) : Expr .scalar := .dot e e
private def le (a b : Expr .scalar) : Test := .expr (.le a b)
private def box (x y w h : Expr .scalar) : Test :=
  .both (.both (le (.lit 0) w) (le (.lit 0) h))
    (.both (.both (le x px) (le px (.add x w))) (.both (le y py) (le py (.add y h))))
private def fillCondition (g : BackendGeometry) (base : Nat) : Test :=
  match g with
  | .rect .. => box (scalar base 0) (scalar base 1) (scalar base 2) (scalar base 3)
  | .circle .. => le (squared (.subV (.var .position) (point base 0))) (.mul (scalar base 2) (scalar base 2))
  | .ellipse .. =>
    let dx := Expr.divide (.sub px (scalar base 0)) (scalar base 2)
    let dy := Expr.divide (.sub py (scalar base 1)) (scalar base 3)
    le (.add (.mul dx dx) (.mul dy dy)) (.lit 1)
  | _ => le (.lit 1) (.lit 0)
private def strokeShapeCondition (g : BackendGeometry) (base : Nat) (cap : LineCap) : Test :=
  let half := Expr.divide (scalar base 16) (.lit 2)
  match g with
  | .rect .. =>
    .both (box (.sub (scalar base 0) half) (.sub (scalar base 1) half)
      (.add (scalar base 2) (scalar base 16)) (.add (scalar base 3) (scalar base 16)))
      (.not (box (.add (scalar base 0) half) (.add (scalar base 1) half)
        (.sub (scalar base 2) (scalar base 16)) (.sub (scalar base 3) (scalar base 16))))
  | .circle .. =>
    let d := squared (.subV (.var .position) (point base 0))
    let inner := Expr.maximum (.lit 0) (.sub (scalar base 2) half)
    let outer := Expr.add (scalar base 2) half
    .both (le (.mul inner inner) d) (le d (.mul outer outer))
  | .line .. =>
    let d := Expr.subV (point base 2) (point base 0)
    let delta := Expr.subV (.var .position) (point base 0)
    let len := squared d
    let h := Expr.divide (.dot delta d) (.maximum len (.divide (.lit 1) (.lit 1000000000000)))
    let butt := .both (.not (le len (.lit 0)))
      (.both (.both (le (.lit 0) h) (le h (.lit 1)))
        (le (squared (.subV delta (.scale h d))) (.mul half half)))
    if cap != .round then butt else
      -- Capsule = finite strip plus its endpoint disks. Cross multiplication
      -- avoids division, including the zero-length round-cap disk case.
      let projection := Expr.dot delta d
      let cross := Expr.sub
        (.mul (.sub px (scalar base 0)) (.sub (scalar base 3) (scalar base 1)))
        (.mul (.sub py (scalar base 1)) (.sub (scalar base 2) (scalar base 0)))
      let strip := Test.both (.not (le len (.lit 0)))
        (.both (.both (le (.lit 0) projection) (le projection len))
          (le (.mul cross cross) (.mul (.mul half half) len)))
      .either strip (.either
        (le (squared delta) (.mul half half))
        (le (squared (.subV (.var .position) (point base 2))) (.mul half half)))
  | _ => le (.lit 1) (.lit 0)
private def strokeCondition (g : BackendGeometry) (base : Nat) (cap : LineCap) : Test :=
  .both (.not (le (scalar base 16) (.lit 0))) (strokeShapeCondition g base cap)
private def triangleCondition (base : Nat) : Test :=
  let a := point base 0
  let b := point base 2
  let c := point base 8
  let cross := fun (u v : Expr .vec2) =>
    Expr.sub (.mul (.dot u (.vec (.lit 1) (.lit 0))) (.dot v (.vec (.lit 0) (.lit 1))))
      (.mul (.dot u (.vec (.lit 0) (.lit 1))) (.dot v (.vec (.lit 1) (.lit 0))))
  let edge := fun u v => cross (.subV v u) (.subV (.var .position) u)
  let ab := edge a b
  let bc := edge b c
  let ca := edge c a
  let area := cross (.subV b a) (.subV c a)
  .both (.not (le (.mul area area) (.lit 0)))
    (.either (.both (le (.lit 0) ab) (.both (le (.lit 0) bc) (le (.lit 0) ca)))
      (.both (le ab (.lit 0)) (.both (le bc (.lit 0)) (le ca (.lit 0)))))
private def pieceCondition (piece : NativeSVGStroke.Piece) (base : Nat) : Test :=
  match piece with
  | .strip .. => strokeCondition (.line 0 0 0 0) base .butt
  | .disk .. => fillCondition (.circle 0 0 0) base
  | .triangle .. => triangleCondition base
private def edgeConditions (a b : Expr .vec2) : Test × Test :=
  let ax := Expr.dot a (.vec (.lit 1) (.lit 0))
  let ay := Expr.dot a (.vec (.lit 0) (.lit 1))
  let bx := Expr.dot b (.vec (.lit 1) (.lit 0))
  let byy := Expr.dot b (.vec (.lit 0) (.lit 1))
  let cross := Expr.sub (.mul (.sub bx ax) (.sub py ay)) (.mul (.sub byy ay) (.sub px ax))
  (.both (.both (le ay py) (.not (le byy py))) (.not (le cross (.lit 0))),
   .both (.both (le byy py) (.not (le ay py))) (.not (le (.lit 0) cross)))
private def windingConditions (base count i : Nat) : Test × Test :=
  edgeConditions (point base (20+2*i)) (point base (20+2*((i+1)%count)))
private def pathConditions (base i : Nat) : Test × Test :=
  edgeConditions (point base (20+4*i)) (point base (22+4*i))
private def boundsCondition (base : Nat) : Test :=
  .both (.both (le (scalar base 0) px) (le px (scalar base 2)))
    (.both (le (scalar base 1) py) (le py (scalar base 3)))
private def windingHit (env : Env) (base count : Nat) (rule : FillRule) : Bool := Id.run do
  let mut winding : Int := 0
  for i in List.range count do
    let (up,down) := windingConditions base count i
    if up.eval env then winding := winding+1
    if down.eval env then winding := winding-1
  return if rule == .nonzero then winding != 0 else winding%2 != 0
private def pathHit (env : Env) (base count : Nat) (rule : FillRule) : Bool := Id.run do
  if !(boundsCondition base).eval env then return false
  let mut winding : Int := 0
  for i in List.range count do
    let (up,down) := pathConditions base i
    if up.eval env then winding := winding+1
    if down.eval env then winding := winding-1
  return if rule == .nonzero then winding != 0 else winding%2 != 0
/-- The two tests of one edge of `pathHit` and `windingHit` as plain code: `edgeConditions`
    of the points at floats `oa` and `ob` of the record, with the same Float operations in
    the same order, and no expression tree, environment or pair (`edgeUp_eq`,
    `polygonUp_eq`). The CPU raster (`SVGRaster`) tests every glyph edge with them. -/
private def edgeUpAt (data : Array Float) (base oa ob : Nat) (q : Float × Float) : Bool :=
  let px := q.1*Float.ofNat 1+q.2*Float.ofNat 0
  let py := q.1*Float.ofNat 0+q.2*Float.ofNat 1
  let a1 := data[base+oa]!
  let a2 := data[base+(oa+1)]!
  let b1 := data[base+ob]!
  let b2 := data[base+(ob+1)]!
  let ax := a1*Float.ofNat 1+a2*Float.ofNat 0
  let ay := a1*Float.ofNat 0+a2*Float.ofNat 1
  let bx := b1*Float.ofNat 1+b2*Float.ofNat 0
  let byy := b1*Float.ofNat 0+b2*Float.ofNat 1
  let cross := (bx-ax)*(py-ay)-(byy-ay)*(px-ax)
  (decide (ay <= py) && !decide (byy <= py)) && !decide (cross <= Float.ofNat 0)
private def edgeDownAt (data : Array Float) (base oa ob : Nat) (q : Float × Float) : Bool :=
  let px := q.1*Float.ofNat 1+q.2*Float.ofNat 0
  let py := q.1*Float.ofNat 0+q.2*Float.ofNat 1
  let a1 := data[base+oa]!
  let a2 := data[base+(oa+1)]!
  let b1 := data[base+ob]!
  let b2 := data[base+(ob+1)]!
  let ax := a1*Float.ofNat 1+a2*Float.ofNat 0
  let ay := a1*Float.ofNat 0+a2*Float.ofNat 1
  let bx := b1*Float.ofNat 1+b2*Float.ofNat 0
  let byy := b1*Float.ofNat 0+b2*Float.ofNat 1
  let cross := (bx-ax)*(py-ay)-(byy-ay)*(px-ax)
  (decide (byy <= py) && !decide (ay <= py)) && !decide (Float.ofNat 0 <= cross)
private def edgeUp (data : Array Float) (base : Nat) (q : Float × Float) (i : Nat) : Bool :=
  edgeUpAt data base (20+4*i) (22+4*i) q
private def edgeDown (data : Array Float) (base : Nat) (q : Float × Float) (i : Nat) : Bool :=
  edgeDownAt data base (20+4*i) (22+4*i) q
private theorem edgeUp_eq (env : Env) (base i : Nat) :
    Test.eval env (pathConditions base i).1 = edgeUp env.data base env.position i := rfl
private theorem edgeDown_eq (env : Env) (base i : Nat) :
    Test.eval env (pathConditions base i).2 = edgeDown env.data base env.position i := rfl

/-- One polygon edge of `windingHit`: from point `i` to point `i+1` (the last to the first). -/
private def polygonEdgeStep (data : Array Float) (base count : Nat) (q : Float × Float) (winding : Int) (i : Nat) : Int :=
  let w := if edgeUpAt data base (20+2*i) (20+2*((i+1)%count)) q then winding+1 else winding
  if edgeDownAt data base (20+2*i) (20+2*((i+1)%count)) q then w-1 else w

private theorem polygonEdge_body (env : Env) (base count i : Nat) (w : Int) :
    (if Test.eval env (windingConditions base count i).fst = true then
        if Test.eval env (windingConditions base count i).snd = true then (pure (ForInStep.yield (w + 1 - 1)) : Id (ForInStep Int))
        else pure (ForInStep.yield (w + 1))
      else
        if Test.eval env (windingConditions base count i).snd = true then pure (ForInStep.yield (w - 1))
        else pure (ForInStep.yield w)) =
      pure (ForInStep.yield (polygonEdgeStep env.data base count env.position w i)) := by
  have up : Test.eval env (windingConditions base count i).1 =
      edgeUpAt env.data base (20+2*i) (20+2*((i+1)%count)) env.position := rfl
  have down : Test.eval env (windingConditions base count i).2 =
      edgeDownAt env.data base (20+2*i) (20+2*((i+1)%count)) env.position := rfl
  rw [up, down]
  unfold polygonEdgeStep
  cases edgeUpAt env.data base (20+2*i) (20+2*((i+1)%count)) env.position <;>
    cases edgeDownAt env.data base (20+2*i) (20+2*((i+1)%count)) env.position <;> rfl

/-- `windingHit` as a loop over `polygonEdgeStep`. -/
private def polygonWindingFrom (data : Array Float) (base : Nat) (q : Float × Float) (count i : Nat)
    (winding : Int) : Int :=
  if i < count then polygonWindingFrom data base q count (i+1) (polygonEdgeStep data base count q winding i) else winding
termination_by count - i

private theorem polygonWindingFrom_eq (data : Array Float) (base : Nat) (q : Float × Float) (count : Nat) :
    ∀ n i winding, count - i = n →
      polygonWindingFrom data base q count i winding = (List.range' i n).foldl (polygonEdgeStep data base count q) winding := by
  intro n
  induction n with
  | zero =>
    intro i winding h
    rw [polygonWindingFrom]
    simp [show ¬ i < count by omega]
  | succ n ih =>
    intro i winding h
    rw [polygonWindingFrom, if_pos (by omega), ih (i+1) _ (by omega)]
    simp [List.range'_succ]

private def windingHitFast (data : Array Float) (base count : Nat) (rule : FillRule) (q : Float × Float) : Bool :=
  let winding := polygonWindingFrom data base q count 0 0
  if rule == .nonzero then winding != 0 else winding%2 != 0

private theorem windingHitFast_eq (env : Env) (base count : Nat) (rule : FillRule) :
    windingHit env base count rule = windingHitFast env.data base count rule env.position := by
  have loop := polygonWindingFrom_eq env.data base env.position count count 0 0 (by omega)
  rw [← List.range_eq_range'] at loop
  simp only [windingHit, windingHitFast, polygonEdge_body, List.forIn_pure_yield_eq_foldl, loop]
  rfl
#print axioms windingHitFast_eq

/-- One edge's change of the winding number in `pathHit`. -/
private def pathEdgeStep (data : Array Float) (base : Nat) (q : Float × Float) (winding : Int) (i : Nat) : Int :=
  let w := if edgeUp data base q i then winding+1 else winding
  if edgeDown data base q i then w-1 else w

/-- The loop body of `pathHit` is `pathEdgeStep`. -/
private theorem pathEdge_body (env : Env) (base i : Nat) (w : Int) :
    (if Test.eval env (pathConditions base i).fst = true then
        if Test.eval env (pathConditions base i).snd = true then (pure (ForInStep.yield (w + 1 - 1)) : Id (ForInStep Int))
        else pure (ForInStep.yield (w + 1))
      else
        if Test.eval env (pathConditions base i).snd = true then pure (ForInStep.yield (w - 1))
        else pure (ForInStep.yield w)) =
      pure (ForInStep.yield (pathEdgeStep env.data base env.position w i)) := by
  rw [edgeUp_eq, edgeDown_eq]
  unfold pathEdgeStep
  cases edgeUp env.data base env.position i <;> cases edgeDown env.data base env.position i <;> rfl

private def pathWindingFrom (data : Array Float) (base : Nat) (q : Float × Float) (count i : Nat)
    (winding : Int) : Int :=
  if i < count then pathWindingFrom data base q count (i+1) (pathEdgeStep data base q winding i) else winding
termination_by count - i

private theorem pathWindingFrom_eq (data : Array Float) (base : Nat) (q : Float × Float) (count : Nat) :
    ∀ n i winding, count - i = n →
      pathWindingFrom data base q count i winding = (List.range' i n).foldl (pathEdgeStep data base q) winding := by
  intro n
  induction n with
  | zero =>
    intro i winding h
    rw [pathWindingFrom]
    simp [show ¬ i < count by omega]
  | succ n ih =>
    intro i winding h
    rw [pathWindingFrom, if_pos (by omega), ih (i+1) _ (by omega)]
    simp [List.range'_succ]

/-- `pathHit` with `pathEdgeStep` in a loop: no list of edge indices and no expression tree. -/
private def pathHitFast (data : Array Float) (base count : Nat) (rule : FillRule) (q : Float × Float) : Bool :=
  let px := q.1*Float.ofNat 1+q.2*Float.ofNat 0
  let py := q.1*Float.ofNat 0+q.2*Float.ofNat 1
  if !((decide (data[base+0]! <= px) && decide (px <= data[base+2]!)) &&
      (decide (data[base+1]! <= py) && decide (py <= data[base+3]!))) then false
  else
    let winding := pathWindingFrom data base q count 0 0
    if rule == .nonzero then winding != 0 else winding%2 != 0

private theorem pathHitFast_eq (env : Env) (base count : Nat) (rule : FillRule) :
    pathHit env base count rule = pathHitFast env.data base count rule env.position := by
  have loop := pathWindingFrom_eq env.data base env.position count count 0 0 (by omega)
  rw [← List.range_eq_range'] at loop
  simp only [pathHit, pathHitFast, pathEdge_body, List.forIn_pure_yield_eq_foldl, loop]
  rfl
#print axioms pathHitFast_eq

/-- The local `py` of `edgeUp` and `edgeDown` at point `q`. -/
def pathSampleY (q : Float × Float) : Float := q.1*Float.ofNat 0+q.2*Float.ofNat 1

/-- The edges of a path record whose two tests can hold on the line at local `py`: an
    edge whose ends are both at or both below `py` (by `<=`, as the tests compare them)
    has both tests false there. -/
def pathSpansAt (data : Array Float) (base count : Nat) (py : Float) : Array Nat := Id.run do
  let mut out := #[]
  for i in [0:count] do
    let a1 := data[base+(20+4*i)]!
    let a2 := data[base+(20+4*i+1)]!
    let b1 := data[base+(22+4*i)]!
    let b2 := data[base+(22+4*i+1)]!
    let ay := a1*Float.ofNat 0+a2*Float.ofNat 1
    let byy := b1*Float.ofNat 0+b2*Float.ofNat 1
    if decide (ay <= py) != decide (byy <= py) then out := out.push i
  return out

/-- `pathHitFast` with the crossing edges of some lines known (`pathSpansAt`): at a point
    on one of those lines (its `pathSampleY` equal, so every comparison with it is the
    same) only those edges are tested; elsewhere every edge is. The CPU raster
    (`SVGRaster`) knows them for the sixteen sample lines of a pixel row. -/
def pathHitSpans (data : Array Float) (base count : Nat) (rule : FillRule)
    (spans : Array (Float × Array Nat)) (q : Float × Float) : Bool :=
  let px := q.1*Float.ofNat 1+q.2*Float.ofNat 0
  let py := q.1*Float.ofNat 0+q.2*Float.ofNat 1
  if !((decide (data[base+0]! <= px) && decide (px <= data[base+2]!)) &&
      (decide (data[base+1]! <= py) && decide (py <= data[base+3]!))) then false
  else
    let winding := match spans.find? (·.1 == py) with
      | some (_,edges) => edges.foldl (pathEdgeStep data base q) 0
      | none => pathWindingFrom data base q count 0 0
    if rule == .nonzero then winding != 0 else winding%2 != 0

/-- Kind: equivalence. Says: with no known lines, `pathHitSpans` is `pathHitFast` (every edge
    is tested). Does not say: anything of a list of lines that `pathSpansAt` did not make. -/
theorem pathHitSpans_nil (data : Array Float) (base count : Nat) (rule : FillRule) (q : Float × Float) :
    pathHitSpans data base count rule #[] q = pathHitFast data base count rule q := by
  simp [pathHitSpans, pathHitFast]

/-- Whether edge `i` of a path record can change the winding number on the line of `q`:
    its two ends compare differently with `q`'s local `y`, by the `<=` of `edgeUp` and
    `edgeDown` on the same Float values. -/
def pathEdgeSpans (data : Array Float) (base : Nat) (q : Float × Float) (i : Nat) : Bool :=
  let py := q.1*Float.ofNat 0+q.2*Float.ofNat 1
  let a1 := data[base+(20+4*i)]!
  let a2 := data[base+(20+4*i+1)]!
  let b1 := data[base+(22+4*i)]!
  let b2 := data[base+(22+4*i+1)]!
  decide (a1*Float.ofNat 0+a2*Float.ofNat 1 <= py) != decide (b1*Float.ofNat 0+b2*Float.ofNat 1 <= py)

/-- An edge that does not span the line of `q` leaves the winding number as it is: both of
    its tests need its ends on two sides of the line. -/
private theorem pathEdgeStep_of_not_spans (data : Array Float) (base : Nat) (q : Float × Float)
    (w : Int) (i : Nat) (h : pathEdgeSpans data base q i = false) : pathEdgeStep data base q w i = w := by
  unfold pathEdgeSpans at h
  unfold pathEdgeStep edgeUp edgeDown edgeUpAt edgeDownAt
  simp only [bne_eq_false_iff_eq, decide_eq_decide] at h
  by_cases hA : data[base+(20+4*i)]!*Float.ofNat 0+data[base+(20+4*i+1)]!*Float.ofNat 1 <=
      q.1*Float.ofNat 0+q.2*Float.ofNat 1 <;>
    by_cases hB : data[base+(22+4*i)]!*Float.ofNat 0+data[base+(22+4*i+1)]!*Float.ofNat 1 <=
      q.1*Float.ofNat 0+q.2*Float.ofNat 1 <;>
    simp_all

/-- A fold that a kept-out element does not change is the fold of the kept elements. -/
theorem foldl_filter_of_fixed {α β : Type} (f : β → α → β) (keep : α → Bool) (l : List α) (b : β)
    (fixed : ∀ x ∈ l, keep x = false → ∀ y, f y x = y) : (l.filter keep).foldl f b = l.foldl f b := by
  induction l generalizing b with
  | nil => rfl
  | cons x rest ih =>
    have restFixed : ∀ x ∈ rest, keep x = false → ∀ y, f y x = y :=
      fun z hz => fixed z (List.mem_cons_of_mem x hz)
    cases hk : keep x with
    | true => simp [hk, ih _ restFixed]
    | false => simp [hk, ih _ restFixed, fixed x List.mem_cons_self hk]

/-- The winding number of a path at `q` from the edges that a filter keeps is the winding
    number from every edge, when the filter keeps every edge that spans the line of `q`:
    the per-tile edge lists of `tilesOf` against the full scan of `pathHitFast`. -/
theorem pathWinding_filter (data : Array Float) (base : Nat) (q : Float × Float) (count : Nat)
    (keep : Nat → Bool) (spans : ∀ i < count, pathEdgeSpans data base q i = true → keep i = true) :
    ((List.range count).filter keep).foldl (pathEdgeStep data base q) 0 = pathWindingFrom data base q count 0 0 := by
  rw [pathWindingFrom_eq data base q count count 0 0 (by omega), ← List.range_eq_range']
  apply foldl_filter_of_fixed
  intro i hi hk w
  apply pathEdgeStep_of_not_spans
  cases hs : pathEdgeSpans data base q i with
  | false => rfl
  | true => simp [spans i (List.mem_range.mp hi) hs] at hk

/-- `pathHitFast` over an edge list: the bounds test, then the winding number from the
    listed edges only. -/
def pathHitList (data : Array Float) (base : Nat) (rule : FillRule) (edges : Array Nat)
    (q : Float × Float) : Bool :=
  let px := q.1*Float.ofNat 1+q.2*Float.ofNat 0
  let py := q.1*Float.ofNat 0+q.2*Float.ofNat 1
  if !((decide (data[base+0]! <= px) && decide (px <= data[base+2]!)) &&
      (decide (data[base+1]! <= py) && decide (py <= data[base+3]!))) then false
  else
    let winding := edges.foldl (pathEdgeStep data base q) 0
    if rule == .nonzero then winding != 0 else winding%2 != 0

/-- The fill over a filtered edge list is the fill over every edge, at a point whose spanning
    edges the filter keeps. -/
theorem pathHitList_eq (data : Array Float) (base count : Nat) (rule : FillRule) (keep : Nat → Bool)
    (q : Float × Float) (spans : ∀ i < count, pathEdgeSpans data base q i = true → keep i = true) :
    pathHitList data base rule ((List.range count).filter keep).toArray q =
      pathHitFast data base count rule q := by
  have w := pathWinding_filter data base q count keep spans
  simp only [pathHitList, pathHitFast, List.foldl_toArray', w]
#print axioms pathHitList_eq

private def windingWGSL (count : Nat) (conditions : Nat → Test × Test) (rule : FillRule) : String :=
  "var winding:i32=0;\n" ++ String.join ((List.range count).map fun i =>
    let (up,down) := conditions i
    "if " ++ up.wgsl ++ " {winding+=1;} if " ++ down.wgsl ++ " {winding-=1;}\n") ++
  (if rule == .nonzero then "let fillHit=winding!=0;\n" else "let fillHit=(winding%2)!=0;\n")
private def polygonWGSL (base count : Nat) (rule : FillRule) : String :=
  windingWGSL count (windingConditions base count) rule

private def resolved (paint : Paint) (style : Style) (alpha : Float) : List Float :=
  match paint with
  | .none => [0,0,0,0]
  | .solid c => [c.r,c.g,c.b,alpha]
  | .current => [style.currentColor.r,style.currentColor.g,style.currentColor.b,alpha]
  | .gradient _ => [0,0,0,0]
  -- A negative alpha marks a gradient: the shader finds its record in the table.
  | .gradientRecord cursor _ => [Float.ofNat cursor,alpha,0,-1]
  | .image _ => [0,0,0,0]
  -- A fourth float below -1 marks an image.
  | .imageRecord cursor _ => [Float.ofNat cursor,alpha,0,-2]
private def pointBounds (points : List Point) : List Float :=
  match points with
  | [] => [0,0,0,0]
  | p::rest =>
    let bounds := rest.foldl (fun (b : Float × Float × Float × Float) p =>
      (min b.1 p.x,min b.2.1 p.y,max b.2.2.1 p.x,max b.2.2.2 p.y)) (p.x,p.y,p.x,p.y)
    [bounds.1,bounds.2.1,bounds.2.2.1,bounds.2.2.2]
private def pointBoundsFast (points : List Point) : List Float :=
  match points with
  | [] => [0,0,0,0]
  | p::rest =>
    let r := rest.foldl BoxFold.add ⟨p.x,p.y,p.x,p.y⟩
    [r.x0,r.y0,r.x1,r.y1]

@[csimp] private theorem pointBounds_eq_fast : @pointBounds = @pointBoundsFast := by
  funext points
  cases points with
  | nil => rfl
  | cons p rest =>
    simp only [pointBounds,pointBoundsFast]
    rw [boxFold_eq rest ⟨p.x,p.y,p.x,p.y⟩]
theorem pointBounds_length (points : List Point) : (pointBounds points).length = 4 := by
  cases points <;> simp [pointBounds]
private def geometryRows : BackendGeometry → List Float
  | .rect x y w h | .ellipse x y w h => [x,y,w,h]
  | .circle x y r => [x,y,r,0]
  | .line x y u v => [x,y,u,v]
  | .polygon points => pointBounds points
  | .path contours => pointBounds (contours.flatMap (·.points))
theorem geometryRows_length (geometry : BackendGeometry) : (geometryRows geometry).length = 4 := by
  cases geometry <;> simp [geometryRows, pointBounds_length]
private theorem resolved_length (paint : Paint) (style : Style) (alpha : Float) :
    (resolved paint style alpha).length = 4 := by
  cases paint <;> simp [resolved]
private def Primitive.effectiveOpacity (p : BackendPrimitive) : Float :=
  if p.transform.det == 0 || !p.style.visible then 0 else p.opacity

theorem Primitive.effectiveOpacity_eq_zero_when_hidden (p : BackendPrimitive)
    (hidden : p.style.visible = false) : p.effectiveOpacity = 0 := by
  simp [Primitive.effectiveOpacity, hidden]
private theorem flatMap_fixed_length {α β : Type} (f : α → List β) (width : Nat)
    (hf : ∀ x, (f x).length = width) (xs : List α) :
    (xs.flatMap f).length = xs.length * width := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.flatMap_cons, List.length_append, hf x, ih,
      List.length_cons, Nat.succ_mul]
    exact Nat.add_comm _ _
def geometryTailRowCount : BackendGeometry → Nat
  | .polygon points => (points.length+1)/2
  | .path contours => (NativeSVGPath.edges contours).length
  | _ => 0

private def geometryTailRowCountFast : BackendGeometry → Nat
  | .polygon points => (points.length+1)/2
  | .path contours => edgeCount contours
  | _ => 0

@[csimp] private theorem geometryTailRowCount_eq_fast :
    @geometryTailRowCount = @geometryTailRowCountFast := by
  funext g; cases g <;> simp [geometryTailRowCount, geometryTailRowCountFast, edges_length]

def geometryTailData : BackendGeometry → List Float
  | .polygon points => points.flatMap (fun p => [p.x,p.y]) ++
      (if points.length%2 == 1 then [0,0] else [])
  | .path contours => (NativeSVGPath.edges contours).flatMap fun (a,b) => [a.x,a.y,b.x,b.y]
  | _ => []
def shaderTailRowsFromHeader (tag count : Nat) : Nat :=
  if tag == Geometry.pathRecordTag then count else (count+1)/2
theorem Geometry.shaderTailRowsFromHeader_eq_tailRows (geometry : BackendGeometry) :
    shaderTailRowsFromHeader geometry.recordTagCount.1 geometry.recordTagCount.2 =
      geometryTailRowCount geometry := by
  cases geometry <;>
    simp [shaderTailRowsFromHeader, Geometry.recordTagCount, Geometry.pathRecordTag,
      Geometry.polygonRecordTag, geometryTailRowCount, Geometry.rectRecordTag,
      Geometry.circleRecordTag, Geometry.ellipseRecordTag, Geometry.lineRecordTag]
theorem geometryTailData_length (geometry : BackendGeometry) :
    (geometryTailData geometry).length = geometryTailRowCount geometry * 4 := by
  cases geometry with
  | rect x y w h => rfl
  | circle x y r => rfl
  | ellipse x y rx ry => rfl
  | line x1 y1 x2 y2 => rfl
  | polygon points =>
    have hflat := flatMap_fixed_length (fun p : Point => [p.x,p.y]) 2 (by intro; rfl) points
    by_cases hodd : points.length % 2 = 1
    · simp [geometryTailData, geometryTailRowCount, hflat, hodd]
      omega
    · have heven : points.length % 2 = 0 := by omega
      simp [geometryTailData, geometryTailRowCount, hflat, heven]
      omega
  | path contours =>
    have hflat := flatMap_fixed_length
      (fun edge : Point × Point => [edge.1.x,edge.1.y,edge.2.x,edge.2.y])
      4 (by intro; rfl) (NativeSVGPath.edges contours)
    simp [geometryTailData, geometryTailRowCount, hflat]
private def geometryTailSize (geometry : BackendGeometry) : Nat := geometryTailRowCount geometry * 4
def primitiveFixedRowCount : Nat := 5
def dashPieceRowCount : Nat := 5
/-- One path of the largest size, with its largest stroke, fits in a scene. -/
theorem maxStrokePath_within_storage :
    (primitiveFixedRowCount + NativeSVGPath.maxPathPoints +
      NativeSVGStroke.maxStrokePieces*dashPieceRowCount)*4 ≤ maxDataFloats := by decide
def affineTransformRowCount : Nat := L4Factoidal.Math.AffineRows.vec4RowCount
def clipRowCount : Nat := 3
def Primitive.headerModeCode (p : BackendPrimitive) : Nat :=
  p.style.lineCap.headerModeBit +
    (if p.transform.identity then 0 else 2) + 4*p.clips.length
theorem Primitive.headerModeCode_roundCap (p : BackendPrimitive) :
    p.headerModeCode % 2 = p.style.lineCap.headerModeBit := by
  cases hcap : p.style.lineCap <;> cases h : p.transform.identity <;>
    simp [Primitive.headerModeCode, LineCap.headerModeBit, hcap, h]
    <;> omega
theorem Primitive.headerModeCode_hasTransform (p : BackendPrimitive) :
    (p.headerModeCode % 4 >= 2) = (!p.transform.identity) := by
  cases hcap : p.style.lineCap <;> cases h : p.transform.identity <;>
    simp [Primitive.headerModeCode, LineCap.headerModeBit, hcap, h]
    <;> omega
theorem Primitive.headerModeCode_clipCount (p : BackendPrimitive) :
    p.headerModeCode / 4 = p.clips.length := by
  cases hcap : p.style.lineCap <;> cases h : p.transform.identity <;>
    simp [Primitive.headerModeCode, LineCap.headerModeBit, hcap, h]
    <;> omega
def Primitive.fixedRows (p : BackendPrimitive) : List Float :=
  let (tag,count) := p.geometry.recordTagCount
  geometryRows p.geometry ++ [Float.ofNat tag,Float.ofNat count,
    if p.style.rule == .evenodd then 1 else 0,Float.ofNat p.headerModeCode] ++
    resolved p.style.fill p.style p.style.fillOpacity ++
    resolved p.style.stroke p.style p.style.strokeOpacity ++
    [p.style.strokeWidth,p.effectiveOpacity,Float.ofNat (p.dashParts.getD []).length,if p.dashParts.isSome then 1 else 0]
theorem Primitive.fixedRows_length (p : BackendPrimitive) :
    p.fixedRows.length = primitiveFixedRowCount * 4 := by
  simp [Primitive.fixedRows, geometryRows_length, resolved_length, primitiveFixedRowCount]
def dashPieceData (width : Float) (piece : NativeSVGStroke.Piece) : List Float :=
  let (geometry,tag,extra) : List Float × Float × List Float := match piece with
    | .strip a b => ([a.x,a.y,b.x,b.y],4, [0,0,0,0])
    | .disk c r => ([c.x,c.y,r,0],2,[0,0,0,0])
    | .triangle a b c => ([a.x,a.y,b.x,b.y],7,[c.x,c.y,0,0])
  geometry ++ [tag,0,0,0] ++ extra ++ [0,0,0,0,width,0,0,0]
theorem dashPieceData_length (width : Float) (piece : NativeSVGStroke.Piece) :
    (dashPieceData width piece).length = dashPieceRowCount * 4 := by
  cases piece <;> simp [dashPieceData, dashPieceRowCount]
def dashPayloadData (width : Float) (pieces : List NativeSVGStroke.Piece) : List Float :=
  pieces.flatMap (dashPieceData width)
theorem dashPayloadData_length (width : Float) (pieces : List NativeSVGStroke.Piece) :
    (dashPayloadData width pieces).length = pieces.length * (dashPieceRowCount * 4) := by
  induction pieces with
  | nil => rfl
  | cons piece rest ih =>
    change (dashPieceData width piece ++ dashPayloadData width rest).length = _
    rw [List.length_append, dashPieceData_length, ih]
    simp [Nat.add_mul, Nat.one_mul, Nat.add_comm]
/-- Optional inverse CTM tail, represented by the shared two-vec4 affine rows. -/
def Primitive.transformTailData (p : BackendPrimitive) : List Float :=
  if p.transform.identity then [] else
    let t := p.transform.inverse
    (t.toPackedRows floatOps).toVec4Rows.flatten
theorem Primitive.transformTailData_length (p : BackendPrimitive) :
    p.transformTailData.length = if p.transform.identity then 0 else affineTransformRowCount * 4 := by
  by_cases h : p.transform.identity
  · simp [Primitive.transformTailData, h]
  · simp only [Primitive.transformTailData, if_neg h]
    rw [L4Factoidal.Math.AffineRows.toVec4Rows_flatten_length]
    rfl
/-- Clip wire record: inverse affine rows (first w is an active flag), then
    local x/y/width/height. Empty/singular clips have a finite inactive record. -/
def ClipRect.rows (clip : ClipRect) : List Float :=
  let active := clip.valid
  let t := if active then clip.transform.inverse else identityTransform
  [t.a,t.c,t.e,if active then 1 else 0,t.b,t.d,t.f,0,
    if active then clip.x else 0,if active then clip.y else 0,
    if active then clip.width else 0,if active then clip.height else 0]

theorem ClipRect.rows_length (clip : ClipRect) : clip.rows.length = clipRowCount*4 := by
  simp [ClipRect.rows,clipRowCount]

def clipPayloadData (clips : List ClipRect) : List Float := clips.flatMap ClipRect.rows

theorem clipPayloadData_length (clips : List ClipRect) :
    (clipPayloadData clips).length = clips.length*(clipRowCount*4) := by
  induction clips with
  | nil => rfl
  | cons clip rest ih =>
      change (clip.rows ++ clipPayloadData rest).length = _
      rw [List.length_append,ClipRect.rows_length,ih]
      simp [List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]

def Primitive.rows (p : BackendPrimitive) : List Float :=
  p.fixedRows ++
  geometryTailData p.geometry ++
  dashPayloadData p.style.strokeWidth (p.dashParts.getD []) ++
  p.transformTailData ++ clipPayloadData p.clips
def Primitive.rowCount (p : BackendPrimitive) : Nat :=
  primitiveFixedRowCount + geometryTailRowCount p.geometry +
  (p.dashParts.getD []).length * dashPieceRowCount +
  (if p.transform.identity then 0 else affineTransformRowCount) + p.clips.length*clipRowCount
theorem Primitive.rowCount_eq_storageRows (p : BackendPrimitive) : p.rowCount = p.storageRows := by
  rfl

def Primitive.shaderRowAdvance (p : BackendPrimitive) : Nat :=
  primitiveFixedRowCount +
  shaderTailRowsFromHeader p.geometry.recordTagCount.1 p.geometry.recordTagCount.2 +
  dashPieceRowCount * (p.dashParts.getD []).length +
  (if p.headerModeCode % 4 >= 2 then affineTransformRowCount else 0) +
  (p.headerModeCode / 4)*clipRowCount

theorem Primitive.clipOffsetRows (p : BackendPrimitive) :
    p.rowCount-p.clips.length*clipRowCount =
      primitiveFixedRowCount + geometryTailRowCount p.geometry +
        (p.dashParts.getD []).length*dashPieceRowCount +
        (if p.transform.identity then 0 else affineTransformRowCount) := by
  simp [Primitive.rowCount]

theorem Primitive.clipRows_within_record (p : BackendPrimitive) (index : Nat)
    (inside : index < p.clips.length) :
    (p.rowCount-p.clips.length*clipRowCount)*4 + (index+1)*(clipRowCount*4) ≤
      p.rowCount*4 := by
  rw [Primitive.clipOffsetRows]
  simp only [Primitive.rowCount,clipRowCount,Nat.add_mul]
  omega
theorem Primitive.shaderRowAdvance_eq_rowCount (p : BackendPrimitive) :
    p.shaderRowAdvance = p.rowCount := by
  cases h : p.transform.identity <;>
    simp [Primitive.shaderRowAdvance, Primitive.rowCount,
      Geometry.shaderTailRowsFromHeader_eq_tailRows,
      Primitive.headerModeCode_hasTransform, Primitive.headerModeCode_clipCount, h, Nat.mul_comm]
theorem Primitive.rows_length (p : BackendPrimitive) :
    p.rows.length = p.rowCount * 4 := by
  by_cases h : p.transform.identity
  · simp [Primitive.rows, Primitive.rowCount, h, Primitive.fixedRows_length,
      geometryTailData_length, dashPayloadData_length, Primitive.transformTailData_length, clipPayloadData_length,
      primitiveFixedRowCount, dashPieceRowCount, clipRowCount, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  · simp [Primitive.rows, Primitive.rowCount, h, Primitive.fixedRows_length,
      geometryTailData_length, dashPayloadData_length, Primitive.transformTailData_length, clipPayloadData_length,
      primitiveFixedRowCount, dashPieceRowCount, affineTransformRowCount, clipRowCount,
      L4Factoidal.Math.AffineRows.vec4RowCount,
      Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
theorem Primitive.rows_length_matches_shaderRowAdvance (p : BackendPrimitive) :
    p.rows.length = p.shaderRowAdvance * 4 := by
  rw [Primitive.rows_length, Primitive.shaderRowAdvance_eq_rowCount]

theorem Primitive.rows_offsets_eq_flattened_length (items : List BackendPrimitive) :
    (items.map fun p => p.rowCount*4).sum = (items.flatMap Primitive.rows).length := by
  rw [List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro primitive _
  exact (Primitive.rows_length primitive).symm
theorem BackendPrimitive.data_length (items : List BackendPrimitive) :
    (items.flatMap Primitive.rows).length = (items.map BackendPrimitive.storageRows).sum*4 := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
    rw [Primitive.rows_length,Primitive.rowCount_eq_storageRows,ih]
    exact (Nat.add_mul _ _ _).symm

def Scene.data (s : Scene) : Array Float :=
  ([s.mapping.sx,s.mapping.sy,s.mapping.tx,s.mapping.ty,
    s.mapping.minX,s.mapping.minY,s.mapping.viewportWidth,s.mapping.viewportHeight] ++
    s.compiled.flatMap Primitive.rows).toArray

private theorem foldl_appendList {α β} (f : β → List α) (items : List β) (acc : Array α) :
    items.foldl (fun acc p => acc.appendList (f p)) acc = (acc.toList ++ items.flatMap f).toArray := by
  induction items generalizing acc with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons, ih]; simp [List.flatMap_cons]

/-- The same floats, pushed onto one array: no list of every float of the scene. -/
private def Scene.dataFast (s : Scene) : Array Float :=
  s.compiled.foldl (fun acc p => acc.appendList p.rows)
    #[s.mapping.sx,s.mapping.sy,s.mapping.tx,s.mapping.ty,
      s.mapping.minX,s.mapping.minY,s.mapping.viewportWidth,s.mapping.viewportHeight]

@[csimp] private theorem Scene.data_eq_fast : @Scene.data = @Scene.dataFast := by
  funext s
  simp only [Scene.data,Scene.dataFast]
  rw [foldl_appendList]

theorem Scene.data_size_eq_record_cursor (s : Scene) :
    s.data.size = 8 + (s.compiled.map fun p => p.rowCount*4).sum := by
  change ([s.mapping.sx,s.mapping.sy,s.mapping.tx,s.mapping.ty,
    s.mapping.minX,s.mapping.minY,s.mapping.viewportWidth,s.mapping.viewportHeight] ++
    s.compiled.flatMap Primitive.rows).length = _
  simp only [List.length_append, List.length_cons, List.length_nil]
  rw [Primitive.rows_offsets_eq_flattened_length]
theorem Scene.data_within_storage_budget (s : Scene) : s.data.size ≤ maxDataFloats := by
  change ([s.mapping.sx,s.mapping.sy,s.mapping.tx,s.mapping.ty,
    s.mapping.minX,s.mapping.minY,s.mapping.viewportWidth,s.mapping.viewportHeight] ++
    s.compiled.flatMap Primitive.rows).length ≤ maxDataFloats
  simp only [List.length_append,List.length_cons,List.length_nil]
  rw [BackendPrimitive.data_length]
  simpa [Nat.add_mul] using compilePrimitives_budget s.mapping s.primitives s.compiled s.compilationCorrect

#print axioms compilePrimitives_length
#print axioms compilePrimitives_budget
#print axioms Scene.make_existing
#print axioms Scene.data_within_storage_budget

/-! ### Storage bytes with no list of floats

`Scene.data` is the reference: the floats of each record, in a list. The host reads
them as IEEE 754 binary32, little-endian. The writers below push the bytes of each
record onto one `ByteArray`, with no list cell and no boxed float. Each writer has a
theorem that it pushes the bytes of its reference list, so `Scene.float32Bytes` has
a `csimp` proof (`Scene.float32Bytes_eq_fast`). -/

/-- One storage float as the GPU reads it: IEEE 754 binary32, little-endian. -/
@[inline] def pushF32 (bytes : ByteArray) (value : Float) : ByteArray :=
  let bits := value.toFloat32.toBits
  bytes.push bits.toUInt8 |>.push (bits >>> 8).toUInt8
    |>.push (bits >>> 16).toUInt8 |>.push (bits >>> 24).toUInt8

/-- Storage floats as binary32 little-endian bytes. -/
def float32Bytes (data : Array Float) : ByteArray :=
  data.foldl pushF32 (ByteArray.emptyWithCapacity (data.size*4))

@[inline] private def push4 (acc : ByteArray) (a b c d : Float) : ByteArray :=
  pushF32 (pushF32 (pushF32 (pushF32 acc a) b) c) d

/-- Point bounds as a fold with no first-point case: `none` before the first point. -/
private def boundsStep : Option BoxFold → Point → Option BoxFold
  | none, p => some ⟨p.x,p.y,p.x,p.y⟩
  | some b, p => some (b.add p)

private theorem boundsStep_some (points : List Point) (b : BoxFold) :
    points.foldl boundsStep (some b) = some (points.foldl BoxFold.add b) := by
  induction points generalizing b with
  | nil => rfl
  | cons p ps ih => exact ih (b.add p)

private def boundsRows : Option BoxFold → List Float
  | none => [0,0,0,0]
  | some r => [r.x0,r.y0,r.x1,r.y1]

private theorem pointBounds_eq_step (points : List Point) :
    pointBounds points = boundsRows (points.foldl boundsStep none) := by
  rw [pointBounds_eq_fast]
  cases points with
  | nil => rfl
  | cons p rest =>
    simp only [pointBoundsFast, List.foldl_cons, boundsStep]
    rw [boundsStep_some]; rfl

/-- Bounds of all points of all contours, with no list of all points. -/
private def contourBounds (contours : List NativeSVGPath.LinearContour) : Option BoxFold :=
  contours.foldl (fun acc c => c.points.foldl boundsStep acc) none

private theorem contourBounds_eq (contours : List NativeSVGPath.LinearContour) :
    (contours.flatMap (·.points)).foldl boundsStep none = contourBounds contours := by
  rw [List.foldl_flatMap]; rfl

private def writeBounds (acc : ByteArray) : Option BoxFold → ByteArray
  | none => push4 acc 0 0 0 0
  | some r => push4 acc r.x0 r.y0 r.x1 r.y1

private theorem writeBounds_eq (acc : ByteArray) (b : Option BoxFold) :
    writeBounds acc b = (boundsRows b).foldl pushF32 acc := by
  cases b <;> rfl

private def writeGeometryRows (acc : ByteArray) : BackendGeometry → ByteArray
  | .rect x y w h | .ellipse x y w h => push4 acc x y w h
  | .circle x y r => push4 acc x y r 0
  | .line x y u v => push4 acc x y u v
  | .polygon points => writeBounds acc (points.foldl boundsStep none)
  | .path contours => writeBounds acc (contourBounds contours)

private theorem writeGeometryRows_eq (acc : ByteArray) (g : BackendGeometry) :
    writeGeometryRows acc g = (geometryRows g).foldl pushF32 acc := by
  cases g with
  | polygon points => simp only [writeGeometryRows, geometryRows, pointBounds_eq_step, writeBounds_eq]
  | path contours =>
    simp only [writeGeometryRows, geometryRows, pointBounds_eq_step, contourBounds_eq, writeBounds_eq]
  | _ => rfl

/-- The fill edges of one closed contour, `prev` to each next point, then the last
point back to `first`: the pairs of `NativeSVGPath.edges`, with no list of pairs. -/
private def writeEdgesFrom (first : Point) : Point → List Point → ByteArray → ByteArray
  | prev, [], acc => push4 acc prev.x prev.y first.x first.y
  | prev, q::qs, acc => writeEdgesFrom first q qs (push4 acc prev.x prev.y q.x q.y)

private def edgeWords (acc : ByteArray) (e : Point × Point) : ByteArray :=
  [e.1.x,e.1.y,e.2.x,e.2.y].foldl pushF32 acc

private theorem writeEdgesFrom_eq (first prev : Point) (qs : List Point) (acc : ByteArray) :
    ((prev::qs).zip (qs ++ [first])).foldl edgeWords acc = writeEdgesFrom first prev qs acc := by
  induction qs generalizing prev acc with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.cons_append, List.zip_cons_cons, List.foldl_cons]
    rw [ih]; rfl

private def writeContourEdges (acc : ByteArray) (c : NativeSVGPath.LinearContour) : ByteArray :=
  match c.points with
  | [] => acc
  | p::rest => writeEdgesFrom p p rest acc

private theorem writeContourEdges_eq (acc : ByteArray) (c : NativeSVGPath.LinearContour) :
    (c.points.zip (c.points.drop 1 ++ c.points.take 1)).foldl edgeWords acc =
      writeContourEdges acc c := by
  unfold writeContourEdges
  split
  · rename_i h; simp [h]
  · rename_i p rest h
    rw [h]
    exact writeEdgesFrom_eq p p rest acc

private def writeGeometryTail (acc : ByteArray) : BackendGeometry → ByteArray
  | .polygon points =>
    let acc := points.foldl (fun acc p => pushF32 (pushF32 acc p.x) p.y) acc
    if points.length%2 == 1 then pushF32 (pushF32 acc 0) 0 else acc
  | .path contours => contours.foldl writeContourEdges acc
  | _ => acc

private theorem writeGeometryTail_eq (acc : ByteArray) (g : BackendGeometry) :
    writeGeometryTail acc g = (geometryTailData g).foldl pushF32 acc := by
  cases g with
  | polygon points =>
    simp only [writeGeometryTail, geometryTailData, List.foldl_append, List.foldl_flatMap]
    split <;> rfl
  | path contours =>
    simp only [writeGeometryTail, geometryTailData, NativeSVGPath.edges, List.foldl_flatMap]
    congr 1
    funext acc c
    rw [← writeContourEdges_eq]
    rfl
  | _ => rfl

private def writeResolved (acc : ByteArray) (paint : Paint) (style : Style) (alpha : Float) : ByteArray :=
  match paint with
  | .none => push4 acc 0 0 0 0
  | .solid c => push4 acc c.r c.g c.b alpha
  | .current => push4 acc style.currentColor.r style.currentColor.g style.currentColor.b alpha
  | .gradient _ => push4 acc 0 0 0 0
  | .gradientRecord cursor _ => push4 acc (Float.ofNat cursor) alpha 0 (-1)
  | .image _ => push4 acc 0 0 0 0
  | .imageRecord cursor _ => push4 acc (Float.ofNat cursor) alpha 0 (-2)

private theorem writeResolved_eq (acc : ByteArray) (paint : Paint) (style : Style) (alpha : Float) :
    writeResolved acc paint style alpha = (resolved paint style alpha).foldl pushF32 acc := by
  cases paint <;> rfl

private def Primitive.writeFixed (p : BackendPrimitive) (acc : ByteArray) : ByteArray :=
  let (tag,count) := p.geometry.recordTagCount
  let acc := writeGeometryRows acc p.geometry
  let acc := push4 acc (Float.ofNat tag) (Float.ofNat count)
    (if p.style.rule == .evenodd then 1 else 0) (Float.ofNat p.headerModeCode)
  let acc := writeResolved acc p.style.fill p.style p.style.fillOpacity
  let acc := writeResolved acc p.style.stroke p.style p.style.strokeOpacity
  push4 acc p.style.strokeWidth p.effectiveOpacity (Float.ofNat (p.dashParts.getD []).length)
    (if p.dashParts.isSome then 1 else 0)

private theorem Primitive.writeFixed_eq (p : BackendPrimitive) (acc : ByteArray) :
    p.writeFixed acc = p.fixedRows.foldl pushF32 acc := by
  simp only [Primitive.writeFixed, Primitive.fixedRows, List.foldl_append,
    writeGeometryRows_eq, writeResolved_eq]
  rfl

private def writeDashPiece (width : Float) (acc : ByteArray) : NativeSVGStroke.Piece → ByteArray
  | .strip a b => push4 (push4 (push4 (push4 (push4 acc a.x a.y b.x b.y) 4 0 0 0) 0 0 0 0) 0 0 0 0) width 0 0 0
  | .disk c r => push4 (push4 (push4 (push4 (push4 acc c.x c.y r 0) 2 0 0 0) 0 0 0 0) 0 0 0 0) width 0 0 0
  | .triangle a b c => push4 (push4 (push4 (push4 (push4 acc a.x a.y b.x b.y) 7 0 0 0) c.x c.y 0 0) 0 0 0 0) width 0 0 0

private theorem writeDashPiece_eq (width : Float) (acc : ByteArray) (piece : NativeSVGStroke.Piece) :
    writeDashPiece width acc piece = (dashPieceData width piece).foldl pushF32 acc := by
  cases piece <;> rfl

private def Primitive.writeTransformTail (p : BackendPrimitive) (acc : ByteArray) : ByteArray :=
  if p.transform.identity then acc else
    let r := p.transform.inverse.toPackedRows floatOps
    push4 (push4 acc r.xx r.xy r.tx r.pad0) r.yx r.yy r.ty r.pad1

private theorem Primitive.writeTransformTail_eq (p : BackendPrimitive) (acc : ByteArray) :
    p.writeTransformTail acc = p.transformTailData.foldl pushF32 acc := by
  simp only [Primitive.writeTransformTail, Primitive.transformTailData]
  split <;> rfl

private def writeClip (acc : ByteArray) (clip : ClipRect) : ByteArray :=
  let active := clip.valid
  let t := if active then clip.transform.inverse else identityTransform
  push4 (push4 (push4 acc t.a t.c t.e (if active then 1 else 0)) t.b t.d t.f 0)
    (if active then clip.x else 0) (if active then clip.y else 0)
    (if active then clip.width else 0) (if active then clip.height else 0)

private theorem writeClip_eq (acc : ByteArray) (clip : ClipRect) :
    writeClip acc clip = clip.rows.foldl pushF32 acc := rfl

/-- The bytes of one record, pushed with no list: the same bytes as `Primitive.rows`. -/
def Primitive.writeRows (acc : ByteArray) (p : BackendPrimitive) : ByteArray :=
  let acc := p.writeFixed acc
  let acc := writeGeometryTail acc p.geometry
  let acc := (p.dashParts.getD []).foldl (writeDashPiece p.style.strokeWidth) acc
  let acc := p.writeTransformTail acc
  p.clips.foldl writeClip acc

theorem Primitive.writeRows_eq (acc : ByteArray) (p : BackendPrimitive) :
    Primitive.writeRows acc p = p.rows.foldl pushF32 acc := by
  have dash : writeDashPiece p.style.strokeWidth =
      fun acc piece => (dashPieceData p.style.strokeWidth piece).foldl pushF32 acc := by
    funext acc piece; exact writeDashPiece_eq _ acc piece
  have clip : writeClip = fun acc clip => clip.rows.foldl pushF32 acc := by
    funext acc clip; exact writeClip_eq acc clip
  simp only [Primitive.writeRows, Primitive.rows, List.foldl_append, Primitive.writeFixed_eq,
    writeGeometryTail_eq, Primitive.writeTransformTail_eq, dashPayloadData, clipPayloadData,
    List.foldl_flatMap, dash, clip]

/-- Count of storage floats, with no list. Equal to `s.data.size` (`Scene.dataSize_eq`). -/
def Scene.dataSize (s : Scene) : Nat :=
  s.compiled.foldl (fun n p => n + p.rowCount*4) 8

private theorem foldl_add_sum (items : List BackendPrimitive) (k : Nat) :
    items.foldl (fun n p => n + p.rowCount*4) k = k + (items.map fun p => p.rowCount*4).sum := by
  induction items generalizing k with
  | nil => simp
  | cons p ps ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [ih]; omega

theorem Scene.dataSize_eq (s : Scene) : s.dataSize = s.data.size := by
  rw [Scene.data_size_eq_record_cursor]; exact foldl_add_sum s.compiled 8

/-- The storage bytes of a scene. Reference: `float32Bytes s.data`. -/
def Scene.float32Bytes (s : Scene) : ByteArray := NativeSVG.float32Bytes s.data

private def Scene.float32BytesFast (s : Scene) : ByteArray :=
  let m := s.mapping
  s.compiled.foldl Primitive.writeRows
    (push4 (push4 (ByteArray.emptyWithCapacity (s.dataSize*4)) m.sx m.sy m.tx m.ty)
      m.minX m.minY m.viewportWidth m.viewportHeight)

@[csimp] private theorem Scene.float32Bytes_eq_fast :
    @Scene.float32Bytes = @Scene.float32BytesFast := by
  funext s
  simp only [Scene.float32Bytes, Scene.float32BytesFast, NativeSVG.float32Bytes, Scene.data,
    List.foldl_toArray, List.foldl_append, List.foldl_flatMap]
  congr 1
  funext acc p
  exact (Primitive.writeRows_eq acc p).symm

#print axioms Primitive.writeRows_eq
#print axioms Scene.dataSize_eq
#print axioms Scene.float32Bytes_eq_fast

private def Primitive.wgsl (p : BackendPrimitive) (base : Nat) : String :=
  "{\n" ++
  (match p.geometry with
   | .polygon points => polygonWGSL base points.length p.style.rule
   | .path contours => windingWGSL (NativeSVGPath.edges contours).length (pathConditions base) p.style.rule
   | _ => "let fillHit=" ++ (fillCondition p.geometry base).wgsl ++ ";\n") ++
  "let strokeHit=" ++ (strokeCondition p.geometry base p.style.lineCap).wgsl ++ ";\n" ++
  s!"let fill=params.rows[{base/4+2}];let stroke=params.rows[{base/4+3}];\n" ++
  "var element=vec4f(0.0);\nif fillHit {element=vec4f(fill.rgb*fill.a,fill.a);}\n" ++
  "if strokeHit {element=vec4f(stroke.rgb*stroke.a,stroke.a)+element*(1.0-stroke.a);}\n" ++
  s!"let opacity=params.rows[{base/4+4}].y;\n" ++
  "rgb=element.rgb*opacity+rgb*(1.0-element.a*opacity);\n}\n"
-- Conditions retain the shared typed expression semantics; only their parameter
-- base is relocated to a runtime record row. No per-primitive shader expansion.
private def relativeCondition (test : Test) : String :=
  test.wgsl.replace "params.rows[" "params.rows[base+"
private def shaderCase (tag : Nat) (g : BackendGeometry) : String :=
  s!"case {tag}u: " ++ "{fillHit=" ++ relativeCondition (fillCondition g 0) ++
  ";strokeHit=" ++ relativeCondition (strokeCondition g 0 .butt) ++ ";}\n"
/-- Screen tile side in pixels for the primitive lists. -/
def tileSize : Nat := 32

/-- Limit on the list entries of all tiles; it bounds the artifact size. -/
def maxTileEntries : Nat := 1000000

/-- A conservative box of a compiled primitive in pixels: the local bounds,
widened for a stroke, through the transform and the page mapping, with a
margin. `none` means the box is not known, and the primitive joins every tile.
Clips can only shrink what is painted, so they are not used. -/
def Primitive.screenBox (m : Mapping) (p : BackendPrimitive) :
    Option (Float × Float × Float × Float) :=
  let bounds : List Float := match p.geometry with
    | .rect x y w h => [min x (x+w),min y (y+h),max x (x+w),max y (y+h)]
    | .circle cx cy r => [cx-r,cy-r,cx+r,cy+r]
    | .ellipse cx cy rx ry => [cx-rx,cy-ry,cx+rx,cy+ry]
    | .line x1 y1 x2 y2 => [min x1 x2,min y1 y2,max x1 x2,max y1 y2]
    | .polygon points => pointBounds points
    | .path contours => pointBounds (contours.flatMap (·.points))
  match bounds with
  | [x0,y0,x1,y1] =>
    let pad : Float := match p.style.stroke with
      | .none => 0
      -- A miter tip is at most miterLimit*width/2 from its vertex, and a square
      -- cap's corner is less than width from its end.
      | _ => (max 2 (p.style.miterLimit/2))*p.style.strokeWidth+1
    let corners := [(x0-pad,y0-pad),(x1+pad,y0-pad),(x0-pad,y1+pad),(x1+pad,y1+pad)]
    let pixels := corners.map fun (x,y) =>
      let w := p.transform.apply x y
      ((w.1-m.minX)*m.sx+m.tx,(w.2-m.minY)*m.sy+m.ty)
    let xs := pixels.map (·.1)
    let ys := pixels.map (·.2)
    if m.sx <= 0 || m.sy <= 0 || (xs++ys).any (fun v => v.isNaN || v.isInf) then none
    else some (xs.foldl min (xs.headD 0)-2,ys.foldl min (ys.headD 0)-2,
               xs.foldl max (xs.headD 0)+2,ys.foldl max (ys.headD 0)+2)
  | _ => none

/-- The bounds of `Primitive.screenBox` with no list: `pointBounds` always has four
values, so the reference's other case is never taken. -/
private def geometryBox : BackendGeometry → BoxFold
  | .rect x y w h => ⟨min x (x+w),min y (y+h),max x (x+w),max y (y+h)⟩
  | .circle cx cy r => ⟨cx-r,cy-r,cx+r,cy+r⟩
  | .ellipse cx cy rx ry => ⟨cx-rx,cy-ry,cx+rx,cy+ry⟩
  | .line x1 y1 x2 y2 => ⟨min x1 x2,min y1 y2,max x1 x2,max y1 y2⟩
  | .polygon points => (points.foldl boundsStep none).getD ⟨0,0,0,0⟩
  | .path contours => (contourBounds contours).getD ⟨0,0,0,0⟩

/-- `Primitive.screenBox` with the same Float operations in the same order, and no
list of corners. `Primitive.screenBox_eq_fast` proves it equal. -/
private def Primitive.screenBoxFast (m : Mapping) (p : BackendPrimitive) :
    Option (Float × Float × Float × Float) :=
  let b := geometryBox p.geometry
  let pad : Float := match p.style.stroke with
    | .none => 0
    | _ => (max 2 (p.style.miterLimit/2))*p.style.strokeWidth+1
  let px := fun (x y : Float) =>
    let w := p.transform.apply x y
    ((w.1-m.minX)*m.sx+m.tx,(w.2-m.minY)*m.sy+m.ty)
  let c0 := px (b.x0-pad) (b.y0-pad)
  let c1 := px (b.x1+pad) (b.y0-pad)
  let c2 := px (b.x0-pad) (b.y1+pad)
  let c3 := px (b.x1+pad) (b.y1+pad)
  let bad := fun (v : Float) => v.isNaN || v.isInf
  if m.sx <= 0 || m.sy <= 0 ||
      (bad c0.1 || (bad c1.1 || (bad c2.1 || (bad c3.1 ||
        (bad c0.2 || (bad c1.2 || (bad c2.2 || (bad c3.2 || false)))))))) then none
  else some (min (min (min (min c0.1 c0.1) c1.1) c2.1) c3.1-2,
             min (min (min (min c0.2 c0.2) c1.2) c2.2) c3.2-2,
             max (max (max (max c0.1 c0.1) c1.1) c2.1) c3.1+2,
             max (max (max (max c0.2 c0.2) c1.2) c2.2) c3.2+2)

private theorem bounds_rows_box (b : Option BoxFold) :
    boundsRows b = [(b.getD ⟨0,0,0,0⟩).x0,(b.getD ⟨0,0,0,0⟩).y0,(b.getD ⟨0,0,0,0⟩).x1,(b.getD ⟨0,0,0,0⟩).y1] := by
  cases b <;> rfl

@[csimp] private theorem Primitive.screenBox_eq_fast :
    @Primitive.screenBox = @Primitive.screenBoxFast := by
  funext m p
  unfold Primitive.screenBox Primitive.screenBoxFast
  cases hg : p.geometry with
  | polygon points =>
    dsimp only [geometryBox]
    rw [pointBounds_eq_step]
    cases points.foldl boundsStep none <;>
      simp only [boundsRows, Option.getD, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.any_cons, List.any_nil, List.foldl_cons, List.foldl_nil, List.headD_cons,
        Bool.or_false]
  | path contours =>
    dsimp only [geometryBox]
    rw [pointBounds_eq_step, contourBounds_eq]
    cases contourBounds contours <;>
      simp only [boundsRows, Option.getD, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.any_cons, List.any_nil, List.foldl_cons, List.foldl_nil, List.headD_cons,
        Bool.or_false]
  | _ =>
    simp only [geometryBox, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.any_cons, List.any_nil, List.foldl_cons, List.foldl_nil, List.headD_cons, Bool.or_false]

#print axioms Primitive.screenBox_eq_fast


/-- The tile of a pixel coordinate, kept in `0..count-1`. -/
private def tileIndex (value : Float) (count : Nat) : Nat :=
  if value <= 0 then 0
  else min (count-1) (value/tileSize.toFloat).floor.toUInt64.toNat

/-- Header words of one paint, with `pixels` as the table offset of an image. -/
private def Paint.tableWordsAt (paint : Paint) (start : Nat) (offsets : Std.HashMap Nat Nat) : List Float :=
  match paint with
  | .imageRecord _ record => record.words (start+offsets.getD record.id 0)
  | other => other.tableWords

/-- `Bitmap.word` of the bytes `rgba`: the pixel as one word, red in the low byte, with 32-bit
operations and no closure. A canvas frame of Particle Rex on the iOS and Android host path pushes
each canvas pixel through this (about 290,000 a frame); `Bitmap.word` cost about 240
instructions a pixel there (issue https://github.com/danbri/factoidal-core/issues/1561). -/
@[inline] def bitmapWord (rgba : ByteArray) (i : Nat) : Nat :=
  let k := 4 * i
  ((rgba.get! k).toUInt32 ||| ((rgba.get! (k+1)).toUInt32 <<< 8) |||
    ((rgba.get! (k+2)).toUInt32 <<< 16) ||| ((rgba.get! (k+3)).toUInt32 <<< 24)).toNat

#guard let b : L4Factoidal.Rendering.Bitmap := ⟨3,1,⟨#[0,0,0,0, 1,2,3,4, 255,128,7,255]⟩⟩
  (List.range 3).all fun i => bitmapWord b.rgba i == b.word i
#guard let bytes := (List.range 1024).foldl (fun (a : ByteArray) i => a.push ((i * 37 + i / 5) % 256).toUInt8) ByteArray.empty
  let b : L4Factoidal.Rendering.Bitmap := ⟨256,1,bytes⟩
  (List.range 256).all fun i => bitmapWord b.rgba i == b.word i

/-- The words of all records as binary32 bit patterns, in the order that
`compilePrimitives` gave their cursors; then the pixels of each image once, one
word for each pixel; then the count of those words. -/
private def paintTailOf (compiled : List BackendPrimitive) : Array Nat := Id.run do
  let mut offsets : Std.HashMap Nat Nat := {}
  let mut bitmaps : Array L4Factoidal.Rendering.Bitmap := #[]
  let mut used := 0
  for p in compiled do
    for paint in [p.style.fill,p.style.stroke] do
      if let .imageRecord _ record := paint then
        if !offsets.contains record.id then
          offsets := offsets.insert record.id used
          bitmaps := bitmaps.push record.bitmap
          used := used+record.bitmap.width*record.bitmap.height
  let start := (compiled.flatMap Primitive.paintWords).length
  let words := compiled.flatMap fun p =>
    p.style.fill.tableWordsAt start offsets ++ p.style.stroke.tableWordsAt start offsets
  let mut out := (words.map (·.toFloat32.toBits.toNat)).toArray
  for bitmap in bitmaps do
    for i in [0:bitmap.width*bitmap.height] do
      out := out.push (bitmapWord bitmap.rgba i)
  return out.push (start+used)

/-- The edge list word of a tile entry that names no list: the shader walks every edge. -/
def allEdges : Nat := 4294967295

/-- Limit on the words of all tile edge lists; past it an entry walks every edge. -/
def maxTileEdgeWords : Nat := 4000000

/-- The range of local `y` that the samples of a pixel box `x0..x1 × y0..y1` can have in a
primitive's own space (page mapping, then the primitive's inverse transform), widened by a
sixteenth of its height and 1/4096 of its size, far more than the rounding of the shader's
binary32 arithmetic;
`none` when a corner is not finite. -/
def Primitive.localRows (m : Mapping) (p : BackendPrimitive) (x0 y0 x1 y1 : Float) : Option (Float × Float) :=
  let inv := p.transform.inverse
  let ys := [(x0,y0),(x1,y0),(x0,y1),(x1,y1)].map fun (x,y) =>
    (inv.apply ((x-m.tx)/m.sx+m.minX) ((y-m.ty)/m.sy+m.minY)).2
  if ys.any (fun v => v.isNaN || v.isInf) then none
  else
    let lo := ys.foldl min (ys.headD 0)
    let hi := ys.foldl max (ys.headD 0)
    let margin := (hi-lo)/16+(lo.abs+hi.abs)/4096+1/4096
    some (lo-margin,hi+margin)

/-- The edges of a path's fill that can change the winding number of a sample whose local
`y` is in `lo..hi`: every edge but those with both ends below `lo` or both above `hi`. -/
def edgeMeets (edges : Array (Float × Float)) (lo hi : Float) (i : Nat) : Bool :=
  let (a,b) := edges[i]!
  !(max a b < lo) && !(min a b > hi)
def edgesMeeting (edges : Array (Float × Float)) (lo hi : Float) : Array Nat :=
  (Array.range edges.size).filter (edgeMeets edges lo hi)

/-- The indices from `i` below `n` that satisfy `p`, pushed onto `acc`: one tail call per index,
no `Array.range` (issue https://github.com/danbri/factoidal-core/issues/1124: the band change
made an `Array.range` for every row band of every tile, 47 M instructions of 654 M). -/
@[specialize] def filterRangeGo (p : Nat → Bool) (n i : Nat) (acc : Array Nat) : Array Nat :=
  if h : i < n then filterRangeGo p n (i+1) (if p i then acc.push i else acc) else acc
termination_by n - i

theorem filterRangeGo_eq (p : Nat → Bool) (n : Nat) : ∀ (k i : Nat) (acc : Array Nat), n - i = k →
    filterRangeGo p n i acc = acc ++ ((List.range' i (n-i)).filter p).toArray := by
  intro k
  induction k with
  | zero =>
    intro i acc hk
    unfold filterRangeGo
    have : ¬ i < n := by omega
    simp [this, hk]
  | succ k ih =>
    intro i acc hk
    unfold filterRangeGo
    have hi : i < n := by omega
    simp only [hi, dite_true]
    rw [ih (i+1) _ (by omega)]
    have : n - i = (n - (i+1)) + 1 := by omega
    rw [this, List.range'_succ]
    cases hp : p i <;> simp [hp]

/-- Says: the loop gives the indices that `(Array.range n).filter p` gives, in order. -/
theorem filterRangeGo_range (p : Nat → Bool) (n : Nat) :
    filterRangeGo p n 0 #[] = (Array.range n).filter p := by
  rw [filterRangeGo_eq p n (n - 0) 0 #[] rfl]
  apply Array.ext'
  simp [Array.toList_range, List.range_eq_range']

/-- `edgesMeeting` by `filterRangeGo`; the compiler uses it in place of `edgesMeeting`
(`edgesMeeting_eq_loop`, `@[csimp]`). -/
def edgesMeetingLoop (edges : Array (Float × Float)) (lo hi : Float) : Array Nat :=
  filterRangeGo (edgeMeets edges lo hi) edges.size 0 #[]

@[csimp] theorem edgesMeeting_eq_loop : @edgesMeeting = @edgesMeetingLoop := by
  funext edges lo hi
  rw [edgesMeeting, edgesMeetingLoop, filterRangeGo_range]
/-- `edgesMeeting` is a filter of `List.range`, the form of `pathHitList_eq`. -/
theorem edgesMeeting_eq (edges : Array (Float × Float)) (lo hi : Float) :
    edgesMeeting edges lo hi = ((List.range edges.size).filter (edgeMeets edges lo hi)).toArray := by
  apply Array.ext'
  simp [edgesMeeting, Array.toList_range]

/-- A box in the primitive's space that holds every point a dash piece covers: the
    piece's points, widened by the stroke width (a strip), the radius (a disk), or a
    millionth (a triangle), with room for rounding. -/
def pieceBox (piece : NativeSVGStroke.Piece) (width : Float) : Float × Float × Float × Float :=
  match piece with
  | .strip a b =>
    let m := width.abs*1.001+1e-6
    (min a.x b.x-m,min a.y b.y-m,max a.x b.x+m,max a.y b.y+m)
  | .disk c r =>
    let m := r.abs*1.001+1e-6
    (c.x-m,c.y-m,c.x+m,c.y+m)
  | .triangle a b c =>
    let m := 1e-6*(1+max (max (max a.x.abs a.y.abs) (max b.x.abs b.y.abs)) (max c.x.abs c.y.abs))
    (min (min a.x b.x) c.x-m,min (min a.y b.y) c.y-m,max (max a.x b.x) c.x+m,max (max a.y b.y) c.y+m)

/-- A clip rectangle's box in target pixels (its corners through its transform and the page
mapping, with the margin of `Primitive.screenBox`); `none` for a clip that `ClipRect.valid`
refuses or a corner that is not finite. -/
def ClipRect.screenBox (m : Mapping) (clip : ClipRect) : Option (Float × Float × Float × Float) :=
  if !clip.valid then none else
  let pixels := [(clip.x,clip.y),(clip.x+clip.width,clip.y),(clip.x,clip.y+clip.height),
      (clip.x+clip.width,clip.y+clip.height)].map fun (x,y) =>
    let w := clip.transform.apply x y
    ((w.1-m.minX)*m.sx+m.tx,(w.2-m.minY)*m.sy+m.ty)
  let xs := pixels.map (·.1)
  let ys := pixels.map (·.2)
  if m.sx <= 0 || m.sy <= 0 || (xs++ys).any (fun v => v.isNaN || v.isInf) then none
  else some (xs.foldl min (xs.headD 0)-2,ys.foldl min (ys.headD 0)-2,
             xs.foldl max (xs.headD 0)+2,ys.foldl max (ys.headD 0)+2)

/-- The pixels a primitive can paint: its conservative box (`Primitive.screenBox`) cut to the
box of each of its clips. A sample outside a clip's box fails that clip's test
(`ClipRect.contains`, `clipPass`), and a record whose clip fails covers nothing there
(`Primitive.sampleStep_clip_fail`), so a tile outside this box can leave the record out. That
the box holds every sample the clip test accepts rests on Float arithmetic: the guards of
`SVGRaster` compare the tiled raster with one over every record. An empty box (a primitive
wholly clipped away) lists the primitive in no tile. -/
def Primitive.paintBox (m : Mapping) (p : BackendPrimitive) : Option (Float × Float × Float × Float) :=
  p.clips.foldl (fun box clip =>
    match box,clip.screenBox m with
    | some (x0,y0,x1,y1),some (a0,b0,a1,b1) => some (max x0 a0,max y0 b0,min x1 a1,min y1 b1)
    | none,some cb => some cb
    | b,none => b) (p.screenBox m)

structure TileListing where
  /-- Each tile the primitive is listed in, with the index of its list record in `lists`, or
  `allEdges`. A record is the path's fill edges then its stroke pieces. The edge part is a
  count and the indices, the count `allEdges` with no indices (every edge), or `cellMark`,
  then `cellsPerSide+1` offsets and the indices of each row band of the tile (`edgeBands`).
  The piece part is a count and the indices, `allEdges` (every piece), or `cellMark`, then
  `cellsPerSide^2+1` offsets and the indices of each cell of the tile (`tileCells`). -/
  tiles : Array (Nat × Nat)
  lists : Array (Array Nat)
  deriving Inhabited

/-- Cells along a side of a tile, for the stroke piece lists and the fill edge bands: a
sample tests only the pieces of its cell and the edges of its band. -/
def cellsPerSide : Nat := 4

/-- Side of a cell in pixels. -/
def cellSize : Nat := tileSize / cellsPerSide

/-- The first word of an edge part or a piece part in cell form. -/
def cellMark : Nat := 4294967294

/-- `tileIndex` for cells: `min (count-1) ⌊value/cellSize⌋`, 0 below 0. With `count` cells
across a grid of `count/cellsPerSide` tiles, the cell's tile is `tileIndex value`, as
`cellSize*cellsPerSide = tileSize` and both divisions are by powers of two. -/
private def cellIndex (value : Float) (count : Nat) : Nat :=
  if value <= 0 then 0
  else min (count-1) (value/cellSize.toFloat).floor.toUInt64.toNat

/-- The box in target pixels of a piece's box (`pieceBox`): its corners through the
transform and the page mapping, widened by two pixels; `none` when a corner is not finite.
The four corners and the margin of the per-tile lists before cells. -/
def pieceScreenBox (mapping : Mapping) (t : Transform) (width : Float) (piece : NativeSVGStroke.Piece) :
    Option (Float × Float × Float × Float) :=
  let (a0,b0,a1,b1) := pieceBox piece width
  let px := fun (x y : Float) =>
    let w := t.apply x y
    ((w.1-mapping.minX)*mapping.sx+mapping.tx,(w.2-mapping.minY)*mapping.sy+mapping.ty)
  let (x0,y0) := px a0 b0
  let (x1,y1) := px a1 b0
  let (x2,y2) := px a0 b1
  let (x3,y3) := px a1 b1
  if x0.isFinite && y0.isFinite && x1.isFinite && y1.isFinite && x2.isFinite && y2.isFinite && x3.isFinite && y3.isFinite then
    some (min (min x0 x1) (min x2 x3)-2,min (min y0 y1) (min y2 y3)-2,max (max x0 x1) (max x2 x3)+2,max (max y0 y1) (max y2 y3)+2)
  else none

/-- Each stroke piece in the cells its screen box meets (`pieceScreenBox`), in record order;
a piece with no finite box in every cell. `cells` holds the cells of the primitive's tiles
`left..right × top..bottom`, row by row. -/
def binPieces (mapping : Mapping) (t : Transform) (width : Float) (across down left top cw ch : Nat)
    (parts : List NativeSVGStroke.Piece) : Array (Array Nat) := Id.run do
  let c0x := left*cellsPerSide
  let c0y := top*cellsPerSide
  let mut cells : Array (Array Nat) := Array.replicate (cw*ch) #[]
  let mut i := 0
  for piece in parts do
    let (l,u,r,b) := match pieceScreenBox mapping t width piece with
      | some (x0,y0,x1,y1) =>
        (max (cellIndex x0 (across*cellsPerSide)) c0x,max (cellIndex y0 (down*cellsPerSide)) c0y,
         min (cellIndex x1 (across*cellsPerSide)) (c0x+cw-1),min (cellIndex y1 (down*cellsPerSide)) (c0y+ch-1))
      | none => (c0x,c0y,c0x+cw-1,c0y+ch-1)
    for y in [u:b+1] do
      for x in [l:r+1] do
        cells := cells.modify ((y-c0y)*cw+(x-c0x)) (·.push i)
    i := i+1
  return cells

/-- The piece part of tile `(tx,ty)` (relative to the listing's first tile) from the cells
of `binPieces`: `#[0]` when no cell lists a piece, else `cellMark`, the offset of each
cell's list and the end, then the lists, cells row by row. -/
def tileCells (cells : Array (Array Nat)) (cw tx ty : Nat) : Array Nat := Id.run do
  let mut offsets : Array Nat := Array.emptyWithCapacity (cellsPerSide*cellsPerSide+2)
  let mut body : Array Nat := #[]
  offsets := offsets.push cellMark
  for cy in [0:cellsPerSide] do
    for cx in [0:cellsPerSide] do
      offsets := offsets.push body.size
      body := body ++ cells.getD ((ty*cellsPerSide+cy)*cw+tx*cellsPerSide+cx) #[]
  if body.isEmpty then return #[0]
  return offsets.push body.size ++ body

/-- The fill edges of each row band of a tile whose pixel rows start at `ty0` and whose
columns are `tx0 .. tx0+tileSize`: for band `k`, the edges whose ends do not both lie below or
both above the local rows of the band's samples, widened by the margin of the tile's local
rows (`Primitive.localRows`), so that each band's range lies in the tile's. `none` when a
corner is not finite. -/
def Primitive.edgeBands (m : Mapping) (p : BackendPrimitive) (edges : Array (Float × Float))
    (tx0 ty0 : Float) : Option (Array Nat) := do
  let inv := p.transform.inverse
  let localY := fun (x y : Float) => (inv.apply ((x-m.tx)/m.sx+m.minX) ((y-m.ty)/m.sy+m.minY)).2
  let tx1 := tx0+tileSize.toFloat
  let rows := fun (y0 y1 : Float) =>
    let a := localY tx0 y0
    let b := localY tx1 y0
    let c := localY tx0 y1
    let d := localY tx1 y1
    (min (min a b) (min c d),max (max a b) (max c d),a.isFinite && b.isFinite && c.isFinite && d.isFinite)
  let (tlo,thi,ok) := rows ty0 (ty0+tileSize.toFloat)
  if !ok then failure
  let mut out : Array Nat := Array.emptyWithCapacity (cellsPerSide+2)
  let mut body : Array Nat := #[]
  out := out.push cellMark
  for k in [0:cellsPerSide] do
    let y0 := ty0+Float.ofNat (k*cellSize)
    let (lo,hi,fine) := rows y0 (y0+cellSize.toFloat)
    if !fine then failure
    let margin := (thi-tlo)/16+(lo.abs+hi.abs)/4096+1/4096
    out := out.push body.size
    body := body ++ edgesMeeting edges (lo-margin) (hi+margin)
  return out.push body.size ++ body

/-! Fill edge ends as an array (issue https://github.com/danbri/factoidal-core/issues/1124):
`NativeSVGPath.edges` makes lists of pairs with `zip` and `flatMap`, which `tileListing` mapped to
their y values for every primitive of a band (about 50 M of 607 M instructions of a band change).
`edgeYs` makes the same array in one pass over each contour's points (`edgeYs_eq`). -/

def cycStep {α β : Type} (f : α → β) : Array (β × β) × α → α → Array (β × β) × α :=
  fun (acc,prev) p => (acc.push (f prev,f p),p)

theorem cycFold {α β : Type} (f : α → β) : ∀ (rest : List α) (prev : α) (acc : Array (β × β)),
    rest.foldl (cycStep f) (acc,prev) =
      (acc ++ (((prev::rest).zip rest).map fun (a,b) => (f a,f b)).toArray, (prev::rest).getLast (by simp)) := by
  intro rest
  induction rest with
  | nil => intro prev acc; simp
  | cons x xs ih =>
    intro prev acc
    simp only [List.foldl_cons, cycStep]
    rw [ih x]
    simp [List.getLast_cons]

theorem zipSnoc {α : Type} (y : α) : ∀ (prev : α) (rest : List α),
    (prev::rest).zip (rest ++ [y]) = (prev::rest).zip rest ++ [((prev::rest).getLast (by simp), y)] := by
  intro prev rest
  induction rest generalizing prev with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.zip_cons_cons, ih x, List.getLast_cons]
    simp

def cycPairs {α β : Type} (f : α → β) (acc : Array (β × β)) : List α → Array (β × β)
  | [] => acc
  | first :: rest =>
    let (acc,last) := rest.foldl (cycStep f) (acc,first)
    acc.push (f last,f first)

theorem cycPairs_eq {α β : Type} (f : α → β) (acc : Array (β × β)) (l : List α) :
    cycPairs f acc l = acc ++ ((l.zip (l.drop 1 ++ l.take 1)).map fun (a,b) => (f a,f b)).toArray := by
  cases l with
  | nil => simp [cycPairs]
  | cons first rest =>
    simp only [cycPairs, cycFold]
    simp only [List.drop_one, List.tail_cons, List.take_one, List.head?_cons, Option.toList_some]
    rw [zipSnoc]
    simp

theorem cycAll {γ α β : Type} (pts : γ → List α) (f : α → β) : ∀ (cs : List γ) (acc : Array (β × β)),
    cs.foldl (fun acc c => cycPairs f acc (pts c)) acc =
      acc ++ (((cs.flatMap fun c => (pts c).zip ((pts c).drop 1 ++ (pts c).take 1))).map fun (a,b) => (f a,f b)).toArray := by
  intro cs
  induction cs with
  | nil => intro acc; simp
  | cons c cs ih =>
    intro acc
    rw [List.foldl_cons, ih, cycPairs_eq]
    simp [List.flatMap_cons, List.map_append, Array.append_assoc]

/-- The local y of each end of each fill edge of `contours`, in the order of
`NativeSVGPath.edges`: one pass over each contour's points. -/
def edgeYs (contours : List NativeSVGPath.LinearContour) : Array (Float × Float) :=
  contours.foldl (fun acc c => cycPairs (·.y) acc c.points) #[]

theorem edgeYs_eq (contours : List NativeSVGPath.LinearContour) :
    edgeYs contours = ((NativeSVGPath.edges contours).map fun (a,b) => (a.y,b.y)).toArray := by
  unfold edgeYs NativeSVGPath.edges
  rw [cycAll]
  simp

/-- The tiles of one primitive, its fill edges in each row band of a tile and its stroke
pieces in each cell (`tilesOf`): a function of the primitive, the mapping and the grid alone,
so a retained compile keeps it with the primitive (`RetainedItem.listing`) and a frame that
changes nothing else lists it again without filtering any edge or placing any piece. -/
def Primitive.tileListing (mapping : Mapping) (across down : Nat) (p : BackendPrimitive) : TileListing := Id.run do
  -- The local y of each end of each fill edge of a path (in the order of its record).
  let ys : Option (Array (Float × Float)) := match p.geometry with
    | .path contours => some (edgeYs contours)
    | _ => none
  -- A transform whose local y does not depend on x (no rotation or skew of y) maps a row
  -- of tiles to one range of local y: one edge part for the row.
  let byRow := p.transform.inverse.b == 0
  -- Effective opacity 0 (`WebPaint.skipRecord` among others): the record changes no pixel of
  -- a finite colour (the blend with opacity 0), so no tile lists it.
  if p.effectiveOpacity == 0 then return ⟨#[],#[]⟩
  let box := p.paintBox mapping
  -- Wholly clipped away, or wholly off the grid (the tile index clamps to the edge): no tile.
  if let some (x0,y0,x1,y1) := box then
    if x1 < x0 || y1 < y0 then return ⟨#[],#[]⟩
    if x1 < 0 || y1 < 0 || x0 >= Float.ofNat (across*tileSize) || y0 >= Float.ofNat (down*tileSize) then
      return ⟨#[],#[]⟩
  let (left,top,right,bottom) := match box with
    | some (x0,y0,x1,y1) => (tileIndex x0 across,tileIndex y0 down,tileIndex x1 across,tileIndex y1 down)
    | none => (0,0,across-1,down-1)
  -- The stroke pieces of each cell of the primitive's tiles (`binPieces`).
  let cw := (right+1-left)*cellsPerSide
  let ch := (bottom+1-top)*cellsPerSide
  let pieces : Option (Array (Array Nat)) := p.dashParts.map
    (binPieces mapping p.transform p.style.strokeWidth across down left top cw ch)
  let mut tiles : Array (Nat × Nat) := #[]
  let mut lists : Array (Array Nat) := #[]
  for y in [top:bottom+1] do
    let mut rowEdges : Option (Array Nat) := none
    for x in [left:right+1] do
      let mut edgePart : Array Nat := #[allEdges]
      if let some edges := ys then
        if let some r := rowEdges then edgePart := r
        else
          if let some bands := p.edgeBands mapping edges (Float.ofNat (x*tileSize)) (Float.ofNat (y*tileSize)) then
            edgePart := bands
          if byRow then rowEdges := some edgePart
      let piecePart : Array Nat := match pieces with
        | some ps => tileCells ps cw (x-left) (y-top)
        | none => #[allEdges]
      if edgePart.size == 1 && piecePart.size == 1 && edgePart[0]! == allEdges && piecePart[0]! == allEdges then
        tiles := tiles.push (y*across+x,allEdges)
      else
        -- One record for a row of tiles that share it.
        let record := edgePart ++ piecePart
        let ref := if lists.back? == some record then lists.size-1 else lists.size
        if ref == lists.size then lists := lists.push record
        tiles := tiles.push (y*across+x,ref)
  return ⟨tiles,lists⟩

/-- Definition theorem. Says: a record of effective opacity 0 (opacity 0, not visible, or a
singular transform) is listed in no tile, so the shader never tests its edges or pieces.
Does not say: that such a record changes no pixel; that rests on the Float blend with opacity 0
(`rgb*1 + 0`), which holds for a finite colour and is checked by the guards of `SVGRaster` and
`WebPaint`, not proved. -/
theorem Primitive.tileListing_hidden (mapping : Mapping) (across down : Nat) (p : BackendPrimitive)
    (h : (p.effectiveOpacity == 0) = true) : p.tileListing mapping across down = ⟨#[],#[]⟩ := by
  simp [Primitive.tileListing, h]

/-- The tile words from the record rows of each primitive and its listing, in paint order
(`tilesOf`), after `tail` (the paint table): a count of each tile's entries, then each entry
written at its tile's next place (no list per tile and no pair per entry). The same words as
`tilesOfListingsRef`; a guard of `SVGRaster` compares the two. -/
def tilesOfListingsRows (width height : Nat) (tail : Array Nat) (rows : Array Nat) (listings : Array TileListing) : Array Nat := Id.run do
  let across := (width+tileSize-1)/tileSize
  let down := (height+tileSize-1)/tileSize
  let n := across*down
  let mut counts : Array Nat := Array.replicate n 0
  for listing in listings do
    for (t,_) in listing.tiles do
      if t < n then counts := counts.modify t (·+1)
  let mut offsets : Array Nat := Array.emptyWithCapacity (n+1)
  let mut total := 0
  for c in counts do
    offsets := offsets.push total
    total := total+c
  offsets := offsets.push total
  -- A very dense page: one tile that lists every primitive once, as before tiles.
  if total > maxTileEntries then
    let mut starts : Array Nat := #[]
    let mut row := 2
    for r in rows do
      starts := starts.push row
      row := row+r
    return #[max width height+1,1,1,0,starts.size] ++ starts ++ Array.replicate starts.size allEdges ++ tail
  let poolStart := 3+offsets.size+2*total
  let mut entries : Array Nat := Array.replicate total 0
  let mut refs : Array Nat := Array.replicate total 0
  let mut next : Array Nat := offsets.pop
  let mut pool : Array Nat := #[]
  let mut base := 2
  let mut k := 0
  for listing in listings do
    -- The listing's lists go into the pool once each; past the limit, every edge.
    let mut at_ : Array Nat := Array.emptyWithCapacity listing.lists.size
    for list in listing.lists do
      if pool.size+list.size <= maxTileEdgeWords then
        at_ := at_.push (poolStart+pool.size)
        pool := pool ++ list
      else at_ := at_.push allEdges
    for (t,ref) in listing.tiles do
      if t < n then
        let place := next[t]!
        entries := entries.set! place base
        refs := refs.set! place (if ref == allEdges then allEdges else at_.getD ref allEdges)
        next := next.modify t (·+1)
    base := base+rows.getD k 0
    k := k+1
  return #[tileSize,across,down] ++ offsets ++ entries ++ refs ++ pool ++ tail

/-- Below this many primitives the listings are made on the calling thread (`listingsOf`). -/
def listingParLeast : Nat := 64
/-- The chunks the listings of a scene are cut into, each listed by a task (`listingsOf`). How
many run at once is the host's thread pool; the result does not depend on it. -/
def listingChunks : Nat := 4

/-- The tile listing of each primitive (`Primitive.tileListing`), in contiguous chunks listed by
tasks when there are at least `listingParLeast`. Each listing is a function of its primitive,
the mapping and the grid alone, so the chunks are independent; `listingsOf_eq` says the result
is the sequential map. -/
def listingsOf (mapping : Mapping) (across down : Nat) (ps : Array BackendPrimitive) : Array TileListing :=
  L4Factoidal.Par.mapChunksAbove listingParLeast listingChunks (Primitive.tileListing mapping across down) ps

theorem listingsOf_eq (mapping : Mapping) (across down : Nat) (ps : Array BackendPrimitive) :
    listingsOf mapping across down ps = ps.map (Primitive.tileListing mapping across down) :=
  L4Factoidal.Par.mapChunksAbove_eq _ _ _ _

/-- The tile words from each primitive's listing, in paint order (`tilesOf`). -/
def tilesOfListings (width height : Nat) (compiled : List BackendPrimitive) (listings : Array TileListing) : Array Nat :=
  tilesOfListingsRows width height (paintTailOf compiled) (compiled.toArray.map (·.rowCount)) listings

/-- `tilesOfListings` as it was written first, with a list of pairs for each tile: the
reference that the guards compare `tilesOfListingsRows` with. -/
def tilesOfListingsRef (width height : Nat) (compiled : List BackendPrimitive) (listings : Array TileListing) : Array Nat := Id.run do
  let tail := paintTailOf compiled
  let across := (width+tileSize-1)/tileSize
  let down := (height+tileSize-1)/tileSize
  let mut lists : Array (Array (Nat × Nat)) := Array.replicate (across*down) #[]
  let mut pool : Array Nat := #[]
  let mut base := 2
  -- An index over an array: no list of pairs (a page of many primitives).
  let mut k := 0
  for p in compiled do
    let listing := listings.getD k default
    k := k+1
    -- The listing's edge lists go into the pool once each; past the limit, every edge.
    let mut at_ : Array Nat := #[]
    for list in listing.lists do
      if pool.size+list.size <= maxTileEdgeWords then
        at_ := at_.push pool.size
        pool := pool ++ list
      else at_ := at_.push allEdges
    for (t,ref) in listing.tiles do
      if t < lists.size then
        lists := lists.modify t (·.push (base,if ref == allEdges then allEdges else at_.getD ref allEdges))
    base := base+p.rowCount
  let mut offsets : Array Nat := #[]
  let mut total := 0
  for list in lists do
    offsets := offsets.push total
    total := total+list.size
  offsets := offsets.push total
  -- A very dense page: one tile that lists every primitive once, as before tiles.
  if total > maxTileEntries then
    let mut rows : Array Nat := #[]
    let mut row := 2
    for p in compiled do
      rows := rows.push row
      row := row+p.rowCount
    return #[max width height+1,1,1,0,rows.size] ++ rows ++ Array.replicate rows.size allEdges ++ tail
  -- Edge lists are placed after the entries and their list words.
  let poolStart := 3+offsets.size+2*total
  let mut entries : Array Nat := #[]
  let mut refs : Array Nat := #[]
  for list in lists do
    for (row,ref) in list do
      entries := entries.push row
      refs := refs.push (if ref == allEdges then allEdges else poolStart+ref)
  return #[tileSize,across,down] ++ offsets ++ entries ++ refs ++ pool ++ tail

/-- Primitive lists for each screen tile, in paint order: tile size, tiles across, tiles
down, one start offset for each tile and a final end offset, then the record row of each
listed primitive (listed in the tiles its `Primitive.paintBox` meets), then for each listed primitive the word of its edge list (`allEdges`, or
the index in these words of a count followed by that many edge indices), then the edge
lists, then the paint table. A primitive is left out of a tile only when its paint box does not
touch the tile; there it can not change a pixel, so the image does not change.
A path's edge list in a tile holds the edges whose ends do not both lie below or both above
the local rows of the samples of each row band of the tile (`Primitive.edgeBands`,
`edgesMeeting`): the other edges change no winding number there (`pathWinding_filter`). The
shader walks the list of the sample's band instead of every edge of the path. A stroke's list
holds, for each cell of the tile, the pieces whose box meets the cell (`binPieces`,
`tileCells`); the shader tests the pieces of the sample's cell (`any_filter_of_keeps`). -/
def tilesOf (width height : Nat) (mapping : Mapping) (compiled : List BackendPrimitive) : Array Nat :=
  let across := (width+tileSize-1)/tileSize
  let down := (height+tileSize-1)/tileSize
  tilesOfListings width height compiled (listingsOf mapping across down compiled.toArray)

/-- The tile words of a scene (`tilesOf` of its compiled primitives). -/
def Scene.tiles (s : Scene) : Array Nat := tilesOf s.width s.height s.mapping s.compiled

def Scene.hasOpacityScopes (s : Scene) : Bool :=
  s.compiled.any (fun p => !p.opacityScopes.isEmpty)

private def gpuOpacityDepth : Nat := 64

/-- The sizes of the group stack that the grouped shader is made for. The shader keeps three
arrays of this size for each sample and indexes them inside the item loop; on the iPhone, arrays
of 64 on the ident page made the frame wait for the GPU (frame path record, finding 4.4). Each
size is one shader text, made once for the process. -/
private def gpuDepthSteps : List Nat := [2, 4, 8, 16, 32, 64]

/-- The smallest step that holds `nesting` group scopes; the largest step (`gpuOpacityDepth`)
when none does. A nesting above `gpuOpacityDepth` is refused where the shader is chosen. -/
def gpuDepthFor (nesting : Nat) : Nat := (gpuDepthSteps.find? (· ≥ nesting)).getD gpuOpacityDepth

/-- Says: for each nesting up to `gpuOpacityDepth`, the chosen step is one of `gpuDepthSteps`
and is at least the nesting, so the group stack of the shader has a place for every scope.
Does not say: that the shader draws correctly at that size (that rests on pixel tests), nor
anything for a larger nesting. -/
theorem gpuDepthFor_covers : ∀ n, n < 65 → n ≤ gpuDepthFor n ∧ gpuDepthFor n ∈ gpuDepthSteps := by
  decide

/-- Each primitive row points to its active group stack. IDs distinguish
consecutive group instances even if intervening leaves are culled from a tile. -/
private def opacityWords (compiled : List BackendPrimitive) (rows : Nat) : Array Nat := Id.run do
  let mut lookup := Array.replicate rows 0
  let mut stacks : Array Nat := #[0]
  let mut previous : Array (L4Factoidal.Rendering.OpacityScope × Nat) := #[]
  let mut nextId := 1
  let mut row := 2
  for primitive in compiled do
    let mut active := #[]
    let mut shared := true
    if !primitive.opacityScopes.isEmpty then
      lookup := lookup.set! row (rows + stacks.size)
      stacks := stacks.push primitive.opacityScopes.length
    for scope in primitive.opacityScopes do
      let mut id := nextId
      if shared then
        match previous[active.size]? with
        | some (old, oldId) =>
          if old.path == scope.path && old.instances == scope.instances then id := oldId
          else shared := false
        | none => shared := false
      if !shared then nextId := nextId + 1
      active := active.push (scope, id)
      stacks := (stacks.push id).push scope.opacity.toFloat32.toBits.toNat
    previous := active
    row := row + primitive.rowCount
  return lookup ++ stacks

private def insertOpacityWords (tiles words : Array Nat) : Array Nat :=
  let paintStart := tiles.size - 1 - tiles.back!
  tiles.extract 0 paintStart ++ words ++ #[words.size] ++ tiles.extract paintStart tiles.size

private def Scene.gpuTiles (s : Scene) (tiles : Array Nat) : Array Nat :=
  if s.hasOpacityScopes then
    insertOpacityWords tiles (opacityWords s.compiled (s.dataSize / 4))
  else tiles

private theorem Scene.gpuTiles_flat (s : Scene) (tiles : Array Nat)
    (h : s.hasOpacityScopes = false) : s.gpuTiles tiles = tiles := by
  simp [Scene.gpuTiles, h]

private def groupStackShader (depth : Nat) (transparent : Bool := false) : String :=
  "let paintEnd=arrayLength(&tiles)-1u;let scopeEnd=paintEnd-tiles[paintEnd]-1u;" ++
  "let scopes=scopeEnd-tiles[scopeEnd];var depth=0u;" ++
  s!"var groups:array<vec4f,{depth+1}>;var ids:array<u32,{depth}>;var alphas:array<f32,{depth}>;" ++
  (if transparent then "groups[0]=vec4f(0.0);" else "groups[0]=vec4f(1.0);")

private def closeGroupShader : String :=
  "let groupColor=groups[depth]*alphas[depth-1u];depth--;groups[depth]=groupColor+groups[depth]*(1.0-groupColor.a);"

private def enterGroupsShader : String :=
  "let stack=scopes+tiles[scopes+base];let wanted=select(tiles[stack],0u,stack==scopes);" ++
  "var sharedDepth=0u;while(sharedDepth<min(depth,wanted)){if(ids[sharedDepth]!=tiles[stack+1u+2u*sharedDepth]){break;}sharedDepth++;}" ++
  "while(depth>sharedDepth){" ++ closeGroupShader ++ "}" ++
  "while(depth<wanted){ids[depth]=tiles[stack+1u+2u*depth];alphas[depth]=word(stack+2u+2u*depth);depth++;groups[depth]=vec4f(0.0);}"

private def sampleOffset (xy : Float × Float) : String :=
  "vec2f(" ++ toString (xy.1-0.5) ++ "," ++ toString (xy.2-0.5) ++ ")"

/-- The fragment body: one `samplePixel` call site in a loop over the sample offsets (the first
four, then the twelve of an edge pixel). A driver's compiler inlines every function: with one call
site for each sample (16) the Mali-G52 of the moto g06 took 23.8 s for one pipeline, and Mesa
lavapipe takes 1.5 to 1.7 s against 0.4 s with the loop (issue 1495, record
`2026-12-07-foafnaut-android.md` section 14). The sums are those of the unrolled form: `total`
starts at 0 and adds the samples in the same order, and the spread of the first four is the same
maximum and minimum. -/
private def sampleLoop : String :=
  let first := pixelSampleFirstOffsets.length
  let all := pixelSampleFirstOffsets ++ pixelSampleRestOffsets
  s!"let offsets=array<vec2f,{all.length}>(" ++ ",".intercalate (all.map sampleOffset) ++ ");" ++
  "var total=vec4f(0.0);var lo=vec4f(3.0e38);var hi=vec4f(-3.0e38);" ++
  s!"for(var k=0u;k<{all.length}u;k++)" ++ "{" ++
  s!"if(k=={first}u&&!(any((hi-lo)>vec4f(" ++ toString pixelSampleEdgeThreshold ++ "))&&arrayLength(&params.rows)<=" ++
    toString pixelSampleRefineRowLimit ++ "u)){return total/" ++ toString first ++ ".0;}" ++
  "let s=samplePixel(vec4f(pixel.xy+offsets[k],0.0,1.0));total+=s;" ++
  s!"if(k<{first}u)" ++ "{lo=min(lo,s);hi=max(hi,s);}}" ++
  "return total/" ++ toString all.length ++ ".0;}\n"

/-! ### Shader kinds

The draw kinds that a scene shader holds code for (issue 1495, record
`2026-12-07-foafnaut-android.md` section 15). A phone driver compiles every case of the shader:
the Mali-G52 of the moto g06 took 23.8 s for the shader with all kinds, and Mesa lavapipe takes
397 ms for all kinds against 54 ms for rectangles, circles and paths only. A scene's shader holds
the kinds that its primitives use; a shader with more kinds draws the same pixels (the code it
adds is for records that the scene does not have), so a host may draw a scene with any compiled
shader whose kinds hold the scene's kinds. Rectangles and circles are in every shader. -/

/-- Bit of ellipse records. -/ def shaderKindEllipse : Nat := 1
/-- Bit of line records. -/ def shaderKindLine : Nat := 2
/-- Bit of polygon records. -/ def shaderKindPolygon : Nat := 4
/-- Bit of path records. -/ def shaderKindPath : Nat := 8
/-- Bit of dash pieces (a stroke drawn as pieces: dashes, and the stroke of every line). -/
def shaderKindDash : Nat := 16
/-- Bit of paint records (gradients and images). -/ def shaderKindPaint : Nat := 32
/-- Every kind: the shader that draws any scene. -/ def shaderKindsAll : Nat := 63
/-- The kinds that the host compiles first, before it knows the page (`gpuShaders`): rectangles,
circles and paths, the kinds of the bundled ident page. -/
def shaderKindsBase : Nat := shaderKindPath

private def hasKind (kinds bit : Nat) : Bool := kinds &&& bit != 0

private def Paint.shaderKinds : Paint → Nat
  | .gradientRecord .. | .imageRecord .. | .gradient _ | .image _ => shaderKindPaint
  | _ => 0

/-- The kinds of one primitive. -/
def Primitive.shaderKinds (p : BackendPrimitive) : Nat :=
  (match p.geometry with
   | .ellipse .. => shaderKindEllipse
   | .line .. => shaderKindLine
   | .polygon _ => shaderKindPolygon
   | .path _ => shaderKindPath
   | _ => 0) |||
  (if p.dashParts.isSome then shaderKindDash else 0) |||
  p.style.fill.shaderKinds ||| p.style.stroke.shaderKinds

/-- The kinds of a list of primitives. -/
def shaderKindsOf (compiled : List BackendPrimitive) : Nat :=
  compiled.foldl (fun k p => k ||| p.shaderKinds) 0

-- Every kind bit is in `shaderKindsAll`, and the bits are distinct.
#guard [shaderKindEllipse,shaderKindLine,shaderKindPolygon,shaderKindPath,shaderKindDash,shaderKindPaint].foldl (· ||| ·) 0 == shaderKindsAll
#guard [shaderKindEllipse,shaderKindLine,shaderKindPolygon,shaderKindPath,shaderKindDash,shaderKindPaint].foldl (· + ·) 0 == shaderKindsAll

/-- The shader does not depend on the scene: all scene values are storage data. A grouped
shader depends only on the size `depth` of its group stack (`gpuDepthSteps`). `transparent`: the
form for a layer raster of the GPU compositor (record `2026-12-03-gpu-compositor-layers.md`,
section 9.5): a sample starts from `(0,0,0,0)`, not from white, and the output is premultiplied. -/
private def sceneShader (grouped : Bool := false) (depth : Nat := gpuOpacityDepth) (transparent : Bool := false)
    (kinds : Nat := shaderKindsAll) : String :=
  let polygonOrPath := hasKind kinds shaderKindPolygon || hasKind kinds shaderKindPath
  let paint := hasKind kinds shaderKindPaint
  "struct Params {rows:array<vec4f>};\n" ++
  "@group(0) @binding(0) var<storage,read> params:Params;\n" ++
  "@group(0) @binding(1) var<storage,read> tiles:array<u32>;\n" ++
  "fn parameter(base:u32,offset:u32)->f32{return params.rows[base+offset/4u][offset%4u];}\n" ++
  (if !polygonOrPath then "" else
  "fn windingContains(base:u32,count:u32,rule:u32,p:vec2f,stride:u32)->bool {var winding:i32=0;" ++
  "for(var i=0u;i<count;i++){let ai=select(2u*i,4u*i,stride==4u);let bi=select(2u*((i+1u)%count),4u*i+2u,stride==4u);" ++
  "let a=vec2f(parameter(base,20u+ai),parameter(base,21u+ai));" ++
  "let b=vec2f(parameter(base,20u+bi),parameter(base,21u+bi));" ++
  "let cross=(b.x-a.x)*(p.y-a.y)-(b.y-a.y)*(p.x-a.x);" ++
  "if(a.y<=p.y&&p.y<b.y&&cross>0.0){winding+=1;}" ++
  "if(b.y<=p.y&&p.y<a.y&&cross<0.0){winding-=1;}}" ++
  "if(rule==1u){return (winding%2)!=0;}return winding!=0; }\n") ++
  -- A path's fill over the tile's edge list (`tilesOf`): a count, then edge indices; the word
  -- `allEdges` walks every edge. The test of each edge is `windingContains`'s.
  -- In cell form (`cellMark`) the list of the sample's row band of the tile (`edgeBands`).
  (if !hasKind kinds shaderKindPath then "" else
  "fn pathWinding(base:u32,count:u32,rule:u32,p:vec2f,list:u32,band:u32)->bool {if(list==" ++ toString allEdges ++ "u){return windingContains(base,count,rule,p,4u);}" ++
  "let n0=tiles[list];if(n0==" ++ toString allEdges ++ "u){return windingContains(base,count,rule,p,4u);}" ++
  "var first=list+1u;var n=min(n0,count);if(n0==" ++ toString cellMark ++ "u){let s=tiles[list+1u+band];first=list+" ++ toString (2+cellsPerSide) ++ "u+s;n=min(tiles[list+2u+band]-s,count);}" ++
  "var winding:i32=0;for(var j=0u;j<n;j++){let i=tiles[first+j];if(i>=count){break;}" ++
  "let a=vec2f(parameter(base,20u+4u*i),parameter(base,21u+4u*i));let b=vec2f(parameter(base,22u+4u*i),parameter(base,23u+4u*i));" ++
  "let cross=(b.x-a.x)*(p.y-a.y)-(b.y-a.y)*(p.x-a.x);" ++
  "if(a.y<=p.y&&p.y<b.y&&cross>0.0){winding+=1;}" ++
  "if(b.y<=p.y&&p.y<a.y&&cross<0.0){winding-=1;}}" ++
  "if(rule==1u){return (winding%2)!=0;}return winding!=0; }\n") ++
  (if !polygonOrPath then "" else
  "fn withinBounds(base:u32,p:vec2f)->bool{let b=params.rows[base];return all(p>=b.xy)&&all(p<=b.zw);}") ++
  "fn word(i:u32)->f32{return bitcast<f32>(tiles[i]);}" ++
  -- With no paint record (`shaderKindPaint`) every paint row is a colour (`w >= 0`).
  (if !paint then "fn paintSample(row:vec4f,p:vec2f)->vec4f{return row;}\n" else
  "fn stopColor(s:u32)->vec4f{return vec4f(word(s+1u),word(s+2u),word(s+3u),word(s+4u));}" ++
  -- `ImageRecord.colorAt`: map, bilinear on premultiplied pixels, edge pixels beyond the edge.
  "fn texel(base:u32,w:u32,h:u32,x:f32,y:f32)->vec4f{let i=u32(clamp(x,0.0,f32(w-1u)));let j=u32(clamp(y,0.0,f32(h-1u)));" ++
  "let c=unpack4x8unorm(tiles[base+j*w+i]);return vec4f(c.rgb*c.a,c.a);}" ++
  "fn imageSample(r:u32,start:u32,p:vec2f,alpha:f32)->vec4f{" ++
  "let dw=word(r+3u);let dh=word(r+7u);let width=abs(dw);let height=abs(dh);" ++
  "var u=word(r)*p.x+word(r+1u)*p.y+word(r+2u);var v=word(r+4u)*p.x+word(r+5u)*p.y+word(r+6u);" ++
  "if(dw<0.0){u=u-floor(u/width)*width;}if(dh<0.0){v=v-floor(v/height)*height;}" ++
  "let fx=u-0.5;let fy=v-0.5;let w=u32(width);let h=u32(height);let base=start+u32(word(r+8u));" ++
  -- unit scale on whole pixels: the pixel each sample falls in (`ImageRecord.colorAt`)
  "if(word(r)==1.0&&word(r+1u)==0.0&&word(r+4u)==0.0&&word(r+5u)==1.0&&fract(word(r+2u))==0.0&&fract(word(r+6u))==0.0){" ++
  "let n=texel(base,w,h,floor(fx+0.5),floor(fy+0.5));if(n.a<=0.0){return vec4f(0.0);}return vec4f(n.rgb/n.a,n.a*alpha);}" ++
  "let x0=floor(fx);let y0=floor(fy);" ++
  "let top=mix(texel(base,w,h,x0,y0),texel(base,w,h,x0+1.0,y0),fx-x0);" ++
  "let bottom=mix(texel(base,w,h,x0,y0+1.0),texel(base,w,h,x0+1.0,y0+1.0),fx-x0);" ++
  "let c=mix(top,bottom,fy-y0);if(c.a<=0.0){return vec4f(0.0);}return vec4f(c.rgb/c.a,c.a*alpha);}\n" ++
  -- `GradientRecord.colorAt`: map, stop search, mix before premultiplying.
  "fn paintSample(row:vec4f,p:vec2f)->vec4f{if(row.w>=0.0){return row;}" ++
  "let last=arrayLength(&tiles)-1u;let r=last-tiles[last]+u32(row.x);" ++
  "if(row.w<-1.5){return imageSample(r,last-tiles[last],p,row.y);}" ++
  "let u=word(r)*p.x+word(r+1u)*p.y+word(r+2u);let v=word(r+4u)*p.x+word(r+5u)*p.y+word(r+6u);" ++
  "let t=select(u,sqrt(u*u+v*v),word(r+3u)==1.0);let n=u32(word(r+7u));" ++
  "var s=r+" ++ toString L4Factoidal.Rendering.gradientRecordHeaderWords ++ "u;var c=stopColor(s);" ++
  "for(var i=1u;i<n;i++){let q=s+" ++ toString L4Factoidal.Rendering.gradientStopWords ++ "u;let o0=word(s);let o1=word(q);" ++
  "if(t>=o1){c=stopColor(q);s=q;continue;}if(t>o0){let f=(t-o0)/(o1-o0);c=c*(1.0-f)+stopColor(q)*f;}break;}" ++
  "return vec4f(c.rgb,c.a*row.y);}\n") ++
  "@vertex fn vertex(@builtin(vertex_index) i:u32)->@builtin(position) vec4f {" ++
  "let vertices=array<vec2f,3>(vec2f(-1,-1),vec2f(3,-1),vec2f(-1,3));return vec4f(vertices[i],0,1); }\n" ++
  "fn samplePixel(pixel:vec4f)->vec4f {" ++
  (if transparent then
    "var acc=vec4f(0.0);let rowLimit=arrayLength(&params.rows);if(rowLimit<2u){return acc;}if any(pixel.xy>=params.rows[1].zw){return acc;}"
   else
    "var rgb=vec3f(1.0);let rowLimit=arrayLength(&params.rows);if(rowLimit<2u){return vec4f(rgb,1.0);}if any(pixel.xy>=params.rows[1].zw){return vec4f(rgb,1.0);}") ++
  "let worldP=vec4f((pixel.xy-params.rows[0].zw)/params.rows[0].xy+params.rows[1].xy,0,1);" ++
  "let across=tiles[1];let down=tiles[2];let tileY=min(u32(pixel.y)/tiles[0],down-1u);let tileX=min(u32(pixel.x)/tiles[0],across-1u);let tile=tileY*across+tileX;" ++
  -- The sample's row band and cell of its tile (`edgeBands`, `tileCells`).
  "let band=min((u32(pixel.y)-tileY*tiles[0])/" ++ toString cellSize ++ "u," ++ toString (cellsPerSide-1) ++ "u);" ++
  "let cell=band*" ++ toString cellsPerSide ++ "u+min((u32(pixel.x)-tileX*tiles[0])/" ++ toString cellSize ++ "u," ++ toString (cellsPerSide-1) ++ "u);" ++
  "let listBase=4u+across*down;let listEnd=tiles[4u+tile];let refBase=listBase+tiles[3u+across*down];\n" ++
  (if grouped then groupStackShader depth transparent else "") ++
  "for(var item=tiles[3u+tile];item<listEnd;item++)" ++ "{var base=tiles[listBase+item];let edgeList=tiles[refBase+item];" ++
  (if grouped then enterGroupsShader else "") ++
  "let remaining=rowLimit-base;if(remaining<5u){break;}let header=vec4u(params.rows[base+1u]);let tag=header.x;let count=header.y;" ++
  "if(count>2u*remaining){break;}let shapeRows=select((count+1u)/2u,count,tag==" ++ toString Geometry.pathRecordTag ++ "u);let dashCount=u32(params.rows[base+4u].z);let clipCount=header.w/4u;" ++
  "if(shapeRows>remaining||dashCount>remaining/" ++ toString dashPieceRowCount ++ "u||clipCount>remaining/" ++ toString clipRowCount ++ "u){break;}let tailRows=shapeRows+" ++ toString dashPieceRowCount ++ "u*dashCount;let affineRows=select(0u," ++ toString affineTransformRowCount ++ "u,(header.w%4u)>=2u);let recordRows=" ++ toString primitiveFixedRowCount ++ "u+tailRows+affineRows+" ++ toString clipRowCount ++ "u*clipCount;if(recordRows>remaining){break;}var p=worldP;if((header.w%4u)>=2u)" ++ "{let tb=base+" ++ toString primitiveFixedRowCount ++ "u+tailRows;let x=params.rows[tb];let y=params.rows[tb+1u];" ++
  "p=vec4f(dot(x.xy,worldP.xy)+x.z,dot(y.xy,worldP.xy)+y.z,0,1);}" ++
  "var clipHit=true;let clipBase=base+" ++ toString primitiveFixedRowCount ++ "u+tailRows+affineRows;for(var ci=0u;ci<clipCount;ci++){let cb=clipBase+" ++ toString clipRowCount ++ "u*ci;let x=params.rows[cb];let y=params.rows[cb+1u];let bounds=params.rows[cb+2u];let q=vec2f(dot(x.xy,worldP.xy)+x.z,dot(y.xy,worldP.xy)+y.z);if(x.w!=1.0||any(q<bounds.xy)||any(q>bounds.xy+bounds.zw)){clipHit=false;break;}}" ++
  -- A record whose clip fails at the sample covers nothing there (`Primitive.sampleStep_clip_fail`):
  -- go to the next record before its geometry. The winding loop of a path walks every edge, so
  -- a large path clipped to a small box (a zoomed SVG) cost seconds a frame (issue 450).
  "if(!clipHit){continue;}" ++
  "var fillHit=false;var strokeHit=false;switch tag {\n" ++
  shaderCase Geometry.rectRecordTag (.rect 0 0 0 0) ++ shaderCase Geometry.circleRecordTag (.circle 0 0 0) ++
  (if hasKind kinds shaderKindEllipse then shaderCase Geometry.ellipseRecordTag (.ellipse 0 0 0 0) else "") ++
  (if !hasKind kinds shaderKindLine then "" else
  s!"case {Geometry.lineRecordTag}u: " ++ "{if((header.w%2u)==1u){strokeHit=" ++ relativeCondition (strokeCondition (.line 0 0 0 0) 0 .round) ++
  ";}else{strokeHit=" ++ relativeCondition (strokeCondition (.line 0 0 0 0) 0 .butt) ++ ";}}\n") ++
  (if !hasKind kinds shaderKindPolygon then "" else
  s!"case {Geometry.polygonRecordTag}u:" ++ "{if(withinBounds(base,p.xy)){fillHit=windingContains(base,count,header.z,p.xy,2u);}}") ++
  (if !hasKind kinds shaderKindPath then "" else
  s!"case {Geometry.pathRecordTag}u:" ++ "{if(withinBounds(base,p.xy)){fillHit=pathWinding(base,count,header.z,p.xy,edgeList,band);}}") ++
  " default:{} }\n" ++
  -- The stroke pieces: the tile's piece list (after the edge part of the record), else every
  -- piece; the first piece that holds the sample ends the loop (the pieces are a union).
  (if !hasKind kinds shaderKindDash then "" else
  "if(params.rows[base+4u].w==1.0)" ++ "{strokeHit=false;let parentBase=base;" ++
  -- In cell form (`cellMark`) the list of the sample's cell (`tileCells`).
  "var pl=" ++ toString allEdges ++ "u;if(edgeList!=" ++ toString allEdges ++ "u){let ne=tiles[edgeList];pl=select(edgeList+1u+ne,edgeList+1u,ne==" ++ toString allEdges ++ "u);" ++
  "if(ne==" ++ toString cellMark ++ "u){pl=edgeList+" ++ toString (2+cellsPerSide) ++ "u+tiles[edgeList+" ++ toString (1+cellsPerSide) ++ "u];}}" ++
  "var listed=false;var first=0u;var pieceCount=dashCount;if(pl!=" ++ toString allEdges ++ "u){let m=tiles[pl];" ++
  "if(m==" ++ toString cellMark ++ "u){let s=tiles[pl+1u+cell];listed=true;first=pl+" ++ toString (2+cellsPerSide*cellsPerSide) ++ "u+s;pieceCount=min(tiles[pl+2u+cell]-s,dashCount);}" ++
  "else if(m!=" ++ toString allEdges ++ "u){listed=true;first=pl+1u;pieceCount=min(m,dashCount);}}" ++
  "for(var dj=0u;dj<pieceCount;dj++){var di=dj;if(listed){di=tiles[first+dj];}if(di>=dashCount){break;}base=parentBase+" ++ toString primitiveFixedRowCount ++ s!"u+shapeRows+di*{dashPieceRowCount}u;let dt=u32(params.rows[base+1u].x);var piece=false;" ++
  "if(dt==4u){piece=" ++ relativeCondition (strokeCondition (.line 0 0 0 0) 0 .butt) ++ ";}" ++
  "else if(dt==2u){piece=" ++ relativeCondition (fillCondition (.circle 0 0 0) 0) ++ ";}" ++
  "else if(dt==7u){piece=" ++ relativeCondition (triangleCondition 0) ++ ";}strokeHit=strokeHit||piece;if(strokeHit){break;}}base=parentBase;}") ++
  "fillHit=fillHit&&clipHit;strokeHit=strokeHit&&clipHit;var element=vec4f(0.0);" ++
  "if fillHit {let fill=paintSample(params.rows[base+2u],p.xy);element=vec4f(fill.rgb*fill.a,fill.a);}" ++
  "if strokeHit {let stroke=paintSample(params.rows[base+3u],p.xy);element=vec4f(stroke.rgb*stroke.a,stroke.a)+element*(1.0-stroke.a);}" ++
  "let opacity=params.rows[base+4u].y;" ++
  (if grouped then
    "groups[depth]=element*opacity+groups[depth]*(1.0-element.a*opacity);}" ++
    "while(depth>0u){" ++ closeGroupShader ++ "}return groups[0];}\n"
   else if transparent then "acc=element*opacity+acc*(1.0-element.a*opacity);}return acc; }\n"
   else "rgb=element.rgb*opacity+rgb*(1.0-element.a*opacity);}return vec4f(rgb,1.0); }\n") ++
  "@fragment fn fragment(@builtin(position) pixel:vec4f)->@location(0) vec4f {" ++
  sampleLoop

/-- The kinds of a scene (`shaderKindsOf` of its primitives). -/
def Scene.shaderKinds (s : Scene) : Nat := shaderKindsOf s.compiled

private def Scene.wgsl (_s : Scene) : String := sceneShader false

/-- The group stack of the grouped layer raster shader (contract 9.5 of the compositor layers
record). -/
def layerGroupedDepth : Nat := 8
/-- JSON text of the transparent shaders of a layer raster (`rasterWgsl`, `rasterGroupedWgsl`),
made once for the process. -/
private def layerShaderFlatJSON : String := quote (sceneShader false gpuOpacityDepth true)
private def layerShaderGroupedJSON : String := quote (sceneShader true layerGroupedDepth true)
def layerShaderJSON (grouped : Bool) : String :=
  if grouped then layerShaderGroupedJSON else layerShaderFlatJSON
/-- The JSON texts of the layer raster shaders for each set of kinds (`shaderKindsAll + 1`
entries for each form), each made at its first use and kept for the process. -/
private def layerShaderKindsJSONs (grouped : Bool) : Array (Thunk String) :=
  (Array.range (shaderKindsAll+1)).map fun k => Thunk.mk fun _ =>
    if grouped then quote (sceneShader true layerGroupedDepth true k)
    else quote (sceneShader false gpuOpacityDepth true k)
private def layerFlatKindsJSONs : Array (Thunk String) := layerShaderKindsJSONs false
private def layerGroupedKindsJSONs : Array (Thunk String) := layerShaderKindsJSONs true
/-- The layer raster shader for `kinds` (`shaderKindsAll` when `kinds` is not a set of kinds). -/
def layerShaderKindsJSON (grouped : Bool) (kinds : Nat) : String :=
  let k := if kinds > shaderKindsAll then shaderKindsAll else kinds
  ((if grouped then layerGroupedKindsJSONs else layerFlatKindsJSONs)[k]!).get
/-- JSON text of the shader, made once for the process. -/
private def sceneShaderJSON : String := quote (sceneShader false)
/-- The JSON texts of the plain scene shader for each set of kinds, made at first use. -/
private def sceneKindsJSONs : Array (Thunk String) :=
  (Array.range (shaderKindsAll+1)).map fun k => Thunk.mk fun _ => quote (sceneShader false gpuOpacityDepth false k)
/-- The plain scene shader for `kinds`. -/
def sceneShaderKindsJSON (kinds : Nat) : String :=
  if kinds ≥ shaderKindsAll then sceneShaderJSON else (sceneKindsJSONs[kinds]!).get
/-- The JSON text of the plain scene shader (`gpuShaders` op of `WebDocument`). -/
def sceneShaderText : String := sceneShaderJSON
/-- JSON text of the grouped shader for each of `gpuDepthSteps`, made at its first use and kept
for the process (issue 1398: the six texts cost 520 M instructions at process start, and a page
with no group opacity uses none of them). -/
private def groupedShaderJSONs : Array (Thunk String) :=
  gpuDepthSteps.toArray.map fun d => Thunk.mk fun _ => quote (sceneShader true d)
/-- The grouped shaders for each depth step and each set of kinds, made at first use. -/
private def groupedKindsJSONs : Array (Array (Thunk String)) :=
  gpuDepthSteps.toArray.map fun d =>
    (Array.range (shaderKindsAll+1)).map fun k => Thunk.mk fun _ => quote (sceneShader true d false k)
/-- The grouped shader for scopes nested `nesting` deep: the text of `gpuDepthFor nesting`. -/
private def groupedShaderJSON (nesting : Nat) : String :=
  match gpuDepthSteps.findIdx? (· ≥ nesting) with
  | some i => (groupedShaderJSONs[i]!).get
  | none => (groupedShaderJSONs.back!).get
/-- The grouped shader for scopes nested `nesting` deep, with the code of `kinds`. -/
private def groupedShaderKindsJSON (nesting kinds : Nat) : String :=
  if kinds ≥ shaderKindsAll then groupedShaderJSON nesting else
  let i := (gpuDepthSteps.findIdx? (· ≥ nesting)).getD (gpuDepthSteps.length - 1)
  ((groupedKindsJSONs[i]!)[kinds]!).get

-- Only the three array sizes change with the step: each text, with the sizes of 64 put back,
-- is the default grouped text (the text before the step existed).
#guard gpuDepthSteps.all fun d =>
  (sceneShader true d).replace
      s!"array<vec4f,{d+1}>;var ids:array<u32,{d}>;var alphas:array<f32,{d}>;"
      "array<vec4f,65>;var ids:array<u32,64>;var alphas:array<f32,64>;" ==
    sceneShader true
#guard (List.range 65).all fun n => groupedShaderJSON n == quote (sceneShader true (gpuDepthFor n))
#guard groupedShaderJSONs.size == gpuDepthSteps.length
-- the one-pass `quote` is `quoteRef` on every shader text
#guard gpuDepthSteps.all fun d => quote (sceneShader true d) == quoteRef (sceneShader true d)
#guard quote (sceneShader false) == quoteRef (sceneShader false)
#guard quote (sceneShader false gpuOpacityDepth true) == quoteRef (sceneShader false gpuOpacityDepth true)
#guard quote (sceneShader true layerGroupedDepth true) == quoteRef (sceneShader true layerGroupedDepth true)
-- The kinds tables hold one text for each set of kinds; the text of all kinds is the default text.
#guard sceneShaderKindsJSON shaderKindsAll == sceneShaderJSON
#guard layerShaderKindsJSON false shaderKindsAll == layerShaderJSON false
#guard layerShaderKindsJSON true shaderKindsAll == layerShaderJSON true
#guard groupedShaderKindsJSON 3 shaderKindsAll == groupedShaderJSON 3
-- A text with fewer kinds is shorter, and the base text has no dash loop and no paint table.
#guard (sceneShader false gpuOpacityDepth false shaderKindsBase).length < (sceneShader false).length
#guard ((sceneShader false gpuOpacityDepth false shaderKindsBase).splitOn "for(var dj=0u").length == 1
#guard ((sceneShader false).splitOn "for(var dj=0u").length == 2
#guard ((sceneShader false gpuOpacityDepth false shaderKindsBase).splitOn "fn stopColor").length == 1
#guard ((sceneShader false gpuOpacityDepth false shaderKindsBase).splitOn "fn pathWinding").length == 2
#guard quote (sceneShader false gpuOpacityDepth true shaderKindsBase) == quoteRef (sceneShader false gpuOpacityDepth true shaderKindsBase)


/-- The clip rectangles of a record, from its first clip row: every one must hold the
    point, as the scene shader's clip loop. -/
private def clipPass (data : Array Float) (clipBase : Nat) : List ClipRect → Float × Float → Bool
  | [],_ => true
  | _::rest,position =>
    if data[clipBase+3]! != 1 then false
    else
      let x := data[clipBase]! * position.1 + data[clipBase+1]! * position.2 + data[clipBase+2]!
      let y := data[clipBase+4]! * position.1 + data[clipBase+5]! * position.2 + data[clipBase+6]!
      if x < data[clipBase+8]! || y < data[clipBase+9]! ||
          x > data[clipBase+8]!+data[clipBase+10]! || y > data[clipBase+9]!+data[clipBase+11]! then false
      else clipPass data (clipBase+clipRowCount*4) rest position

/-- Fill and stroke coverage at a point of the primitive's own space (after its
    transform), with no clip. -/
private def Primitive.coverageLocal (primitive : BackendPrimitive) (data : Array Float)
    (base : Nat) (localPoint : Float × Float) : Bool × Bool :=
  let env : Env := {data,position:=localPoint}
  let fillHit := match primitive.geometry with
    | .polygon points => (boundsCondition base).eval env && windingHit env base points.length primitive.style.rule
    | .path contours => pathHit env base (NativeSVGPath.edges contours).length primitive.style.rule
    | _ => (fillCondition primitive.geometry base).eval env
  let strokeHit := match primitive.dashParts with
    | none => (strokeCondition primitive.geometry base primitive.style.lineCap).eval env
    | some pieces => Id.run do
      let mut hit := false
      let mut offset := base+20+geometryTailSize primitive.geometry
      for piece in pieces do
        hit := hit || (pieceCondition piece offset).eval env
        offset := offset+20
      return hit
  (fillHit,strokeHit)

/-- The first float of a record's clip rows. -/
private def Primitive.clipStart (primitive : BackendPrimitive) (base : Nat) : Nat :=
  base + (primitive.rowCount-primitive.clips.length*clipRowCount)*4

def Primitive.coverageAt (primitive : BackendPrimitive) (data : Array Float)
    (base : Nat) (position : Float × Float) : Bool × Bool :=
  if clipPass data (primitive.clipStart base) primitive.clips position then
    primitive.coverageLocal data base (primitive.transform.inverse.apply position.1 position.2)
  else (false,false)

/-- `fillCondition` of a rectangle as plain code: the same Float operations in the same
    order, with no closures or boxed values. `rectHit_eq_fillCondition` ties the two. -/
private def rectHit (x y w h : Float) (q : Float × Float) : Bool :=
  let px := q.1*Float.ofNat 1+q.2*Float.ofNat 0
  let py := q.1*Float.ofNat 0+q.2*Float.ofNat 1
  (decide (Float.ofNat 0 <= w) && decide (Float.ofNat 0 <= h)) &&
    ((decide (x <= px) && decide (px <= x+w)) && (decide (y <= py) && decide (py <= y+h)))

private theorem rectHit_eq_fillCondition (data : Array Float) (base : Nat) (a b c d : Float)
    (q : Float × Float) :
    rectHit data[base+0]! data[base+1]! data[base+2]! data[base+3]! q =
      (fillCondition (.rect a b c d) base).eval {data,position := q} := rfl

/-- Coverage with the work that does not depend on the point done once: the inverse
    transform, the conditions with their data, the clip rows. Dashed strokes keep the
    reference test of each piece (`local`). -/
inductive PreparedCoverage where
  | rectFill (inverse : Transform) (x y w h : Float)
  | analytic (inverse : Transform) (data : Array Float) (fill stroke : Prepared Bool)
  | local (inverse : Transform) (run : Float × Float → Bool × Bool)
  | clipped (pass : Float × Float → Bool) (inner : PreparedCoverage)

def PreparedCoverage.eval : PreparedCoverage → (Float × Float) → Bool × Bool
  | .rectFill inverse x y w h,position =>
    (rectHit x y w h (inverse.apply position.1 position.2),false)
  | .analytic inverse data fill stroke,position =>
    let env : Env := {data,position := inverse.apply position.1 position.2}
    (fill.eval env,stroke.eval env)
  | .local inverse run,position => run (inverse.apply position.1 position.2)
  | .clipped pass inner,position => if pass position then inner.eval position else (false,false)

private def Primitive.prepareLocal (p : BackendPrimitive) (data : Array Float) (base : Nat) : PreparedCoverage :=
  match p.dashParts,p.geometry with
  | none,.rect .. | none,.circle .. | none,.ellipse .. | none,.line .. =>
    .analytic p.transform.inverse data ((fillCondition p.geometry base).prepare data)
      ((strokeCondition p.geometry base p.style.lineCap).prepare data)
  | none,.polygon points =>
    let count := points.length
    .analytic p.transform.inverse data
      (((boundsCondition base).prepare data).and
        (.dynamic (fun env => windingHitFast env.data base count p.style.rule env.position)))
      ((strokeCondition p.geometry base p.style.lineCap).prepare data)
  | none,.path contours =>
    let count := (NativeSVGPath.edges contours).length
    .analytic p.transform.inverse data
      (.dynamic (fun env => pathHitFast env.data base count p.style.rule env.position))
      ((strokeCondition p.geometry base p.style.lineCap).prepare data)
  | _,_ => .local p.transform.inverse (p.coverageLocal data base)

def Primitive.prepareCoverage (p : BackendPrimitive) (data : Array Float) (base : Nat) : PreparedCoverage :=
  match p.clips with
  | [] => p.prepareLocal data base
  | clips => .clipped (clipPass data (p.clipStart base) clips) (p.prepareLocal data base)

private theorem Primitive.prepareLocal_correct (p : BackendPrimitive) (data : Array Float)
    (base : Nat) (position : Float × Float) :
    (p.prepareLocal data base).eval position =
      p.coverageLocal data base (p.transform.inverse.apply position.1 position.2) := by
  cases dash : p.dashParts with
  | some pieces => simp [Primitive.prepareLocal,PreparedCoverage.eval,dash]
  | none =>
    cases geo : p.geometry <;>
      simp [Primitive.prepareLocal,PreparedCoverage.eval,Primitive.coverageLocal,dash,geo,
        Prepared.eval_and,Test.prepare_correct] <;> simp [Prepared.eval,pathHitFast_eq,windingHitFast_eq]

/-- A page point in the primitive's own space. -/
def Primitive.localPoint (p : BackendPrimitive) (x y : Float) : Float × Float :=
  p.transform.inverse.apply x y

/-- The edge count of a path record without dashes: the primitives whose fill
    `prepareCoverageSpans` tests with known crossing edges. -/
def Primitive.pathEdges? (p : BackendPrimitive) : Option Nat :=
  match p.dashParts,p.geometry with
  | none,.path contours => some (NativeSVGPath.edges contours).length
  | _,_ => none

/-- A dash piece's test as plain code: `pieceCondition (.disk ..)`, the Float operations written
    out in the same order, with no expression tree, environment or closure (`diskHit_eq`). -/
private def diskHit (data : Array Float) (base : Nat) (q : Float × Float) : Bool :=
  let dx := q.1-data[base+0]!
  let dy := q.2-data[base+1]!
  decide (dx*dx+dy*dy <= data[base+2]!*data[base+2]!)

/-- `pieceCondition (.strip ..)` as plain code, as `diskHit` (`stripHit_eq`). -/
private def stripHit (data : Array Float) (base : Nat) (q : Float × Float) : Bool :=
  let width := data[base+16]!
  let half := width/Float.ofNat 2
  let d1 := data[base+2]!-data[base+0]!
  let d2 := data[base+3]!-data[base+1]!
  let e1 := q.1-data[base+0]!
  let e2 := q.2-data[base+1]!
  let len := d1*d1+d2*d2
  let h := (e1*d1+e2*d2)/max len (Float.ofNat 1/Float.ofNat 1000000000000)
  let f1 := e1-h*d1
  let f2 := e2-h*d2
  !decide (width <= Float.ofNat 0) &&
    (!decide (len <= Float.ofNat 0) &&
      ((decide (Float.ofNat 0 <= h) && decide (h <= Float.ofNat 1)) &&
        decide (f1*f1+f2*f2 <= half*half)))

/-- The cross product of `triangleCondition`, with its multiplications by 1 and 0 kept. -/
private def crossAt (u1 u2 v1 v2 : Float) : Float :=
  (u1*Float.ofNat 1+u2*Float.ofNat 0)*(v1*Float.ofNat 0+v2*Float.ofNat 1)-
    (u1*Float.ofNat 0+u2*Float.ofNat 1)*(v1*Float.ofNat 1+v2*Float.ofNat 0)

/-- `pieceCondition (.triangle ..)` as plain code, as `diskHit` (`triangleHit_eq`). -/
private def triangleHit (data : Array Float) (base : Nat) (q : Float × Float) : Bool :=
  let ax := data[base+0]!
  let ay := data[base+1]!
  let bx := data[base+2]!
  let byy := data[base+3]!
  let cx := data[base+8]!
  let cy := data[base+9]!
  let ab := crossAt (bx-ax) (byy-ay) (q.1-ax) (q.2-ay)
  let bc := crossAt (cx-bx) (cy-byy) (q.1-bx) (q.2-byy)
  let ca := crossAt (ax-cx) (ay-cy) (q.1-cx) (q.2-cy)
  let area := crossAt (bx-ax) (byy-ay) (cx-ax) (cy-ay)
  !decide (area*area <= Float.ofNat 0) &&
    ((decide (Float.ofNat 0 <= ab) && (decide (Float.ofNat 0 <= bc) && decide (Float.ofNat 0 <= ca))) ||
      (decide (ab <= Float.ofNat 0) && (decide (bc <= Float.ofNat 0) && decide (ca <= Float.ofNat 0))))

/-- Which of the three tests a piece takes: 0 strip, 1 disk, 2 triangle. -/
def pieceKind : NativeSVGStroke.Piece → UInt8
  | .strip .. => 0
  | .disk .. => 1
  | .triangle .. => 2

/-- The test of a piece of kind `kind` whose record floats start at `base`, at the point `q`. -/
def pieceHit (data : Array Float) (kind : UInt8) (base : Nat) (q : Float × Float) : Bool :=
  if kind == 0 then stripHit data base q else if kind == 1 then diskHit data base q else triangleHit data base q

/-- Says: the plain test of each kind of piece is the typed condition of `pieceCondition`, the same
    Float operations in the same order, at every point. Does not say: that the piece's box
    (`pieceBox`) holds the point; the raster tests the box first, and no theorem states that a point
    outside the box is outside the piece. -/
theorem pieceHit_eq (piece : NativeSVGStroke.Piece) (data : Array Float) (base : Nat) (q : Float × Float) :
    pieceHit data (pieceKind piece) base q = (pieceCondition piece base).eval {data,position := q} := by
  cases piece <;> rfl

/-- The stroke pieces of a dashed record as the CPU raster tests them: four floats a piece for
    its box (`pieceBox`), its kind (`pieceKind`), and the record's float where piece 0 starts. -/
structure DashPieces where
  boxes : FloatArray
  kinds : ByteArray
  start : Nat

def Primitive.dashPieces (p : BackendPrimitive) (data : Array Float) (base : Nat) : DashPieces :=
  let start := base+20+geometryTailSize p.geometry
  let (boxes,kinds) := (p.dashParts.getD []).zipIdx.foldl
    (fun (acc : FloatArray × ByteArray) (piece,i) =>
      let b := pieceBox piece data[start+20*i+16]!
      ((((acc.1.push b.1).push b.2.1).push b.2.2.1).push b.2.2.2,acc.2.push (pieceKind piece)))
    (FloatArray.empty,ByteArray.empty)
  ⟨boxes,kinds,start⟩

/-- The piece `i` when its box holds `q` and its test does. -/
@[inline] def DashPieces.hits (d : DashPieces) (data : Array Float) (q : Float × Float) (i : Nat) : Bool :=
  d.boxes.get! (4*i) <= q.1 && q.1 <= d.boxes.get! (4*i+2) && d.boxes.get! (4*i+1) <= q.2 &&
    q.2 <= d.boxes.get! (4*i+3) && pieceHit data (d.kinds.get! i) (d.start+20*i) q

/-- Some piece from `i` on hits `q`. -/
def DashPieces.anyFrom (d : DashPieces) (data : Array Float) (q : Float × Float) (i : Nat) : Bool :=
  if i < d.kinds.size then
    if d.hits data q i then true else d.anyFrom data q (i+1)
  else false
termination_by d.kinds.size - i

/-- Some piece among those listed from position `k` on hits `q`. -/
def DashPieces.anyListed (d : DashPieces) (data : Array Float) (q : Float × Float) (listed : Array Nat)
    (k : Nat) : Bool :=
  if h : k < listed.size then
    if d.hits data q listed[k] then true else d.anyListed data q listed (k+1)
  else false
termination_by listed.size - k

/-- The pieces whose box holds the local line `y = py` (`y0 <= py && py <= y1`): a point of that
    line is outside every other piece's box. -/
def DashPieces.crossing (d : DashPieces) (py : Float) : Array Nat := Id.run do
  let mut out := #[]
  for i in [0:d.kinds.size] do
    if d.boxes.get! (4*i+1) <= py && py <= d.boxes.get! (4*i+3) then out := out.push i
  return out

/-- Some piece hits `q`, taking only the pieces listed for the line of `q` when `spans` lists
    that line (its `y` is the key, compared as floats) and every piece otherwise. A piece not
    listed for a line has a box that misses it, so the two are the same value. -/
def DashPieces.any (d : DashPieces) (data : Array Float) (spans : Array (Float × Array Nat)) (q : Float × Float) : Bool :=
  match spans.find? (·.1 == q.2) with
  | some (_,listed) => d.anyListed data q listed 0
  | none => d.anyFrom data q 0

/-- `PreparedCoverage` with the fill test left out (false) where the form allows it. A form
    with its own closure (`local`) keeps its test, which may then hold. The CPU raster uses it
    for a record whose fill alpha is exactly 0 (`SVGRaster.prep`): the colour is the same whether
    the fill test holds or not. -/
def PreparedCoverage.withoutFill : PreparedCoverage → PreparedCoverage
  | .rectFill inverse .. => .analytic inverse #[] (.constant false) (.constant false)
  | .analytic inverse data _ stroke => .analytic inverse data (.constant false) stroke
  | .local inverse run => .local inverse run
  | .clipped pass inner => .clipped pass inner.withoutFill

/-- As `withoutFill`, for the stroke test. -/
def PreparedCoverage.withoutStroke : PreparedCoverage → PreparedCoverage
  | .rectFill inverse x y w h => .rectFill inverse x y w h
  | .analytic inverse data fill _ => .analytic inverse data fill (.constant false)
  | .local inverse run => .local inverse run
  | .clipped pass inner => .clipped pass inner.withoutStroke

/-- `prepareCoverage` for the CPU raster: a dashed stroke tests a piece only when the
    point is in the piece's box (`pieceBox`). A point outside the box is outside the
    piece, so the coverage is that of `prepareCoverage`; no theorem states this (it
    is geometry over Float), and the CPU raster's differential test checks it. -/
def Primitive.prepareCoverageCulled (p : BackendPrimitive) (data : Array Float) (base : Nat)
    (fillLive strokeLive : Bool) (pieces : DashPieces) (spans : Array (Float × Array Nat))
    (edgeSpans : Array (Float × Array Nat) := #[]) : PreparedCoverage :=
  match p.dashParts with
  | none => p.prepareCoverage data base
  | some _ =>
    -- The edge and point counts are found once here, not at each sample. A paint that is
    -- known to add nothing (`fillLive`, `strokeLive` false: its alpha is exactly 0) has its
    -- test left out: the colour is the same whether that test holds or not.
    let fill : Prepared Bool := if !fillLive then .constant false else match p.geometry with
      | .polygon points =>
        let count := points.length
        ((boundsCondition base).prepare data).and
          (.dynamic (fun env => windingHitFast env.data base count p.style.rule env.position))
      | .path contours =>
        -- The fill tests the edges that cross the sample's line when the raster knows them
        -- (`edgeSpans`, `SVGRaster.Prep.forRow`: `pathSpansAt` of the row's sixteen lines),
        -- as `prepareCoverageSpans` does for a path with no dash; with none, every edge
        -- (`pathHitSpans_nil`). Measured 2026-11-26 on MDN's page: every edge at every sample
        -- was about 40% of the first layout (https://github.com/danbri/factoidal-core/issues/1168).
        let count := (NativeSVGPath.edges contours).length
        .dynamic (fun env => pathHitSpans env.data base count p.style.rule edgeSpans env.position)
      | g => (fillCondition g base).prepare data
    let inner : PreparedCoverage := .local p.transform.inverse fun q =>
      let fillHit := match fill with
        | .constant b => b
        | .dynamic run => run {data,position := q}
      (fillHit,strokeLive && pieces.any data spans q)
    match p.clips with
    | [] => inner
    | clips => .clipped (clipPass data (p.clipStart base) clips) inner

/-- `prepareCoverage` with the path fill test `pathHitSpans`. -/
def Primitive.prepareCoverageSpans (p : BackendPrimitive) (data : Array Float) (base : Nat)
    (spans : Array (Float × Array Nat)) : PreparedCoverage :=
  let inner : PreparedCoverage := match p.dashParts,p.geometry with
    | none,.path contours =>
      let count := (NativeSVGPath.edges contours).length
      .analytic p.transform.inverse data
        (.dynamic (fun env => pathHitSpans env.data base count p.style.rule spans env.position))
        ((strokeCondition p.geometry base p.style.lineCap).prepare data)
    | _,_ => p.prepareLocal data base
  match p.clips with
  | [] => inner
  | clips => .clipped (clipPass data (p.clipStart base) clips) inner

/-- `prepareCoverage` with the path fill test over an edge list (`pathHitList`): the fill
    of a tile's samples as the scene shader computes it from the tile's edge list. -/
def Primitive.prepareCoverageEdges (p : BackendPrimitive) (data : Array Float) (base : Nat)
    (edges : Array Nat) : PreparedCoverage :=
  let inner : PreparedCoverage := match p.dashParts,p.geometry with
    | none,.path _ =>
      .analytic p.transform.inverse data
        (.dynamic (fun env => pathHitList env.data base p.style.rule edges env.position))
        ((strokeCondition p.geometry base p.style.lineCap).prepare data)
    | _,_ => p.prepareLocal data base
  match p.clips with
  | [] => inner
  | clips => .clipped (clipPass data (p.clipStart base) clips) inner

/-- A union over the elements a filter keeps is the union over all of them, when the filter
    keeps every element that holds: the stroke pieces of a tile's list against all pieces. -/
theorem any_filter_of_keeps {α : Type} (l : List α) (f keep : α → Bool)
    (keeps : ∀ x ∈ l, f x = true → keep x = true) : (l.filter keep).any f = l.any f := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
    have restKeeps : ∀ y ∈ rest, f y = true → keep y = true := fun y hy => keeps y (List.mem_cons_of_mem x hy)
    cases hk : keep x with
    | true => simp [hk, ih restKeeps]
    | false =>
      have hf : f x = false := by
        cases h : f x with
        | false => rfl
        | true => simp [keeps x List.mem_cons_self h] at hk
      simp [hk, hf, ih restKeeps]

/-- `prepareCoverageCulled` for one tile, as the scene shader draws it from the tile's list
    record (`tilesOf`): a path's fill over the tile's edge list (`pathHitList`) when there is
    one, and the stroke over the tile's pieces (`any_filter_of_keeps`) when there are. -/
def Primitive.prepareCoverageTile (p : BackendPrimitive) (data : Array Float) (base : Nat)
    (edges pieceList : Option (Array Nat)) : PreparedCoverage :=
  match p.dashParts with
  | none => match edges with
    | some e => p.prepareCoverageEdges data base e
    | none => p.prepareCoverage data base
  | some pieces =>
    let fill : Prepared Bool := match p.geometry,edges with
      | .polygon points,_ => ((boundsCondition base).prepare data).and
          (.dynamic (fun env => windingHitFast env.data base points.length p.style.rule env.position))
      | .path _,some e => .dynamic (fun env => pathHitList env.data base p.style.rule e env.position)
      | .path contours,none =>
        .dynamic (fun env => pathHitFast env.data base (NativeSVGPath.edges contours).length p.style.rule env.position)
      | g,_ => (fillCondition g base).prepare data
    let start := base+20+geometryTailSize p.geometry
    let all := pieces.zipIdx
    let chosen := match pieceList with
      | some l => all.filter fun (x : NativeSVGStroke.Piece × Nat) => l.contains x.2
      | none => all
    let culled := (chosen.map fun (piece,i) =>
      let o := start+20*i
      (pieceBox piece data[o+16]!,(pieceCondition piece o).prepare data)).toArray
    let inner : PreparedCoverage := .local p.transform.inverse fun q =>
      let env : Env := {data,position := q}
      (fill.eval env,culled.any fun ((x0,y0,x1,y1),c) =>
        x0 <= q.1 && q.1 <= x1 && y0 <= q.2 && q.2 <= y1 && c.eval env)
    match p.clips with
    | [] => inner
    | clips => .clipped (clipPass data (p.clipStart base) clips) inner

theorem Primitive.prepareCoverage_correct (p : BackendPrimitive) (data : Array Float)
    (base : Nat) (position : Float × Float) :
    (p.prepareCoverage data base).eval position = p.coverageAt data base position := by
  unfold Primitive.prepareCoverage Primitive.coverageAt
  cases clips : p.clips with
  | nil => simp [clipPass,Primitive.prepareLocal_correct]
  | cons clip rest =>
    simp only [PreparedCoverage.eval,Primitive.prepareLocal_correct]

#print axioms Primitive.prepareCoverage_correct

/-- Topmost geometric paint item at a viewport coordinate, in the same
    painter order and using the exact retained coverage predicates as sampling.
    The result is the zero-based index in `primitives`; it is a paint-item
    identity, not yet an XML element identity or a DOM event-target guarantee. -/
def Scene.hitTestAt (s : Scene) (screenX screenY : Float) : Option (Fin s.primitives.length) := Id.run do
  if screenX < 0 || screenY < 0 || screenX >= s.mapping.viewportWidth || screenY >= s.mapping.viewportHeight then
    return none
  let position := ((screenX-s.mapping.tx)/s.mapping.sx+s.mapping.minX,
    (screenY-s.mapping.ty)/s.mapping.sy+s.mapping.minY)
  let data := s.data
  let mut records : Array (Fin s.compiled.length × BackendPrimitive × Nat) := #[]
  let mut base := 8
  for (index,primitive) in (List.finRange s.compiled.length).zip s.compiled do
    records := records.push (index,primitive,base)
    base := base+primitive.rowCount*4
  for (index,primitive,recordBase) in records.toList.reverse do
    let (fillHit,strokeHit) := primitive.coverageAt data recordBase position
    if fillHit || strokeHit then
      return some ⟨index.val,by rw [← s.compiled_length]; exact index.isLt⟩
  return none

/-- SVG 2 §15.6: whether a hit on the fill or the stroke region of a shape counts,
    under its `pointer-events`. "Painted" means a paint other than `none`. -/
def pointerAccepts (style : Style) (fillHit strokeHit : Bool) : Bool :=
  let painted := fun (p : Paint) => match p with | .none => false | _ => true
  let paintedHit := (fillHit && painted style.fill) || (strokeHit && painted style.stroke)
  match style.pointerEvents with
  | "none" => false
  | "visibleFill" => style.visible && fillHit
  | "visibleStroke" => style.visible && strokeHit
  | "visible" => style.visible && (fillHit || strokeHit)
  | "painted" => paintedHit
  | "fill" => fillHit
  | "stroke" => strokeHit
  | "all" | "bounding-box" => fillHit || strokeHit
  | _ => style.visible && paintedHit

/-- As `hitTestAt`, the topmost paint item at a viewport coordinate in painter order, with
    the same coverage predicates, but a hit counts only when the primitive's
    `pointer-events` accepts it (`pointerAccepts`): the target of a pointer event. -/
def Scene.hitTestWith (s : Scene) (screenX screenY : Float) : Option (Fin s.primitives.length) := Id.run do
  if screenX < 0 || screenY < 0 || screenX >= s.mapping.viewportWidth || screenY >= s.mapping.viewportHeight then
    return none
  let position := ((screenX-s.mapping.tx)/s.mapping.sx+s.mapping.minX,
    (screenY-s.mapping.ty)/s.mapping.sy+s.mapping.minY)
  let data := s.data
  let mut records : Array (Fin s.compiled.length × BackendPrimitive × Nat) := #[]
  let mut base := 8
  for (index,primitive) in (List.finRange s.compiled.length).zip s.compiled do
    records := records.push (index,primitive,base)
    base := base+primitive.rowCount*4
  for (index,primitive,recordBase) in records.toList.reverse do
    if primitive.style.pointerEvents == "none" then continue
    let (fillHit,strokeHit) := primitive.coverageAt data recordBase position
    if pointerAccepts primitive.style fillHit strokeHit then
      return some ⟨index.val,by rw [← s.compiled_length]; exact index.isLt⟩
  return none

theorem Scene.hitTestAt_none_outside_viewport (s : Scene) (screenX screenY : Float)
    (outside : (screenX < 0 || screenY < 0 || screenX >= s.mapping.viewportWidth ||
      screenY >= s.mapping.viewportHeight) = true) :
    s.hitTestAt screenX screenY = none := by
  simp [Scene.hitTestAt, outside]

def paintLayer (fill stroke : List Float) (opacity : Float)
    (hits : Bool × Bool) : NativeGraphics.PremultipliedLayer :=
  let fa : Float := if hits.1 then fill[3]! else 0
  let sa : Float := if hits.2 then stroke[3]! else 0
  let premul : Color := ⟨stroke[0]!*sa+fill[0]!*fa*(1-sa),stroke[1]!*sa+fill[1]!*fa*(1-sa),stroke[2]!*sa+fill[2]!*fa*(1-sa)⟩
  ⟨premul.r*opacity,premul.g*opacity,premul.b*opacity,(sa+fa*(1-sa))*opacity⟩

def overColors (fill stroke : List Float) (opacity : Float)
    (hits : Bool × Bool) (result : Color) : Color :=
  (paintLayer fill stroke opacity hits).overOpaque result

/-- Paint `[r,g,b,a]` at a world position: the row of a plain paint, and the
    colour of a gradient at the primitive's local point. -/
private def Primitive.paintAt (p : BackendPrimitive) (paint : Paint) (alpha : Float)
    (position : Float × Float) : List Float :=
  match paint with
  | .gradientRecord _ record =>
    let q := p.transform.inverse.apply position.1 position.2
    let c := record.colorAt q.1 q.2
    [c[0]!,c[1]!,c[2]!,c[3]!*alpha]
  | .imageRecord _ record =>
    let q := p.transform.inverse.apply position.1 position.2
    let c := record.colorAt q.1 q.2
    [c[0]!,c[1]!,c[2]!,c[3]!*alpha]
  | _ => resolved paint p.style alpha

/-- A paint that is the same row at every point. Not inlined, so that the row is made
    once when the record is prepared and not again at each sample. -/
@[noinline] private def constantPaint (row : List Float) : Float × Float → List Float := fun _ => row

/-- `paintAt` with the work that does not depend on the position done once. -/
private def Primitive.preparePaint (p : BackendPrimitive) (paint : Paint) (alpha : Float) :
    Float × Float → List Float :=
  match paint with
  | .gradientRecord _ record =>
    let inverse := p.transform.inverse
    fun position =>
      let q := inverse.apply position.1 position.2
      let c := record.colorAt q.1 q.2
      [c[0]!,c[1]!,c[2]!,c[3]!*alpha]
  | .imageRecord _ record =>
    let inverse := p.transform.inverse
    fun position =>
      let q := inverse.apply position.1 position.2
      let c := record.colorAt q.1 q.2
      [c[0]!,c[1]!,c[2]!,c[3]!*alpha]
  | _ => constantPaint (resolved paint p.style alpha)

private theorem Primitive.preparePaint_correct (p : BackendPrimitive) (paint : Paint) (alpha : Float)
    (position : Float × Float) : p.preparePaint paint alpha position = p.paintAt paint alpha position := by
  cases paint <;> rfl

/-- The row of a paint that is the same at every point (the `constantPaint` case of
    `preparePaint`); none for a gradient or an image, whose colour depends on the point.
    The CPU raster reads the row once per record and not through a closure at each sample. -/
def Primitive.constantPaintRow? (p : BackendPrimitive) (paint : Paint) (alpha : Float) : Option (List Float) :=
  match paint with
  | .gradientRecord .. | .imageRecord .. => none
  | _ => some (resolved paint p.style alpha)

/-- Says: when `constantPaintRow?` gives a row, `preparePaint` gives that row at every point.
    Does not say: anything about a paint that gives none; its colour is read at the point. -/
private theorem Primitive.constantPaintRow?_correct (p : BackendPrimitive) (paint : Paint) (alpha : Float)
    (row : List Float) (h : p.constantPaintRow? paint alpha = some row) (position : Float × Float) :
    p.preparePaint paint alpha position = row := by
  cases paint <;> simp_all [Primitive.constantPaintRow?,Primitive.preparePaint,constantPaint]

def Primitive.sampleStep (p : BackendPrimitive) (data : Array Float) (base : Nat)
    (position : Float × Float) (result : Color) : Color :=
  overColors (p.paintAt p.style.fill p.style.fillOpacity position)
    (p.paintAt p.style.stroke p.style.strokeOpacity position) p.effectiveOpacity
    (p.coverageAt data base position) result

/-- A record whose clip rectangles do not all hold the point covers nothing there, whatever
    its geometry: its step is the step of no coverage (both hits false), so the scene shader may
    skip the record's geometry (the winding loop over every edge of a path) at such a sample.
    That the no-coverage step leaves the colour as it is, as the shader's `continue` does, is
    the same assumption as the tile lists and `Raster.rasterFast`'s skipped steps (a zero-alpha
    layer over the result), checked byte for byte by the differential raster test, not proved
    on `Float`. -/
theorem Primitive.sampleStep_clip_fail (p : BackendPrimitive) (data : Array Float) (base : Nat)
    (position : Float × Float) (result : Color)
    (fails : clipPass data (p.clipStart base) p.clips position = false) :
    p.sampleStep data base position result =
      overColors (p.paintAt p.style.fill p.style.fillOpacity position)
        (p.paintAt p.style.stroke p.style.strokeOpacity position) p.effectiveOpacity (false,false) result := by
  simp [Primitive.sampleStep,Primitive.coverageAt,fails]

structure PreparedSample where
  coverage : PreparedCoverage
  fill : Float × Float → List Float
  stroke : Float × Float → List Float
  opacity : Float

def PreparedSample.apply (p : PreparedSample) (position : Float × Float) (result : Color) : Color :=
  overColors (p.fill position) (p.stroke position) p.opacity (p.coverage.eval position) result

/-- With no stroke paint the stroke's alpha is the literal 0 on both branches, so the
    stroke test cannot change a sample. Text rectangles are this case. -/
private theorem overColors_no_stroke (fill : List Float) (style : Style) (alpha opacity : Float)
    (hits : Bool × Bool) (result : Color) :
    overColors fill (resolved .none style alpha) opacity hits result =
      overColors fill (resolved .none style alpha) opacity (hits.1,false) result := by
  cases hits with
  | mk a b => cases b <;> rfl

def Primitive.prepareSample (p : BackendPrimitive) (data : Array Float) (base : Nat) : PreparedSample :=
  let fill := p.preparePaint p.style.fill p.style.fillOpacity
  let stroke := p.preparePaint p.style.stroke p.style.strokeOpacity
  match p.clips,p.dashParts,p.geometry,p.style.stroke with
  | [],none,.rect ..,.none =>
    ⟨.rectFill p.transform.inverse data[base+0]! data[base+1]! data[base+2]! data[base+3]!,
      fill,stroke,p.effectiveOpacity⟩
  | _,_,_,_ => ⟨p.prepareCoverage data base,fill,stroke,p.effectiveOpacity⟩

theorem Primitive.prepareSample_correct (p : BackendPrimitive) (data : Array Float)
    (base : Nat) (position : Float × Float) (result : Color) :
    (p.prepareSample data base).apply position result = p.sampleStep data base position result := by
  simp only [Primitive.prepareSample]
  split
  next a b c d clips dash geo noStroke =>
    have fillHit := rectHit_eq_fillCondition data base a b c d
      (p.transform.inverse.apply position.1 position.2)
    have covered : (p.coverageAt data base position).1 =
        (fillCondition (.rect a b c d) base).eval
          {data,position := p.transform.inverse.apply position.1 position.2} := by
      simp [Primitive.coverageAt,clipPass,Primitive.coverageLocal,clips,dash,geo]
    simp only [PreparedSample.apply,PreparedCoverage.eval,Primitive.sampleStep,
      Primitive.preparePaint_correct,noStroke]
    change overColors _ (resolved .none p.style p.style.strokeOpacity) _ _ _ =
      overColors _ (resolved .none p.style p.style.strokeOpacity) _ _ _
    rw [overColors_no_stroke _ _ _ _ (p.coverageAt data base position),covered,fillHit]
  next => simp only [PreparedSample.apply,Primitive.sampleStep,Primitive.preparePaint_correct,
    Primitive.prepareCoverage_correct]

private def sampleFold (items : List BackendPrimitive) (data : Array Float) (position : Float × Float)
    (base : Nat) (initial : Color) : Color × Nat :=
  items.foldl (fun state p =>
    (p.sampleStep data state.2 position state.1,state.2+p.rowCount*4)) (initial,base)

private def Scene.sampleAt (s : Scene) (data : Array Float)
    (screenX screenY : Float) : Color := Id.run do
  if screenX >= s.mapping.viewportWidth || screenY >= s.mapping.viewportHeight then return rgb 255 255 255
  let position := ((screenX-s.mapping.tx)/s.mapping.sx+s.mapping.minX,
    (screenY-s.mapping.ty)/s.mapping.sy+s.mapping.minY)
  let mut result := rgb 255 255 255
  let mut base := 8
  for primitive in s.compiled do
    let (fillHit,strokeHit) := primitive.coverageAt data base position
    let fill := primitive.paintAt primitive.style.fill primitive.style.fillOpacity position
    let stroke := primitive.paintAt primitive.style.stroke primitive.style.strokeOpacity position
    let fa : Float := if fillHit then fill[3]! else 0
    let sa : Float := if strokeHit then stroke[3]! else 0
    -- Compose this element's fill/stroke in premultiplied form, then apply its
    -- non-inherited opacity once to the whole element, including their overlap.
    let premul : Color := ⟨stroke[0]!*sa+fill[0]!*fa*(1-sa),stroke[1]!*sa+fill[1]!*fa*(1-sa),stroke[2]!*sa+fill[2]!*fa*(1-sa)⟩
    let opacity := primitive.effectiveOpacity
    let layer : NativeGraphics.PremultipliedLayer :=
      ⟨premul.r*opacity,premul.g*opacity,premul.b*opacity,(sa+fa*(1-sa))*opacity⟩
    result := layer.overOpaque result
    base := base+primitive.rowCount*4
  return result

private def Scene.sampleAtFold (s : Scene) (data : Array Float)
    (screenX screenY : Float) : Color :=
  if screenX >= s.mapping.viewportWidth || screenY >= s.mapping.viewportHeight then rgb 255 255 255
  else
    let position := ((screenX-s.mapping.tx)/s.mapping.sx+s.mapping.minX,
      (screenY-s.mapping.ty)/s.mapping.sy+s.mapping.minY)
    (sampleFold s.compiled data position 8 (rgb 255 255 255)).1

private theorem Scene.sampleAt_eq_fold (s : Scene) (data : Array Float) (x y : Float) :
    s.sampleAt data x y = s.sampleAtFold data x y := by
  simp [Scene.sampleAt,Scene.sampleAtFold,sampleFold,Primitive.sampleStep,overColors,paintLayer]
  rfl

-- Prepare each primitive once, preserving its packed-data cursor and paint order.
private def prepareSamples (data : Array Float) : List BackendPrimitive → Nat → List PreparedSample
  | [],_ => []
  | p::ps,base => p.prepareSample data base :: prepareSamples data ps (base+p.rowCount*4)

private def prepareSamplesLoop (data : Array Float) : List BackendPrimitive → Nat →
    List PreparedSample → List PreparedSample
  | [],_,acc => acc.reverse
  | p::ps,base,acc => prepareSamplesLoop data ps (base+p.rowCount*4) (p.prepareSample data base::acc)

private theorem prepareSamplesLoop_correct (data : Array Float) (items : List BackendPrimitive)
    (base : Nat) (acc : List PreparedSample) :
    prepareSamplesLoop data items base acc = acc.reverse ++ prepareSamples data items base := by
  induction items generalizing base acc with
  | nil => simp [prepareSamplesLoop,prepareSamples]
  | cons p ps ih => simp [prepareSamplesLoop,prepareSamples,ih,List.reverse_cons,List.append_assoc]

private def prepareSamplesFast (data : Array Float) (items : List BackendPrimitive) (base : Nat) :=
  prepareSamplesLoop data items base []

@[csimp] private theorem prepareSamples_eq_loop :
    prepareSamples = prepareSamplesFast := by
  funext data items base
  simp [prepareSamplesFast,prepareSamplesLoop_correct]

private theorem preparedSamples_fold (data : Array Float) (items : List BackendPrimitive)
    (position : Float × Float) (base : Nat) (initial : Color) :
    (prepareSamples data items base).foldl (fun color run => run.apply position color) initial =
      (sampleFold items data position base initial).1 := by
  induction items generalizing base initial with
  | nil => rfl
  | cons p ps ih =>
    simp only [prepareSamples,List.foldl_cons,Primitive.prepareSample_correct]
    rw [ih]
    rfl

private def Scene.sampleAtPrepared (s : Scene)
    (prepared : List PreparedSample) (screenX screenY : Float) : Color :=
  if screenX >= s.mapping.viewportWidth || screenY >= s.mapping.viewportHeight then rgb 255 255 255
  else
    let position := ((screenX-s.mapping.tx)/s.mapping.sx+s.mapping.minX,
      (screenY-s.mapping.ty)/s.mapping.sy+s.mapping.minY)
    prepared.foldl (fun color run => run.apply position color) (rgb 255 255 255)

private theorem Scene.sampleAtPrepared_correct (s : Scene) (data : Array Float) (x y : Float) :
    s.sampleAtPrepared (prepareSamples data s.compiled 8) x y = s.sampleAt data x y := by
  rw [Scene.sampleAt_eq_fold]
  simp only [Scene.sampleAtPrepared,Scene.sampleAtFold,preparedSamples_fold]

/-- The CPU statement of the fragment shader: four samples, and the other twelve
    when two of the four differ by more than the threshold in a channel. -/
def adaptiveSampleAt (at_ : Float → Float → Color) (rows : Nat) (px py : Float) : Color := Id.run do
  let sample := fun ((dx,dy) : Float × Float) => at_ (px+dx) (py+dy)
  let mut total : Color := ⟨0,0,0⟩
  let mut low : Color := ⟨1e9,1e9,1e9⟩
  let mut high : Color := ⟨-1e9,-1e9,-1e9⟩
  for offset in pixelSampleFirstOffsets do
    let c := sample offset
    total := ⟨total.r+c.r,total.g+c.g,total.b+c.b⟩
    low := ⟨min low.r c.r,min low.g c.g,min low.b c.b⟩
    high := ⟨max high.r c.r,max high.g c.g,max high.b c.b⟩
  let mut n := Float.ofNat pixelSampleFirstOffsets.length
  if rows <= pixelSampleRefineRowLimit && (high.r-low.r > pixelSampleEdgeThreshold ||
      high.g-low.g > pixelSampleEdgeThreshold || high.b-low.b > pixelSampleEdgeThreshold) then
    for offset in pixelSampleRestOffsets do
      let c := sample offset
      total := ⟨total.r+c.r,total.g+c.g,total.b+c.b⟩
    n := n+Float.ofNat pixelSampleRestOffsets.length
  return ⟨total.r/n,total.g/n,total.b/n⟩

/-- `adaptiveSampleAt` at pixel `(x,y)`; a host that draws a row converts `y` once. -/
def adaptiveSample (at_ : Float → Float → Color) (rows x y : Nat) : Color :=
  adaptiveSampleAt at_ rows (Float.ofNat x) (Float.ofNat y)

private def Scene.sampleWithData (s : Scene) (data : Array Float) (x y : Nat) : Color :=
  adaptiveSample (s.sampleAt data) (data.size/4) x y

private def Scene.sampleWithPrepared (s : Scene)
    (prepared : List PreparedSample) (rows x y : Nat) : Color :=
  adaptiveSample (s.sampleAtPrepared prepared) rows x y

private theorem Scene.sampleWithPrepared_correct (s : Scene) (data : Array Float) (x y : Nat) :
    s.sampleWithPrepared (prepareSamples data s.compiled 8) (data.size/4) x y = s.sampleWithData data x y := by
  have same : s.sampleAtPrepared (prepareSamples data s.compiled 8) = s.sampleAt data := by
    funext a b
    exact Scene.sampleAtPrepared_correct s data a b
  simp only [Scene.sampleWithPrepared,Scene.sampleWithData,same]

private def Scene.samplesWithData (s : Scene) (data : Array Float) (coordinates : List (Nat × Nat)) : List Color :=
  coordinates.map (fun (x,y) => s.sampleWithData data x y)

private def Scene.samplesWithDataFast (s : Scene) (data : Array Float) (coordinates : List (Nat × Nat)) : List Color :=
  let prepared := prepareSamples data s.compiled 8
  coordinates.map (fun (x,y) => s.sampleWithPrepared prepared (data.size/4) x y)

@[csimp] private theorem Scene.samplesWithData_eq_fast :
    Scene.samplesWithData = Scene.samplesWithDataFast := by
  funext s data coordinates
  simp only [Scene.samplesWithData,Scene.samplesWithDataFast,Scene.sampleWithPrepared_correct]

-- Audit the exact compiled replacements as well as their interpreter theorem.
#print axioms Scene.samplesWithData_eq_fast
#print axioms prepareSamples_eq_loop

private def Scene.sample (s : Scene) (x y : Nat) : Color :=
  s.sampleWithData s.data x y

private def Color.json (c : Color) : String := jsonArray ([c.r,c.g,c.b].map fun f => toString ((max 0 (min 255 (f*255))).round.toUInt32.toNat))
/-- Scene storage keeps the sign of zero. The shared formatter's integer shortcut
    is still used for every other value, and remains unchanged for its CSS callers. -/
private def floatJSON (x : Float) : String :=
  if x.toBits == 0x8000000000000000 then "-0.0"
  else L4Factoidal.Rendering.FloatFormat.format x

/-- Kind: transport spelling. Says: the exact binary64 negative-zero pattern is
    written as a floating JSON token with its sign. Does not say: that any parser
    or GPU preserves that token; those are separate transport checks. -/
private theorem floatJSON_negative_zero (x : Float) (h : x.toBits = 0x8000000000000000) :
    floatJSON x = "-0.0" := by
  simp [floatJSON,h]

/-- Kind: transport equality. Says: every other bit pattern keeps the existing
    formatter's bytes. Does not say: that positive and negative zero are
    interchangeable in arithmetic or in a shader. -/
private theorem floatJSON_other (x : Float) (h : x.toBits ≠ 0x8000000000000000) :
    floatJSON x = L4Factoidal.Rendering.FloatFormat.format x := by
  simp [floatJSON,h]

private def floatJSONStep (cache : L4Factoidal.Rendering.FloatFormat.Cache) (x : Float) :
    String × L4Factoidal.Rendering.FloatFormat.Cache :=
  if x.toBits == 0x8000000000000000 then ("-0.0",cache)
  else L4Factoidal.Rendering.FloatFormat.step cache x

/-- Kind: cached transport equality. Says: one local step writes the reference
    spelling and preserves the existing bit-keyed cache invariant. Does not say:
    anything about JSON decoding or execution of the generated native code. -/
private theorem floatJSONStep_correct (cache : L4Factoidal.Rendering.FloatFormat.Cache)
    (x : Float) (h : L4Factoidal.Rendering.FloatFormat.Valid cache) :
    (floatJSONStep cache x).1 = floatJSON x ∧
      L4Factoidal.Rendering.FloatFormat.Valid (floatJSONStep cache x).2 := by
  by_cases zero : x.toBits = 0x8000000000000000
  · simpa [floatJSONStep,floatJSON,zero] using (And.intro (rfl : "-0.0" = "-0.0") h)
  · simpa [floatJSONStep,floatJSON,zero] using
      L4Factoidal.Rendering.FloatFormat.step_correct cache x h

private def floatJSONLoop : List Float → L4Factoidal.Rendering.FloatFormat.Cache →
    List String → List String × L4Factoidal.Rendering.FloatFormat.Cache
  | [],cache,acc => (acc.reverse,cache)
  | x::rest,cache,acc =>
    let (text,next) := floatJSONStep cache x
    floatJSONLoop rest next (text::acc)

/-- Kind: loop invariant. Says: the one-pass loop preserves cache validity and
    writes the accumulated prefix followed by the reference formatting of the
    remaining values. Does not say: anything about host allocation or timing. -/
private theorem floatJSONLoop_correct (xs : List Float) :
    ∀ cache acc, L4Factoidal.Rendering.FloatFormat.Valid cache →
      (floatJSONLoop xs cache acc).1 = acc.reverse ++ xs.map floatJSON ∧
        L4Factoidal.Rendering.FloatFormat.Valid (floatJSONLoop xs cache acc).2 := by
  induction xs with
  | nil => intro cache acc h; exact ⟨by simp [floatJSONLoop],h⟩
  | cons x rest ih =>
    intro cache acc h
    cases pair : floatJSONStep cache x with
    | mk text next =>
      have correct := floatJSONStep_correct cache x h
      rw [pair] at correct
      have textEq : text = floatJSON x := correct.1
      subst text
      have tail := ih next (floatJSON x::acc) correct.2
      constructor
      · simpa [floatJSONLoop,pair,List.reverse_cons,List.append_assoc] using tail.1
      · simpa [floatJSONLoop,pair] using tail.2

/-- Reference list formatting stays visible; compilation selects the proved
    one-pass memoized twin, including the negative-zero spelling. -/
private def floatJSONList (xs : List Float) : List String := xs.map floatJSON

private def floatJSONListCached (xs : List Float) : List String := (floatJSONLoop xs {} []).1

/-- Kind: compiled transport equality. Says: the selected cached list writer
    equals the reference map in every position. Does not say: that a downstream
    JSON decoder or floating-point conversion preserves the emitted numbers. -/
@[csimp] private theorem floatJSONList_eq_cached :
    floatJSONList = floatJSONListCached := by
  funext xs
  simpa [floatJSONList,floatJSONListCached] using
    (floatJSONLoop_correct xs {} [] L4Factoidal.Rendering.FloatFormat.valid_empty).1.symm

#guard floatJSON (Float.ofBits 0x8000000000000000) == "-0.0"
#guard floatJSON (Float.ofBits 0) == "0"
#guard floatJSONListCached [Float.ofBits 0x8000000000000000,0,1,-1,0.1,
    Float.ofBits 0x8000000000000000,0.1] == ["-0.0","0","1","-1","0.1","-0.0","0.1"]
#print axioms floatJSON_negative_zero
#print axioms floatJSON_other
#print axioms floatJSONList_eq_cached

private def Geometry.name {contourType : Type} : Geometry contourType → String
  | .rect .. => "rect"
  | .circle .. => "circle"
  | .ellipse .. => "ellipse"
  | .line .. => "line"
  | .polygon .. => "polygon"
  | .path .. => "path"

mutual
  private def DisplayNode.json : DisplayNode → String
    | .paint primitive =>
        "{\"kind\":\"paint\",\"geometry\":" ++ quote primitive.geometry.name ++
        "}"
    | .group id transform children =>
        "{\"kind\":\"group\",\"id\":" ++
        (match id with | none => "null" | some value => quote value) ++
        ",\"transform\":" ++ jsonArray
          ([transform.a,transform.b,transform.c,transform.d,transform.e,transform.f].map floatJSON) ++
        ",\"children\":" ++ DisplayNode.listJSON children ++ "}"
    | .clipped id transform clip children =>
        "{\"kind\":\"group\",\"id\":" ++
        (match id with | none => "null" | some value => quote value) ++
        ",\"transform\":" ++ jsonArray
          ([transform.a,transform.b,transform.c,transform.d,transform.e,transform.f].map floatJSON) ++
        ",\"clip\":{\"bounds\":" ++ jsonArray ([clip.x,clip.y,clip.width,clip.height].map floatJSON) ++
        ",\"transform\":" ++ jsonArray
          ([clip.transform.a,clip.transform.b,clip.transform.c,clip.transform.d,clip.transform.e,clip.transform.f].map floatJSON) ++
        "},\"children\":" ++ DisplayNode.listJSON children ++ "}"
  termination_by node => sizeOf node

  private def DisplayNode.listJSON : List DisplayNode → String
    | [] => "[]"
    | node :: rest => "[" ++ DisplayNode.json node ++
        String.join (rest.map fun child => "," ++ DisplayNode.json child) ++ "]"
  termination_by nodes => sizeOf nodes
end

private def base64Table : ByteArray :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toUTF8

/-- Reference for `float32Base64` (the differential guards below compare them).
Storage floats as the GPU reads them: IEEE 754 binary32, little-endian, in Base64.
Decimal text for these floats was 57% of a frame of the status page. The host stores
them as binary32 either way, so the text form carried nothing more. -/
def float32Base64Ref (data : Array Float) : String := Id.run do
  let mut bytes := ByteArray.emptyWithCapacity (data.size*4)
  for value in data do
    let bits := value.toFloat32.toBits
    bytes := bytes.push bits.toUInt8 |>.push (bits >>> 8).toUInt8
      |>.push (bits >>> 16).toUInt8 |>.push (bits >>> 24).toUInt8
  let whole := bytes.size/3*3
  let mut text := ByteArray.emptyWithCapacity ((bytes.size+2)/3*4)
  for index in [0:whole:3] do
    let a := bytes[index]!
    let b := bytes[index+1]!
    let c := bytes[index+2]!
    text := text.push base64Table[(a >>> 2).toNat]!
      |>.push base64Table[(((a &&& 3) <<< 4) ||| (b >>> 4)).toNat]!
      |>.push base64Table[(((b &&& 15) <<< 2) ||| (c >>> 6)).toNat]!
      |>.push base64Table[(c &&& 63).toNat]!
  if whole+1 == bytes.size then
    let a := bytes[whole]!
    text := text.push base64Table[(a >>> 2).toNat]!
      |>.push base64Table[((a &&& 3) <<< 4).toNat]! |>.push 61 |>.push 61
  else if whole+2 == bytes.size then
    let a := bytes[whole]!
    let b := bytes[whole+1]!
    text := text.push base64Table[(a >>> 2).toNat]!
      |>.push base64Table[(((a &&& 3) <<< 4) ||| (b >>> 4)).toNat]!
      |>.push base64Table[((b &&& 15) <<< 2).toNat]! |>.push 61
  return String.fromUTF8! text

/-- A byte below 128 is one ASCII character: pushing it keeps the bytes valid UTF-8. -/
private theorem ascii_push_valid {b : ByteArray} (h : b.IsValidUTF8) (x : UInt8) :
    (b.push (x &&& 127)).IsValidUTF8 := by
  have hn : x.toNat &&& 127 < 128 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hx : (x &&& 127).toNat < 128 := by rw [UInt8.toNat_and]; exact hn
  have hc : (Char.ofNat (x &&& 127).toNat).utf8Size = 1 := by
    unfold Char.ofNat
    split
    · simp only [Char.utf8Size, Char.ofNatAux]
      split
      · rfl
      · rename_i no; exfalso; apply no; simp [UInt32.le_iff_toNat_le]; omega
    · rfl
  have e : (Char.ofNat (x &&& 127).toNat).toUInt8 = x &&& 127 := by
    unfold Char.ofNat
    split
    · simp only [Char.toUInt8, Char.ofNatAux]
      apply UInt8.toNat_inj.mp
      simp
    · rename_i no; exfalso; apply no; simp [Nat.isValidChar]; omega
  have := h.push hc
  rwa [e] at this

/-- Bytes that are valid UTF-8 by construction: the `String` needs no check. -/
private structure Utf8Bytes where
  bytes : ByteArray
  valid : bytes.IsValidUTF8

/-- Pushes `x` with its top bit cleared; the Base64 alphabet is ASCII, so `x` itself. -/
@[inline] private def Utf8Bytes.pushAscii (t : Utf8Bytes) (x : UInt8) : Utf8Bytes :=
  ⟨t.bytes.push (x &&& 127), ascii_push_valid t.valid x⟩

/-- Base64 of bytes. The text is valid UTF-8 by construction, so no pass checks it.
The differential guards below compare it with `float32Base64Ref`. -/
def base64Bytes (bytes : ByteArray) : String := Id.run do
  let whole := bytes.size/3*3
  let mut text : Utf8Bytes := ⟨ByteArray.emptyWithCapacity ((bytes.size+2)/3*4), ByteArray.isValidUTF8_empty⟩
  for index in [0:whole:3] do
    let a := bytes[index]!
    let b := bytes[index+1]!
    let c := bytes[index+2]!
    text := text.pushAscii base64Table[(a >>> 2).toNat]!
      |>.pushAscii base64Table[(((a &&& 3) <<< 4) ||| (b >>> 4)).toNat]!
      |>.pushAscii base64Table[(((b &&& 15) <<< 2) ||| (c >>> 6)).toNat]!
      |>.pushAscii base64Table[(c &&& 63).toNat]!
  if whole+1 == bytes.size then
    let a := bytes[whole]!
    text := text.pushAscii base64Table[(a >>> 2).toNat]!
      |>.pushAscii base64Table[((a &&& 3) <<< 4).toNat]! |>.pushAscii 61 |>.pushAscii 61
  else if whole+2 == bytes.size then
    let a := bytes[whole]!
    let b := bytes[whole+1]!
    text := text.pushAscii base64Table[(a >>> 2).toNat]!
      |>.pushAscii base64Table[(((a &&& 3) <<< 4) ||| (b >>> 4)).toNat]!
      |>.pushAscii base64Table[((b &&& 15) <<< 2).toNat]! |>.pushAscii 61
  return String.fromUTF8 text.bytes text.valid

/-- Storage floats as the GPU reads them: IEEE 754 binary32, little-endian, in Base64. -/
def float32Base64 (data : Array Float) : String := base64Bytes (float32Bytes data)

-- Differential guards, not a proof: `float32Base64` against its reference, for each
-- length modulo 3 of the bytes, and values over the whole Base64 alphabet.
private def base64Probe : Array Float :=
  (List.range 67).toArray.map fun i => (Float.ofNat i*1.37-40.0)*(if i%3==0 then 1.0e-3 else 1.0e5)
#guard (List.range 8).all fun n =>
  float32Base64 (base64Probe.extract 0 n) == float32Base64Ref (base64Probe.extract 0 n)
#guard float32Base64 base64Probe == float32Base64Ref base64Probe
#guard float32Base64 #[0.0/0.0,1.0/0.0,-1.0/0.0,-0.0,3.4e38,1.0e-45] ==
  float32Base64Ref #[0.0/0.0,1.0/0.0,-1.0/0.0,-0.0,3.4e38,1.0e-45]
#guard float32Base64 #[1.5,-2.0,0.1] == "AADAPwAAAMDNzMw9"

/-- Lean's expected colors for the GPU readback check. A frame of a page that is
already on screen (`live`) has one probe; each probe costs a pass over the scene. -/
private def Scene.checks (s : Scene) (data : Array Float) (live : Bool := false) : List String :=
  let rawProbes := if live then [(s.width/2,s.height/2)] else
    [(1,1),(s.width/4,s.height/4),(s.width/2,s.height/2),
     (s.width*3/4,s.height/2),(s.width/2,s.height*3/4),(s.width-2,s.height-2)]
  let probes := (rawProbes.map fun (x,y) => (min (s.width-1) x,min (s.height-1) y)).eraseDups
  (probes.zip (s.samplesWithData data probes)).map fun ((x,y),color) => "{\"x\":" ++ toString x ++ ",\"y\":" ++ toString y ++ ",\"rgb\":" ++ color.json ++ "}"

/-- How a scene answer carries its storage floats and its tile words (issue 1268). -/
inductive DataForm where
  /-- `"data"` and `"tiles"` as decimal numbers. -/
  | decimal
  /-- `"dataBase64"`: the binary32 little-endian bytes in Base64; `"tiles"` as decimal. -/
  | base64
  /-- `"dataSection":k,"tilesSection":k+1`: the bytes go beside the JSON text, as
  section `k` (binary32 little-endian) and section `k+1` (uint32 little-endian). -/
  | sections (first : Nat)
  /-- As `sections`, and `"pixelsSection":k+2`: the RGBA bytes of the scene drawn on the
  CPU (`SVGRaster`, docs/designissues/2026-11-08-cpu-render-backend.md). The scene's own
  answer is that of `sections`; the frontend (`WebRender.artifactWith`) adds the pixels. -/
  | sectionsCpu (first : Nat)

/-- The form of the next scene of the same answer: its sections follow these two (three
with the CPU pixels). -/
def DataForm.next : DataForm → DataForm
  | .sections k => .sections (k+2)
  | .sectionsCpu k => .sectionsCpu (k+3)
  | other => other

/-- Tile words as uint32 little-endian bytes, the bytes that the host writes to the GPU
from the decimal `"tiles"`. Every tile word is below 2^32: offsets and rows are bounded
by `maxTileEntries` and `maxDataFloats`, paint words are binary32 bit patterns and
pixels. -/
@[inline] private def pushWord (bytes : ByteArray) (word : Nat) : ByteArray :=
  let w := word.toUInt32
  ((bytes.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8 |>.push (w >>> 24).toUInt8
def wordBytes (words : Array Nat) : ByteArray :=
  words.foldl pushWord (ByteArray.emptyWithCapacity (words.size*4))

/-- `checks` false leaves out the CPU probes: they are for the GPU readback check, and
    one probe was 19% of a frame of the status page and of the FOAF graph page.
    `tree` false gives `"tree":null`: the inspector tree is for an inspector only, and
    it was 10% of a frame of the status page (issue 1268). -/
private def Scene.jsonWith (s : Scene) (live : Bool) (form : DataForm) (checks tree : Bool) :
    Except String (String × Array ByteArray) := do
  -- `s.data` is built only for the probes and the decimal text; the size and the
  -- binary text come from the scene with no array of floats (`Scene.dataSize_eq`,
  -- `Scene.float32Bytes_eq_fast`).
  if s.dataSize > maxDataFloats then throw s!"storage data exceeds {maxDataFloats} floats"
  let tiles := s.tiles
  -- The last word of `tiles` is the size of the paint table.
  if tiles.back! > maxPaintTableWords then throw s!"paint table exceeds {maxPaintTableWords} words"
  let grouped := match form with
    | .sectionsCpu _ => false
    | _ => s.hasOpacityScopes
  let nesting := if grouped then s.compiled.foldl (fun n p => max n p.opacityScopes.length) 0 else 0
  if nesting > gpuOpacityDepth then
    throw s!"GPU opacity nesting exceeds {gpuOpacityDepth}"
  let tiles := if grouped then s.gpuTiles tiles else tiles
  let kinds := s.shaderKinds
  let shader := if grouped then groupedShaderKindsJSON nesting kinds else sceneShaderKindsJSON kinds
  let checks := if checks && !s.hasOpacityScopes then s.checks s.data live else []
  let tree := if tree && DisplayNode.listNodeCount s.tree <= maxInspectorNodes
    then DisplayNode.listJSON s.tree else "null"
  let (dataText,tilesText,sections) := match form with
    | .decimal => (",\"data\":" ++ jsonArray (floatJSONList s.data.toList),
        ",\"tiles\":" ++ jsonArray (tiles.toList.map toString),#[])
    | .base64 => (",\"dataBase64\":\"" ++ base64Bytes s.float32Bytes ++ "\"",
        ",\"tiles\":" ++ jsonArray (tiles.toList.map toString),#[])
    | .sections k => (",\"dataSection\":" ++ toString k,",\"tilesSection\":" ++ toString (k+1),
        #[s.float32Bytes,wordBytes tiles])
    | .sectionsCpu k => (",\"dataSection\":" ++ toString k,",\"tilesSection\":" ++ toString (k+1),
        #[s.float32Bytes,wordBytes tiles])
  return ("{\"abi\":\"lean-svg-v1\",\"profile\":\"painted-primitives-experiment\",\"binding\":\"read-only-storage\",\"width\":" ++ toString s.width ++
    ",\"height\":" ++ toString s.height ++ ",\"primitiveCount\":" ++ toString s.compiled.length ++
    ",\"tree\":" ++ tree ++ dataText ++ tilesText ++ ",\"wgsl\":" ++ shader ++ ",\"shaderKinds\":" ++ toString kinds ++
    ",\"shaderForm\":" ++ toString (if grouped then gpuDepthFor nesting else 0) ++
    ",\"checks\":" ++ jsonArray checks ++ "}",
    sections)
/-- The sections of a layer raster of the GPU compositor (contract 9.4): the storage floats
(binary32), the tile words with the group words when the scene has static group opacity
(uint32), the deepest nesting of group scopes (0: the flat shader), and the shader kinds of the
scene (`Scene.shaderKinds`). -/
def Scene.layerSections (s : Scene) : Except String (ByteArray × ByteArray × Nat × Nat) := do
  if s.dataSize > maxDataFloats then throw s!"storage data exceeds {maxDataFloats} floats"
  let tiles := s.tiles
  if tiles.back! > maxPaintTableWords then throw s!"paint table exceeds {maxPaintTableWords} words"
  let nesting := s.compiled.foldl (fun n p => max n p.opacityScopes.length) 0
  return (s.float32Bytes, wordBytes (s.gpuTiles tiles), nesting, s.shaderKinds)

/-! ### Retained compile of a layer (issue 1268, "partial compile")

A frame in which little of the page changed (a transform or an opacity set by a script or
by SMIL, the next frame of a canvas) keeps the compile of the rest of the page. The compile
is per primitive: `Retained` holds for each primitive of the last frame its key (`κ`, chosen
by the caller: what makes two primitives of the source the same, here the object of the
layout's scene and its place, `WebPaint.LeafKey`), its compiled record, its bytes and its
paint cursor. The next frame compiles a primitive again only when `same` says that its key
is not the one at the same index, and copies the bytes of the others.

`compileRetained` also says which primitives changed; `damageRects` turns them into rectangles
of tiles, from the conservative boxes of `Primitive.screenBox` (`Scene.tiles`: a primitive is
listed only in tiles that touch it, so it can change no pixel elsewhere). A primitive that
keeps its index and key keeps its pixels. A primitive added or removed is not a change at an
index: the answer is then no rectangles (`none`), and the host draws the whole layer.

Not proved equal to `Scene.artifactWith`: `partial_frame_test.ts` compares the bytes with the
plain path (`same` always false) frame by frame. -/

/-- The compile of one primitive, kept for the next frame. -/
structure RetainedItem (κ : Type) where
  key : κ
  compiled : BackendPrimitive
  /-- Its records: `compiled.writeRows` on empty bytes. -/
  bytes : ByteArray
  /-- The paint table cursor it was compiled at: a gradient or image record carries it. -/
  cursor : Nat
  rows : Nat
  paintWords : Nat
  box : Option (Float × Float × Float × Float)
  /-- Its tiles and edge lists (`Primitive.tileListing`), made when it is compiled. -/
  listing : TileListing

/-- The compile of a layer. -/
structure Retained (κ : Type) where
  width : Nat
  height : Nat
  mapping : Mapping
  items : Array (RetainedItem κ)

private def sameFloat (a b : Float) : Bool := a.toBits == b.toBits
private def sameMapping (a b : Mapping) : Bool :=
  sameFloat a.sx b.sx && sameFloat a.sy b.sy && sameFloat a.tx b.tx && sameFloat a.ty b.ty &&
  sameFloat a.minX b.minX && sameFloat a.minY b.minY &&
  sameFloat a.viewportWidth b.viewportWidth && sameFloat a.viewportHeight b.viewportHeight

/-- What the last frame's compile of a primitive is worth for this frame. -/
inductive Reuse where
  /-- The same primitive in the same place: the record is kept. -/
  | same
  /-- The same geometry and style under another transform with the same linear part: curves
  flattened for the old screen are those of the new one, so only the transform and opacity of
  the record change (a group moved by a script or SMIL: no curve is flattened again). -/
  | moved (transform : Transform) (opacity : Float)
  | different

/-- The item of a compiled primitive: its records, box and tile listing. -/
def retainedRecord {κ : Type} (mapping : Mapping) (width height cursor : Nat) (key : κ)
    (compiled : BackendPrimitive) : RetainedItem κ :=
  ⟨key,compiled,Primitive.writeRows (ByteArray.emptyWithCapacity (compiled.storageRows*16)) compiled,
    cursor,compiled.storageRows,compiled.paintWords.length,compiled.paintBox mapping,
    compiled.tileListing mapping ((width+tileSize-1)/tileSize) ((height+tileSize-1)/tileSize)⟩

/-- One primitive of `compileRetained`: the item, whether its pixels can change, and whether
it kept its geometry under a new transform. `kept` is last frame's item at this index with
the reuse of its key, when the cursor is the same. -/
def retainItem {κ : Type} (mapping : Mapping) (width height cursor : Nat) (key : κ)
    (render : Unit → Except String Primitive) (kept : Option (RetainedItem κ × Reuse)) :
    Except String (RetainedItem κ × Bool × Bool) :=
  match kept with
  | some (item,.same) => pure ({item with key},false,false)
  | some (item,.moved transform opacity) =>
    pure (retainedRecord mapping width height cursor key {item.compiled with transform,opacity},true,true)
  | _ => do
    let p ← render ()
    let compiled ← compilePrimitive mapping cursor p
    pure (retainedRecord mapping width height cursor key compiled,true,false)

/-- Cost theorem (what is not recomputed). Says: a primitive whose key is the same as last
frame's at its index (`Reuse.same`) keeps last frame's item whole: its compiled primitive (no
curve flattened, no stroke piece made), its records (no row written) and its tile listing (no
edge filtered, no piece placed in a cell); only the key is replaced, and its pixels are not
marked as changed. Does not say: when the reuse function answers `same` (that is
`WebPaint.samePrimitive` and `LeafKey.sameContext`), nor anything of time. -/
theorem retainItem_same {κ : Type} (mapping : Mapping) (width height cursor : Nat) (key : κ)
    (render : Unit → Except String Primitive) (item : RetainedItem κ) :
    retainItem mapping width height cursor key render (some (item,.same)) = .ok ({item with key},false,false) := rfl

/-- Cost theorem. Says: a primitive moved under a new transform with the same linear part
(`Reuse.moved`) keeps last frame's geometry and stroke pieces: the new item's compiled
primitive has the same geometry, style and `dashParts`, so no curve is flattened and no
stroke piece is made again; `render` is not called. Only its records and tile listing are made
for the new transform. Does not say: that the new listing is cheap, or when `moved` is answered. -/
theorem retainItem_moved {κ : Type} (mapping : Mapping) (width height cursor : Nat) (key : κ)
    (render : Unit → Except String Primitive) (item : RetainedItem κ) (t : Transform) (o : Float) :
    retainItem mapping width height cursor key render (some (item,.moved t o)) =
      .ok (retainedRecord mapping width height cursor key {item.compiled with transform:=t,opacity:=o},true,true) := rfl

theorem retainedRecord_pieces {κ : Type} (mapping : Mapping) (width height cursor : Nat) (key : κ)
    (item : RetainedItem κ) (t : Transform) (o : Float) :
    (retainedRecord mapping width height cursor key {item.compiled with transform:=t,opacity:=o}).compiled.dashParts =
      item.compiled.dashParts ∧
    (retainedRecord mapping width height cursor key {item.compiled with transform:=t,opacity:=o}).compiled.geometry =
      item.compiled.geometry := ⟨rfl,rfl⟩

/-- `retainedRecord` with no tile listing yet (`default`): `compileRetained` lists the items
that need a listing after its loop (`listRetained`, in parallel chunks); `retainedBare_listed`
says that such an item with its listing written is `retainedRecord`. -/
def retainedBare {κ : Type} (mapping : Mapping) (cursor : Nat) (key : κ)
    (compiled : BackendPrimitive) : RetainedItem κ :=
  ⟨key,compiled,Primitive.writeRows (ByteArray.emptyWithCapacity (compiled.storageRows*16)) compiled,
    cursor,compiled.storageRows,compiled.paintWords.length,compiled.paintBox mapping,default⟩

/-- `retainItem` with the listing of a changed item left for `listRetained`: the item (a kept
one whole, a changed one bare), whether its pixels can change, and whether it kept its geometry. -/
def retainItemBare {κ : Type} (mapping : Mapping) (cursor : Nat) (key : κ)
    (render : Unit → Except String Primitive) (kept : Option (RetainedItem κ × Reuse)) :
    Except String (RetainedItem κ × Bool × Bool) :=
  match kept with
  | some (item,.same) => pure ({item with key},false,false)
  | some (item,.moved transform opacity) =>
    pure (retainedBare mapping cursor key {item.compiled with transform,opacity},true,true)
  | _ => do
    let p ← render ()
    let compiled ← compilePrimitive mapping cursor p
    pure (retainedBare mapping cursor key compiled,true,false)

/-- An item with its own listing kept (`keep`), or made from its compiled primitive: what
`listRetained` is to leave at each index. -/
def RetainedItem.listed {κ : Type} (mapping : Mapping) (across down : Nat) (item : RetainedItem κ) (keep : Bool) : RetainedItem κ :=
  if keep then item else {item with listing := item.compiled.tileListing mapping across down}

/-- Says: a bare item (`retainedBare`) with its listing made is the item `retainItem` makes at
once (`retainedRecord`), so the cost theorems `retainItem_moved` and `retainedRecord_pieces`
speak of the listed items too. -/
theorem retainedBare_listed {κ : Type} (mapping : Mapping) (width height cursor : Nat) (key : κ) (compiled : BackendPrimitive) :
    (retainedBare mapping cursor key compiled).listed mapping ((width+tileSize-1)/tileSize) ((height+tileSize-1)/tileSize) false =
      retainedRecord mapping width height cursor key compiled := rfl

/-- Says: `retainItemBare` followed by the listing of what changed is `retainItem`, for every
reuse: the same item, the same changed and moved marks, the same refusal. A kept item
(`Reuse.same`) is not listed again. Does not say: that `listRetained` leaves `listed` at each
index (its listings are `listingsOf`, which `listingsOf_eq` says is the sequential map; the
writing back in place is tested by `partial_frame_test.ts`, not proved). -/
theorem retainItemBare_listed {κ : Type} (mapping : Mapping) (width height cursor : Nat) (key : κ)
    (render : Unit → Except String Primitive) (kept : Option (RetainedItem κ × Reuse)) :
    (retainItemBare mapping cursor key render kept).map (fun r =>
      (r.1.listed mapping ((width+tileSize-1)/tileSize) ((height+tileSize-1)/tileSize) (!r.2.1),r.2.1,r.2.2)) =
    retainItem mapping width height cursor key render kept := by
  unfold retainItemBare retainItem
  split
  · rfl
  · rfl
  · cases render () with
    | error e => rfl
    | ok p =>
      show Except.map _ (compilePrimitive mapping cursor p >>= fun compiled =>
          pure (retainedBare mapping cursor key compiled,true,false)) =
        (compilePrimitive mapping cursor p >>= fun compiled =>
          pure (retainedRecord mapping width height cursor key compiled,true,false))
      cases compilePrimitive mapping cursor p with
      | error e => rfl
      | ok compiled => rfl

/-- The items of a retained compile with the listing of each item that did not keep its own
(`kept` false) made again. Only those items' primitives go to the tasks (`listingsOf`, in
parallel chunks when there are at least `listingParLeast`): a task marks what it is given as
shared between threads, so the kept items are not given to it. The listings are then written
back in place, in order. `listingsOf_eq` says the listings are the sequential map. -/
def listRetained {κ : Type} (mapping : Mapping) (across down : Nat) (items : Array (RetainedItem κ)) (kept : Array Bool) :
    Array (RetainedItem κ) := Id.run do
  let mut fresh : Array Nat := #[]
  for i in [0:items.size] do
    if !(kept.getD i true) then fresh := fresh.push i
  -- Every index in `fresh` is below `items.size`, so no primitive is dropped here.
  let listings := listingsOf mapping across down (fresh.filterMap fun i => items[i]?.map (·.compiled))
  let mut out := items
  for k in [0:fresh.size] do
    out := out.modify (fresh.getD k 0) fun item => {item with listing := listings.getD k default}
  return out


/-- Compile the primitives of `leaves` (a key, and how to make the primitive when it has to be
compiled), reusing the items of `prev` by `reuse` of their key and the key at their index. The
second result is the indices whose pixels can change, or `none` when `prev` does not serve
(first frame, a size change, a different number of primitives). The third is how many of those
kept their geometry (`Reuse.moved`). -/
def compileRetained {κ : Type} (reuse : κ → κ → Reuse) (prev : Option (Retained κ))
    (width height : Nat) (mapping : Mapping) (leaves : Array (κ × (Unit → Except String Primitive))) :
    Except String (Retained κ × Option (Array Nat) × Nat) := do
  let usable := prev.filter fun (r : Retained κ) => r.width == width && r.height == height &&
    sameMapping r.mapping mapping && r.items.size == leaves.size
  let mut items : Array (RetainedItem κ) := Array.emptyWithCapacity leaves.size
  let mut changed : Option (Array Nat) := usable.map fun _ => #[]
  let mut rows := 2
  let mut cursor := 0
  let mut moved := 0
  -- Whether each item kept its listing (`Reuse.same`); the others are listed after the loop,
  -- in parallel chunks (`listRetained`).
  let mut kept : Array Bool := Array.emptyWithCapacity leaves.size
  for (key,render) in leaves, i in [0:leaves.size] do
    let reused : Option (RetainedItem κ × Reuse) := match usable with
      | some r => match r.items[i]? with
        | some item => if item.cursor == cursor then some (item,reuse item.key key) else none
        | none => none
      | none => none
    let (item,isChanged,isMoved) ← retainItemBare mapping cursor key render reused
    if isChanged then changed := changed.map (fun (c : Array Nat) => c.push i)
    if isMoved then moved := moved+1
    kept := kept.push (!isChanged)
    rows := rows+item.rows
    if rows*4 > maxDataFloats then throw s!"storage data exceeds {maxDataFloats} floats"
    cursor := cursor+item.paintWords
    items := items.push item
  let listed := listRetained mapping ((width+tileSize-1)/tileSize) ((height+tileSize-1)/tileSize) items kept
  return (⟨width,height,mapping,listed⟩,changed,moved)

/-- The storage bytes of a retained compile: the same as `Scene.float32Bytes` of its scene:
the two mapping rows, then the records. -/
def Retained.dataBytes {κ : Type} (r : Retained κ) : ByteArray :=
  let m := r.mapping
  let header := push4 (push4 (ByteArray.emptyWithCapacity ((r.items.foldl (fun n i => n+i.rows) 2)*16))
    m.sx m.sy m.tx m.ty) m.minX m.minY m.viewportWidth m.viewportHeight
  r.items.foldl (fun acc item => acc.append item.bytes) header

/-- The tile words of a retained compile. -/
def Retained.tileWords {κ : Type} (r : Retained κ) : Array Nat :=
  -- Each item's rows are its compiled primitive's (`retainedRecord`: `storageRows`, which is
  -- `rowCount`): no dash piece list is counted again.
  tilesOfListingsRows r.width r.height (paintTailOf (r.items.toList.map (·.compiled))) (r.items.map (·.rows)) (r.items.map (·.listing))

/-- The JSON of a layer answer with `sections` data (checks and inspector tree off), as
`Scene.artifactWith` gives it, and its sections. -/
def Retained.json {κ : Type} (r : Retained κ) (first : Nat) (tiles : Array Nat) :
    Except String (String × Array ByteArray) := do
  let nesting := r.items.foldl (fun n item => max n item.compiled.opacityScopes.length) 0
  let grouped := nesting > 0
  if nesting > gpuOpacityDepth then
    throw s!"GPU opacity nesting exceeds {gpuOpacityDepth}"
  let tiles := if grouped then
    insertOpacityWords tiles (opacityWords (r.items.toList.map (·.compiled))
      (r.items.foldl (fun n item => n + item.rows) 2))
    else tiles
  let kinds := r.items.foldl (fun k item => k ||| item.compiled.shaderKinds) 0
  let shader := if grouped then groupedShaderKindsJSON nesting kinds else sceneShaderKindsJSON kinds
  return ("{\"abi\":\"lean-svg-v1\",\"profile\":\"painted-primitives-experiment\",\"binding\":\"read-only-storage\",\"width\":" ++ toString r.width ++
    ",\"height\":" ++ toString r.height ++ ",\"primitiveCount\":" ++ toString r.items.size ++
    ",\"tree\":null,\"dataSection\":" ++ toString first ++ ",\"tilesSection\":" ++ toString (first+1) ++
    ",\"wgsl\":" ++ shader ++ ",\"shaderKinds\":" ++ toString kinds ++
    ",\"shaderForm\":" ++ toString (if grouped then gpuDepthFor nesting else 0) ++ ",\"checks\":[]}",
   #[r.dataBytes,wordBytes tiles])

/-- A damage rectangle: pixels `x .. x+w`, `y .. y+h`. -/
abbrev DamageRect := Nat × Nat × Nat × Nat

/-- The tiles whose pixels the primitives `changed` can touch, before (`prev`) and after
(`items`), as merged rectangles; `none` when a box is not known or the damage is more than
half the tiles (then one full draw is no slower). Rows of a tile are merged across, then
equal runs are merged down. -/
def damageRects {κ : Type} (prev items : Array (RetainedItem κ)) (changed : Array Nat)
    (width height : Nat) : Option (Array DamageRect) := Id.run do
  let across := (width+tileSize-1)/tileSize
  let down := (height+tileSize-1)/tileSize
  let mut marks : Array Bool := Array.replicate (across*down) false
  let mut marked := 0
  for i in changed do
    for box in [(prev[i]?).bind (·.box),(items[i]?).bind (·.box)] do
      let some (x0,y0,x1,y1) := box | return none
      for y in [tileIndex y0 down:tileIndex y1 down+1] do
        for x in [tileIndex x0 across:tileIndex x1 across+1] do
          let at_ := y*across+x
          if !marks[at_]! then
            marks := marks.set! at_ true
            marked := marked+1
  if marked*2 > across*down then return none
  let mut rects : Array DamageRect := #[]
  -- Runs of each row, a run joined to a rectangle above with the same columns.
  for y in [0:down] do
    let mut start : Option Nat := none
    for x in [0:across+1] do
      if x < across && marks[y*across+x]! then
        if start.isNone then start := some x
      else if let some sx := start then
        start := none
        let (x0,w) := (sx*tileSize,min (x*tileSize) width-sx*tileSize)
        let y0 := y*tileSize
        let h := min ((y+1)*tileSize) height-y0
        rects := match rects.back? with
          | some (rx,ry,rw,rh) =>
            if rx == x0 && rw == w && ry+rh == y0 then rects.pop.push (rx,ry,rw,rh+h)
            else rects.push (x0,y0,w,h)
          | none => rects.push (x0,y0,w,h)
  return some rects

/-- The rectangles as JSON numbers. -/
def damageJSON (rects : Array DamageRect) : String :=
  jsonArray (rects.toList.map fun (x,y,w,h) => jsonArray [toString x,toString y,toString w,toString h])

private def Scene.json (s : Scene) (live binary : Bool := false) (checks : Bool := true)
    (tree : Bool := true) : Except String String := do
  Prod.fst <$> s.jsonWith live (if binary then .base64 else .decimal) checks tree
/-- The answer of `Scene.artifact` with the storage floats and tile words in the form
`form`, and the sections that it names. -/
def Scene.artifactWith (s : Scene) (live : Bool) (form : DataForm) (checks tree : Bool) :
    Except String (String × Array ByteArray) := do
  s.jsonWith live form (checks && !s.hasOpacityScopes) tree
/-- Serialize an existing checked SVG scene through the same packed-data/WGSL
    producer as the string ABI; no XML serialization or reparsing is required. -/
def Scene.artifact (s : Scene) (live binary : Bool := false) (checks : Bool := true)
    (tree : Bool := true) : Except String String :=
  s.json live binary checks tree

/-- Each part of the artifact as separate work, so that a tool can time it. A part
returns a size, so that the work is done. -/
def Scene.artifactParts (s : Scene) : List (String × (Unit → Nat)) :=
  let data := s.data
  [("compiled",fun _ => s.compiled.length),
   ("data",fun _ => s.data.size),
   ("checks",fun _ => (s.checks data).length),
   ("tree",fun _ => (DisplayNode.listJSON s.tree).utf8ByteSize),
   ("dataText",fun _ => (jsonArray (floatJSONList data.toList)).utf8ByteSize),
   ("tiles",fun _ => s.tiles.size),
   ("tilesText",fun _ => (jsonArray (s.tiles.toList.map toString)).utf8ByteSize),
   ("wgsl",fun _ => sceneShaderJSON.utf8ByteSize)]

/-- Four-quarter-point CPU reference color for an existing scene. SVG 2 §3
    rendering order and the lab's explicit sample grid match the string ABI. -/
def Scene.samplePixel (s : Scene) (x y : Nat) : Color := s.sample x y

/-- Batch the same CPU reference samples while constructing the packed scene
    array once. Coordinates and operation order within each sample are unchanged. -/
def Scene.samplePixels (s : Scene) (coordinates : List (Nat × Nat)) : List Color :=
  let data := s.data
  s.samplesWithData data coordinates

theorem Scene.samplePixels_eq_samplePixel (s : Scene) (coordinates : List (Nat × Nat)) :
    s.samplePixels coordinates = coordinates.map (fun (x,y) => s.samplePixel x y) := rfl

@[export svg_compile]
def compile (xml : String) (width height : UInt32) : String :=
  match parse xml width.toNat height.toNat >>= Scene.artifact with
  | .ok artifact => artifact | .error message => "{\"error\":" ++ quote message ++ "}"
/-- URL context is supplied by the host; reference resolution stays in Lean. -/
@[export svg_compile_url]
def compileWithURL (xml : String) (width height : UInt32) (documentURL : String) : String :=
  match parse xml width.toNat height.toNat (some documentURL) >>= Scene.artifact with
  | .ok artifact => artifact | .error message => "{\"error\":" ++ quote message ++ "}"
@[export svg_sample]
def sample (xml : String) (width height x y : UInt32) : String :=
  match parse xml width.toNat height.toNat with
  | .error message => "{\"error\":" ++ quote message ++ "}"
  | .ok s =>
    if s.hasOpacityScopes then "{\"error\":" ++ quote "SVG group opacity requires the CPU compositor" ++ "}"
    else "{\"rgb\":" ++ (s.samplePixel x.toNat y.toNat).json ++ "}"
@[export svg_hit]
def hit (xml : String) (width height : UInt32) (x y : Float) : String :=
  match parse xml width.toNat height.toNat with
  | .error message => "{\"error\":" ++ quote message ++ "}"
  | .ok s =>
    match s.hitTestAt x y with
    | none => "{\"paintIndex\":null}"
    | some index => "{\"paintIndex\":" ++ toString index.val ++ "}"
end NativeSVG
