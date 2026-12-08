import L4Factoidal.JSON.Value
import L4Factoidal.Rendering.FontPolicy

/-! # System fonts (https://github.com/danbri/factoidal/issues/1233)

Owner, 2026-12-07, verbatim: "Could we also find a way to use system fonts and not just those
we bundle?"

A host lists the font faces that the device has installed (the inventory, `systemFaces` in the
`bundledFonts` request: family, style, weight, and an opaque id) and gives the bytes of a face
when the engine names it. The host decides nothing. This module decides, from the inventory and
the text of the page:

* whether system fonts are used at all (`FontPolicy.Policy.systemFonts`: on in `standard`, off
  in `safe`; a request can turn them off with `systemFonts: false`);
* which installed family is the sans-serif first font, the serif face and the monospace face
  (`genericCandidates`, by platform);
* which installed family draws each script that the page's text has (`scriptRules`, by
  platform), and which bundled fallback families that choice replaces;
* which face of a family (not italic, the weight nearest to regular).

Resolution order, for the text of an element:

1. page fonts (`@font-face`, CSS Fonts 4 section 4), as before (`WebDocument.familyFonts`);
2. system faces: the generic face that the family list resolves to, then the held fallback
   list in which a system face for a script comes before the bundled faces;
3. the pinned OFL set (`WebBundledFonts`): the generic faces that no system face gives, the
   scripts that no installed family covers, and all emoji.

Coordinator's reading, not the owner's words: on Linux the generic faces stay the pinned set
(the candidate lists are empty), so that a Linux build draws Latin text as before and as CI
measures it; system faces on Linux are for scripts. On macOS and iOS the generic faces come
from the system (Helvetica Neue, Times, Menlo).

A system face goes through the same reader, table settings and limits as any other font
(`FontPolicy.decide`); `FontPolicy.systemFormat` refuses the formats that the reader can not
use (sbix-only, variable CFF2). Its source gives it no trust.

Open items, refused or approximated today, with expected failures in `WebSystemFontsTests`:
https://github.com/danbri/factoidal-core/issues/1482 (sbix glyphs, variable font instances other
than the default, a page that names an installed family, coverage from the host). -/
namespace WebSystemFonts
open L4Factoidal

/-- The platform whose family names the tables use. The host names it (`platform`). -/
inductive Platform where
  | apple | linux | other
  deriving Repr, BEq, DecidableEq

def Platform.ofName : String → Platform
  | "macos" | "ios" | "apple" => .apple
  | "linux" => .linux
  | _ => .other

/-- One installed face, as the host lists it. `form` is `file` (the host gives the file's
bytes; `face` is the index in a collection) or `tables` (the host gives the face's tables, as
CoreText does, and `sfntOfTables` makes the sfnt). `weight` is on the host's scale
(`weightScale`: `fontconfig`, where 80 is regular, or `coretext`, 1000 times the CoreText weight
trait, where 0 is regular). -/
structure Face where
  id : String
  family : String
  style : String := ""
  weight : Int := 0
  form : String := "file"
  face : Nat := 0
  deriving Repr, BEq

structure Inventory where
  platform : Platform
  /-- The weight of a regular face on the host's scale. -/
  regular : Int
  faces : Array Face
  deriving Repr

private def int? : JSON.Json → Option Int
  | .number n => if n.startsWith "-" then (n.drop 1).toString.toNat?.map (- ·) else n.toNat?.map (·)
  | _ => none

private def faceOf (j : JSON.Json) : Option Face := do
  let id ← j.getString? "id"
  let family ← j.getString? "family"
  if id.isEmpty || family.isEmpty then none
  let form := (j.getString? "form").getD "file"
  if form != "file" && form != "tables" then none
  return { id, family, form, style := (j.getString? "style").getD "",
           weight := ((j.field? "weight").bind int?).getD 0,
           face := (((j.field? "face").bind int?).getD 0).toNat }

/-- Most faces read from one inventory. -/
def maxFaces : Nat := 8192

/-- The inventory of a `bundledFonts` request: `none` when the policy refuses system fonts,
the request says `systemFonts: false`, or the host gave none. -/
def inventory? (policy : Rendering.FontPolicy.Policy) (request : JSON.Json) : Option Inventory := do
  if !policy.systemFonts then none
  if request.getBool? "systemFonts" == some false then none
  let items ← request.getArray? "systemFaces"
  let platform := Platform.ofName ((request.getString? "platform").getD "")
  let regular : Int := if request.getString? "weightScale" == some "fontconfig" then 80 else 0
  return { platform, regular, faces := ((items.take maxFaces).filterMap faceOf).toArray }

/-! ## Tables -/

/-- Installed families for the generic faces, in order of preference (`mode` of
`web_session_font_call_bin`: 0 the first font, 3 serif, 4 monospace). Empty on Linux: see the
module header. -/
def genericCandidates : Platform → Nat → List String
  | .apple, 0 => ["Helvetica Neue", "Helvetica", "Arial"]
  | .apple, 3 => ["Times New Roman", "Times"]
  | .apple, 4 => ["Menlo", "Courier New", "Courier"]
  | _, _ => []

/-- A script: the scalar ranges that select it, the installed families that draw it on each
platform in order of preference, and the bundled fallback families that a chosen system family
replaces. Emoji have no rule: they always come from the bundled Noto Color Emoji set. -/
structure ScriptRule where
  name : String
  ranges : List (Nat × Nat)
  apple : List String
  linux : List String
  replaces : List String

def scriptRules : List ScriptRule := [
  { name := "Japanese kana", ranges := [(0x3040, 0x30ff), (0x31f0, 0x31ff), (0xff65, 0xff9f)],
    apple := ["Hiragino Sans", "Hiragino Kaku Gothic ProN"],
    linux := ["Noto Sans CJK JP", "Noto Sans JP", "Source Han Sans JP", "IPAexGothic", "IPAGothic",
      "TakaoGothic", "VL Gothic", "WenQuanYi Zen Hei"],
    replaces := ["Noto Sans JP Kana", "Noto Sans JP Han", "Noto Sans JP Han More"] },
  { name := "Han", ranges := [(0x3000, 0x303f), (0x3400, 0x4dbf), (0x4e00, 0x9fff), (0xf900, 0xfaff)],
    apple := ["Hiragino Sans", "PingFang SC", "Hiragino Kaku Gothic ProN"],
    linux := ["Noto Sans CJK JP", "Noto Sans CJK SC", "Source Han Sans JP", "WenQuanYi Zen Hei"],
    replaces := ["Noto Sans JP Han", "Noto Sans JP Han More", "Noto Sans SC Han", "Noto Sans SC Han More"] },
  { name := "Hangul", ranges := [(0x1100, 0x11ff), (0x3130, 0x318f), (0xac00, 0xd7af)],
    apple := ["Apple SD Gothic Neo"],
    linux := ["Noto Sans CJK KR", "NanumGothic", "UnDotum", "WenQuanYi Zen Hei"],
    replaces := ["Noto Sans KR Hangul", "Noto Sans KR Hangul More"] },
  { name := "Arabic", ranges := [(0x600, 0x6ff), (0x750, 0x77f), (0xfb50, 0xfdff), (0xfe70, 0xfeff)],
    apple := ["Geeza Pro"], linux := ["Noto Sans Arabic", "Noto Naskh Arabic"],
    replaces := ["Noto Sans Arabic"] },
  { name := "Hebrew", ranges := [(0x590, 0x5ff), (0xfb1d, 0xfb4f)],
    apple := ["Arial Hebrew"], linux := ["Noto Sans Hebrew"], replaces := ["Noto Sans Hebrew"] },
  { name := "Thai", ranges := [(0xe00, 0xe7f)],
    apple := ["Thonburi"], linux := ["Noto Sans Thai", "Loma", "Garuda"], replaces := ["Noto Sans Thai"] },
  { name := "Devanagari", ranges := [(0x900, 0x97f)],
    apple := ["Kohinoor Devanagari", "Devanagari Sangam MN"],
    linux := ["Noto Sans Devanagari", "Lohit Devanagari"], replaces := ["Noto Sans Devanagari"] },
  { name := "Bengali", ranges := [(0x980, 0x9ff)],
    apple := ["Kohinoor Bangla", "Bangla Sangam MN"],
    linux := ["Noto Sans Bengali", "Lohit Bengali"], replaces := ["Noto Sans Bengali"] },
  { name := "Tamil", ranges := [(0xb80, 0xbff)],
    apple := ["Tamil Sangam MN"], linux := ["Noto Sans Tamil", "Lohit Tamil"],
    replaces := ["Noto Sans Tamil"] }
]

def ScriptRule.candidates (r : ScriptRule) : Platform → List String
  | .apple => r.apple
  | .linux => r.linux
  | .other => []

/-! ## Choice -/

/-- One face the engine asks the host for. `name` is the token the host passes back as the
`sha256` argument of `web_session_font_call_bin` (`nameOf`). -/
structure Choice where
  id : String
  family : String
  name : String
  mode : Nat
  /-- Why: `sans-serif`, `serif`, `monospace` or a script name. -/
  reason : String
  deriving Repr, BEq

def nameOf (f : Face) : String := s!"system:{f.form}:{f.face}:{f.id}"

/-- The form, face index and id of a token from `nameOf`. -/
def parseName (name : String) : Option (String × Nat × String) :=
  match name.splitOn ":" with
  | "system" :: form :: face :: rest =>
    if (form == "file" || form == "tables") && !rest.isEmpty then
      face.toNat?.map fun k => (form, k, ":".intercalate rest)
    else none
  | _ => none

def isSystemName (name : String) : Bool := (parseName name).isSome

private def lower (s : String) : String := s.toLower

private def slanted (f : Face) : Bool :=
  let s := lower f.style
  s.contains "italic" || s.contains "oblique"

/-- The face of `family`: not italic first, then the weight nearest to regular, then the
inventory order. -/
def faceFor (inv : Inventory) (family : String) : Option Face :=
  let key := lower family
  let cost := fun (f : Face) => (if slanted f then 100000 else 0) + (f.weight - inv.regular).natAbs
  inv.faces.foldl (fun best f =>
    if lower f.family != key then best else
    match best with
    | some b => if cost f < cost b then some f else best
    | none => some f) none

/-- The first family of `names` that the inventory has, with its face. -/
def firstInstalled (inv : Inventory) (names : List String) : Option Face :=
  names.findSome? (faceFor inv)

private def inRanges (ranges : List (Nat × Nat)) (c : Nat) : Bool :=
  ranges.any fun (a, b) => a ≤ c && c ≤ b

/-- The scripts of `scriptRules` that the text has, in rule order. -/
def scriptsOf (runs : Array String) : List ScriptRule :=
  let found := runs.foldl (fun (acc : Array Bool) run =>
    run.foldl (fun acc ch =>
      let c := ch.toNat
      if c ≤ 0x7f then acc else
      (List.range scriptRules.length).foldl (fun acc i =>
        match scriptRules[i]? with
        | some r => if inRanges r.ranges c then acc.set! i true else acc
        | none => acc) acc) acc)
    (Array.replicate scriptRules.length false)
  (List.range scriptRules.length).filterMap fun i =>
    if found[i]?.getD false then scriptRules[i]? else none

/-- What the system set gives for one `bundledFonts` question. -/
structure Plan where
  choices : Array Choice := #[]
  /-- Bundled fallback families that a system face replaces: `WebBundledFonts.requests` takes
  them as held. -/
  replaced : List String := []
  /-- The generic faces that a system face gives (the bundled one is then not asked for). -/
  sans : Bool := false
  serif : Bool := false
  mono : Bool := false
  deriving Repr

/-- The system plan. `wantSans`, `wantSerif`, `wantMono`: the generic faces the layout needs
and the engine does not hold; `held`: the families of the held fallback list. -/
def plan (inv : Inventory) (runs : Array String) (held : List String)
    (wantSans wantSerif wantMono : Bool) : Plan := Id.run do
  let mut p : Plan := {}
  for (want, mode, label) in [(wantSans, 0, "sans-serif"), (wantSerif, 3, "serif"), (wantMono, 4, "monospace")] do
    if !want then continue
    if let some f := firstInstalled inv (genericCandidates inv.platform mode) then
      let c : Choice := ⟨f.id, f.family, nameOf f, mode, label⟩
      p := { p with choices := p.choices.push c, sans := p.sans || mode == 0,
                    serif := p.serif || mode == 3, mono := p.mono || mode == 4 }
  for rule in scriptsOf runs do
    let some f := firstInstalled inv (rule.candidates inv.platform) | continue
    p := { p with replaced := p.replaced ++ rule.replaces }
    if held.contains f.family || p.choices.any (fun c => c.id == f.id && c.mode == 1) then continue
    let c : Choice := ⟨f.id, f.family, nameOf f, 1, rule.name⟩
    p := { p with choices := p.choices.push c }
  return p

/-- The answer item; `after` is the load position (`WebDocument.bundledFontAnswer`). -/
def Choice.json (c : Choice) (after : Nat := 0) : JSON.Json :=
  .object [("id", .string c.id), ("family", .string c.family), ("name", .string c.name),
    ("mode", .number (toString c.mode)), ("reason", .string c.reason),
    ("after", .number (toString after))]

/-! ## Bytes -/

private def u16 (b : ByteArray) (i : Nat) : Nat := (b.get! i).toNat * 256 + (b.get! (i + 1)).toNat
private def u32 (b : ByteArray) (i : Nat) : Nat := u16 b i * 65536 + u16 b (i + 2)
private def tagAt (b : ByteArray) (i : Nat) : String :=
  String.ofList ((List.range 4).map fun k => Char.ofNat (b.get! (i + k)).toNat)
private def push16 (b : ByteArray) (v : Nat) : ByteArray := (b.push (v / 256 % 256).toUInt8).push (v % 256).toUInt8
private def push32 (b : ByteArray) (v : Nat) : ByteArray := push16 (push16 b (v / 65536 % 65536)) (v % 65536)
private def pushTag (b : ByteArray) (t : String) : ByteArray :=
  t.toList.foldl (fun b c => b.push c.toNat.toUInt8) b

/-- The sum of the big-endian 32-bit words of a table, padded with zeros (OpenType section 5,
"Calculating checksums"). -/
def tableChecksum (data : ByteArray) : Nat := Id.run do
  -- `UInt32` addition is the sum modulo 2^32: no `Nat` literal of 2^32 (read from text at
  -- each call, skills/lean4-performance)
  let mut sum : UInt32 := 0
  for k in [0:(data.size + 3) / 4] do
    let i := 4 * k
    let byte := fun j => if i + j < data.size then (data.get! (i + j)).toUInt32 else 0
    sum := sum + ((byte 0 <<< 24) ||| (byte 1 <<< 16) ||| (byte 2 <<< 8) ||| byte 3)
  return sum.toNat

/-- An sfnt from a list of tables: the host's `tables` form, a sequence of records `tag` (4
bytes), `length` (32-bit big-endian) and the table's bytes, as CoreText gives them
(`CTFontCopyTable`). The table directory, the offsets and the checksums are made here; tags
must be distinct and printable, and the limits of `FontPolicy.readDirectory` hold. -/
def sfntOfTables (input : ByteArray) (limits : Rendering.FontPolicy.Limits := {}) :
    Except String ByteArray := do
  if input.size > limits.fontBytes then throw "font.tables.too-large"
  let mut tables : Array (String × ByteArray) := #[]
  let mut i := 0
  for _ in [0:limits.tables + 1] do
    if i == input.size then break
    if i + 8 > input.size then throw "font.tables.malformed: record header out of bounds"
    let tag := tagAt input i
    unless tag.all (fun c => c.toNat ≥ 0x20 && c.toNat ≤ 0x7e) do throw "font.tables.malformed: tag"
    let len := u32 input (i + 4)
    if i + 8 + len > input.size then throw s!"font.tables.malformed: table {tag.quote} out of bounds"
    if tables.any (·.1 == tag) then throw s!"font.tables.malformed: table {tag.quote} appears twice"
    tables := tables.push (tag, input.extract (i + 8) (i + 8 + len))
    i := i + 8 + len
  if i != input.size then throw s!"font.tables.malformed: more than {limits.tables} tables"
  if tables.isEmpty then throw "font.tables.malformed: no table"
  let sorted := tables.qsort (fun a b => a.1 < b.1)
  let n := sorted.size
  let cff := sorted.any fun t => t.1 == "CFF " || t.1 == "CFF2"
  let mut power := 1
  let mut log := 0
  for _ in [0:16] do
    if power * 2 ≤ n then
      power := power * 2
      log := log + 1
  let mut out := ByteArray.emptyWithCapacity (12 + 16 * n + input.size + 4 * n)
  out := if cff then pushTag out "OTTO" else push32 out 0x00010000
  out := push16 (push16 (push16 (push16 out n) (16 * power)) log) (16 * n - 16 * power)
  let mut offset := 12 + 16 * n
  for entry in sorted do
    let tag := entry.1
    let data := entry.2
    out := push32 (push32 (push32 (pushTag out tag) (tableChecksum data)) offset) data.size
    offset := offset + (data.size + 3) / 4 * 4
  for entry in sorted do
    out := out ++ entry.2
    for _ in [0:(4 - entry.2.size % 4) % 4] do out := out.push 0
  return out

/-- The bytes and the face index that the reader takes for a font loaded under the system
token `name`: a `tables` face is made into an sfnt (face 0); a `file` face is read at its
index. `none` for a name that is not a system token. -/
def bytesFor (bytes : ByteArray) (name : String) : Option (Except String (ByteArray × Nat)) :=
  (parseName name).map fun (form, face, _) =>
    if form == "tables" then (sfntOfTables bytes).map (·, 0) else .ok (bytes, face)

/-! ## Checks -/

private def inv (p : Platform) (faces : List Face) (regular : Int := 0) : Inventory :=
  { platform := p, regular, faces := faces.toArray }

private def appleFaces : List Face := [
  { id := "HelveticaNeue", family := "Helvetica Neue", style := "Regular" },
  { id := "HelveticaNeue-Italic", family := "Helvetica Neue", style := "Italic" },
  { id := "Times-Roman", family := "Times", style := "Roman" },
  { id := "Menlo-Regular", family := "Menlo", style := "Regular" },
  { id := "HiraginoSans-W6", family := "Hiragino Sans", style := "W6", weight := 400 },
  { id := "HiraginoSans-W3", family := "Hiragino Sans", style := "W3", weight := 0 },
  { id := "AppleColorEmoji", family := "Apple Color Emoji", style := "Regular" }]

#guard (plan (inv .apple appleFaces) #["あ"] [] true true true).choices.map (·.id) ==
  #["HelveticaNeue", "Times-Roman", "Menlo-Regular", "HiraginoSans-W3"]
#guard (plan (inv .apple appleFaces) #["あ"] [] false false false).replaced ==
  ["Noto Sans JP Kana", "Noto Sans JP Han", "Noto Sans JP Han More"]
-- The kana face also draws Han: one load, both scripts replaced.
#guard (plan (inv .apple appleFaces) #["あ中"] [] false false false).choices.size == 1
-- A held family is not asked again; its scripts stay replaced.
#guard (plan (inv .apple appleFaces) #["あ"] ["Hiragino Sans"] false false false).choices.isEmpty
-- Emoji: no rule; the bundled set draws them.
#guard (plan (inv .apple appleFaces) #["😀"] [] false false false).choices.isEmpty
-- Linux: no generic face from the system; a script face from fontconfig's list.
private def wqy : Face := { id := "/usr/share/fonts/wqy.ttc#0", family := "WenQuanYi Zen Hei", weight := 80 }
#guard (plan (inv .linux [wqy] 80) #["日本語"] [] true true true).choices.map (·.reason) == #["Han"]
#guard (plan (inv .linux []) #["日本語"] [] true true true).choices.isEmpty
#guard parseName (nameOf { id := "/a:b.ttc", family := "F", form := "file", face := 2 }) ==
  some ("file", 2, "/a:b.ttc")
#guard parseName "0123abcd" == none
-- the sum wraps at 2^32; a short last word is padded with zero bytes (OpenType, "Calculating Checksums")
#guard tableChecksum (ByteArray.mk #[255, 255, 255, 255, 0, 0, 0, 2]) == 1
#guard tableChecksum (ByteArray.mk #[1, 2, 3]) == 0x01020300
#guard (inventory? .safe (.object [("systemFaces", .array [])])).isNone
#guard (inventory? .standard (.object [("systemFaces", .array []), ("systemFonts", .bool false)])).isNone
#guard ((inventory? .standard (.object [("platform", .string "ios"), ("systemFaces", .array [
    .object [("id", .string "x"), ("family", .string "Menlo"), ("weight", .number "-400")]])])).map
      (fun i => (i.platform, i.faces.map (·.weight)))) == some (.apple, #[-400])

-- Two tables, out of order: the sfnt has them sorted, aligned, and the directory reads.
private def tablesInput : ByteArray :=
  let rec_ := fun (b : ByteArray) (tag : String) (data : List UInt8) =>
    push32 (pushTag b tag) data.length ++ ⟨data.toArray⟩
  rec_ (rec_ ByteArray.empty "head" [1, 2, 3, 4, 5]) "cmap" [9, 9]
#guard match sfntOfTables tablesInput with
  | .ok b => match Rendering.FontPolicy.readDirectory b with
    | .ok dir => dir.map (·.tag) == #["cmap", "head"] && dir.map (·.offset) == #[44, 48] &&
        b.size == 56
    | .error _ => false
  | .error _ => false
#guard (sfntOfTables (push32 (pushTag ByteArray.empty "head") 99)).toOption.isNone
#guard (sfntOfTables (tablesInput ++ (push32 (pushTag ByteArray.empty "head") 0))).toOption.isNone

end WebSystemFonts
