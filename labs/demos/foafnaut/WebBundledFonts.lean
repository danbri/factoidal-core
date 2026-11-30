import WebBundledFontCatalogue
import Std.Data.HashSet

/-! Request the pinned font files a host may supply. This is separate from CSS
`@font-face` URLs and the shaper's final glyph selection. -/
namespace WebBundledFonts

/-- The generic families demanded by layout, in catalogue order. The host
supplies bytes for the returned resources and does not decide which face to use. -/
def standardRequests (sans serif mono : Bool) (held : List String) : Array Resource :=
  standards.filter fun font =>
    (match font.mode with | 0 => sans | 3 => serif | 4 => mono | _ => false) &&
      !held.contains font.family

private def aboveAscii (runs : Array String) : Bool :=
  runs.any fun run => run.any fun (ch : Char) => decide (ch.toNat > 0x7f)

private structure Demand where
  chars : Std.HashSet Nat := {}
  vs16 : Std.HashSet Nat := {}
  regional : Std.HashSet Nat := {}

private def isRegional (value : Nat) : Bool := value >= 0x1f1e6 && value <= 0x1f1ff

/-- Text runs are already decoded by the HTML/XML reader. Reset sequence state
between runs so text in separate runs does not form a flag or a variation pair. -/
private def demand (runs : Array String) : Demand := Id.run do
  let mut found : Demand := {}
  for run in runs do
    let mut previous := none
    let mut pending := none
    for ch in run do
      let value := ch.toNat
      if value > 0x7f then found := {found with chars := found.chars.insert value}
      if value == 0xfe0f then
        if let some base := previous then
          found := {found with vs16 := found.vs16.insert base}
      if isRegional value then
        if let some first := pending then
          found := {found with regional := found.regional.insert first}
          pending := none
        else
          pending := some value
      else
        pending := none
      previous := some value
  return found

private def hex (value : String) : Nat :=
  value.foldl (fun total ch => total * 16 +
    if ch >= 'a' then ch.toNat - 'a'.toNat + 10 else ch.toNat - '0'.toNat) 0

private def range (text : String) : Nat × Nat :=
  match text.splitOn "-" with
  | [a, b] => (hex a, hex b)
  | _ => let code := hex text; (code, code)

/-- The generator supplies sorted, disjoint ranges. The search only reads a
logarithmic number of ranges for each demanded scalar. -/
private def contains (ranges : Array (Nat × Nat)) (value : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, low, high =>
    if low ≥ high then false else
    let mid := (low + high) / 2
    let (a, b) := ranges[mid]!
    if value < a then contains ranges value fuel low mid
    else if value > b then contains ranges value fuel (mid + 1) high
    else true

private def intersects (codes : Std.HashSet Nat) (encoded : String) : Bool :=
  if encoded.isEmpty || codes.isEmpty then false else
  let ranges := ((encoded.splitOn ",").map range).toArray
  codes.toArray.any fun code => contains ranges code ranges.size 0 ranges.size

private def wants (found : Demand) (font : Entry) : Bool :=
  intersects found.vs16 font.vs16 || intersects found.regional font.regional ||
    ((font.blocks.isEmpty || intersects found.chars font.blocks) &&
      intersects found.chars font.adds && font.needs.all (intersects found.chars))

private def select (fonts : List Entry) (found : Demand) (svgText : Bool)
    (held : List String) : List Entry :=
  let outline := svgText && fonts.any fun font => font.colour && wants found font
  fonts.filter fun font =>
    !held.contains font.resource.family && (wants found font || (font.svgText && outline))

/-- Request relevant fallback files. Ordinary ASCII never enters the catalogue.
CJK coverage is decoded only when a demanded character is in its blocks.
The outline emoji face is also needed for SVG text with colour emoji demand,
even if the colour face has already been supplied. -/
def requests (runs : Array String) (svgText : Bool) (held : List String) : Array Resource :=
  if aboveAscii runs then
    ((select catalogue.toList (demand runs) svgText held).map (·.resource)).toArray
  else #[]

theorem requests_ascii (runs : Array String) (svgText : Bool) (held : List String)
    (h : (runs.any fun run => run.any fun (ch : Char) => decide (ch.toNat > 0x7f)) = false) :
    requests runs svgText held = #[] := by
  simp [requests, aboveAscii, h]

theorem requests_empty (svgText : Bool) (held : List String) :
    requests #[] svgText held = #[] := by
  simp [requests, aboveAscii]

/-- Requests retain catalogue precedence and introduce no entries of their own. -/
theorem requests_sublist (runs : Array String) (svgText : Bool) (held : List String) :
    (requests runs svgText held).toList.Sublist (catalogue.toList.map (·.resource)) := by
  unfold requests
  split
  · unfold select
    exact List.filter_sublist.map _
  · exact List.nil_sublist _

private def families (runs : Array String) (svgText : Bool := false) (held : List String := []) :
    Array String := (requests runs svgText held).map (·.family)

#guard families #["<p>ASCII only</p>"] == #[]
#guard (standardRequests true true true ["Liberation Serif"]).map (·.family) ==
  #["Noto Sans", "Liberation Mono"]
#guard families #["سلام שלום"] == #["Noto Sans Hebrew", "Noto Sans Arabic"]
#guard families #["سلام שלום"] false ["Noto Sans Hebrew"] == #["Noto Sans Arabic"]
#guard families #["あ"] == #["Noto Sans JP Kana"]
#guard families #["中"] == #["Noto Sans JP Han"]
#guard (families #["❤️"]).contains "Noto Color Emoji Smileys"
#guard (families #["🇬🇧"]).contains "Noto Color Emoji Flags F-K"
#guard !(families #["🇬", "🇧"]).contains "Noto Color Emoji Flags F-K"
#guard (families #["😀"] true ["Noto Color Emoji Smileys"]).contains "Noto Emoji"

#print axioms requests_ascii
#print axioms requests_empty
#print axioms requests_sublist

end WebBundledFonts
