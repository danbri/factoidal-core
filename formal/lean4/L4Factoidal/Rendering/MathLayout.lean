import L4Factoidal.Rendering.Fragment

/-! MathML Core layout (https://w3c.github.io/mathml-core/, section 3) of the boxes whose
`display` is `block math` or `inline math`: the math formatting context.

`Style.lean` gives MathML elements their user agent styles (MathML Core Appendix A) and the
presentational hints of `mspace`. `Layout.layoutTask` lays out the contents of a MathML box
that is not a token element with `mathLayout` below, and measures them with `mathIntrinsic`:
the children are laid out through the `Children` callbacks (`Rendering/Fragment.lean`), each
at its max-content width, and placed on a common baseline.

What this layer does (issue https://github.com/danbri/factoidal-core/issues/1592, step 1):
the layout of `mrow` and of every element that falls back to it (§3.3.1.2), the spacing of
embellished operators from the operator dictionary (§3.2.4, Appendix B.1), `mspace`
(§3.2.5), and `display: block math` centred in its box. Not yet: `mfrac`, radicals, scripts,
`mpadded`, stretchy operators, the OpenType MATH table, `mtable` (later steps of the issue). -/
namespace L4Factoidal.Rendering.Layout
open DOM CSS

namespace MathML

/-- Token elements (§3.2): their contents are text, laid out by the inline layout. -/
def tokenNames : List String := ["mi", "mn", "mo", "ms", "mtext"]
/-- Grouping elements (§3.3.1): laid out as `mrow`. -/
def groupingNames : List String :=
  ["maction", "math", "merror", "mphantom", "mprescripts", "mrow", "mstyle", "none", "semantics", "a"]
/-- Scripted elements (§3.4). -/
def scriptedNames : List String := ["msub", "msup", "msubsup", "munder", "mover", "munderover", "mmultiscripts"]

def isMath (n : DOM.Node) : Bool := n.type == .element && n.ns == some DOM.mathmlNS

/-- The form of an operator (§3.2.4.2). -/
inductive OpForm where
  | inner | pre | post
  deriving Repr, BEq, Inhabited

/-- MathML Core Appendix B.1, Figure 25: the category of each (character, form) of the operator
dictionary, as ranges of code points. Generated from the specification text of
https://w3c.github.io/mathml-core/ (2026-12-09). -/
def operatorRanges : Array (Char × OpForm × Array (Nat × Nat)) := #[
  ('A', .inner, #[(0x2190,0x2195), (0x219A,0x21AE), (0x21B0,0x21B5), (0x21B9,0x21B9), (0x21BC,0x21D5), (0x21DA,0x21F0), (0x21F3,0x21FF), (0x2794,0x2794), (0x2799,0x2799), (0x279B,0x27A1), (0x27A5,0x27A6), (0x27A8,0x27AF), (0x27B1,0x27B1), (0x27B3,0x27B3), (0x27B5,0x27B5), (0x27B8,0x27B8), (0x27BA,0x27BE), (0x27F0,0x27F1), (0x27F4,0x27FF), (0x2900,0x2920), (0x2934,0x2937), (0x2942,0x2975), (0x297C,0x297F), (0x2B04,0x2B07), (0x2B0C,0x2B11), (0x2B30,0x2B3E), (0x2B40,0x2B4C), (0x2B60,0x2B65), (0x2B6A,0x2B6D), (0x2B70,0x2B73), (0x2B7A,0x2B7D), (0x2B80,0x2B87), (0x2B95,0x2B95), (0x2BA0,0x2BAF), (0x2BB8,0x2BB8)]),
  ('B', .inner, #[(0x002B,0x002B), (0x002D,0x002D), (0x00B1,0x00B1), (0x00F7,0x00F7), (0x0322,0x0322), (0x2044,0x2044), (0x2212,0x2216), (0x2227,0x222A), (0x2236,0x2236), (0x2238,0x2238), (0x228C,0x228E), (0x2293,0x2296), (0x2298,0x2298), (0x229D,0x229F), (0x22BB,0x22BD), (0x22CE,0x22CF), (0x22D2,0x22D3), (0x2795,0x2797), (0x29B8,0x29B8), (0x29BC,0x29BC), (0x29C4,0x29C5), (0x29F5,0x29FB), (0x2A1F,0x2A2E), (0x2A38,0x2A3A), (0x2A3E,0x2A3E), (0x2A40,0x2A4F), (0x2A51,0x2A63), (0x2ADB,0x2ADB), (0x2AF6,0x2AF6), (0x2AFB,0x2AFB), (0x2AFD,0x2AFD)]),
  ('C', .inner, #[(0x0025,0x0025), (0x002A,0x002A), (0x002E,0x002E), (0x003F,0x0040), (0x005E,0x005E), (0x00B7,0x00B7), (0x00D7,0x00D7), (0x0323,0x0323), (0x032E,0x032E), (0x2022,0x2022), (0x2043,0x2043), (0x2217,0x2219), (0x2240,0x2240), (0x2297,0x2297), (0x2299,0x229B), (0x22A0,0x22A1), (0x22BA,0x22BA), (0x22C4,0x22C7), (0x22C9,0x22CC), (0x2305,0x2306), (0x27CB,0x27CB), (0x27CD,0x27CD), (0x29C6,0x29C8), (0x29D4,0x29D7), (0x29E2,0x29E2), (0x2A1D,0x2A1E), (0x2A2F,0x2A37), (0x2A3B,0x2A3D), (0x2A3F,0x2A3F), (0x2A50,0x2A50), (0x2A64,0x2A65), (0x2ADC,0x2ADD), (0x2AFE,0x2AFE)]),
  ('D', .pre, #[(0x0021,0x0021), (0x002B,0x002B), (0x002D,0x002D), (0x00AC,0x00AC), (0x00B1,0x00B1), (0x0331,0x0331), (0x2018,0x2018), (0x201C,0x201C), (0x2200,0x2201), (0x2203,0x2204), (0x2207,0x2207), (0x2212,0x2213), (0x221F,0x2222), (0x2234,0x2235), (0x223C,0x223C), (0x22BE,0x22BF), (0x2310,0x2310), (0x2319,0x2319), (0x2795,0x2796), (0x27C0,0x27C0), (0x299B,0x29AF), (0x2AEC,0x2AED)]),
  ('E', .post, #[(0x0021,0x0022), (0x0025,0x0027), (0x0060,0x0060), (0x00A8,0x00A8), (0x00B0,0x00B0), (0x00B2,0x00B4), (0x00B8,0x00B9), (0x02CA,0x02CB), (0x02D8,0x02DA), (0x02DD,0x02DD), (0x0311,0x0311), (0x0320,0x0320), (0x0325,0x0325), (0x0327,0x0327), (0x0331,0x0331), (0x2019,0x201B), (0x201D,0x201F), (0x2032,0x2037), (0x2057,0x2057), (0x20DB,0x20DC), (0x23CD,0x23CD)]),
  ('F', .pre, #[(0x0028,0x0028), (0x005B,0x005B), (0x007B,0x007B), (0x007C,0x007C), (0x2016,0x2016), (0x2308,0x2308), (0x230A,0x230A), (0x2329,0x2329), (0x2772,0x2772), (0x27E6,0x27E6), (0x27E8,0x27E8), (0x27EA,0x27EA), (0x27EC,0x27EC), (0x27EE,0x27EE), (0x2980,0x2980), (0x2983,0x2983), (0x2985,0x2985), (0x2987,0x2987), (0x2989,0x2989), (0x298B,0x298B), (0x298D,0x298D), (0x298F,0x298F), (0x2991,0x2991), (0x2993,0x2993), (0x2995,0x2995), (0x2997,0x2997), (0x2999,0x2999), (0x29D8,0x29D8), (0x29DA,0x29DA), (0x29FC,0x29FC)]),
  ('G', .post, #[(0x0029,0x0029), (0x005D,0x005D), (0x007C,0x007C), (0x007D,0x007D), (0x2016,0x2016), (0x2309,0x2309), (0x230B,0x230B), (0x232A,0x232A), (0x2773,0x2773), (0x27E7,0x27E7), (0x27E9,0x27E9), (0x27EB,0x27EB), (0x27ED,0x27ED), (0x27EF,0x27EF), (0x2980,0x2980), (0x2984,0x2984), (0x2986,0x2986), (0x2988,0x2988), (0x298A,0x298A), (0x298C,0x298C), (0x298E,0x298E), (0x2990,0x2990), (0x2992,0x2992), (0x2994,0x2994), (0x2996,0x2996), (0x2998,0x2998), (0x2999,0x2999), (0x29D9,0x29D9), (0x29DB,0x29DB), (0x29FD,0x29FD)]),
  ('H', .pre, #[(0x222B,0x2233), (0x2A0B,0x2A1C)]),
  ('I', .post, #[(0x005E,0x005F), (0x007E,0x007E), (0x00AF,0x00AF), (0x02C6,0x02C7), (0x02C9,0x02C9), (0x02CD,0x02CD), (0x02DC,0x02DC), (0x02F7,0x02F7), (0x0302,0x0302), (0x203E,0x203E), (0x2322,0x2323), (0x23B4,0x23B5), (0x23DC,0x23E1)]),
  ('J', .pre, #[(0x220F,0x2211), (0x22C0,0x22C3), (0x2A00,0x2A0A), (0x2A1D,0x2A1E), (0x2AFC,0x2AFC), (0x2AFF,0x2AFF)]),
  ('K', .inner, #[(0x002F,0x002F), (0x005C,0x005C), (0x005F,0x005F), (0x2061,0x2064), (0x2206,0x2206)]),
  ('L', .pre, #[(0x2145,0x2146), (0x2202,0x2202), (0x221A,0x221C)]),
  ('M', .inner, #[(0x002C,0x002C), (0x003A,0x003A), (0x003B,0x003B)])
]

/-- The dictionary properties of an operator (§3.2.4.2): spaces in em. -/
structure OpProps where
  lspace : Float := 5/18
  rspace : Float := 5/18
  stretchy : Bool := false
  symmetric : Bool := false
  largeop : Bool := false
  movablelimits : Bool := false
  deriving Repr

/-- Figure 26: the values of each category; `'0'` is Default and ForceDefault. -/
def categoryProps : Char → OpProps
  | 'A' => {lspace := 5/18, rspace := 5/18, stretchy := true}
  | 'B' => {lspace := 4/18, rspace := 4/18}
  | 'C' => {lspace := 3/18, rspace := 3/18}
  | 'D' | 'E' | 'K' => {lspace := 0, rspace := 0}
  | 'F' | 'G' => {lspace := 0, rspace := 0, stretchy := true, symmetric := true}
  | 'H' => {lspace := 3/18, rspace := 3/18, symmetric := true, largeop := true}
  | 'I' => {lspace := 0, rspace := 0, stretchy := true}
  | 'J' => {lspace := 3/18, rspace := 3/18, symmetric := true, largeop := true, movablelimits := true}
  | 'L' => {lspace := 3/18, rspace := 0}
  | 'M' => {lspace := 0, rspace := 3/18}
  | _ => {}

/-- Figure 24: the two-character ASCII operators, in the order that gives their keys. -/
def twoCharOperators : Array String :=
  #["!!", "!=", "&&", "**", "*=", "++", "+=", "--", "-=", "->", "//", "/=", ":=", "<=", "<>", "==", ">=", "||"]

/-- The category of an operator `(content, form)` (Appendix B.1): `'0'` for Default, `'1'`
for ForceDefault. -/
def category (content : String) (form : OpForm) : Char := Id.run do
  let cs := content.toList
  let units := cs.foldl (fun n c => n + (if c.toNat ≥ 0x10000 then 2 else 1)) 0
  if units != 1 && units != 2 then return '0'
  let mut c : Nat := 0
  if units == 1 then
    c := cs[0]!.toNat
    if 0x320 ≤ c && c ≤ 0x3FF then return '0'
  else if cs.length == 1 then
    -- one character outside the basic plane (two UTF-16 units)
    let d := cs[0]!.toNat
    return if (d == 0x1EEF0 || d == 0x1EEF1) && form == .post then 'I' else '0'
  else
    let second := cs[1]!.toNat
    if second == 0x338 || second == 0x20D2 then c := cs[0]!.toNat
    else match twoCharOperators.findIdx? (· == content) with
      | some i => c := 0x320 + i
      | none => return '0'
  if form == .inner && (c == 0x7C || c == 0x223C) then return '1'
  for (cat, f, ranges) in operatorRanges do
    if f == form && ranges.any (fun (lo, hi) => lo ≤ c && c ≤ hi) then return cat
  return '0'

#guard category "+" .inner == 'B'
#guard category "(" .pre == 'F'
#guard category ")" .post == 'G'
#guard category "∑" .pre == 'J'
#guard category "|" .inner == '1'
#guard category "&&" .inner == 'B'
#guard category "x" .inner == '0'

/-- The in-flow element children of `id` (`collectItems`: not `display: none`, not
absolutely positioned). -/
def inFlowKids (dom : Dom) (styles : Array Computed) (id : Nat) : Array Nat :=
  (dom.get id).kids.filter fun k =>
    (dom.get k).type == .element && (styles[k]!).display != .none && !(styles[k]!).pos.isAbsolute

/-- The text content of a token element: its text, with white space at both ends removed
(§3.2: the text of token elements is trimmed). -/
def tokenText (dom : Dom) (id : Nat) : String :=
  ((dom.textContent id).getD "").trimAscii.toString

/-- Space-like elements (§3.2.5.1): `mtext`, `mspace`, and a grouping element or `mpadded`
whose in-flow children are all space-like. `fuel` bounds the depth. -/
def spaceLike (dom : Dom) (styles : Array Computed) : Nat → Nat → Bool
  | 0, _ => false
  | fuel+1, id =>
    let n := dom.get id
    if !isMath n then false
    else if n.lname == "mtext" || n.lname == "mspace" then true
    else if groupingNames.contains n.lname || n.lname == "mpadded" then
      (inFlowKids dom styles id).all (spaceLike dom styles fuel)
    else false

/-- The core operator of an embellished operator (§3.2.4.1), or `none` when `id` is not one. -/
def coreOperator (dom : Dom) (styles : Array Computed) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel+1, id =>
    let n := dom.get id
    if !isMath n then none
    else if n.lname == "mo" then some id
    else if scriptedNames.contains n.lname || n.lname == "mfrac" then
      (inFlowKids dom styles id)[0]?.bind (coreOperator dom styles fuel)
    else if groupingNames.contains n.lname || n.lname == "mpadded" then
      let kids := inFlowKids dom styles id
      let ops := kids.filterMap (coreOperator dom styles fuel)
      if ops.size == 1 && kids.all (fun k => (coreOperator dom styles fuel k).isSome || spaceLike dom styles fuel k)
      then ops[0]? else none
    else none

/-- The form of the embellished operator `id`, a child of `parent` (§3.2.4.2), when no
`form` attribute says otherwise. -/
def formIn (dom : Dom) (styles : Array Computed) (parent id : Nat) : OpForm :=
  let p := dom.get parent
  let kids := (inFlowKids dom styles parent).filter fun k => !spaceLike dom styles 32 k
  if groupingNames.contains p.lname || p.lname == "mpadded" || p.lname == "msqrt" then
    if kids.size > 1 && kids[0]? == some id then .pre
    else if kids.size > 1 && kids.back? == some id then .post
    else .inner
  else if scriptedNames.contains p.lname && (inFlowKids dom styles parent)[0]? != some id then .post
  else .inner

/-- `lspace` and `rspace` (px) of the embellished operator `id` in `parent` (§3.2.4.2). -/
def operatorSpacing (dom : Dom) (styles : Array Computed) (parent id core : Nat) : Float × Float :=
  let n := dom.get core
  let fontSize := (styles[core]!).fontSize
  let formAttr := (CSS.attrValue n "form").toLower
  let explicit : Option OpForm :=
    if formAttr == "prefix" then some .pre else if formAttr == "postfix" then some .post
    else if formAttr == "infix" then some .inner else none
  let form := explicit.getD (formIn dom styles parent id)
  let text := tokenText dom core
  let cat0 := category text form
  let cat := if cat0 == '0' && explicit.isNone then
      let a := category text .inner
      if a != '0' then a else
      let b := category text .post
      if b != '0' then b else category text .pre
    else cat0
  let props := categoryProps cat
  let resolve := fun (attr : String) (dflt : Float) =>
    match CSS.mathLength (CSS.attrValue n attr) fontSize with
    | some (CSS.MathLen.px v) => v
    | some (CSS.MathLen.share p) => p*dflt
    | none => dflt
  (resolve "lspace" (props.lspace*fontSize), resolve "rspace" (props.rspace*fontSize))

/-- A MathML box whose contents this module lays out: a MathML element that is not a token
element, with `display` `block math` or `inline math` (here `block` and `inline-block`). -/
def isMathBox (dom : Dom) (styles : Array Computed) (id : Nat) : Bool :=
  let n := dom.get id
  isMath n && !tokenNames.contains n.lname &&
    (let d := (styles[id]!).display
     d == .block || d == .inlineBlock)

/-- A child laid out with its margin box at `(0,0)`: its margin box width, and the distances
from the top of the margin box to its baseline (`ascent`) and from the baseline to the
bottom (`descent`). A box with no baseline sits on its bottom edge. -/
structure Placed where
  result : Result
  width : Float
  ascent : Float
  descent : Float
  deriving Inhabited

/-- The child `item` laid out at its max-content width. -/
def place (kids : Children) (item : Item) (available : Float) (measure : Bool) : Except String Placed := do
  let s := kids.style item
  let (_, hi) ← kids.intrinsic item
  let margins := s.margin.left + s.margin.right
  let r ← kids.layout item 0 0 {available, width := some (max 0 (hi - margins)), measure}
  let ascent := match r.baseline with
    | some b => b
    | none => r.height
  return {result := r, width := hi, ascent, descent := r.height - ascent}

/-- Two fragments as one: the paint, boxes and pending boxes of both. -/
def join (a b : Result) : Result :=
  {a with nodes := a.nodes ++ b.nodes, boxes := a.boxes ++ b.boxes, runs := a.runs ++ b.runs,
          pending := a.pending ++ b.pending, work := a.work + b.work, rough := a.rough || b.rough}

/-- The spaces before and after each item of the row `container` (§3.3.1.2): an embellished
operator's `lspace` and `rspace`, when the container is `math` or not itself an embellished
operator. -/
def rowSpaces (dom : Dom) (styles : Array Computed) (container : Nat) (items : Array Item) : Array (Float × Float) :=
  let addSpace := (dom.get container).lname == "math" || (coreOperator dom styles 32 container).isNone
  items.map fun item => match item with
    | .element k =>
      if !addSpace then (0, 0) else
      match coreOperator dom styles 32 k with
      | some core => operatorSpacing dom styles container k core
      | none => (0, 0)
    | .anonymous .. => (0, 0)

/-- The `mspace` metrics (§3.2.5): the requested line-ascent and line-descent, px. -/
def spaceMetrics (n : DOM.Node) (fontSize : Float) : Float × Float :=
  let get := fun (attr : String) => match CSS.mathLength (CSS.attrValue n attr) fontSize with
    | some (CSS.MathLen.px v) => max 0 v
    | _ => 0
  (get "height", get "depth")

/-- The contents of the MathML box `id` (`isMathBox`) in its content box `box`: the result's
`height` is the content height and its baseline the box's alphabetic baseline. -/
def mathLayout (dom : Dom) (styles : Array Computed) (kids : Children) (id : Nat)
    (items : Array Item) (box : ContentBox) : Except String Result := do
  let n := dom.get id
  let s := styles[id]!
  if n.lname == "mspace" then
    let (ascent, descent) := spaceMetrics n s.fontSize
    return {height := ascent + descent, baseline := some (box.y + ascent), lastBaseline := some (box.y + ascent)}
  -- §3.3.1.2: the row of the in-flow children on one baseline
  let spaces := rowSpaces dom styles id items
  let mut placed : Array Placed := #[]
  for item in items do
    placed := placed.push (← place kids item box.width box.measure)
  let mut width : Float := 0
  let mut ascent : Float := 0
  let mut descent : Float := 0
  for i in [0:placed.size] do
    let p := placed[i]!
    let (l, r) := spaces[i]!
    width := width + l + p.width + r
    ascent := max ascent p.ascent
    descent := max descent p.descent
  -- `display: block math` (§4.1): the math content centred in the content box
  let center := n.lname == "math" && s.display == .block
  let x0 := box.x + (if center then max 0 ((box.width - width)/2) else 0)
  let rtl := s.direction == .rtl
  let mut out : Result := {}
  let mut x := 0
  for i in [0:placed.size] do
    let p := placed[i]!
    let (l, r) := spaces[i]!
    x := x + l
    -- right to left: the row mirrored in its own width
    let px := if rtl then width - x - p.width else x
    out := join out (p.result.shift (x0 + px) (box.y + ascent - p.ascent))
    x := x + p.width + r
  let baseline := box.y + ascent
  return {out with height := ascent + descent, baseline := some baseline, lastBaseline := some baseline}

/-- The min-content and max-content widths of the contents of the MathML box `id`. -/
def mathIntrinsic (dom : Dom) (styles : Array Computed) (kids : Children) (id : Nat)
    (items : Array Item) : Except String (Float × Float) := do
  let n := dom.get id
  if n.lname == "mspace" then return (0, 0)
  let spaces := rowSpaces dom styles id items
  let mut lo : Float := 0
  let mut hi : Float := 0
  for i in [0:items.size] do
    let (a, b) ← kids.intrinsic items[i]!
    let (l, r) := spaces[i]!
    lo := lo + l + a + r
    hi := hi + l + b + r
  return (lo, hi)

/-- The absolutely positioned children of a MathML box, pending at the start of its content
box (their static position: MathML Core §3.1.2 lays them out as CSS does). -/
def mathAbsolutes (dom : Dom) (styles : Array Computed) (id : Nat) (x y : Float) : Array Pending :=
  (dom.get id).kids.filterMap fun k =>
    let cs := styles[k]!
    if (dom.get k).type == .element && cs.display != .none && cs.pos.isAbsolute then some {id := k, x, y}
    else none

end MathML
end L4Factoidal.Rendering.Layout
