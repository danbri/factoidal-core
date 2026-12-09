import L4Factoidal.Rendering.CssValues.Properties

/-! Computed values that flex and grid layout share (CSS Box Alignment 3): content and
self alignment, gaps and `order`. `Computed.align` holds them. Every value is read through
the property table (`CssValues`): the table decides what is a value of a property and
gives its canonical text; this module only names the keywords the layout acts on. -/
namespace L4Factoidal.Rendering.CSS

private instance : Repr CssValues.Calc where
  reprPrec expr prec := reprPrec (CssValues.Calc.text expr) prec

/-- A length of the layout profile: px, a percentage (as a fraction), or viewport units
(fractions of the viewport, resolved when it is known: `Length.atViewport`). -/
inductive Length where
  | auto | px (value : Float) | percent (value : Float)
  | vw (value : Float) | vh (value : Float)
  /-- A percentage (as a fraction) plus px: `calc(50% - 8px)`, and what a `border-box`
  percentage is as a content-box size. -/
  | calc (percent : Float) (px : Float)
  /-- A size calculation whose length can be determined without a containing-block percentage.
  Its element font size is known during the cascade and its viewport when layout starts. -/
  | viewportMath (expression : CssValues.Calc) (fontSize : Rat)
  /-- The sizing keywords (CSS Sizing 3 §3.2, 4 §6.1): a size taken from the contents, or
  `stretch`, the size that fills the containing block. They are not numbers: `resolve`
  answers `none` for them, and the layout gives them their sizes (`Layout.sizeKeyword`). -/
  | minContent | maxContent | fitContent | stretch
  /-- `calc-size(basis, scale * size + pct% + px)` (CSS Values 5 §7.1) when the basis is not a
  plain length: a sizing keyword or `auto` (its size is known in layout), or a percentage
  (`.percent`, `.calc`: a percentage of an indefinite size makes the basis `auto`). The
  basis `.px 0` stands for `any` (no `size`), kept only when the sum has a percentage, which
  is 0 against an indefinite size. `pct` is a fraction. -/
  | calcSize (basis : Length) (scale : Float) (pct : Float) (px : Float)
  deriving Repr

/-- The same length (a NaN is not the same as itself, as with `==` on floats). -/
def Length.same : Length → Length → Bool
  | .auto, .auto => true
  | .px a, .px b => a == b
  | .percent a, .percent b => a == b
  | .vw a, .vw b => a == b
  | .vh a, .vh b => a == b
  | .calc a c, .calc b d => a == b && c == d
  | .minContent, .minContent => true
  | .maxContent, .maxContent => true
  | .fitContent, .fitContent => true
  | .stretch, .stretch => true
  -- the basis last: a tail call (a loop in the emitted C)
  | .calcSize b s p x, .calcSize b' s' p' x' => s == s' && p == p' && x == x' && Length.same b b'
  | _, _ => false

#guard Length.same (.calcSize .auto 1 0 2) (.calcSize .auto 1 0 2)
#guard !Length.same (.calcSize .auto 1 0 2) (.calcSize .stretch 1 0 2)
#guard !Length.same (.calcSize .auto 1 0 2) (.calcSize .auto 1 0 3)

/-- A sizing keyword: a size that the layout takes from the contents or the containing block. -/
def Length.isKeyword : Length → Bool
  | .minContent | .maxContent | .fitContent | .stretch => true
  | _ => false

/-- A sizing keyword by name (CSS Sizing 3 §3.2; `stretch` also under its older names). -/
def sizeKeyword? (name : String) : Option Length :=
  match name with
  | "min-content" => some .minContent
  | "max-content" => some .maxContent
  | "fit-content" => some .fitContent
  | "stretch" | "-webkit-fill-available" | "-moz-available" => some .stretch
  | _ => none

/-- An exact number of the property table as a float. -/
def ratToFloat (r : Rat) : Float := Float.ofInt r.num / Float.ofNat r.den

/-- A font size or other positive px value for the property table, to a thousandth. -/
def tableRat (x : Float) : Rat :=
  if x.isFinite && x > 0 then ((x * 1000).round.toUInt64.toNat : Rat) / 1000 else 0

/-- A unit varies with the viewport exactly when changing both viewport dimensions
changes its conversion factor. Font metrics stay fixed in the two contexts. -/
private def usesViewport : Nat → CssValues.Calc → Bool
  | 0, _ => false
  | fuel + 1, expression => match expression with
    | .val _ unit =>
      let narrow : CssValues.Ctx := {viewportW := 100, viewportH := 100}
      let wide : CssValues.Ctx := {viewportW := 200, viewportH := 200}
      narrow.pxPer unit != wide.pxPer unit
    | .sum terms | .prod terms | .fn _ terms => terms.any (usesViewport fuel)
    | .neg inner | .inv inner => usesViewport fuel inner
    | .kw _ => false

/-- Read a length-valued sizing function without substituting a default viewport.
Percentages that require a layout basis and calculations independent of the viewport
are handled by the existing length paths. -/
def viewportSizeMath (fontSize : Float) (source : String) : Option Length := do
  let [part] := CssValues.stripWs (CssValues.CV.parse source) | none
  let expr ← CssValues.Calc.parse part
  let fuel := CssValues.Calc.depth 64 expr + 4
  if usesViewport fuel expr && expr.type .percent fuel == some (CssValues.Ty.ofKind .length) then
    some (.viewportMath expr (tableRat fontSize))
  else none

/-- Used size in CSS pixels, with the nonnegative range of width and height. -/
def viewportSizePixels (expression : CssValues.Calc) (fontSize viewportW viewportH : Rat) :
    Option Rat :=
  let context : CssValues.Ctx := {fontSize, viewportW, viewportH}
  let pixels := match expression.simp (some context) (expression.depth 64 + 4) with
    | .val px "px" => some px
    | _ => none
  pixels.map fun px => if 0 ≤ px then px else 0

/-- Every pixel size supplied by a viewport calculation is nonnegative. -/
theorem viewportSizePixels_nonnegative (expression : CssValues.Calc)
    (fontSize viewportW viewportH px : Rat)
    (h : viewportSizePixels expression fontSize viewportW viewportH = some px) : 0 ≤ px := by
  dsimp only [viewportSizePixels] at h
  obtain ⟨value, _, rfl⟩ := Option.map_eq_some_iff.mp h
  split
  · assumption
  · exact Rat.le_refl

#print axioms viewportSizePixels_nonnegative

private def sizeAt (source : String) (viewport : Rat) : Option Rat := do
  match ← viewportSizeMath 16 source with
  | .viewportMath expr font => viewportSizePixels expr font viewport 736
  | _ => none

#guard sizeAt "clamp(3.75rem, 2.51rem + 6.198vw, 7.5rem)" 1440 == some 120
#guard sizeAt "clamp(3.75rem, 2.51rem + 6.198vw, 7.5rem)" 1280 == some (1194944 / 10000)
#guard sizeAt "clamp(3.75rem, 2.51rem + 6.198vw, 7.5rem)" 480 == some (699104 / 10000)
#guard sizeAt "max(-10px, -2vw)" 1280 == some 0
#guard sizeAt "min(100px, 40vw)" 200 == some 80
#guard (sizeAt "clamp(20px, 50%, 120px)" 1280).isNone
#guard (viewportSizeMath 16 "calc(10px * 2)").isNone

/-- The components of the computed value of `value` for `property` by the property table,
with font-relative lengths in px against `fontSize`; `none` when it is not a value of the
property. -/
def tableComponents (fontSize : Float) (property value : String) : Option (List CssValues.CV) :=
  (CssValues.specified property value).map fun s =>
    CssValues.stripWs (CssValues.CV.parse
      (CssValues.computed { num := { fontSize := tableRat fontSize } } property s))

/-- One component as a length: px, a percentage, a viewport length kept for the layout
(the viewport is not known to the cascade), or `auto`. -/
def lengthOfComponent : CssValues.CV → Option Length
  | .tok (.dim v _ "px") => some (.px (ratToFloat v))
  | .tok (.pct v) => some (.percent (ratToFloat v / 100))
  | .tok (.num v _) => if v == 0 then some (.px 0) else none
  | .tok (.ident "auto") => some .auto
  | .fn "calc" args =>
    -- the computed form of a sum of a percentage and a length: `calc(P% + Npx)`, `calc(P% - Npx)`
    match CssValues.stripWs args with
    | [.tok (.pct p), .tok (.delim '+'), .tok (.dim v _ "px")] => some (.calc (ratToFloat p / 100) (ratToFloat v))
    | [.tok (.pct p), .tok (.delim '-'), .tok (.dim v _ "px")] => some (.calc (ratToFloat p / 100) (-(ratToFloat v)))
    | [.tok (.dim v _ "px"), .tok (.delim '+'), .tok (.pct p)] => some (.calc (ratToFloat p / 100) (ratToFloat v))
    | [.tok (.dim v _ "px"), .tok (.delim '-'), .tok (.pct p)] => some (.calc (-(ratToFloat p / 100)) (ratToFloat v))
    | _ => none
  | _ => none

/-! ### `calc-size()` as a length (CSS Values 5 §7.1) -/

/-- A sum `s * size + p + x px` (`p` a fraction), or the plain number `n` when `num`. -/
structure SizeLin where
  s : Float := 0
  p : Float := 0
  x : Float := 0
  n : Float := 0
  num : Bool := false

def SizeLin.plus (a b : SizeLin) : Option SizeLin :=
  if a.num != b.num then none
  else some {s := a.s+b.s, p := a.p+b.p, x := a.x+b.x, n := a.n+b.n, num := a.num}

def SizeLin.times (k : Float) (a : SizeLin) : SizeLin :=
  {a with s := k*a.s, p := k*a.p, x := k*a.x, n := k*a.n}

/-- The product of two factors when at most one is not a number. -/
def SizeLin.mul (a b : SizeLin) : Option SizeLin :=
  if a.num then some (b.times a.n) else if b.num then some (a.times b.n) else none

/-- A computed calculation (lengths in px, percentages, numbers, `size`) as a sum linear in
`size`; `none` for anything else (a math function other than a sum or product). -/
def sizeLin : Nat → CssValues.Calc → Option SizeLin
  | 0, _ => none
  | fuel + 1, c =>
    match c with
    | .val v "" => some {n := ratToFloat v, num := true}
    | .val v "%" => some {p := ratToFloat v / 100}
    | .val v "px" => some {x := ratToFloat v}
    | .kw "size" => some {s := 1}
    | .sum terms => terms.foldlM (init := ({} : SizeLin)) fun acc t => do
        let v ← sizeLin fuel t
        if acc.s == 0 && acc.p == 0 && acc.x == 0 && acc.n == 0 && !acc.num then some v else acc.plus v
    | .prod factors => factors.foldlM (init := ({n := 1, num := true} : SizeLin)) fun acc f => do
        acc.mul (← sizeLin fuel f)
    | .neg inner => (sizeLin fuel inner).map (·.times (-1))
    | .inv inner => do
        let v ← sizeLin fuel inner
        if v.num && v.n != 0 then some {n := 1 / v.n, num := true} else none
    | _ => none

/-- A basis and the sum over it: `calc-size(basis, s * size + p + x)`. `.px 0` is `any`. -/
def calcSizeLength (basis : Length) (v : SizeLin) : Length :=
  match basis with
  | .px b => if v.p == 0 then .px (v.s*b+v.x) else .calcSize (.px 0) 0 v.p (v.s*b+v.x)
  | b => .calcSize b v.s v.p v.x

/-- The computed component `calc-size(basis, sum)` as a length; nested bases are folded in
(`calc-size(calc-size(auto, size / 2), size * 3)` is `calc-size(auto, 1.5 * size)`). The
recursion is on the nesting of the basis. -/
def calcSizeOfComponent : Nat → CssValues.CV → Option Length
  | 0, _ => none
  | fuel + 1, cv =>
    match cv with
    | .fn name args =>
      if name.toLower != "calc-size" then none else
      match CssValues.splitCommas args with
      | [b, e] => do
        let es := e
        let eLin ← sizeLin 64 (← CssValues.calcExpr true (CssValues.cvSize 64 es + 8) es)
        if eLin.num then none else
        -- the basis, and the basis's size as a sum (`size` itself for a keyword)
        let (basis, inner) : Length × SizeLin ← match CssValues.stripWs b with
          | [.tok (.ident k)] =>
            match k.toLower with
            | "any" => some (.px 0, {})
            | "auto" => some (.auto, {s := 1})
            | other => (sizeKeyword? other).map (·, {s := 1})
          | [nested@(.fn n _)] =>
            if n.toLower == "calc-size" then
              match calcSizeOfComponent fuel nested with
              | some (.calcSize b' s p x) => some (b', {s, p, x})
              | some (.px x) => some (.px 0, {x})
              | _ => none
            else do
              let bs := b
              let v ← sizeLin 64 (← CssValues.calcExpr false (CssValues.cvSize 64 bs + 8) bs)
              if v.num then none else
              some (if v.p == 0 then (.px 0, {x := v.x}) else (.calc v.p v.x, {s := 1}))
          | _ => do
            let v ← sizeLin 64 (← CssValues.calcExpr false (CssValues.cvSize 64 b + 8) b)
            if v.num then none else
            some (if v.p == 0 then (.px 0, {x := v.x}) else (.calc v.p v.x, {s := 1}))
        -- `size` in the sum is the basis's size
        let composed : SizeLin := {s := eLin.s*inner.s, p := eLin.s*inner.p+eLin.p, x := eLin.s*inner.x+eLin.x}
        some (calcSizeLength basis composed)
      | _ => none
    | _ => none

/-- A `calc-size()` value of a sizing property as a length, by its computed text. -/
def calcSizeOfText (fontSize : Float) (property value : String) : Option Length :=
  match tableComponents fontSize property value with
  | some [c] => calcSizeOfComponent 16 c
  | _ => none

#guard match calcSizeOfText 20 "height" "calc-size(auto, size * 1.5)" with
  | some (.calcSize .auto s 0 0) => s == 1.5 | _ => false
#guard match calcSizeOfText 20 "height" "calc-size(83px, size * 3)" with
  | some (.px v) => v == 249 | _ => false
#guard match calcSizeOfText 20 "height" "calc-size(30px, 15em)" with
  | some (.px v) => v == 300 | _ => false
#guard match calcSizeOfText 20 "height" "calc-size(calc-size(min-content, size), size)" with
  | some (.calcSize .minContent s 0 0) => s == 1 | _ => false
#guard match calcSizeOfText 20 "height" "calc-size(fit-content, size / 2 + 30px)" with
  | some (.calcSize .fitContent s 0 x) => s == 0.5 && x == 30 | _ => false
#guard match calcSizeOfText 20 "height" "calc-size(any, 31% + 12px)" with
  | some (.calcSize (.px 0) 0 p x) => p == 0.31 && x == 12 | _ => false
#guard match calcSizeOfText 20 "height" "calc-size(31%, size)" with
  | some (.calcSize (.calc p 0) 1 0 0) => p == 0.31 | _ => false
#guard match calcSizeOfText 20 "width" "calc-size(calc-size(auto, size / 2), size * 3)" with
  | some (.calcSize .auto s 0 0) => s == 1.5 | _ => false

/-- The used size of a `calc-size()` whose basis has the size `basisSize` (CSS Values 5
§7.1); its percentages are of `pctBasis`, and 0 when that is indefinite. `none` for any
other length. -/
def Length.calcSizeWith (l : Length) (basisSize : Float) (pctBasis : Option Float) : Option Float :=
  match l with
  | .calcSize _ s p x => some (max 0 (s*basisSize+p*(pctBasis.getD 0)+x))
  | _ => none

/-- The basis of a `calc-size()`. -/
def Length.calcSizeBasis : Length → Option Length
  | .calcSize b _ _ _ => some b
  | _ => none

/-- A size taken from the contents: a sizing keyword, or a `calc-size()` over one. -/
def Length.contentSized : Length → Bool
  | .minContent | .maxContent | .fitContent | .stretch => true
  | .calcSize b _ _ _ => b.isKeyword
  | _ => false

/-- The text `calc(P% + Npx)` or `calc(P% - Npx)` as a length: the computed form of a sum
of a percentage and a length. -/
def calcLengthOfText (text : String) : Option Length :=
  match CssValues.stripWs (CssValues.CV.parse text) with
  | [.fn "calc" args] => lengthOfComponent (.fn "calc" args)
  | _ => none

/-- A length-valued property read through the property table. Viewport units are read
from the specified value, since the table computes them against a default viewport. -/
def tableLength (fontSize : Float) (property value : String) : Option Length :=
  match (CssValues.specified property value).map fun s => CssValues.stripWs (CssValues.CV.parse s) with
  | some [.tok (.dim v _ "vw")] => some (.vw (ratToFloat v / 100))
  | some [.tok (.dim v _ "vh")] => some (.vh (ratToFloat v / 100))
  | some _ =>
    match tableComponents fontSize property value with
    | some [c] => lengthOfComponent c
    | _ => none
  | none => none

/-- `justify-content` and `align-content` (CSS Box Alignment 3 §4). -/
inductive ContentAlign where
  | normal | start | end_ | flexStart | flexEnd | center | left | right
  | spaceBetween | spaceAround | spaceEvenly | stretch | baseline
  deriving Repr, BEq

/-- `align-items`, `align-self`, `justify-items` and `justify-self` (§5 and §6). -/
inductive ItemAlign where
  | auto | normal | stretch | start | end_ | flexStart | flexEnd | selfStart | selfEnd
  | center | left | right | baseline | lastBaseline
  deriving Repr, BEq

/-- The alignment and gap values of an element. -/
structure AlignStyle where
  justifyContent : ContentAlign := .normal
  alignContent : ContentAlign := .normal
  alignItems : ItemAlign := .normal
  alignSelf : ItemAlign := .auto
  justifyItems : ItemAlign := .normal
  justifySelf : ItemAlign := .auto
  /-- `row-gap` and `column-gap`; `auto` stands for `normal` (no gap in flex and grid). -/
  rowGap : Length := .auto
  columnGap : Length := .auto
  order : Int := 0
  /-- The overflow position `safe` (CSS Box Alignment 3 §4.4) of `align-items`,
  `align-self`, `justify-items`, `justify-self`: an item larger than its alignment
  container is aligned to its start. `unsafe` and no keyword are false. -/
  alignItemsSafe : Bool := false
  alignSelfSafe : Bool := false
  justifyItemsSafe : Bool := false
  justifySelfSafe : Bool := false
  deriving Repr

/-- Every field equal: the two lay out the same. -/
def AlignStyle.same (a b : AlignStyle) : Bool :=
  a.justifyContent == b.justifyContent && a.alignContent == b.alignContent &&
  a.alignItems == b.alignItems && a.alignSelf == b.alignSelf &&
  a.justifyItems == b.justifyItems && a.justifySelf == b.justifySelf &&
  a.rowGap.same b.rowGap && a.columnGap.same b.columnGap && a.order == b.order &&
  a.alignItemsSafe == b.alignItemsSafe && a.alignSelfSafe == b.alignSelfSafe &&
  a.justifyItemsSafe == b.justifyItemsSafe && a.justifySelfSafe == b.justifySelfSafe

/-- The words of a canonical keyword value, without the overflow position (`safe`,
`unsafe`: this layout aligns as `unsafe` does, except where the specification falls back). -/
def alignWords (canonical : String) : List String :=
  (canonical.splitOn " ").filter fun w => w != "" && w != "safe" && w != "unsafe"

/-- The value has the overflow position `safe`. -/
def alignSafe (canonical : String) : Bool := (canonical.splitOn " ").contains "safe"

#guard alignSafe "safe end" && !alignSafe "unsafe end" && !alignSafe "end"

def contentAlignOf (canonical : String) : Option ContentAlign :=
  match alignWords canonical with
  | ["normal"] => some .normal
  | ["start"] => some .start
  | ["end"] => some .end_
  | ["flex-start"] => some .flexStart
  | ["flex-end"] => some .flexEnd
  | ["center"] => some .center
  | ["left"] => some .left
  | ["right"] => some .right
  | ["space-between"] => some .spaceBetween
  | ["space-around"] => some .spaceAround
  | ["space-evenly"] => some .spaceEvenly
  | ["stretch"] => some .stretch
  | ["baseline"] | ["first", "baseline"] | ["last", "baseline"] => some .baseline
  | _ => none

def itemAlignOf (canonical : String) : Option ItemAlign :=
  match alignWords canonical with
  | ["auto"] => some .auto
  | ["normal"] => some .normal
  | ["stretch"] => some .stretch
  | ["start"] => some .start
  | ["end"] => some .end_
  | ["flex-start"] => some .flexStart
  | ["flex-end"] => some .flexEnd
  | ["self-start"] => some .selfStart
  | ["self-end"] => some .selfEnd
  | ["center"] | ["anchor-center"] => some .center
  | ["left"] => some .left
  | ["right"] => some .right
  | ["baseline"] | ["first", "baseline"] => some .baseline
  | ["last", "baseline"] => some .lastBaseline
  | ["legacy"] => some .normal
  | ["legacy", "left"] => some .left
  | ["legacy", "right"] => some .right
  | ["legacy", "center"] => some .center
  | _ => none

/-- The property names this module reads, as the table names them. -/
def alignProperties : List String :=
  ["justify-content", "align-content", "align-items", "align-self", "justify-items", "justify-self",
   "row-gap", "column-gap", "order"]

/-- The shorthands of those properties. -/
def alignShorthands : List String :=
  ["gap", "grid-gap", "place-content", "place-items", "place-self"]

/-- A CSS-wide keyword that resets to the initial value here (`initial`; and `unset`,
`revert`, `revert-layer`, since none of these properties is inherited or set by the user
agent sheet). `inherit` is not read. -/
def resetsToInitial (canonical : String) : Bool :=
  canonical == "initial" || canonical == "unset" || canonical == "revert" || canonical == "revert-layer"

/-- `a` with the declaration `property: value` applied, when `property` is one of
`alignProperties` (or its legacy alias) and `value` is a value of it; else `none`. The
check of the name comes first, so a declaration of any other property costs a few string
comparisons and no parse. -/
def AlignStyle.set (fontSize : Float) (a : AlignStyle) (property value : String) : Option AlignStyle :=
  let p := if property.startsWith "-webkit-" || property.startsWith "grid-" then CssValues.propertyName property else property
  if !alignProperties.contains p then none else
  match CssValues.specified p value with
  | none => none
  | some v =>
    let reset := resetsToInitial v
    match p with
    | "justify-content" => if reset then some {a with justifyContent := .normal} else (contentAlignOf v).map fun x => {a with justifyContent := x}
    | "align-content" => if reset then some {a with alignContent := .normal} else (contentAlignOf v).map fun x => {a with alignContent := x}
    | "align-items" => if reset then some {a with alignItems := .normal, alignItemsSafe := false}
        else (itemAlignOf v).map fun x => {a with alignItems := x, alignItemsSafe := alignSafe v}
    | "align-self" => if reset then some {a with alignSelf := .auto, alignSelfSafe := false}
        else (itemAlignOf v).map fun x => {a with alignSelf := x, alignSelfSafe := alignSafe v}
    | "justify-items" => if reset then some {a with justifyItems := .normal, justifyItemsSafe := false}
        else (itemAlignOf v).map fun x => {a with justifyItems := x, justifyItemsSafe := alignSafe v}
    | "justify-self" => if reset then some {a with justifySelf := .auto, justifySelfSafe := false}
        else (itemAlignOf v).map fun x => {a with justifySelf := x, justifySelfSafe := alignSafe v}
    | "row-gap" =>
      if reset || v == "normal" then some {a with rowGap := .auto} else (tableLength fontSize p value).map fun x => {a with rowGap := x}
    | "column-gap" =>
      if reset || v == "normal" then some {a with columnGap := .auto} else (tableLength fontSize p value).map fun x => {a with columnGap := x}
    | "order" =>
      if reset then some {a with order := 0} else
      match tableComponents fontSize p value with
      | some [.tok (.num n _)] => some {a with order := n.floor}
      | _ => none
    | _ => none

/-- The longhand declarations of an alignment shorthand, by the property table; `none`
for any other property or a value that is not one of the shorthand's. -/
def alignShorthand (property value : String) : Option (List (String × String)) :=
  if alignShorthands.contains property then CssValues.expand property value else none

#guard ((AlignStyle.set 16 {} "justify-content" "space-between").map (·.justifyContent)) == some .spaceBetween
#guard ((AlignStyle.set 16 {} "justify-content" "safe CENTER").map (·.justifyContent)) == some .center
#guard ((AlignStyle.set 16 {} "align-items" "last baseline").map (·.alignItems)) == some .lastBaseline
#guard ((AlignStyle.set 16 {} "justify-self" "safe end").map fun a => (a.justifySelf, a.justifySelfSafe)) == some (.end_, true)
#guard ((AlignStyle.set 16 {} "align-self" "unsafe end").map (·.alignSelfSafe)) == some false
#guard ((AlignStyle.set 16 {} "align-items" "bogus").map (·.alignItems)) == none
#guard ((AlignStyle.set 16 {} "-webkit-align-items" "center").map (·.alignItems)) == some .center
#guard ((AlignStyle.set 10 {} "column-gap" "1.5em").map fun a => match a.columnGap with | .px v => v | _ => -1) == some 15
#guard ((AlignStyle.set 10 {} "row-gap" "10%").map fun a => match a.rowGap with | .percent v => v | _ => -1) == some 0.1
#guard ((AlignStyle.set 16 {} "order" "-3").map (·.order)) == some (-3)
#guard (AlignStyle.set 16 {} "color" "red").isNone
#guard ((tableLength 10 "width" "calc(100% - 2em)").map fun l => match l with | .calc p x => (p, x) | _ => (0, 0)) == some (1, -20)
#guard ((tableLength 10 "width" "calc(1em + 50%)").map fun l => match l with | .calc p x => (p, x) | _ => (0, 0)) == some (0.5, 10)
#guard ((tableLength 10 "width" "calc(1em * 3)").map fun l => match l with | .px x => x | _ => 0) == some 30
#guard ((tableLength 10 "width" "12vw").map fun l => match l with | .vw x => x | _ => 0) == some 0.12
#guard alignShorthand "gap" "4px 8px" == some [("row-gap", "4px"), ("column-gap", "8px")]
#guard alignShorthand "gap" "4px" == some [("row-gap", "4px"), ("column-gap", "4px")]
#guard alignShorthand "place-items" "center" == some [("align-items", "center"), ("justify-items", "center")]

end L4Factoidal.Rendering.CSS
