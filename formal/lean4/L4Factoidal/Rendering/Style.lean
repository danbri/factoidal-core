import L4Factoidal.Rendering.Scene
import L4Factoidal.DOM.OfHtml
import L4Factoidal.DOM.Forms
import L4Factoidal.DOM.FormControls
import L4Factoidal.Unicode.Bidi
import L4Factoidal.Rendering.MediaQuery
import L4Factoidal.Rendering.CssValues.Properties
import L4Factoidal.Rendering.FlexStyle
import L4Factoidal.Rendering.GridStyle
import L4Factoidal.Rendering.CssValues.Logical
import L4Factoidal.Rendering.SheetReader
import L4Factoidal.Rendering.CssVars
import L4Factoidal.Rendering.FontSynthesis
import L4Factoidal.DOM.Selectors
import L4Factoidal.HTML.Dimension
import Std.Data.TreeMap
import Std.Data.HashMap

/-! Computed styles for an explicitly bounded CSS block/inline profile.
Selectors: universal, type, id and class compound selectors, selector lists and
descendants, and the pseudo-classes `:link`, `:visited`, `:any-link`, `:hover`
and `:active` (Selectors Level 4 §8 and §9) over an `ElementState` that the
host supplies. CSS error handling applies: what this profile does not understand
is dropped, and the rest of the sheet still applies. A page is never refused
for its style sheet. -/
namespace L4Factoidal.Rendering.CSS
open DOM
private def trim (s : String) := s.trimAscii.toString
-- `Length` is in `Rendering/BoxAlign.lean`, which the flex and alignment values also use.
structure Edges where
  top : Float := 0
  right : Float := 0
  bottom : Float := 0
  left : Float := 0
  deriving Repr
/-- CSS Display 3 outer and inner display types that this profile lays out.
The table values are those of CSS 2.1 §17.2 (CSS Tables 3 §2). -/
inductive Display where
  | none | block | inline | inlineBlock
  | table | inlineTable | tableRowGroup | tableHeaderGroup | tableFooterGroup
  | tableRow | tableCell | tableCaption | tableColumn | tableColumnGroup
  /-- Flex and grid containers (CSS Display 3 §2.2): block-level, or inline-level. -/
  | flex | inlineFlex | grid | inlineGrid
  deriving Repr, BEq

/-- Boxes that are laid out by the table layout. `inline-table` is laid out as a
block-level table: this profile has no atomic inline boxes
(https://github.com/danbri/factoidal/issues/1272). -/
def Display.isTable : Display → Bool
  | .table | .inlineTable => true | _ => false
/-- Internal table boxes (CSS 2.1 §17.2): outside a table they get an anonymous table. -/
def Display.isTableInternal : Display → Bool
  | .tableRowGroup | .tableHeaderGroup | .tableFooterGroup | .tableRow | .tableCell
  | .tableCaption | .tableColumn | .tableColumnGroup => true
  | _ => false
/-- Boxes that stack in block flow: blocks and tables. -/
def Display.isBlockLevel (d : Display) : Bool := d == .block || d.isTable || d == .flex || d == .grid
/-- A flex container (CSS Flexbox 1 §3): its children are flex items. -/
def Display.isFlex (d : Display) : Bool := d == .flex || d == .inlineFlex
/-- A grid container (CSS Grid 2 §5.1). -/
def Display.isGrid (d : Display) : Bool := d == .grid || d == .inlineGrid
/-- CSS Display 3 §2.7: the display of a flex or grid item is blockified. -/
def Display.blockified : Display → Display
  | .inline | .inlineBlock => .block
  | .inlineTable => .table
  | .inlineFlex => .flex
  | .inlineGrid => .grid
  | .tableRowGroup | .tableHeaderGroup | .tableFooterGroup | .tableRow | .tableCell
  | .tableCaption | .tableColumn | .tableColumnGroup => .block
  | d => d
/-- An inline-level flex or grid container: one atomic box on a line. -/
def Display.isInlineContainer (d : Display) : Bool := d == .inlineFlex || d == .inlineGrid
/-- Boxes whose contents are one block formatting context (the strut of their lines). -/
def Display.isBlockContainer (d : Display) : Bool :=
  d == .block || d == .tableCell || d == .tableCaption

/-- `vertical-align` as it applies to table cells (CSS 2.1 §17.5.3). -/
inductive VerticalAlign where | baseline | top | middle | bottom
  deriving Repr, BEq
/-- CSS Images 3 §5.5 `object-fit`: how a replaced element's content fills its box. -/
inductive ObjectFit where | fill | contain | cover | none | scaleDown
  deriving Repr, BEq
/-- CSS Text 3 §6.1 `text-align` of this profile. `start` and `end_` (`end`)
follow `direction`; `left` and `right` do not. -/
inductive TextAlign where | start | right | center | left | end_
  deriving Repr, BEq
/-- CSS Writing Modes 3 §2.1 `direction` (inherited). -/
inductive Direction where | ltr | rtl
  deriving Repr, BEq
/-- CSS Writing Modes 3 §2.2 `unicode-bidi` (not inherited): how an inline box
takes part in the Unicode Bidirectional Algorithm (§2.4.2 gives the bidi
control characters of each value). -/
inductive UnicodeBidi where | normal | embed | isolate | bidiOverride | isolateOverride | plaintext
  deriving Repr, BEq
/-- CSS Backgrounds 3 §4.2 line styles (`hidden` is `none` here: no table conflict
resolution reads it). -/
inductive BorderStyle where | none | solid | inset | outset | dotted | dashed | double | groove | ridge
  deriving Repr, BEq
/-- One value for each side of a box: top, right, bottom, left. -/
structure Sides (α : Type) where
  top : α
  right : α
  bottom : α
  left : α
  deriving Repr
def Sides.all (a : α) : Sides α := ⟨a,a,a,a⟩
/-- The sides in the order of CSS's one-to-four-value shorthands (CSS Backgrounds 3 §4). -/
def Sides.ofList : List α → Option (Sides α)
  | [a] => some ⟨a,a,a,a⟩
  | [a,b] => some ⟨a,b,a,b⟩
  | [a,b,c] => some ⟨a,b,c,b⟩
  | [a,b,c,d] => some ⟨a,b,c,d⟩
  | _ => none
/-- The side named `top`, `right`, `bottom` or `left` set to `a`. -/
def Sides.set (x : Sides α) (side : String) (a : α) : Sides α :=
  match side with
  | "top" => {x with top := a} | "right" => {x with right := a}
  | "bottom" => {x with bottom := a} | _ => {x with left := a}
def Sides.toList (x : Sides α) : List α := [x.top, x.right, x.bottom, x.left]
/-- The border paint is independent of whether its widths take up space. -/
inductive BorderColor where
  | current
  | transparent
  | solid (color : Color)
  deriving Repr

/-- Substitute the element's computed text colour when the border uses currentcolor. -/
def BorderColor.resolve (paint : BorderColor) (currentColor : Color) : Option Color :=
  match paint with
  | .current => some currentColor
  | .transparent => none
  | .solid c => some c

/-- One value of `border-image-slice`, `-width` or `-outset` (CSS Backgrounds 3 §6.2 to §6.5):
a number (image pixels for a slice; a multiple of the border width for a width or outset), a
length in px, a percentage as a fraction, or `auto` (a width only). -/
inductive BorderImageAmount where
  | number (n : Float)
  | length (px : Float)
  | percent (fraction : Float)
  | auto
  deriving Repr

/-- `border-image-repeat` for one axis (CSS Backgrounds 3 §6.6). -/
inductive BorderImageRepeat where
  | stretch | tile | round | space
  deriving Repr, BEq

/-- The border image properties (CSS Backgrounds 3 §6): source (an absolute URL once the
engine resolved it against its sheet), the decoded image and its paint-table id (set by the
host after the cascade, as `Computed.backgroundBitmap` is), slice, `fill`, width, outset and
the repeat modes of the horizontal and vertical edges. Initial values: no source, slice
100%, width 1, outset 0, stretch. Not inherited. -/
structure BorderImage where
  source : Option String := none
  bitmap : Option (Nat × Bitmap) := none
  slice : Sides BorderImageAmount := .all (.percent 1)
  fill : Bool := false
  width : Sides BorderImageAmount := .all (.number 1)
  outset : Sides BorderImageAmount := .all (.number 0)
  repeatX : BorderImageRepeat := .stretch
  repeatY : BorderImageRepeat := .stretch
  deriving Repr

/-- A `linear-gradient()` background image (CSS Images 3 §3.1): the direction as an angle in
degrees (0 is up, 90 is right; `to bottom`, the default, is 180), or a corner (`to top
right`: x and y each -1, 0 or 1), whose angle depends on the box; and the colour stops, each
a colour, its opacity and its position when it has one (px, or a fraction of the line when
`percent`). -/
structure BackgroundGradient where
  angle : Float := 180
  corner : Option (Int × Int) := none
  stops : List (Color × Float × Option (Float × Bool)) := []
  deriving Repr

/-- Size of the first raster background layer (CSS Backgrounds 3 §2.9). -/
inductive BackgroundSize where
  | dimensions (width height : Length)
  | cover
  | contain
  deriving Repr

/-- An offset from the start of a background's physical positioning axis. -/
inductive BackgroundOffset where
  | length (value : Length)
  | calculation (expression : CssValues.Calc) (units : CssValues.Ctx)

instance : Repr BackgroundOffset where
  reprPrec
    | .length value, prec => reprPrec value prec
    | .calculation expr _, prec => reprPrec (CssValues.Calc.text expr) prec

structure CornerLengths where
  topLeft : Length × Length := (.px 0,.px 0)
  topRight : Length × Length := (.px 0,.px 0)
  bottomRight : Length × Length := (.px 0,.px 0)
  bottomLeft : Length × Length := (.px 0,.px 0)
  deriving Inhabited, Repr

structure Computed where
  display : Display := .inline
  width : Length := .auto
  height : Length := .auto
  margin : Edges := {}
  padding : Edges := {}
  color : Color := ⟨0,0,0⟩
  background : Option Color := none
  /-- `background-image: linear-gradient(...)`, painted over the colour; other images are
  not drawn. -/
  backgroundGradient : Option BackgroundGradient := none
  /-- `column-count` and `column-width` (px) of a multi-column container (CSS Multi-column
  Layout 1 §3); none is `auto`. With both `auto` the box is not a multi-column container. -/
  columnCount : Option Nat := none
  columnWidth : Option Float := none
  fontSize : Float := 16
  /-- `text-size-adjust` (inherited; CSS Mobile Text Size Adjustment 1 §2; `-webkit-` prefix as
  WebKit and Blink read it): none for `auto` (the engine may enlarge the text,
  `Layout.autosizeStyles`); a percentage as a fraction; `none` is 1 (no change). -/
  textSizeAdjust : Option Float := none
  /-- CSS Fonts 4 §2.1: the initial value is the user agent's; as in browsers, `serif`
  (`FontFaceRule.genericOf`: drawn with the serif face when the engine holds one, else with
  its first font, as before). -/
  fontFamily : String := "serif"
  lineHeight : Float := 19.2
  lineHeightFactor : Option Float := some 1.2
  /-- `line-height: normal` (inherited; any other `line-height` value clears it). The cascade
  keeps 1.2 times the font size in `lineHeight`; layout replaces it with the font's line
  spacing when the font has real metrics (`Layout.FontProfile.normalLineHeight`, issue
  https://github.com/danbri/factoidal-core/issues/1485). -/
  lineHeightNormal : Bool := true
  visible : Bool := true
  clipOverflow : Bool := false
  /-- Unlike `overflow: hidden`, `clip` does not make the box a scroll container. -/
  overflowClipOnly : Bool := false
  underline : Bool := false
  decorationColor : Option Color := none
  /-- Source spaces, tabs and line feeds are preserved. -/
  preformatted : Bool := false
  /-- Source line feeds are preserved while spaces and tabs collapse. -/
  preserveSegmentBreaks : Bool := false
  /-- Border widths as specified; `Computed.borderEdges` is the used width (0 with no style). -/
  borderWidth : Edges := ⟨3,3,3,3⟩
  /-- `border-*-style`, one for each side. -/
  borderStyles : Sides BorderStyle := .all .none
  /-- `border-*-color`, one for each side. -/
  borderColors : Sides BorderColor := .all .current
  cornerLengths : Option CornerLengths := none
  /-- `border-spacing`, horizontal and vertical (inherited). -/
  borderSpacingX : Float := 0
  borderSpacingY : Float := 0
  /-- `border-collapse: collapse` (inherited). -/
  borderCollapse : Bool := false
  /-- `caption-side: bottom` (inherited). -/
  captionBottom : Bool := false
  verticalAlign : VerticalAlign := .baseline
  /-- `table-layout: fixed`. -/
  tableFixed : Bool := false
  /-- CSS 2.1 §10.4 and §10.7: `auto` is 0 for a minimum and `none` for a maximum. -/
  minWidth : Length := .auto
  maxWidth : Length := .auto
  minHeight : Length := .auto
  maxHeight : Length := .auto
  objectFit : ObjectFit := .fill
  objectPosition : Option (Length × Length) := none
  /-- `text-align` (inherited): where the lines of a block container sit. -/
  textAlign : TextAlign := .start
  /-- Choose more even soft breaks for a block's inline formatting context. -/
  balanceText : Bool := false
  /-- Whether `text-wrap-mode` permits selecting balanced soft breaks. -/
  balanceWrap : Bool := true
  /-- `letter-spacing` and `word-spacing` (inherited, CSS Text 3 §8.1, §8.2): added after each
  character, and to each word separator. `normal` is 0. A percentage is of the font size of the
  element that uses it, so it inherits as a percentage (`letterSpacingPx`). -/
  letterSpacing : Length := .px 0
  wordSpacing : Length := .px 0
  /-- `text-indent` (inherited, CSS Text 3 §8.3): the indent of the first line of a block
  container; a percentage is of the container's width. -/
  textIndent : Length := .px 0
  /-- `direction` (inherited), from CSS or the HTML `dir` attribute. -/
  direction : Direction := .ltr
  /-- `unicode-bidi` (not inherited). -/
  unicodeBidi : UnicodeBidi := .normal
  /-- `margin-left: auto` and `margin-right: auto` (CSS 2.1 §10.3.3): the used margin
  takes the room a block-level box leaves; `margin` holds 0 on such a side. -/
  autoMarginLeft : Bool := false
  autoMarginRight : Bool := false
  /-- `margin-top: auto` and `margin-bottom: auto`: read by flex and grid layout (in block
  flow they are 0, CSS 2.1 §10.6.3). -/
  autoMarginTop : Bool := false
  autoMarginBottom : Bool := false
  /-- Box alignment, gaps and `order` (`Rendering/BoxAlign.lean`): read by flex and grid. -/
  align : AlignStyle := {}
  /-- The flex container and flex item values (`Rendering/FlexStyle.lean`). -/
  flex : FlexStyle := {}
  /-- Positioning, floats and box sizing (`Rendering/BoxPosition.lean`). -/
  pos : PositionStyle := {}
  /-- The custom properties of the element (CSS Variables 1 §2; inherited): name to
  computed value. Empty on a page that declares none; an element that declares none
  shares its parent's map. -/
  vars : CssVars.Vars := {}
  /-- The grid container and grid item values (`Rendering/GridStyle.lean`). -/
  grid : GridStyle := {}
  /-- `font-weight` (inherited): 1 to 1000, 400 is `normal`. Text of 600 and up is drawn with
  the bold face the engine makes (`Rendering/FontSynthesis.lean`: one regular face is held). -/
  fontWeight : Nat := 400
  /-- The parent's `font-weight`: what `bolder` and `lighter` are relative to (CSS Fonts 4
  §2.2.1), kept beside the element's own weight, which a user agent default may have set. -/
  inheritedWeight : Nat := 400
  /-- `font-style: italic` or `oblique` (inherited): drawn with the oblique face the engine
  makes. -/
  oblique : Bool := false
  /-- The element has a `mask-image` whose image this engine does not draw (a `url()` other
  than a reference into the document; not inherited). CSS Masking 1 §7.1 counts an image
  that is not shown as a transparent black layer, which hides the element. Pages use such
  masks on empty elements whose background colour is the shape of an icon; drawn unmasked,
  that background is a filled square. So the element's own background and border are not
  painted (`Layout.decorations`); its content still is, unmasked, and its boxes stay in the
  layout. -/
  masked : Bool := false
  /-- `vertical-align: super` (1), `sub` (-1) or neither (0) of this element (not
  inherited); `rise` is the baseline shift it and its ancestors give its text. -/
  shift : Int := 0
  /-- How far the baseline of this element's text is raised, in px (inherited, summed down
  the tree: CSS 2.1 §10.8.1 `super` and `sub`, a third and a fifth of the parent's font
  size, as other browsers draw them). Only the glyphs move; the line box is not grown. -/
  rise : Float := 0
  /-- HTML §15.3.3: an element with `align=center` (and `center`) centres its block-level
  descendants, as `text-align: -webkit-center` does in other engines. Inherited as
  `text-align` is; any other `text-align` clears it. -/
  centerBlocks : Bool := false
  /-- `clip: rect(...)` with no area (CSS 2.1 §11.1.2; it applies to absolutely positioned
  boxes) and `clip-path: inset(50%)` or more: what pages write to hide text visually and keep
  it for screen readers (skip links, labels). Not inherited; `clipHidden` is. -/
  clipRectEmpty : Bool := false
  clipPathEmpty : Bool := false
  /-- The element or an ancestor is clipped to nothing: none of it is painted (`visible`
  false), and its boxes stay in the layout. Inherited, never cleared by a descendant. -/
  clipHidden : Bool := false
  /-- The element's computed opacity clamps to zero. -/
  opacityZero : Bool := false
  /-- The element or an ancestor is completely transparent. This affects paint only. -/
  transparent : Bool := false
  /-- `background-image: url(...)` (CSS Backgrounds 3 §3.3), the first layer's URL as the page
  wrote it after the engine resolved it against its sheet (`WebDocument`); none for `none` or a
  gradient. Not inherited. -/
  backgroundImage : Option String := none
  /-- The decoded image of `backgroundImage` and its paint-table id, when the host gave its
  bytes and they decoded (`WebDocument` sets it after the cascade); `Layout.background` tiles
  it. None: only the colour (and a gradient) is painted, as before. -/
  backgroundBitmap : Option (Nat × Bitmap) := none
  /-- The natural width, height and ratio (width over height) of the background image, any of
  them missing (CSS Images 3 §5.1): an SVG image may have none. None: those of
  `backgroundBitmap`. -/
  backgroundNatural : Option (Option Float × Option Float × Option Float) := none
  backgroundSize : BackgroundSize := .dimensions .auto .auto
  backgroundRepeat : Bool × Bool := (true, true)
  backgroundPositionX : BackgroundOffset := .length (.percent 0)
  backgroundPositionY : BackgroundOffset := .length (.percent 0)
  /-- `background-clip` (CSS Backgrounds 3 §3.7): the box each layer is painted in, as
  0 border box, 1 padding box, 2 content box; one item per comma-separated value. -/
  backgroundClip : List Nat := [0]
  /-- The number of background layers: the comma-separated items of `background-image`
  (CSS Backgrounds 3 §3.1). -/
  backgroundLayers : Nat := 1
  /-- The element's own SVG author winners. The SVG renderer handles paint inheritance. -/
  svgAuthor : List (String × String) := []
  /-- `border-image` (CSS Backgrounds 3 §6); drawn in place of the border style when its
  image decoded. -/
  borderImage : BorderImage := {}
  deriving Repr
instance : Inhabited Computed := ⟨{}⟩
/-- The clip of the final layer, which the background colour uses (CSS Backgrounds 3 §3.7):
the `background-clip` list repeats to the number of layers. -/
def Computed.colorClip (s : Computed) : Nat :=
  s.backgroundClip.getD ((s.backgroundLayers - 1) % max 1 s.backgroundClip.length) 0

/-- Visibility affects both paint and hit testing. Zero opacity only affects paint. -/
def Computed.paintVisible (s : Computed) : Bool := s.visible && !s.transparent

/-- Properties consumed by HTML style/layout, including an embedded SVG root.
The DOM-to-SVG adapter uses this same list to avoid a second interpretation. -/
def htmlProperties : List String :=
  ["display","width","height","margin","padding",
   "margin-top","margin-right","margin-bottom","margin-left",
   "padding-top","padding-right","padding-bottom","padding-left",
   "color","background","background-color","font-size","font-family",
   "line-height","visibility","overflow","text-decoration","text-decoration-line",
   "border","border-width","border-style","border-color",
   "border-spacing","border-collapse","caption-side","vertical-align","table-layout",
   "min-width","max-width","min-height","max-height","object-fit","object-position","text-align",
   "direction","unicode-bidi","background-size","background-repeat",
   "background-position","background-position-x","background-position-y","background-clip"]

/-- Longhands the embedded SVG adapter can pass to the SVG style reader. -/
def svgAuthorProperties : List String :=
  ["fill","stroke","color","fill-opacity","stroke-opacity","stroke-width",
   "stroke-linecap","stroke-linejoin","stroke-miterlimit","fill-rule","stroke-dasharray","stroke-dashoffset",
   "display","visibility","stop-color","stop-opacity","solid-color","solid-opacity","pointer-events","clip-rule",
   "opacity","overflow","width","height","cx","cy","r","rx","ry","x","y",
   "font","font-family","font-size","font-style","font-weight","font-variant","font-stretch","font-size-adjust",
   "font-kerning","font-feature-settings","text-anchor","letter-spacing","word-spacing","writing-mode","direction",
   "unicode-bidi","dominant-baseline","alignment-baseline","baseline-shift","text-decoration","text-rendering",
   "glyph-orientation-vertical","glyph-orientation-horizontal","kerning","line-increment","text-align",
   "display-align","text-transform","white-space"]

/-- CSS Backgrounds 3 §4.3: the computed border width is 0 when the style is none. -/
def Computed.borderEdges (s : Computed) : Edges :=
  let w := s.borderWidth
  let b := s.borderStyles
  ⟨if b.top == .none then 0 else w.top, if b.right == .none then 0 else w.right,
   if b.bottom == .none then 0 else w.bottom, if b.left == .none then 0 else w.left⟩

/-- The style of the first side, of top, right, bottom and left, that has one; `none` when
no side has a border. -/
def Computed.borderStyle (s : Computed) : BorderStyle :=
  (s.borderStyles.toList.find? (· != .none)).getD .none
/-- Whether some side has a border style (it may still be 0 wide). -/
def Computed.hasBorder (s : Computed) : Bool := s.borderStyle != .none
/-- All four sides with the one style `st`. -/
def Computed.withBorderStyle (s : Computed) (st : BorderStyle) : Computed := {s with borderStyles := .all st}

structure Declaration where
  property : String
  value : String
  important : Bool := false
  deriving Repr
/-- Selectors Level 4 location (§8) and user action (§9) pseudo-classes. -/
inductive PseudoClass where | link | visited | anyLink | hover | active
  deriving Repr, BEq
/-- A compound parsed by the full selector grammar inside a host-scoped selector. -/
structure ScopedCompound where
  selector : DOM.Selectors.Complex
  specificity : Nat × Nat × Nat
instance : Repr ScopedCompound := ⟨fun f _ => "scoped compound " ++ repr f.specificity⟩

structure Compound where
  tag : Option String := none
  id : Option String := none
  classes : List String := []
  pseudo : List PseudoClass := []
  /-- `:host` or `:host(compound)` (CSS Scoping 1 §3.2.1): it matches only the shadow host
  of the rule's shadow tree, and the other fields test that host. -/
  host : Bool := false
  /-- The complete predicate when these fields are only a bucket prefilter. -/
  scopeFilter : Option ScopedCompound := none
  deriving Repr
structure Selector where
  /-- Rightmost compound first; ancestors follow. -/
  parts : List Compound
  specificity : Nat × Nat × Nat
  /-- `::slotted(compound)` after the rightmost compound (CSS Scoping 1 §3.2.2): the
  selector matches an element assigned to a slot that `parts` matches. -/
  slotted : Option Compound := none
  /-- A selector beyond compounds and descendant combinators (child and sibling
  combinators, attribute selectors, `:not()`, `:nth-child()` and the rest of Selectors 4
  that `DOM.Selectors` reads): the whole selector, matched by `DOM.Selectors.matchComplex`.
  `parts` then holds one compound with the id, classes and type of the selector's rightmost
  compound: a necessary condition, which puts the rule in a bucket. -/
  complex : Option DOM.Selectors.Complex := none
instance : Repr Selector := ⟨fun s _ =>
  "{ parts := " ++ repr s.parts ++ ", specificity := " ++ repr s.specificity ++ ", slotted := " ++ repr s.slotted ++
    (if s.complex.isSome then ", complex" else "") ++ " }"⟩
/-- A selector that names `:visited` anywhere. Such a rule sets only colours. -/
def Selector.visitedDependent (sel : Selector) : Bool :=
  sel.parts.any (·.pseudo.contains .visited) || (sel.slotted.any (·.pseudo.contains .visited))

/-- The element state the host says (Selectors Level 4 §9.1-§9.2, HTML §4.16.3):
the element the pointer designates, the element being activated (each with its
ancestors), and the hyperlinks whose target is in the session history. -/
structure ElementState where
  hover : Option Nat := none
  active : Option Nat := none
  visited : List Nat := []
  /-- The values of running animations and transitions (`Rendering.Animation`): node,
  longhand, computed value text, and whether a transition gives it. They enter the cascade
  as declarations of their own origins (`animatedIndex`). Empty on a page that animates
  nothing. -/
  animated : List (Nat × String × String × Bool) := []
  deriving Repr, BEq, Inhabited
/-- The reading of one declaration by the property table that does not depend on the style
(`tableStaticRead`), kept with the property and value it was made for, and computed at most
once (a `Thunk`) however many elements the declaration reaches. A memo is used for a
declaration only when its property and value are those of the declaration
(`tableValueM`). `TableMemo.make` is the one constructor. -/
structure TableMemo where
  property : String
  value : String
  result : Thunk (Option String)

instance : Repr TableMemo := ⟨fun m _ => "memo " ++ repr m.property⟩

/-- The longhands of one declaration (`CssValues.expand`), kept with the property and value
they were made for and computed at most once (a `Thunk`). A rule is given its memos when its
sheet is read (`ruleOfLeaf`), so a host that keeps the parsed sheet (the engine keeps each
sheet by its text) keeps the memos too: a declaration is expanded once, however many elements
it reaches and however many cascades follow (issue 1398: 850 expansions, 0.67e9 instructions,
in one script turn of the iPhone app page). A memo is used for a declaration only when its
property and value are those of the declaration (`expandM`). `ExpandMemo.make` is the one
constructor. -/
structure ExpandMemo where
  property : String
  value : String
  result : Thunk (Option (List (String × String)))

instance : Repr ExpandMemo := ⟨fun m _ => "expansion " ++ repr m.property⟩

def ExpandMemo.make (d : Declaration) : ExpandMemo :=
  ⟨d.property, d.value, Thunk.mk fun _ => CssValues.expand d.property d.value⟩

/-- `CssValues.expand d.property d.value`, read from `memo` when `memo` is that of this
property and value; a memo of another declaration is ignored. -/
def expandM (memo : Option ExpandMemo) (d : Declaration) : Option (List (String × String)) :=
  match memo with
  | some m => if m.property == d.property && m.value == d.value then m.result.get
    else CssValues.expand d.property d.value
  | none => CssValues.expand d.property d.value

/-- Kind: equivalence. Says: a memo made by `ExpandMemo.make`, for any declaration, gives the
expansion of `d`. Does not say: that the memo is kept between cascades; that is the host's. -/
theorem expandM_make (d0 d : Declaration) :
    expandM (some (ExpandMemo.make d0)) d = CssValues.expand d.property d.value := by
  unfold expandM ExpandMemo.make
  by_cases h : (d0.property == d.property && d0.value == d.value) = true
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2, Thunk.get]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]

theorem expandM_none (d : Declaration) : expandM none d = CssValues.expand d.property d.value := rfl

-- a memo gives the expansion of its own declaration, and is ignored for another one
#guard let d : Declaration := {property := "margin", value := "1px 2px", important := false}
  expandM (some (ExpandMemo.make d)) d == CssValues.expand "margin" "1px 2px"
  && (expandM (some (ExpandMemo.make d)) {d with value := "3px"}) == CssValues.expand "margin" "3px"
  && (expandM (some (ExpandMemo.make d)) {d with property := "padding"}) == CssValues.expand "padding" "1px 2px"
  && (CssValues.expand "margin" "1px 2px").isSome

structure Rule where
  selectors : List Selector
  declarations : List Declaration
  /-- The shadow root whose style sheet the rule is from (CSS Scoping 1 §3.1); none for
  the document's. -/
  scope : Option Nat := none
  /-- The place of the rule's cascade layer in the layer order of its sheet (CSS Cascade 5
  §6.4, `SheetReader.rankOf`): 0 for a rule in no layer, 1 for the first layer declared. -/
  layer : Nat := 0
  /-- A declaration of the rule is a custom property or mentions `var()`: an element that
  no such rule matches (and whose `style` attribute has none) skips the substitution step
  of `computedFrom`. -/
  usesVars : Bool := false
  /-- A declaration of the rule may be for a flow-relative property (`margin-inline-start`,
  `inline-size`; `CssValues.Logical.mentions`): an element that no such rule matches
  skips the mapping to physical properties in `computedFrom`. -/
  usesLogical : Bool := false
  /-- The selectors of the rule that end in `::before` (CSS Pseudo-Elements 4 §4.1), each
  without the pseudo-element: a selector of the originating element. `selectors` has none
  of them, so the rule matches no element by them; `Generated` gives the pseudo-element
  its box and these rules. -/
  before : List Selector := []
  /-- The same for `::after`. -/
  after : List Selector := []
  /-- The same for `::first-letter` (CSS Pseudo-Elements 4 §2.3); `Generated.firstLetters`
  wraps the first letter of the originating element in an element that has these rules. -/
  firstLetter : List Selector := []
  /-- The table readings of `declarations`, one for each, when there are any (`memoRule`):
  empty for a rule not yet through `ruleEntries`. -/
  memos : Array TableMemo := #[]
  /-- The longhands of `declarations`, one for each (`memoRule`, `ExpandMemo`). -/
  expands : Array ExpandMemo := #[]
  deriving Repr

def attrValue (n : DOM.Node) (key : String) : String :=
  ((n.attrs.find? fun a => a.ns.isNone && a.lname == key).map (·.value)).getD ""
def hasAttribute (n : DOM.Node) (key : String) : Bool :=
  n.attrs.any (fun a => a.ns.isNone && a.lname == key)

private def words (s : String) : List String :=
  (s.replace "\n" " " |>.replace "\t" " " |>.replace "\r" " ").splitOn " " |>.filter (· != "")
/-- Splits `source` at white space outside quotes and parentheses, so that `rgb(0, 0, 255)`
is one value. One pass, no recursion. -/
def topWords (source : String) : List String := Id.run do
  let mut out : Array String := #[]
  let mut item := ""
  let mut depth := 0
  let mut quote : Option Char := none
  for c in source.toList do
    if let some q := quote then
      item := item.push c
      if c == q then quote := none
    else if c == '"' || c == '\'' then
      quote := some c
      item := item.push c
    else if c == '(' then
      depth := depth+1
      item := item.push c
    else if c == ')' then
      depth := depth-1
      item := item.push c
    else if (c == ' ' || c == '\t' || c == '\n' || c == '\r') && depth == 0 then
      if !item.isEmpty then out := out.push item
      item := ""
    else item := item.push c
  if !item.isEmpty then out := out.push item
  return out.toList
#guard topWords "1px  solid rgb(0, 0, 255)" == ["1px","solid","rgb(0, 0, 255)"]
private def ident (s : String) : Bool := !s.isEmpty && s.toList.all (fun c => c.isAlphanum || c == '-' || c == '_')
/-- Splits `source` at the commas outside quotes and parentheses (CSS Syntax 3 §5.3.11,
for a comma-separated list of component values). One pass, no recursion. -/
def splitTopCommas (source : String) : List String := Id.run do
  let mut out : Array String := #[]
  let mut item := ""
  let mut depth := 0
  let mut quote : Option Char := none
  for c in source.toList do
    if let some q := quote then
      item := item.push c
      if c == q then quote := none
    else if c == '"' || c == '\'' then
      quote := some c
      item := item.push c
    else if c == '(' then
      depth := depth+1
      item := item.push c
    else if c == ')' then
      depth := depth-1
      item := item.push c
    else if c == ',' && depth == 0 then
      out := out.push item
      item := ""
    else item := item.push c
  return (out.push item).toList

/-- The generic family keywords of CSS Fonts 4 §2.1 and the CSS-wide keywords, lower case: an
unquoted item spelled so is a keyword, a quoted one a family name (`familyNames`). -/
def genericFamilyKeywords : List String :=
  ["serif","sans-serif","monospace","cursive","fantasy","system-ui","ui-serif","ui-sans-serif",
    "ui-monospace","ui-rounded","math","emoji","fangsong","generic","default","initial","inherit",
    "unset","revert","revert-layer"]

/-- CSS Fonts 4 §2.1 `<family-name>#`: a quoted string, or identifiers separated by
white space (joined by one space). Generic family keywords stay as they are. A quoted
string spelled like a generic or CSS-wide keyword is a family name, not the keyword
(CSS Fonts 4 §5.1: `"monospace"` names a font called monospace), so it keeps its double
quotes and no generic-family test matches it. `none` for a list this profile can not read:
an empty item, a backslash escape, an unclosed quote, or an unquoted item that is not
identifiers. -/
def familyNames (value : String) : Option (List String) := do
  let items ← (splitTopCommas value).mapM fun item => do
    let raw := trim item
    if raw.isEmpty || raw.contains '\\' then none
    if raw.startsWith "\"" || raw.startsWith "'" then
      let q := raw.front
      if raw.length < 2 || !raw.endsWith q.toString then none
      let inner := ((raw.drop 1).dropEnd 1).toString
      if inner.contains q || inner.isEmpty then none
      if genericFamilyKeywords.contains inner.toLower then pure ("\"" ++ inner ++ "\"") else pure inner
    else
      let parts := words raw
      if parts.isEmpty || !parts.all ident then none
      pure (" ".intercalate parts)
  if items.isEmpty then none else some items

/-- The list of `familyNames` as `Computed.fontFamily` holds it: the names joined by
", ". One family stays the name itself, as before. -/
def familyValue (names : List String) : String := ", ".intercalate names

/-- The names of a `Computed.fontFamily` value. -/
def familyList (value : String) : List String :=
  ((value.splitOn ", ").map trim).filter (!·.isEmpty)

private def pseudoClass : String → Option PseudoClass
  | "link" => some .link | "visited" => some .visited | "any-link" => some .anyLink
  | "hover" => some .hover | "active" => some .active | _ => none
private def compoundBody (s : String) : Except String Compound := do
  let chunks := s.toList.foldl (fun (acc : List String) c =>
    if c == '#' || c == '.' || c == ':' then String.singleton c :: acc
    else match acc with | [] => [String.singleton c] | a::rest => (a.push c)::rest) []
  let mut out : Compound := {}
  for chunk in chunks.reverse do
    if chunk.startsWith "#" then
      let value := (chunk.drop 1).toString
      if !ident value || out.id.isSome then throw "unsupported CSS id selector"
      out := {out with id := some value}
    else if chunk.startsWith "." then
      let value := (chunk.drop 1).toString
      if !ident value then throw "unsupported CSS class selector"
      out := {out with classes := value :: out.classes}
    else if chunk.startsWith ":" then
      let some value := pseudoClass ((chunk.drop 1).toString.toLower) | throw s!"unsupported CSS pseudo-class: {chunk}"
      out := {out with pseudo := value :: out.pseudo}
    else if chunk == "*" then pure ()
    else if ident chunk then out := {out with tag := some chunk.toLower}
    else throw s!"unsupported CSS selector: {s}"
  return out
/-- The specificity of a selector of `DOM.Selectors` (Selectors 4 §17): ids; classes,
attributes and pseudo-classes; types and pseudo-elements. `:is()`, `:not()`, `:has()` and the `of`
list of `:nth-child()` count as their most specific argument. The recursion is on the
nesting of the selector (at most `DOM.Selectors.maxNesting`). -/
def complexSpecificity : Nat → DOM.Selectors.Complex → Nat × Nat × Nat
  | 0, _ => (0, 0, 0)
  | fuel + 1, .mk parts =>
    let add := fun (a b : Nat × Nat × Nat) => (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
    let most := fun (l : List DOM.Selectors.Complex) =>
      (l.map (complexSpecificity fuel)).foldl (fun m x =>
        if m.1 < x.1 || (m.1 == x.1 && (m.2.1 < x.2.1 || (m.2.1 == x.2.1 && m.2.2 < x.2.2))) then x else m) (0, 0, 0)
    parts.foldl (fun acc (_, simples) =>
      simples.foldl (fun acc simple => add acc (match simple with
        | .type _ (some _) => (0, 0, 1)
        | .type _ none => (0, 0, 0)
        | .id _ => (1, 0, 0)
        | .cls _ => (0, 1, 0)
        | .attr _ _ _ _ _ _ => (0, 1, 0)
        -- a pseudo-element by name (`::before`) counts once, as its `.never` does
        | .pseudo n => if n.startsWith "::" then (0, 0, 0) else (0, 1, 0)
        | .lang _ => (0, 1, 0)
        | .nth _ _ _ of => add (0, 1, 0) (most (of.getD []))
        | .not l => most l
        | .is l => most l
        | .has l => most l
        -- only made after the specificity is taken (`resolveHas`)
        | .anchors _ => (0, 0, 0)
        | .never => (0, 0, 1))) acc) (0, 0, 0)

/-- The id, classes and type that the rightmost compound of a selector of `DOM.Selectors`
names: an element the selector matches has them (`DOM.Selectors.matchSimple`: the same
attribute, the same white space split, and a lower-case type name is the local name of an
HTML or other element alike). -/
def complexPrefilter : DOM.Selectors.Complex → Compound
  | .mk parts =>
    match parts.getLast? with
    | none => {}
    | some (_, simples) =>
      { id := simples.findSome? fun simple => match simple with
          | .id v => some v
          | _ => none
        classes := simples.filterMap fun simple => match simple with
          | .cls v => some v
          | _ => none
        tag := simples.findSome? fun simple => match simple with
          | .type .default (some n) => if n == n.toLower then some n else none
          | _ => none }

private def scopedCompound (s : String) : Except String Compound :=
  match DOM.Selectors.parse s with
  | some [c@(.mk [(' ', _)])] =>
    .ok { complexPrefilter c with
      scopeFilter := some ⟨c, complexSpecificity DOM.Selectors.maxNesting c⟩ }
  | _ => .error s!"unsupported CSS compound: {s}"

private def compound (s : String) (contextual : Bool) : Except String Compound := do
  if s == ":host" then return {host := true}
  let parseBody := fun body => match compoundBody body with
    | .error message => if contextual then scopedCompound body else .error message
    | .ok fields => .ok fields
  if s.startsWith ":host(" && s.endsWith ")" then
    let inner ← parseBody ((s.drop 6).dropEnd 1).toString
    return {inner with host := true}
  parseBody s

private def compoundSpecificity (n : Nat × Nat × Nat) (p : Compound) : Nat × Nat × Nat :=
  let (ids, classes, tags) := match p.scopeFilter with
    | some f => f.specificity
    | none => (if p.id.isSome then 1 else 0, p.classes.length + p.pseudo.length,
        if p.tag.isSome then 1 else 0)
  (n.1 + ids, n.2.1 + classes + (if p.host then 1 else 0), n.2.2 + tags)

/-- A selector that the compound grammar below does not read, through `DOM.Selectors`. -/
private def complexSelector (s : String) : Except String Selector :=
  match DOM.Selectors.parse s with
  | some [c] =>
    .ok { parts := [complexPrefilter c], specificity := complexSpecificity DOM.Selectors.maxNesting c, complex := some c }
  | _ => .error s!"unsupported CSS selector: {s}"

private def compoundSelector (s : String) (contextual : Bool := false) : Except String Selector := do
  let ws := if contextual then topWords (trim s) else words (trim s)
  -- `::slotted(compound)` ends the last compound (CSS Scoping 1 §3.2.2).
  let (ws, slotted) ← match ws.getLast? with
    | some w =>
      match w.splitOn "::slotted(" with
      | [before, inner] => do
        if !inner.endsWith ")" then throw "unsupported ::slotted() selector"
        let c ← compoundBody (inner.dropEnd 1).toString
        pure (ws.dropLast ++ [if before.isEmpty then "*" else before], some c)
      | _ => pure (ws, none)
    | none => pure (ws, none)
  let parts ← ws.mapM (compound · contextual)
  if contextual && !(parts.any (·.host)) then throw "expected a shadow host selector"
  if parts.isEmpty || parts.length > 16 then throw "CSS selector exceeds supported depth"
  let specificity := (parts ++ slotted.toList).foldl compoundSpecificity (0,0,0)
  -- `::slotted` is a pseudo-element: one more in the last count.
  let specificity := if slotted.isSome then (specificity.1, specificity.2.1, specificity.2.2 + 1) else specificity
  return {parts := parts.reverse, specificity, slotted}

/-- One selector of a rule: the compound grammar of this profile (which has the dynamic
pseudo-classes and the shadow tree selectors), else all of what `DOM.Selectors` reads. -/
private def selector (s : String) : Except String Selector :=
  match compoundSelector s with
  | .ok sel => .ok sel
  | .error _ =>
    if s.contains ":host" then
      match compoundSelector s true with
      | .ok sel => .ok sel
      | .error _ => complexSelector s
    else complexSelector s

/-- A selector that ends in the pseudo-element `::before` or `::after` (`:before` and
`:after` too: CSS 2.1 §5.12.3), split: the selector of the originating element, and
whether the pseudo-element is `::before`. A pseudo-element alone, or after a combinator,
stands on `*`. `none` for any other selector. -/
def generatedSelector (s : String) : Option (String × Bool) :=
  let t := trim s
  let low := t.toLower
  let split := fun (n : Nat) (before : Bool) =>
    let base := (t.dropEnd n).toString
    let bare := match base.toList.getLast? with
      | none => true
      | some c => c == ' ' || c == '>' || c == '+' || c == '~' || c == '\t' || c == '\n'
    some ((if bare then base ++ "*" else base), before)
  if low.endsWith "::before" then split 8 true
  else if low.endsWith "::after" then split 7 false
  else if low.endsWith ":before" then split 7 true
  else if low.endsWith ":after" then split 6 false
  else none

/-- A selector that ends in `::first-letter` (or CSS 2's `:first-letter`): the selector of
its originating element. -/
def firstLetterSelector (s : String) : Option String :=
  let t := trim s
  let low := t.toLower
  let split := fun (n : Nat) =>
    let base := (t.dropEnd n).toString
    let bare := match base.toList.getLast? with
      | none => true
      | some c => c == ' ' || c == '>' || c == '+' || c == '~' || c == '\t' || c == '\n'
    some (if bare then base ++ "*" else base)
  if low.endsWith "::first-letter" then split 14
  else if low.endsWith ":first-letter" then split 13
  else none

#guard firstLetterSelector "p::first-letter" == some "p"
#guard firstLetterSelector "div:first-letter" == some "div"
#guard firstLetterSelector "::first-letter" == some "*"
#guard firstLetterSelector "p::before" == none

private def radiusNames : List String :=
  ["border-top-left-radius", "border-top-right-radius", "border-bottom-right-radius", "border-bottom-left-radius"]

private def specifiedRadii (value : String) : Option (List (String × String)) := do
  let _ ← CssValues.specified "border-radius" value
  let components := (CssValues.stripWs (CssValues.CV.parse value)).map fun v => CssValues.serialize [v]
  let horizontal := components.takeWhile (· != "/")
  let axes ← match components.drop horizontal.length with
    | [] => some horizontal
    | "/" :: vertical => some vertical
    | _ => none
  let (a,b,c,d) ← CssValues.expand4 horizontal
  let (e,f,g,h) ← CssValues.expand4 axes
  return [a,b,c,d].zip [e,f,g,h]

#guard specifiedRadii "10% 20% / 4px 8px 12px" ==
  some [("10%","4px"),("20%","8px"),("10%","12px"),("20%","8px")]
#guard (specifiedRadii "10px / -1px").isNone

/-- The longhands that a side shorthand read by this profile sets, in the order of its
values: the four sides of `margin`, `padding` and `inset`, the two sides of a
flow-relative shorthand of one axis (`margin-block`, `padding-inline`, `inset-block`;
`CssValues.Logical.pair`), or the two axes of `background-position`. -/
def sidesOf (property : String) : List String :=
  if property == "margin" || property == "padding" then ["top","right","bottom","left"].map (property ++ "-" ++ ·)
  else if property == "inset" then ["top","right","bottom","left"]
  else if property == "background-position" then ["background-position-x","background-position-y"]
  else if property == "text-wrap" then ["text-wrap-mode","text-wrap-style"]
  else if property == "border-radius" then radiusNames
  else match CssValues.Logical.pair property with
    | some (a, b) => [a, b]
    | none => []

/-- The longhand declarations of a side shorthand: one to four values for four sides (CSS
Box 4 §3.2), one or two for the two sides of an axis (CSS Logical 1 §4.2). The values are
the component values: `calc(1px + 2px)` and `var(--a, 1px 2px)` are one each.
`background-position` uses the shared property grammar. -/
def expandSides (property value : String) (important : Bool) : List Declaration :=
  if property == "border-radius" then
    if CssValues.cssWide.contains (trim value).toLower then
      radiusNames.map fun name => ⟨name,value,important⟩
    else
      (radiusNames.zip ((specifiedRadii value).getD [])).map fun (name,(x,y)) =>
        ⟨name,if x == y then x else x ++ " " ++ y,important⟩
  else if property == "background-position" || property == "text-wrap" then
    ((CssValues.expand property value).getD []).filterMap fun (name, v) =>
      if name == property then none else some ⟨name,v,important⟩
  else
    let names := sidesOf property
    let each := match names.length, SheetReader.splitWords value with
      | 4, [a] => [a,a,a,a]
      | 4, [a,b] => [a,b,a,b]
      | 4, [a,b,c] => [a,b,c,b]
      | 4, [a,b,c,d] => [a,b,c,d]
      | 2, [a] => [a,a]
      | 2, [a,b] => [a,b]
      | _, _ => []
    (names.zip each).map fun (name, v) => ⟨name,v,important⟩

/-- The longhands of a `font` shorthand that this profile has (size, family, line height),
each with its canonical specified value; none when the value is not a `font` value or is a
system font. -/
def fontLonghands (value : String) (important : Bool) : List Declaration :=
  match CssValues.expand "font" value with
  | some ls => ["font-size", "font-family", "line-height", "font-weight", "font-style"].filterMap fun n =>
      (ls.lookup n).map fun v => (⟨n, v, important⟩ : Declaration)
  | none => []

/-- The URL of the first `url(...)` of a value (CSS Values 4 §4.5: unquoted, or a quoted
string), as written; none when the value has none or it is not closed. Case is kept. -/
def firstUrl? (value : String) : Option String := do
  let parts := value.toLower.splitOn "url("
  if parts.length < 2 then none
  let at_ := parts.head!.length
  let rest := ((value.toList.drop (at_+4)).dropWhile Char.isWhitespace)
  match rest with
  | [] => none
  | q :: more =>
    if q == '"' || q == '\'' then
      let inner := more.takeWhile (· != q)
      if inner.length == more.length then none
      some (String.ofList inner)
    else
      let inner := rest.takeWhile (· != ')')
      if inner.length == rest.length then none
      let url := String.ofList (inner.reverse.dropWhile Char.isWhitespace).reverse
      if url.isEmpty then none else some url

/-- The text inside the first `linear-gradient(` ... `)` of a value, to its matching
parenthesis; none when the value has none. -/
def gradientArgs (value : String) : Option String := do
  let lower := value.toLower
  let parts := lower.splitOn "linear-gradient("
  -- `repeating-linear-gradient` is not read: its stops repeat
  if parts.length < 2 || (parts.head!.endsWith "repeating-") then none
  let rest := (parts.drop 1).foldl (fun acc p => if acc.isEmpty then p else acc ++ "linear-gradient(" ++ p) ""
  let mut depth := 1
  let mut out := ""
  for c in rest.toList do
    if c == '(' then depth := depth+1
    if c == ')' then
      depth := depth-1
      if depth == 0 then return out
    out := out.push c
  none

/-- The words of a `border-image` value, with `/` a word of its own outside a `url()`. -/
def borderImageWords (value : String) : List String :=
  (topWords value).flatMap fun w =>
    if w.toLower.startsWith "url(" || !w.contains '/' then [w] else
    let parts := w.splitOn "/"
    (parts.zipIdx.flatMap fun (p,i) => (if i == 0 then [] else ["/"]) ++ (if p.isEmpty then [] else [p]))

/-- The longhands of a `border-image` value (CSS Backgrounds 3 §6.7) as text, the omitted parts at
their initial values, so that the cascade keeps one winner for each longhand in source order; a
CSS-wide keyword is that keyword on each. None for a value with more than two slashes. -/
def borderImageLonghands (value : String) : Option (List (String × String)) := Id.run do
  let names := ["border-image-source","border-image-slice","border-image-width","border-image-outset","border-image-repeat"]
  if CssValues.cssWide.contains (trim value).toLower then return some (names.map fun n => (n,(trim value).toLower))
  let mut source := "none"
  let mut group := 0
  let mut slice : List String := []
  let mut width : List String := []
  let mut outset : List String := []
  let mut modes : List String := []
  for w in borderImageWords value do
    let t := (trim w).toLower
    if w == "/" then group := group+1
    else if t.startsWith "url(" || t == "none" then source := w
    else if ["stretch","repeat","round","space"].contains t then modes := modes ++ [w]
    else if t == "fill" then slice := slice ++ [w]
    else if group == 0 then slice := slice ++ [w]
    else if group == 1 then width := width ++ [w]
    else outset := outset ++ [w]
  if group > 2 then return none
  let join := fun (l : List String) (initial : String) => if l.isEmpty then initial else " ".intercalate l
  return some [("border-image-source",source),("border-image-slice",join slice "100%"),
    ("border-image-width",join width "1"),("border-image-outset",join outset "0"),("border-image-repeat",join modes "stretch")]

/-- The initial values of the border image longhands: what the `border` shorthand sets (CSS
Backgrounds 3 §4.4). -/
def borderImageInitial : List (String × String) :=
  [("border-image-source","none"),("border-image-slice","100%"),("border-image-width","1"),
   ("border-image-outset","0"),("border-image-repeat","stretch")]

/-- The flow-relative border side shorthands (CSS Logical 1 §4.4) and the sides each sets:
`border-block-start` sets one side, `border-block` both sides of its axis; [] for any other
name. -/
def logicalBorderSides (name : String) : List String :=
  match name with
  | "border-block-start" | "border-block-end" | "border-inline-start" | "border-inline-end" => [name]
  | "border-block" => ["border-block-start", "border-block-end"]
  | "border-inline" => ["border-inline-start", "border-inline-end"]
  | _ => []

/-- The declarations of this profile for declarations as written (`SheetReader.Decl`):
side shorthands as their longhands (`expandSides`), `background` as the colour, the layout
shorthands (`flex`, `flex-flow`, `gap`, `place-*`) as their longhands, so the cascade
orders them. -/
def declarationsOf (ds : List SheetReader.Decl) : List Declaration :=
  ds.foldr (fun d acc =>
    let key := d.name
    let whole : Declaration := ⟨key,d.value,d.important⟩
    -- `background` is also its colour, `background-color`, which this profile reads (`apply`,
    -- `tableDeclaration`); the shorthand stays for getComputedStyle's other longhands
    -- and its image. A CSS-wide keyword applies to the image longhand too.
    if key == "background" then
      let wide := CssValues.cssWide.contains (trim d.value).toLower
      let image := if wide || (gradientArgs d.value).isSome || (firstUrl? d.value).isSome then d.value else "none"
      let expanded := CssValues.expand key d.value
      let rasterPlacement : List Declaration := ["background-size", "background-repeat", "background-clip",
        "background-position-x", "background-position-y"].filterMap fun name =>
        (expanded.bind (·.lookup name)).map fun value => ⟨name,value,d.important⟩
      (⟨"background-color",d.value,d.important⟩ : Declaration) :: ⟨"background-image",image,d.important⟩ ::
        rasterPlacement ++ (whole :: acc) else
    -- `border-image` as its longhands, and the `border` shorthand resetting them (CSS Backgrounds 3
    -- §4.4, §6.7), each winning in source order like any longhand
    if key == "border-image" && !CssVars.mentions d.value then
      match borderImageLonghands d.value with
      | some ls => (ls.map fun (k,v) => (⟨k,v,d.important⟩ : Declaration)) ++ acc
      | none => acc else
    if key == "border" && !CssVars.mentions d.value then
      (borderImageInitial.map fun (k,v) => (⟨k,v,d.important⟩ : Declaration)) ++ (whole :: acc) else
    if (key == "background-position" || key == "text-wrap" || key == "border-radius") && !CssVars.mentions d.value then
      expandSides key d.value d.important ++ acc else
    -- a side's border shorthand as that side's width, style and colour (CSS Backgrounds 3 §4.4),
    -- the flow-relative sides too (CSS Logical 1 §4.4: `border-inline-start` ... as their
    -- flow-relative longhands, which the cascade maps to a physical side; `border-block` and
    -- `border-inline` set both sides of the axis). Before 2026-12-07 a flow-relative border
    -- shorthand was kept whole, mapped to `border-left` after the cascade and never expanded,
    -- so `.toc > ul {border-inline-start: solid 3px}` (www.w3.org) drew no border.
    if (["border-top", "border-right", "border-bottom", "border-left"].contains key ||
        logicalBorderSides key != []) && !CssVars.mentions d.value then
      let expanded : Option (List (String × String)) :=
        if logicalBorderSides key == [] then CssValues.expand key d.value
        else (CssValues.expand "border-top" d.value).map fun ls =>
          (logicalBorderSides key).flatMap fun side => ls.map fun (n, v) => (side ++ (n.drop 10).toString, v)
      match expanded with
      | some ls =>
        -- CSS Backgrounds 3 §4.3: with style `none` or `hidden` the side's computed width is 0,
        -- whatever width the shorthand gives (its initial `medium`, 3 px, since border widths
        -- are read in every unit: `borderWidthPx`).
        let hidden := ls.any fun (n, v) => n.endsWith "-style" && ["none","hidden"].contains (trim v).toLower
        let ls := if hidden then ls.map (fun (n, v) => if n.endsWith "-width" then (n, "0") else (n, v)) else ls
        (ls.map fun (n, v) => (⟨n, v, d.important⟩ : Declaration)) ++ acc
      | none => acc
    else
    -- a side shorthand that mentions `var()` is kept whole: its sides are known only
    -- after substitution (`computedFrom`)
    if (key == "margin" || key == "padding" || key == "inset" || CssValues.Logical.mentions key) &&
        !CssVars.mentions d.value then
      match expandSides key d.value d.important with
      | [] => if key == "margin" || key == "padding" then acc else whole :: acc
      | sides => sides ++ acc
    else if key == "font" && d.value.utf8ByteSize ≤ 14 &&
        ["inherit","initial","unset","revert","revert-layer"].contains (trim d.value).toLower then
      -- a CSS-wide keyword on the shorthand is that keyword on each longhand the profile has
      ["font-size","font-family","line-height","font-weight","font-style"].map (fun name => (⟨name,d.value,d.important⟩ : Declaration)) ++ acc
    else if key == "font" && !CssVars.mentions d.value then
      -- the `font` shorthand (CSS Fonts 4 §2.8) as the longhands this profile has, and
      -- whole for getComputedStyle's other longhands (`font-weight` ...); a system font
      -- (`caption` ...) is kept whole and not read
      match fontLonghands d.value d.important with
      | [] => whole :: acc
      | ls => whole :: ls ++ acc
    else match layoutShorthand key d.value with
      | some longhands => longhands.map (fun (k,v) => (⟨k,v,d.important⟩ : Declaration)) ++ acc
      | none =>
        -- `grid`, `grid-template`, `grid-area`, `grid-row`, `grid-column`: their longhands
        -- (one that mentions `var()` is kept whole)
        match (if CssVars.mentions d.value then none else gridShorthand key d.value) with
        | some longhands => longhands.map (fun (k,v) => (⟨k,v,d.important⟩ : Declaration)) ++ acc
        | none => whole :: acc) []

-- Flow-relative border side shorthands become their flow-relative longhands (issue 1473:
-- www.w3.org `.toc > ul {border-inline-start: solid 3px #005a9c}` drew no border).
#guard (declarationsOf [{name := "border-inline-start", value := "solid 3px #005a9c"}]).map (fun d => (d.property, d.value)) ==
  [("border-inline-start-width", "3px"), ("border-inline-start-style", "solid"), ("border-inline-start-color", "rgb(0, 90, 156)")]
#guard (declarationsOf [{name := "border-block", value := "solid 2px red"}]).map (·.property) ==
  ["border-block-start-width", "border-block-start-style", "border-block-start-color",
   "border-block-end-width", "border-block-end-style", "border-block-end-color"]
#guard (declarationsOf [{name := "border-block-end", value := "none"}]).map (fun d => (d.property, d.value)) ==
  [("border-block-end-width", "0"), ("border-block-end-style", "none"), ("border-block-end-color", "currentcolor")]
#guard (declarationsOf [{name := "border-left", value := "red solid"}]).map (·.property) ==
  ["border-left-width", "border-left-style", "border-left-color"]

/-- A declaration that is a custom property or mentions `var()`. -/
def Declaration.usesVars (d : Declaration) : Bool :=
  d.property.startsWith "--" || CssVars.mentions d.value

/-- A winning declaration with its `var()` references replaced by the element's custom
properties, as the declaration of longhand `key`: a side shorthand kept whole (`sidesOf`)
gives its side `key` after substitution. `none`: invalid at computed-value time (CSS Variables 1
§3.1), so the property is as if not declared. -/
def substituted (vars : CssVars.Vars) (key : String) (d : Declaration) : Option Declaration :=
  if !CssVars.mentions d.value then (if d.property == key then some d else none)
  else match vars.apply d.value with
    | none => none
    | some value =>
      if d.property == key then some {d with value}
      else (expandSides d.property value d.important).find? (·.property == key)

/-- A declaration with no `var()` is not changed by substitution. -/
theorem substituted_plain (vars : CssVars.Vars) (d : Declaration) (h : CssVars.mentions d.value = false) :
    substituted vars d.property d = some d := by
  simp [substituted, h]

/-- The declarations of a declaration list (a `style` attribute), split as CSS Syntax 3
says (`SheetReader.splitDecls`: a `;` in a string, a `url()` or a block ends nothing).
A declaration this profile can not read is dropped later (`applyOrKeep`); the others
stand. -/
def declarations (s : String) : Except String (List Declaration) :=
  .ok (declarationsOf (SheetReader.splitDecls s))

/-- A media query list of `@media` (Media Queries Level 4 §2) holds for the media
type `medium` when one of its queries is that type or `all`, with an optional
`only`. A query with a media feature, `not`, or `and` is not read by this profile,
and so does not hold. -/
def mediaMatches (medium queries : String) : Bool :=
  (queries.splitOn ",").any fun query =>
    let words := ((trim query).toLower.splitOn " ").filter (· != "")
    let words := if words.head? == some "only" then words.drop 1 else words
    match words with
    | [kind] => kind == medium || kind == "all"
    | _ => false

/-- The most bytes of a sheet text that are read: 8 MiB. The text of all the sheets of a
document is read as one (`WebDocument.sheetSource`), and a large site's sheets are a few
hundred kilobytes to a few megabytes. The bound keeps the cost of a hostile page's sheet
finite; what is past it is not read. -/
def maxSheetBytes : Nat := 8388608

/-- The leaves of a sheet text (`SheetReader.read`), with `@supports` conditions answered
by the property table (`CssSupports.ruleHolds`). -/
def sheetLeaves (source : String) : Array SheetReader.Leaf :=
  SheetReader.read CssSupports.ruleHolds
    (if source.utf8ByteSize ≤ maxSheetBytes then source else (source.take maxSheetBytes).toString)

/-- A style rule of a sheet with the query lists of the `@media` rules around it, innermost
first (none outside one): the rule applies when every list holds. -/
abbrev RawRule := List String × Rule

/-- The style rule of a leaf of a sheet. A rule with a selector this profile can not read
is dropped whole, as CSS drops an invalid selector list. -/
def ruleOfLeaf (leaf : SheetReader.Leaf) : Option Rule :=
  if !leaf.kind.isEmpty then none
  else
    -- each selector with the pseudo-element it ends in: `none`, `::before`, `::after`
    let texts := (splitTopCommas leaf.prelude).map fun s => match generatedSelector s with
      | some (base,before) => (base,some (if before then 0 else 1))
      | none => match firstLetterSelector s with
        | some base => (base,some 2)
        | none => (s,none)
    match texts.mapM (fun t => selector t.1) with
    | .ok all =>
      let tagged := all.zip (texts.map (·.2))
      let pick := fun (which : Option Nat) => tagged.filterMap fun (sel,w) => if w == which then some sel else none
      let declarations := declarationsOf leaf.decls
      let usesVars := declarations.any (·.usesVars)
      let usesLogical := declarations.any fun d => CssValues.Logical.mentions d.property
      -- the expansions are made here, with the rule, so a host that keeps the parsed sheet
      -- keeps them (`ExpandMemo`)
      some {selectors := pick none, before := pick (some 0), after := pick (some 1), firstLetter := pick (some 2),
            declarations, layer := leaf.rank, usesVars, usesLogical,
            expands := declarations.toArray.map ExpandMemo.make}
    | .error _ => none

/-- The rules of a sheet, each with the query lists of the `@media` rules it is in, before
any media environment is read: what `parseInRaw` filters. Read by `SheetReader`: rules in
`@media` (nested too), in `@supports` when the condition holds, in `@layer` (with the
layer's place in the layer order), and nested style rules; `@container`, `@scope` and
`@starting-style` blocks are skipped. -/
def parseRaw (source : String) : Except String (List RawRule) :=
  .ok ((sheetLeaves source).toList.filterMap fun leaf => (ruleOfLeaf leaf).map fun rule => (leaf.media,rule))

/-- The rules of `parseRaw` that hold in the media environment `env`: those outside an
`@media` block or in blocks whose query lists all hold. A relayout at another width needs
only this step; a host may keep what `parseRaw` read (realperf: reading Wikipedia's sheets
again was 30 ms of each relayout). -/
def parseInRaw (env : MediaQuery.Env) (raw : List RawRule) : List Rule :=
  raw.filterMap fun (queries,rule) => if queries.all (MediaQuery.applies env) then some rule else none

/-- Rules of a sheet in the media environment `env` (`MediaQuery.Env`: the media type,
and the viewport and colour scheme when the host gives them), with the media conditions
tested before a rule's selectors are read. A list that `MediaQuery` can not read does not
hold. Agrees with `parseIn` (`parseInBlocks_eq`). -/
def parseInBlocks (env : MediaQuery.Env) (source : String) : Except String (List Rule) :=
  .ok ((sheetLeaves source).toList.filterMap fun leaf =>
    if leaf.media.all (MediaQuery.applies env) then ruleOfLeaf leaf else none)

/-- Rules of a sheet in the media environment `env`: `parseRaw`, then `parseInRaw`. -/
def parseIn (env : MediaQuery.Env) (source : String) : Except String (List Rule) := do
  return parseInRaw env (← parseRaw source)

/-- Reading the rules and then filtering by the media conditions (`parseIn`, what a host
that keeps the read sheet does) gives the rules of filtering first (`parseInBlocks`). -/
theorem parseInBlocks_eq (env : MediaQuery.Env) (source : String) :
    parseIn env source = parseInBlocks env source := by
  simp only [parseIn, parseRaw, parseInRaw, parseInBlocks, bind, Except.bind, pure, Except.pure]
  congr 1
  rw [List.filterMap_filterMap]
  congr 1
  funext leaf
  cases h : ruleOfLeaf leaf <;> simp [Option.bind]

/-- Rules of a sheet for the media type `medium` ("screen" or "print") with no viewport:
an `@media` query with a width or colour-scheme feature does not hold. -/
def parseFor (medium source : String) : Except String (List Rule) := parseIn {medium} source

/-- The descriptor blocks of the `@font-face` rules of a sheet (CSS Fonts 4 §4.1), in
order: those outside `@media`, and those in `@media` blocks whose query lists hold in `env`
(by default the media type `medium` with no viewport). -/
def fontFaceBlocks (medium source : String) (env : MediaQuery.Env := {medium}) : List String :=
  (sheetLeaves source).toList.filterMap fun leaf =>
    if leaf.kind == "font-face" && leaf.media.all (MediaQuery.applies env) then some leaf.body else none

/-- `id` is `target` or one of its ancestors. The walk is bounded by the arena size. -/
def inclusiveAncestor (dom : Dom) (id : Nat) : Nat → Option Nat → Bool
  | 0, _ => false
  | _+1, none => false
  | f+1, some at_ => at_ == id || inclusiveAncestor dom id f (dom.get at_).parent

/-- HTML §4.16.3: an `a` or `area` element with an `href` attribute is a hyperlink. -/
def isHyperlink (n : DOM.Node) : Bool :=
  (n.lname == "a" || n.lname == "area") && hasAttribute n "href"

private def pseudoMatches (dom : Dom) (state : ElementState) (id : Nat) (n : DOM.Node) : PseudoClass → Bool
  | .anyLink => isHyperlink n
  | .link => isHyperlink n && !state.visited.contains id
  | .visited => isHyperlink n && state.visited.contains id
  | .hover => inclusiveAncestor dom id (dom.size+1) state.hover
  | .active => inclusiveAncestor dom id (dom.size+1) state.active

/-- The rules of a sheet on a screen. -/
def parse (source : String) : Except String (List Rule) := parseFor "screen" source

/-- What the matcher reads of an element besides its tag and pseudo-classes: its class
words and its `id` attribute. `ElemKey.read` reads them from the node; a cascade reads
them once per element (`ElemKeys`), not once per element and rule (realperf, record
docs/designissues/2026-11-09-real-site-layout-speed.md: splitting `class` for every
element and rule was 95% of a Wikipedia layout). -/
structure ElemKey where
  classes : List String := []
  id : String := ""
  /-- The ancestor filter of the element (`ancOf`): empty when none was made, which stands
  for every key (`ancAdmits`). The matcher of compounds reads only `classes` and `id`. -/
  anc : Array Nat := #[]
  deriving Inhabited
def ElemKey.read (n : DOM.Node) : ElemKey := { classes := words (attrValue n "class"), id := attrValue n "id" }
/-- The keys of each node, read from the arena when asked: the reference. -/
def readKeys (dom : Dom) : Nat → ElemKey := fun i => ElemKey.read (dom.get i)

/-! ### The ancestor filter

A selector with a descendant or child combinator names keys (type, `id`, classes) that an
ancestor of the element must have. Most elements of a real page lack the ancestor that a
rule names (Wikipedia's `.ns-100 .mw-parser-output :not(.notheme)` is tried on every
element), and the matcher then walks to the root before it fails. As browsers do (an
ancestor Bloom filter), each element has a bit set of the keys of its ancestors
(`ancOf`, held in `ElemKey.anc`), and a selector is tried only when each key that it
requires of an ancestor (`Selector.need`) is in the set. A key that is not in the set is
not on any ancestor, so the selector does not match; a key that is in it by a hash
collision costs one matcher call, as before (`ancAdmits`). The filter is a necessary
condition only: `RuleIndex.matched_eq_plain` is its equivalence with the plain matcher. -/

/-- The bit slots of a filter: 9 words of 60 bits. -/
def ancSlots : Nat := 540
/-- The bit of a key: its slot, `String.hash s % ancSlots`, taken in `UInt64`. The filter reads a
key only through `b % ancSlots` (`ancTest`, `ancSet`), so the bits are those of the full hash;
the key is below 540 and a scalar. The full hash as a `Nat` is above 2^63 - 1 for half of all
keys: a big number, and each `%` on it was a library call (`lean_nat_big_mod`: 908,710 calls and
822 M instructions in one render call with a new layout, issue
https://github.com/danbri/factoidal-core/issues/1395). -/
def ancBit (s : String) : Nat := (String.hash s % ancSlots.toUInt64).toNat
/-- Whether the filter has the bit of a key. -/
def ancTest (anc : Array Nat) (b : Nat) : Bool :=
  (anc.getD ((b % ancSlots) / 60) 0).testBit ((b % ancSlots) % 60)
/-- The filter with the bit of a key set. -/
def ancSet (anc : Array Nat) (b : Nat) : Array Nat :=
  anc.set! ((b % ancSlots) / 60) (anc.getD ((b % ancSlots) / 60) 0 ||| (1 <<< ((b % ancSlots) % 60)))
/-- A selector is tried on an element when the element's filter has each key `need`, or when
the element has no filter. -/
def ancAdmits (anc : Array Nat) (need : List Nat) : Bool := anc.isEmpty || need.all (ancTest anc)

/-- The keys that a node gives to the filters of its descendants: its type (`lname`), its `id`
and its classes as the compound matcher reads them, and the classes and `id` values that
`DOM.Selectors` reads (white space as in HTML, and every `id` attribute). -/
def ownOf (n : DOM.Node) : List Nat :=
  let k := ElemKey.read n
  -- the lower-case name too: in an HTML document a type selector matches an HTML element
  -- with no regard to ASCII case (`DOM.Selectors.htmlOf`), and a script can give an HTML
  -- element a name with capitals (`createElementNS`)
  ancBit n.lname :: ancBit (DOM.Selectors.lowerAscii n.lname) :: ancBit k.id :: k.classes.map ancBit ++
    (DOM.Selectors.wsSplit (attrValue n "class")).map ancBit ++
    n.attrs.toList.filterMap fun a => if a.ns.isNone && a.lname == "id" then some (ancBit a.value) else none

/-- The filter of an element whose parent chain starts at `start`: the keys of every ancestor
(`own`). When the chain is longer than the fuel (a cycle), the empty filter, which admits all. -/
def ancWalk (dom : Dom) (own : Nat → List Nat) : Nat → Option Nat → Array Nat → Array Nat
  | 0, some _, _ => #[]
  | _, none, acc => acc
  | f+1, some p, acc => ancWalk dom own f (dom.get p).parent ((own p).foldl ancSet acc)

/-- The filter of element `i`; none for a node that is no element. -/
def ancOf (dom : Dom) (own : Nat → List Nat) (i : Nat) : Array Nat :=
  if (dom.get i).type == .element then
    ancWalk dom own (dom.size + 1) (dom.get i).parent (Array.replicate 9 0)
  else #[]

/-- The keys that each node of an arena gives to its descendants, made once. -/
def ownTable (dom : Dom) : Array (List Nat) := dom.nodes.map ownOf
/-- The keys of node `p`: from the table, or made (a node outside the table). -/
def ownGet (t : Array (List Nat)) (dom : Dom) (p : Nat) : List Nat :=
  match t[p]? with
  | some l => l
  | none => ownOf (dom.get p)

/-- The keys that a selector's compounds require of the ancestors of the element: each
compound after the rightmost. -/
def needOfCompound (c : Compound) : List Nat :=
  (c.tag.toList ++ c.id.toList ++ c.classes).map ancBit

/-- The id, classes and lower-case type of a compound of `DOM.Selectors`, outside `:not()`,
`:is()` and the other functional pseudo-classes. -/
def needSimples : List DOM.Selectors.Simple → List Nat
  | [] => []
  | .cls v :: r => ancBit v :: needSimples r
  | .id v :: r => ancBit v :: needSimples r
  | .type _ (some n) :: r =>
    if DOM.Selectors.lowerAscii n == n then ancBit n :: needSimples r else needSimples r
  | _ :: r => needSimples r

/-- The keys that the compounds of a complex selector require of ancestors. `parts` is the
subject first, each with the combinator between it and the part on its left
(`DOM.Selectors.matchFrom`); a part is an ancestor of the subject while the combinators
before it are descendant or child combinators. -/
def needChain : List (Char × List DOM.Selectors.Simple) → List Nat
  | [] => []
  | (comb, _) :: rest =>
    if comb == ' ' || comb == '>' then
      (match rest with
       | [] => []
       | (_, c) :: _ => needSimples c ++ needChain rest)
    else []

/-- `needSimples` in reverse order onto `acc`, as a loop: one frame for any number of simple
selectors. -/
def needSimplesRev : List DOM.Selectors.Simple → List Nat → List Nat
  | [], acc => acc
  | .cls v :: r, acc => needSimplesRev r (ancBit v :: acc)
  | .id v :: r, acc => needSimplesRev r (ancBit v :: acc)
  | .type _ (some n) :: r, acc =>
    if DOM.Selectors.lowerAscii n == n then needSimplesRev r (ancBit n :: acc) else needSimplesRev r acc
  | _ :: r, acc => needSimplesRev r acc

theorem needSimplesRev_eq : ∀ (xs : List DOM.Selectors.Simple) (acc : List Nat),
    needSimplesRev xs acc = (needSimples xs).reverse ++ acc
  | [], _ => rfl
  | s :: r, acc => by
    have ih := needSimplesRev_eq r
    cases s
    case type ns o =>
      cases o with
      | none => simp [needSimplesRev, needSimples, ih]
      | some n =>
        by_cases h : DOM.Selectors.lowerAscii n == n <;> simp [needSimplesRev, needSimples, h, ih]
    all_goals simp [needSimplesRev, needSimples, ih]

/-- `needSimples` as a loop (`needSimples_eq_loop` is the `@[csimp]` equation). -/
def needSimplesLoop (xs : List DOM.Selectors.Simple) : List Nat := (needSimplesRev xs []).reverse

@[csimp] theorem needSimples_eq_loop : @needSimples = @needSimplesLoop := by
  funext xs; simp [needSimplesLoop, needSimplesRev_eq]

/-- `needChain` in reverse order onto `acc`, as a loop: one frame for any number of compounds. -/
def needChainRev : List (Char × List DOM.Selectors.Simple) → List Nat → List Nat
  | [], acc => acc
  | (comb, _) :: rest, acc =>
    if comb == ' ' || comb == '>' then
      match rest with
      | [] => acc
      | (_, c) :: _ => needChainRev rest (needSimplesRev c acc)
    else acc

theorem needChainRev_eq : ∀ (ps : List (Char × List DOM.Selectors.Simple)) (acc : List Nat),
    needChainRev ps acc = (needChain ps).reverse ++ acc
  | [], _ => rfl
  | (comb, _) :: rest, acc => by
    have ih := needChainRev_eq rest
    by_cases h : (comb == ' ' || comb == '>') = true
    · cases rest with
      | nil => simp [needChainRev, needChain, h]
      | cons p r =>
        obtain ⟨c0, c⟩ := p
        rw [needChainRev.eq_def, needChain.eq_def]
        simp only [h, if_true]
        rw [ih, needSimplesRev_eq]
        simp
    · simp [needChainRev, needChain, h]

/-- `needChain` as a loop (`needChain_eq_loop` is the `@[csimp]` equation). -/
def needChainLoop (ps : List (Char × List DOM.Selectors.Simple)) : List Nat := (needChainRev ps []).reverse

@[csimp] theorem needChain_eq_loop : @needChain = @needChainLoop := by
  funext ps; simp [needChainLoop, needChainRev_eq]

/-- The keys that a selector requires of the ancestors of the element it matches. -/
def Selector.need (sel : Selector) : List Nat :=
  match sel.complex with
  | none => (sel.parts.drop 1).flatMap needOfCompound
  | some (.mk parts) => needChain parts.reverse

/-- The fields of a compound on element `id`, the test of `:host` apart. -/
private def compoundFieldsK (keys : Nat → ElemKey) (dom : Dom) (state : ElementState) (id : Nat) (s : Compound) : Bool :=
  let n := dom.get id
  n.type == .element && (s.tag.map (· == n.lname)).getD true &&
    (s.id.map (· == (keys id).id)).getD true &&
    s.classes.all ((keys id).classes.contains ·) &&
    s.pseudo.all (pseudoMatches dom state id n)
/-- A compound on element `id` of a tree with no shadow scope: `:host` matches nothing. -/
private def compoundMatchesK (keys : Nat → ElemKey) (dom : Dom) (state : ElementState) (id : Nat) (s : Compound) : Bool :=
  !s.host && compoundFieldsK keys dom state id s
private def matchAncestorsK (keys : Nat → ElemKey) (dom : Dom) (state : ElementState) : Nat → Option Nat → Compound → Option Nat
  | 0, _, _ => none
  | _+1, none, _ => none
  | f+1, some id, sel =>
    if compoundMatchesK keys dom state id sel then some id else matchAncestorsK keys dom state f (dom.get id).parent sel
private def partsMatchK (keys : Nat → ElemKey) (dom : Dom) (state : ElementState) : List Compound → Option Nat → Bool
  | [], _ => true
  | sel::rest, ancestor => match matchAncestorsK keys dom state (dom.size+1) ancestor sel with
    | none => false
    | some id => partsMatchK keys dom state rest (dom.get id).parent

/-- The compounds of a selector on element `id` (keys from `keys`): the whole selector of
the compound grammar, the necessary condition of a selector with `complex`. -/
def selectorPartsMatchK (keys : Nat → ElemKey) (dom : Dom) (id : Nat) (sel : Selector) (state : ElementState := {}) : Bool :=
  match sel.parts with
  | [] => false
  | head::rest => sel.slotted.isNone && compoundMatchesK keys dom state id head && partsMatchK keys dom state rest (dom.get id).parent

/-- The rest of a selector with `complex`: `DOM.Selectors` matches it on the tree. -/
def complexMatches (dom : Dom) (id : Nat) (sel : Selector) : Bool :=
  match sel.complex with
  | none => true
  | some c => DOM.Selectors.matchComplex dom none DOM.Selectors.matchFuel id c

/-- `selectorMatches` with the element keys `keys` (`readKeys dom` or a table of them). -/
def selectorMatchesK (keys : Nat → ElemKey) (dom : Dom) (id : Nat) (sel : Selector) (state : ElementState := {}) : Bool :=
  selectorPartsMatchK keys dom id sel state && complexMatches dom id sel

def selectorMatches (dom : Dom) (id : Nat) (sel : Selector) (state : ElementState := {}) : Bool :=
  selectorMatchesK (readKeys dom) dom id sel state

/-- The keys of every node of an arena, read once. -/
def ElemKeys := Array ElemKey
def ElemKeys.of (dom : Dom) : ElemKeys :=
  let ownT := ownTable dom
  (dom.nodes.map ElemKey.read).mapIdx fun i k => { k with anc := ancOf dom (ownGet ownT dom) i }
/-- The keys of node `i`: from the table, or read (a node outside the table). -/
def ElemKeys.get (ks : ElemKeys) (dom : Dom) (i : Nat) : ElemKey :=
  match (show Array ElemKey from ks)[i]? with
  | some k => k
  | none => ElemKey.read (dom.get i)

/-- Two key functions that give the same classes and `id` (the matcher reads no more of
them: not the ancestor filter). -/
def SameKeys (k1 k2 : Nat → ElemKey) : Prop :=
  ∀ i, (k1 i).classes = (k2 i).classes ∧ (k1 i).id = (k2 i).id

/-- The table gives the classes and `id` that the arena gives. -/
theorem ElemKeys.get_of (dom : Dom) : SameKeys ((ElemKeys.of dom).get dom) (readKeys dom) := by
  intro i
  unfold ElemKeys.get ElemKeys.of readKeys Dom.get
  rw [Array.getElem?_mapIdx, Array.getElem?_map]
  cases h : dom.nodes[i]? with
  | none => simp [Array.getD]
  | some n =>
    have hi := (Array.getElem?_eq_some_iff.mp h)
    simp [Array.getD, hi.1, hi.2]

private theorem compoundFieldsK_congr {k1 k2 : Nat → ElemKey} (h : SameKeys k1 k2) (dom : Dom)
    (state : ElementState) (id : Nat) (s : Compound) :
    compoundFieldsK k1 dom state id s = compoundFieldsK k2 dom state id s := by
  unfold compoundFieldsK; rw [(h id).1, (h id).2]

private theorem compoundMatchesK_congr {k1 k2 : Nat → ElemKey} (h : SameKeys k1 k2) (dom : Dom)
    (state : ElementState) (id : Nat) (s : Compound) :
    compoundMatchesK k1 dom state id s = compoundMatchesK k2 dom state id s := by
  unfold compoundMatchesK; rw [compoundFieldsK_congr h]

private theorem matchAncestorsK_congr {k1 k2 : Nat → ElemKey} (h : SameKeys k1 k2) (dom : Dom)
    (state : ElementState) (sel : Compound) :
    ∀ (f : Nat) (anc : Option Nat), matchAncestorsK k1 dom state f anc sel = matchAncestorsK k2 dom state f anc sel
  | 0, _ => rfl
  | _+1, none => rfl
  | f+1, some id => by
    simp only [matchAncestorsK]
    rw [compoundMatchesK_congr h, matchAncestorsK_congr h dom state sel f]

private theorem partsMatchK_congr {k1 k2 : Nat → ElemKey} (h : SameKeys k1 k2) (dom : Dom)
    (state : ElementState) :
    ∀ (parts : List Compound) (anc : Option Nat), partsMatchK k1 dom state parts anc = partsMatchK k2 dom state parts anc
  | [], _ => rfl
  | sel::rest, anc => by
    simp only [partsMatchK]
    rw [matchAncestorsK_congr h dom state sel]
    cases matchAncestorsK k2 dom state (dom.size+1) anc sel with
    | none => rfl
    | some id => exact partsMatchK_congr h dom state rest _

/-- The matcher of compounds reads the classes and `id` of the keys, and no more. -/
theorem selectorMatchesK_congr {k1 k2 : Nat → ElemKey} (h : SameKeys k1 k2) (dom : Dom) (id : Nat)
    (sel : Selector) (state : ElementState) :
    selectorMatchesK k1 dom id sel state = selectorMatchesK k2 dom id sel state := by
  unfold selectorMatchesK selectorPartsMatchK
  cases sel.parts with
  | nil => rfl
  | cons head rest =>
    simp only []
    rw [compoundMatchesK_congr h, partsMatchK_congr h]

/-- The matcher over a key table is the matcher of the arena. -/
theorem selectorMatchesK_of (dom : Dom) (id : Nat) (sel : Selector) (state : ElementState) :
    selectorMatchesK ((ElemKeys.of dom).get dom) dom id sel state = selectorMatches dom id sel state :=
  selectorMatchesK_congr (ElemKeys.get_of dom) dom id sel state

/-! ### Selectors of shadow trees (CSS Scoping 1 §3)

A page with a shadow tree is laid out on its flat tree (`DOM.Dom.flat`); its selectors
match on the node tree, each rule in its own tree: a rule of the document's style sheets
matches elements of the document tree, a rule of a shadow tree's `style` elements matches
elements of that shadow tree, its `:host` the shadow host, and its `::slotted()` the
elements assigned to its slots. A page with no shadow tree never takes this path. -/

/-- The node tree of a flat-tree layout and each node's shadow root (none in the document
tree). -/
structure TreeScope where
  tree : Dom
  scopes : Array (Option Nat)
  deriving Inhabited

def TreeScope.of (tree : Dom) : TreeScope := Id.run do
  let mut scopes := Array.replicate tree.size (none : Option Nat)
  for i in [0:tree.size] do
    if tree.isShadowRoot i then
      for k in tree.treeOrder i do scopes := scopes.set! k (some i)
  return {tree, scopes}

/-- The shadow root of node `id`'s tree; none in the document tree. -/
def TreeScope.scopeOf (ts : TreeScope) (id : Nat) : Option Nat := ts.scopes.getD id none

def hostOfScope (ts : TreeScope) (scope : Option Nat) : Option Nat :=
  scope.bind fun r => (ts.tree.get r).host

/-- A compound of a rule of tree `scope`: a `:host` compound matches only the host of that
tree, and no other compound matches it (the host is featureless there). -/
private def compoundInK (keys : Nat → ElemKey) (ts : TreeScope) (state : ElementState) (scope : Option Nat) (id : Nat) (s : Compound) : Bool :=
  s.host == (hostOfScope ts scope == some id) && compoundFieldsK keys ts.tree state id s &&
    (s.scopeFilter.map fun f =>
      DOM.Selectors.matchComplex ts.tree none DOM.Selectors.matchFuel id f.selector).getD true

/-- The next node up for a selector of tree `scope`: the parent, and from that tree's
shadow root its host. -/
private def upIn (ts : TreeScope) (scope : Option Nat) (n : Nat) : Option Nat :=
  match (ts.tree.get n).parent with
  | some p => some p
  | none => if scope == some n then (ts.tree.get n).host else none

private def matchAncestorsInK (keys : Nat → ElemKey) (ts : TreeScope) (state : ElementState) (scope : Option Nat) : Nat → Option Nat → Compound → Option Nat
  | 0, _, _ => none
  | _+1, none, _ => none
  | f+1, some id, sel =>
    if compoundInK keys ts state scope id sel then some id else matchAncestorsInK keys ts state scope f (upIn ts scope id) sel
private def partsInK (keys : Nat → ElemKey) (ts : TreeScope) (state : ElementState) (scope : Option Nat) : List Compound → Option Nat → Bool
  | [], _ => true
  | sel::rest, ancestor => match matchAncestorsInK keys ts state scope (ts.tree.size+1) ancestor sel with
    | none => false
    | some id => partsInK keys ts state scope rest (upIn ts scope id)

/-- The compounds of `sel`, of a rule of tree `scope`, on element `id` (keys from `keys`). -/
def selectorPartsMatchInK (keys : Nat → ElemKey) (ts : TreeScope) (state : ElementState) (scope : Option Nat) (id : Nat) (sel : Selector) : Bool :=
  match sel.parts with
  | [] => false
  | head::rest =>
    match sel.slotted with
    | none =>
      (head.host || ts.scopeOf id == scope) &&
        compoundInK keys ts state scope id head && partsInK keys ts state scope rest (upIn ts scope id)
    | some c =>
      scope.isSome && compoundFieldsK keys ts.tree state id c &&
      match ts.tree.findSlot id with
      | some sl => ts.scopeOf sl == scope && compoundInK keys ts state scope sl head &&
          partsInK keys ts state scope rest (upIn ts scope sl)
      | none => false

/-- `sel`, of a rule of tree `scope`, matches element `id` (keys from `keys`). -/
def selectorMatchesInK (keys : Nat → ElemKey) (ts : TreeScope) (state : ElementState) (scope : Option Nat) (id : Nat) (sel : Selector) : Bool :=
  selectorPartsMatchInK keys ts state scope id sel && complexMatches ts.tree id sel

/-- `selectorMatchesInK` with the arena's keys: the reference. -/
def selectorMatchesIn (ts : TreeScope) (state : ElementState) (scope : Option Nat) (id : Nat) (sel : Selector) : Bool :=
  selectorMatchesInK (readKeys ts.tree) ts state scope id sel

/-- Strict finite decimal conversion for CSS lengths; exponent syntax is outside
this first profile, and malformed declarations are refused. -/
def number (source : String) : Except String Float := do
  let s := trim source
  let negative := s.startsWith "-"
  let s := if negative || s.startsWith "+" then (s.drop 1).toString else s
  if s.length > 24 || s.isEmpty then throw "unsupported CSS number"
  let parts := s.splitOn "."
  if parts.length > 2 || parts.any (fun p => !p.toList.all Char.isDigit) || parts.all String.isEmpty then throw "invalid CSS number"
  let whole := (parts.headD "").toNat?.getD 0
  let fraction := parts[1]?.getD ""
  let scale := fraction.toList.foldl (fun (n : Float) _ => n*10) 1
  let value := Float.ofNat whole + Float.ofNat (fraction.toNat?.getD 0)/scale
  let value := if negative then -value else value
  if !value.isFinite || value.abs > 1000000 then throw "CSS number exceeds finite range"
  return value

/-- A MathML `<length-percentage>` attribute value (§2.1.2): a length in px, or a share. -/
inductive MathLen where
  | px (v : Float)
  | share (p : Float)
  deriving Repr, BEq

/-- `Len` of an attribute value: a CSS `<length-percentage>` with the absolute and font
relative units (`ex` is half an `em`: this profile has no x-height here). `none` for an
invalid value. -/
def mathLength (text : String) (fontSize : Float) : Option MathLen :=
  let s := text.trimAscii.toString.toLower
  if s == "0" then some (.px 0) else
  let unit := fun (u : String) (k : Float) =>
    if s.endsWith u && s.length > u.length then
      (number (s.dropEnd u.length).toString).toOption.map fun v => MathLen.px (v*k)
    else none
  if s.endsWith "%" then (number (s.dropEnd 1).toString).toOption.map fun v => MathLen.share (v/100) else
  (unit "px" 1).orElse fun _ => (unit "rem" 16).orElse fun _ => (unit "em" fontSize).orElse fun _ =>
  (unit "ex" (fontSize/2)).orElse fun _ => (unit "in" 96).orElse fun _ => (unit "cm" (96/2.54)).orElse fun _ =>
  (unit "mm" (96/25.4)).orElse fun _ => (unit "pt" (96/72)).orElse fun _ => (unit "pc" 16).orElse fun _ =>
  (unit "q" (96/101.6))

#guard mathLength "20px" 16 == some (.px 20)
#guard mathLength " 2em " 10 == some (.px 20)
#guard mathLength "50%" 16 == some (.share 0.5)
#guard mathLength "20" 16 == none
#guard mathLength "px" 16 == none

def length (s : String) : Except String Length := do
  let s := trim s
  if s == "auto" then return .auto
  -- the sizing keywords of `width`, `height` and their limits (CSS Sizing 3 §3.2)
  if let some keyword := sizeKeyword? s.toLower then return keyword
  if s.endsWith "px" then return .px (← number ((s.dropEnd 2).toString))
  if s.endsWith "%" then return .percent ((← number ((s.dropEnd 1).toString))/100)
  if s.endsWith "vw" then return .vw ((← number ((s.dropEnd 2).toString))/100)
  if s.endsWith "vh" then return .vh ((← number ((s.dropEnd 2).toString))/100)
  if s == "0" then return .px 0
  if s.startsWith "calc(" then
    if let some l := calcLengthOfText s then return l
  throw s!"unsupported CSS length unit: {s}"
def resolve (basis : Float) : Length → Option Float
  | .auto | .vw _ | .vh _ | .viewportMath _ _ => none | .px n => some n | .percent n => some (basis*n)
  | .calc p n => some (basis*p+n)
  | .minContent | .maxContent | .fitContent | .stretch => none
  -- `calc-size()` whose basis is a length or a percentage of `basis`; a keyword basis is
  -- sized by the layout (`Length.calcSizeOf`)
  | .calcSize b s p x => match b with
    | .px v => some (s*v+basis*p+x)
    | .percent q => some (s*(basis*q)+basis*p+x)
    | .calc q v => some (s*(basis*q+v)+basis*p+x)
    | _ => none
/-- The used `letter-spacing` and `word-spacing` in px: a percentage is of this element's font
size (CSS Text 4 §8.1, §8.2). -/
def Computed.letterSpacingPx (s : Computed) : Float := (resolve s.fontSize s.letterSpacing).getD 0
def Computed.wordSpacingPx (s : Computed) : Float := (resolve s.fontSize s.wordSpacing).getD 0
/-- CSS Values 4 §6.2: viewport units, computed once the viewport is known. -/
def Length.atViewport (width height : Float) : Length → Length
  | .vw n => .px (n*width).floor
  | .vh n => .px (n*height).floor
  | .viewportMath expr fontSize =>
    ((viewportSizePixels expr fontSize (tableRat width) (tableRat height)).map
      fun n => .px (ratToFloat n)).getD .auto
  | other => other

def CornerLengths.atViewport (vw vh : Float) (radii : CornerLengths) : CornerLengths :=
  let pair := fun (xy : Length × Length) => (xy.1.atViewport vw vh, xy.2.atViewport vw vh)
  ⟨pair radii.topLeft, pair radii.topRight, pair radii.bottomRight, pair radii.bottomLeft⟩

def BackgroundOffset.atViewport (vw vh : Float) : BackgroundOffset → BackgroundOffset
  | .length value => .length (value.atViewport vw vh)
  | .calculation expr units =>
    .calculation expr {units with viewportW := tableRat vw, viewportH := tableRat vh}

-- Percentages use the space left by the sized tile, which can be negative.
def BackgroundOffset.resolve (basis : Float) : BackgroundOffset → Option Float
  | .length value => L4Factoidal.Rendering.CSS.resolve basis value
  | .calculation expr units =>
    let reference := if basis < 0 then -(tableRat (-basis)) else tableRat basis
    let units := {units with percentageBasis := some reference}
    match CssValues.Calc.simp (some units) (CssValues.Calc.depth 64 expr + 4) expr with
    | .val result "px" => some (ratToFloat result)
    | _ => none

def BackgroundSize.atViewport (vw vh : Float) : BackgroundSize → BackgroundSize
  | .dimensions w h => .dimensions (w.atViewport vw vh) (h.atViewport vw vh)
  | .cover => .cover
  | .contain => .contain

/-- Read one axis of a position validated by the CSS property grammar. -/
private def objectPositionAxis (s : String) : Option Length :=
  match s with
  | "left" | "top" => some (.percent 0)
  | "center" => some (.percent 0.5)
  | "right" | "bottom" => some (.percent 1)
  | _ =>
    let edge := (s.splitOn " ").headD ""
    if edge == "left" || edge == "top" then
      (length (s.drop (edge.length + 1)).toString).toOption
    else if edge == "right" || edge == "bottom" then
      match (length (s.drop (edge.length + 1)).toString).toOption with
      | some (.px n) => some (.calc 1 (-n))
      | some (.percent p) => some (.percent (1-p))
      | some (.calc p n) => some (.calc (1-p) (-n))
      | _ => none
    else (length s).toOption

private def pixels (s : String) : Except String Float := do
  match ← length s with | .px n => return n | _ => throw "box edges require px in this CSS profile"
private def color (source : String) : Except String Color := do
  let s := (trim source).toLower
  let named : List (String × Color) := [("black",⟨0,0,0⟩),("white",⟨1,1,1⟩),("red",⟨1,0,0⟩),("green",⟨0,0.5019607843137255,0⟩),("lime",⟨0,1,0⟩),("blue",⟨0,0,1⟩),("yellow",⟨1,1,0⟩),("gray",⟨0.5019607843137255,0.5019607843137255,0.5019607843137255⟩),("navy",⟨0,0,0.5019607843137255⟩)]
  if let some (_,c) := named.find? (fun p => p.1 == s) then return c
  let hex := fun c => if c >= '0' && c <= '9' then some (c.toNat-48) else if c >= 'a' && c <= 'f' then some (c.toNat-87) else none
  if s.startsWith "#" then
    let some ds := ((s.drop 1).toString.toList.mapM hex) | throw "invalid CSS hex color"
    let rgb (r g b : Nat) : Color := ⟨Float.ofNat r/255,Float.ofNat g/255,Float.ofNat b/255⟩
    match ds with
    | [a,b,c] => return rgb (a*17) (b*17) (c*17)
    | [a,b,c,d,e,f] => return rgb (a*16+b) (c*16+d) (e*16+f)
    | _ => throw "unsupported CSS hex color length"
  -- CSS Color 4 §4.1: rgb() with commas or spaces, numbers or percentages.
  if s.startsWith "rgb(" && s.endsWith ")" then
    let inner := ((s.drop 4).toString.dropEnd 1).toString
    let channels := (inner.splitOn ",").flatMap (·.splitOn " ") |>.filter (· != "")
    let channel := fun (c : String) => do
      let value ← if c.endsWith "%" then (fun n => n/100) <$> number (c.dropEnd 1).toString
        else (fun n => n/255) <$> number c
      pure (max 0 (min 1 value))
    match channels with
    | [r,g,b] => return ⟨← channel r,← channel g,← channel b⟩
    | _ => throw s!"unsupported CSS color: {source}"
  throw s!"unsupported CSS color: {source}"
/-- A font size or other positive float as a rational, to a thousandth. -/
def ratOfFloat (x : Float) : Rat :=
  if x.isFinite && x > 0 then ((x * 1000).round.toUInt64.toNat : Rat) / 1000 else 0

/-- The computed value of `value` for `property` by the property table, with lengths in px
against font size `fontSize`; `none` when it is not a value of the property. -/
def tableComputed (fontSize : Float) (property value : String) : Option String :=
  (CssValues.specified property value).map fun s =>
    CssValues.computed { num := { fontSize := ratOfFloat fontSize } } property s

private def borderPaint (source : String) : Except String BorderColor :=
  match (trim source).toLower with
  | "transparent" => .ok .transparent
  | "currentcolor" => .ok .current
  | _ => .solid <$> color source

private def edgeValues (s : String) : Except String Edges := do
  let vals ← (words s).mapM pixels
  if vals.any (· < 0) then throw "negative edges outside first CSS profile"
  match vals with
  | [a] => return ⟨a,a,a,a⟩
  | [a,b] => return ⟨a,b,a,b⟩
  | [a,b,c] => return ⟨a,b,c,b⟩
  | [a,b,c,d] => return ⟨a,b,c,d⟩
  | _ => throw "CSS edge shorthand requires one to four values"
private def edgePixel (source : String) : Except String Float := do
  let value ← pixels source
  if value < 0 then throw "negative edges outside first CSS profile"
  return value
/-- One border width (CSS Backgrounds 3 §4.3 `<line-width>`): `thin`, `medium` and `thick`
are 1, 3 and 5 px; a length in any unit is read by the property table, `em` against font
size `fontSize`. Before 2026-11-22 only `px` was read, and a width such as `1in`, `6pt` or
`1em` gave the initial 3 px (846 WPT reftests set a border width so, mostly in css/CSS2). -/
def borderWidthPx (fontSize : Float) (source : String) : Except String Float :=
  snapBorderWidth <$> borderWidthRaw fontSize source
where
  /-- CSS Values 4 §"snap as a border width", at one device pixel per px: a width above 1 is
  rounded down to whole pixels, a width between 0 and 1 is rounded up to 1. -/
  snapBorderWidth (w : Float) : Float := if w <= 0 then 0 else if w < 1 then 1 else w.floor
  borderWidthRaw (fontSize : Float) (source : String) : Except String Float := do
    match edgePixel source with
    | .ok v => return v
    | .error e =>
      match (trim source).toLower with
      | "thin" => return 1
      | "medium" => return 3
      | "thick" => return 5
      | _ =>
        match tableComputed fontSize "border-top-width" source with
        | some t => if t == source then throw e else edgePixel t
        | none => throw e

/-! ### `border-image` (CSS Backgrounds 3 §6) -/

/-- A length of `border-image-width` or `-outset`, in px (any unit the property table reads). -/
private def borderImagePixels (fontSize : Float) (w : String) : Except String Float := do
  let v ← match pixels w with
    | .ok v => pure v
    | .error e =>
      match tableComputed fontSize "border-top-width" w with
      | some t => if t == w then throw e else pixels t
      | none => throw e
  if v < 0 then throw "negative border image length"
  return v

/-- One component: a number, a percentage when `percent`, a length when `lengths`, `auto`
when `auto`. -/
private def borderImageAmount (fontSize : Float) (percent lengths auto : Bool) (w : String) :
    Except String BorderImageAmount := do
  let t := (trim w).toLower
  if t == "auto" then
    if auto then return .auto else throw "auto is not allowed here"
  if t.endsWith "%" then
    unless percent do throw "a percentage is not allowed here"
    let p ← number (t.dropEnd 1).toString
    if p < 0 then throw "negative border image percentage"
    return .percent (p/100)
  match number t with
  | .ok n => if n < 0 then throw "negative border image number" else return .number n
  | .error _ =>
    unless lengths do throw "a length is not allowed here"
    return .length (← borderImagePixels fontSize t)

private def borderImageSides (fontSize : Float) (percent lengths auto : Bool) (ws : List String) :
    Except String (Sides BorderImageAmount) := do
  match Sides.ofList (← ws.mapM (borderImageAmount fontSize percent lengths auto)) with
  | some x => return x
  | none => throw "one to four values required"

private def borderImageMode (w : String) : Except String BorderImageRepeat :=
  match (trim w).toLower with
  | "stretch" => pure .stretch
  | "repeat" => pure .tile
  | "round" => pure .round
  | "space" => pure .space
  | _ => throw "unsupported border-image-repeat"

private def borderImageModes (ws : List String) : Except String (BorderImageRepeat × BorderImageRepeat) := do
  match ← ws.mapM borderImageMode with
  | [a] => return (a,a)
  | [a,b] => return (a,b)
  | _ => throw "border-image-repeat takes one or two keywords"

private def isBorderImageMode (w : String) : Bool :=
  ["stretch","repeat","round","space"].contains (trim w).toLower

/-- The URL of a `border-image-source` word: `none` has none; a `url()` has it; anything else
(a gradient) is not drawn. -/
private def borderImageSource (w : String) : Except String (Option String) := do
  let t := (trim w).toLower
  if t == "none" then return none
  if t.startsWith "url(" then
    let some u := firstUrl? w | throw "border-image-source: url() not read"
    return some u
  throw "border-image-source: only url() is drawn"

/-- The `border-image` shorthand (§6.7): `<source> || <slice> [/ <width>? [/ <outset>]?]? || <repeat>`;
every omitted part takes its initial value. -/
private def borderImageShorthand (fontSize : Float) (value : String) : Except String BorderImage := do
  let mut out : BorderImage := {}
  let mut group := 0
  let mut slice : List String := []
  let mut width : List String := []
  let mut outset : List String := []
  let mut modes : List String := []
  for w in borderImageWords value do
    if w == "/" then group := group+1
    else if w.toLower.startsWith "url(" || (trim w).toLower == "none" then out := {out with source := ← borderImageSource w}
    else if isBorderImageMode w then modes := modes ++ [w]
    else if (trim w).toLower == "fill" then out := {out with fill := true}
    else if group == 0 then slice := slice ++ [w]
    else if group == 1 then width := width ++ [w]
    else outset := outset ++ [w]
  if group > 2 then throw "border-image: too many slashes"
  if !slice.isEmpty then out := {out with slice := ← borderImageSides fontSize true false false slice}
  if !width.isEmpty then out := {out with width := ← borderImageSides fontSize true true true width}
  if !outset.isEmpty then out := {out with outset := ← borderImageSides fontSize false true false outset}
  if !modes.isEmpty then
    let (a,b) ← borderImageModes modes
    out := {out with repeatX := a, repeatY := b}
  return out

/-- The `border-width` shorthand: one to four `borderWidthPx` values. -/
private def borderEdges (fontSize : Float) (s : String) : Except String Edges := do
  match ← (words s).mapM (borderWidthPx fontSize) with
  | [a] => return ⟨a,a,a,a⟩
  | [a,b] => return ⟨a,b,a,b⟩
  | [a,b,c] => return ⟨a,b,c,b⟩
  | [a,b,c,d] => return ⟨a,b,c,d⟩
  | _ => throw "CSS edge shorthand requires one to four values"
/-- One margin: its length and its percentage part, a fraction of the containing block's
width that the layout resolves (`Layout.percentEdges`). A margin may be negative. -/
private def marginParts (source : String) : Except String (Float × Float × Option ViewportEdge) := do
  let value ← match length source with
    | .ok value => pure value
    | .error _ => length source.toLower
  match value with
  | .px n => return (n, 0, none)
  | .percent p => return (0, p, none)
  | .calc p v => return (v, p, none)
  | .vw n => return (0, 0, some (.width n))
  | .vh n => return (0, 0, some (.height n))
  | _ => throw "box edges require a length or a percentage"
/-- One padding, as `marginParts`; never negative. -/
private def paddingParts (source : String) : Except String (Float × Float × Option ViewportEdge) := do
  let (px, of, viewport) ← marginParts source
  let fraction : Float := match viewport with
    | some (.width n) | some (.height n) => n
    | none => 0
  if px < 0 || of < 0 || fraction < 0 then throw "negative edges outside first CSS profile"
  return (px, of, viewport)
/-- The four margins of a `margin` shorthand: a margin may be negative (CSS 2.1 §8.3). -/
private def marginValues (s : String) : Except String Edges := do
  match ← (words s).mapM pixels with
  | [a] => return ⟨a,a,a,a⟩
  | [a,b] => return ⟨a,b,a,b⟩
  | [a,b,c] => return ⟨a,b,c,b⟩
  | [a,b,c,d] => return ⟨a,b,c,d⟩
  | _ => throw "CSS edge shorthand requires one to four values"
private def borderStyle (source : String) : Except String BorderStyle :=
  match (trim source).toLower with
  | "none" | "hidden" => pure .none
  | "solid" => pure .solid
  | "inset" => pure .inset
  | "outset" => pure .outset
  | "dotted" => pure .dotted
  | "dashed" => pure .dashed
  | "double" => pure .double
  | "groove" => pure .groove
  | "ridge" => pure .ridge
  | _ => throw "unsupported CSS border style"
/-- A `min-*` or `max-*` value: `none` and `auto` are `auto` here; a negative length is
invalid (CSS 2.1 §10.4). -/
private def sizeLength (fontSize : Float) (source : String) : Except String Length :=
  match length source with
  | .ok value => .ok value
  | .error error =>
    -- `calc-size()` (CSS Values 5 §7.1), read from its computed text
    if (trim source).toLower.startsWith "calc-size(" then
      match calcSizeOfText fontSize "height" source with
      | some value => .ok value
      | none => .error error
    else
    match if source.contains '(' then viewportSizeMath fontSize source else none with
    | some value => .ok value
    | none => .error error

private def limit (fontSize : Float) (source : String) : Except String Length := do
  let v := (trim source).toLower
  if v == "none" || v == "auto" then return .auto
  match ← sizeLength fontSize v with
  | .px n => if n < 0 then throw "negative CSS size limit" else return .px n
  | .percent n => if n < 0 then throw "negative CSS size limit" else return .percent n
  | other => return other
/-- Text split at `sep` outside parentheses, each piece trimmed, empty pieces kept. -/
private def topLevelSplit (sep : Char) (inner : String) : List String := Id.run do
  let mut depth := 0
  let mut cur := ""
  let mut out : Array String := #[]
  for c in inner.toList do
    if c == '(' then depth := depth+1
    if c == ')' then depth := depth-1
    if c == sep && depth == 0 then
      out := out.push (trim cur)
      cur := ""
    else cur := cur.push c
  return (out.push (trim cur)).toList
/-- The arguments of a function at its top level, split at commas outside parentheses. -/
private def topLevelArgs (inner : String) : List String := topLevelSplit ',' inner

/-- A colour stop's position: a percentage of the gradient line, or px. -/
private def stopPosition (p : String) : Except String (Float × Bool) :=
  if p.endsWith "%" then do pure ((← number (p.dropEnd 1).toString)/100,true)
  else do pure (← pixels p,false)

/-- CSS Images 3 §3.1.1: a `linear-gradient()` from its arguments. The direction is an
angle (`deg`, `grad`, `rad`, `turn`) or `to` a side or corner; each stop a colour with
at most two positions (px or %). Two stops at least. -/
def parseLinearGradient (args : String) : Except String BackgroundGradient := do
  let parts := topLevelArgs args
  let some first := parts.head? | throw "linear-gradient has no arguments"
  let words := (first.splitOn " ").filter (· != "")
  let angleOf := fun (w : String) => do
    let unit := fun (u : String) (k : Float) => if w.endsWith u then some ((number (w.dropEnd u.length).toString).toOption.map (·*k)) else none
    match unit "deg" 1 <|> unit "grad" 0.9 <|> unit "turn" 360 <|> unit "rad" (180/3.141592653589793) with
    | some (some a) => some a
    | _ => if w == "0" then some 0 else none
  let dir : Float × Option (Int × Int) × List String ←
    if words.head? == some "to" then
      let x : Int := if words.contains "left" then -1 else if words.contains "right" then 1 else 0
      let y : Int := if words.contains "top" then -1 else if words.contains "bottom" then 1 else 0
      if words.length < 2 || words.length > 3 || (x == 0 && y == 0) then throw "linear-gradient direction is not valid"
      if x != 0 && y != 0 then pure (180,some (x,y),parts.drop 1)
      else pure (if y == -1 then 0 else if x == 1 then 90 else if y == 1 then 180 else 270,none,parts.drop 1)
    else match words with
      | [w] => match angleOf w with
        | some a => pure (a,none,parts.drop 1)
        | none => pure (180,none,parts)
      | _ => pure (180,none,parts)
  let (angle,corner,stopParts) := dir
  let mut stops : List (Color × Float × Option (Float × Bool)) := []
  for part in stopParts do
    -- the colour is the part before its positions (a colour function keeps its spaces)
    let pieces := (topLevelSplit ' ' part).filter (· != "")
    let colourText := pieces.head?.getD ""
    let positions := pieces.drop 1
    let co : Color × Float ← if colourText.toLower == "transparent" then pure (⟨0,0,0⟩,0)
      else match color colourText with
        | .ok c => pure (c,1)
        | .error _ => throw s!"linear-gradient stop is not a colour: {colourText}"
    let (c,opacity) := co
    match positions with
    | [] => stops := stops ++ [(c,opacity,none)]
    | [p] => stops := stops ++ [(c,opacity,some (← stopPosition p))]
    | [p,q] => stops := stops ++ [(c,opacity,some (← stopPosition p)),(c,opacity,some (← stopPosition q))]
    | _ => throw "linear-gradient stop has more than two positions"
  if stops.length < 2 then throw "linear-gradient needs two colour stops"
  return {angle,corner,stops}

/-- Whether a `mask-image` or `mask` value has a layer whose image is a `url()` that is not
a reference into the document (`url(#mask)`): an image this engine does not draw. -/
def maskHides (value : String) : Bool :=
  match value.toLower.splitOn "url(" with
  | [] | [_] => false
  | _ :: rest => rest.any fun p => (p.toList.dropWhile (fun c => c == ' ' || c == '"' || c == '\'')).head? != some '#'

/-- CSS 2.1 §11.1.2: whether `clip: rect(top, right, bottom, left)` (commas or spaces; `auto`
is the box's edge) has no area: its bottom at or above its top, or its right at or left of
its left. Any other value clips nothing here. -/
def clipRectEmpty (value : String) : Bool :=
  let v := (trim value).toLower
  if !(v.startsWith "rect(" && v.endsWith ")") then false else
  let inner := String.ofList ((v.toList.drop 5).dropLast)
  let parts := ((inner.replace "," " ").splitOn " ").filter (· != "")
  match parts.map (fun p => if p == "auto" then none else (pixels p).toOption) with
  | [t, r, b, l] =>
    (match t, b with | some t, some b => b <= t | _, _ => false) ||
    (match r, l with | some r, some l => r <= l | _, _ => false)
  | _ => false

/-- CSS Masking 1 §6.1: whether `clip-path: inset(...)` with every inset at 50% or more
leaves no area. Other shapes and references clip nothing here. -/
def clipPathEmpty (value : String) : Bool :=
  let v := (trim value).toLower
  if !(v.startsWith "inset(" && v.endsWith ")") then false else
  let parts := ((String.ofList ((v.toList.drop 6).dropLast)).splitOn " ").filter (· != "")
  !parts.isEmpty && parts.all fun p => p.endsWith "%" && ((String.ofList p.toList.dropLast).toNat?.getD 0) ≥ 50

#guard clipRectEmpty "rect(0 0 0 0)"
#guard clipRectEmpty "rect(0, 0, 0, 0)"
#guard clipRectEmpty "rect(1px, 1px, 1px, 1px)"
#guard clipRectEmpty "RECT(1px 1px 1px 1px)"
#guard !clipRectEmpty "rect(0, 10px, 10px, 0)"
#guard !clipRectEmpty "rect(auto, auto, auto, auto)"
#guard !clipRectEmpty "auto"
#guard clipPathEmpty "inset(50%)"
#guard clipPathEmpty "inset(100%)"
#guard !clipPathEmpty "inset(10%)"
#guard !clipPathEmpty "circle(40%)"

#guard maskHides "url(https://example.org/icon.svg)"
#guard maskHides "url(\"data:image/svg+xml,%3Csvg%3E\") no-repeat center / 20px"
#guard maskHides "linear-gradient(red, blue), url(a.svg)"
#guard !maskHides "none"
#guard !maskHides "linear-gradient(to bottom, black, transparent)"
#guard !maskHides "url(#fade)"
#guard !maskHides "url( '#fade' )"

private def cornerPair (fontSize : Float) (source : String) : Except String (Length × Length) := do
  let parse := fun value => do
    let length ← match sizeLength fontSize value with
      | .ok length => pure length
      | .error error => match tableComputed fontSize "border-top-left-radius" value with
        | some v => sizeLength fontSize v
        | none => throw error
    match length with
    | .auto => throw "border radius cannot be auto"
    | .px n | .percent n => if n < 0 then throw "negative CSS border radius" else pure length
    | _ => pure length
  match SheetReader.splitWords source with
  | [x] => let v ← parse x; pure (v,v)
  | [x,y] => pure (← parse x, ← parse y)
  | _ => throw "a border corner radius takes one or two values"

/-- Share the computed style update across border-image declarations and CSS-wide values. -/
@[noinline] def Computed.withBorderImage (s : Computed) (borderImage : BorderImage) : Computed :=
  {s with borderImage}

/-! ### Shared computed-style updates

Keep the large `Computed` record update at one compiled boundary for declaration
parsing and CSS-wide copying. Each helper is the record update it names; the
private equalities below are definitional and add no parsing or layout rule.
-/
@[noinline] def Computed.withBackground (s : Computed) (value : Option Color) : Computed :=
  {s with background := value}

@[noinline] private def Computed.withBackgroundClip (s : Computed) (value : List Nat) : Computed :=
  {s with backgroundClip := value}

@[noinline] private def Computed.withBackgroundPositionX (s : Computed) (value : BackgroundOffset) : Computed :=
  {s with backgroundPositionX := value}

@[noinline] private def Computed.withBackgroundPositionY (s : Computed) (value : BackgroundOffset) : Computed :=
  {s with backgroundPositionY := value}

@[noinline] private def Computed.withBackgroundRepeat (s : Computed) (value : Bool × Bool) : Computed :=
  {s with backgroundRepeat := value}

@[noinline] private def Computed.withBackgroundSize (s : Computed) (value : BackgroundSize) : Computed :=
  {s with backgroundSize := value}

@[noinline] private def Computed.withBalanceText (s : Computed) (value : Bool) : Computed :=
  {s with balanceText := value}

@[noinline] private def Computed.withBalanceWrap (s : Computed) (value : Bool) : Computed :=
  {s with balanceWrap := value}

@[noinline] private def Computed.withBorderCollapse (s : Computed) (value : Bool) : Computed :=
  {s with borderCollapse := value}

@[noinline] private def Computed.withBorderColors (s : Computed) (value : Sides BorderColor) : Computed :=
  {s with borderColors := value}

@[noinline] private def Computed.withBorderStyles (s : Computed) (value : Sides BorderStyle) : Computed :=
  {s with borderStyles := value}

@[noinline] private def Computed.withBorderWidth (s : Computed) (value : Edges) : Computed :=
  {s with borderWidth := value}

@[noinline] private def Computed.withCaptionBottom (s : Computed) (value : Bool) : Computed :=
  {s with captionBottom := value}

@[noinline] private def Computed.withColor (s : Computed) (value : Color) : Computed :=
  {s with color := value}

@[noinline] private def Computed.withColumnCount (s : Computed) (value : Option Nat) : Computed :=
  {s with columnCount := value}

@[noinline] private def Computed.withColumnWidth (s : Computed) (value : Option Float) : Computed :=
  {s with columnWidth := value}

@[noinline] private def Computed.withCornerLengths (s : Computed) (value : Option CornerLengths) : Computed :=
  {s with cornerLengths := value}

@[noinline] def Computed.withDirection (s : Computed) (value : Direction) : Computed :=
  {s with direction := value}

@[noinline] private def Computed.withFontFamily (s : Computed) (value : String) : Computed :=
  {s with fontFamily := value}

@[noinline] private def Computed.withFontWeight (s : Computed) (value : Nat) : Computed :=
  {s with fontWeight := value}

@[noinline] def Computed.withHeight (s : Computed) (value : Length) : Computed :=
  {s with height := value}

@[noinline] private def Computed.withLetterSpacing (s : Computed) (value : Length) : Computed :=
  {s with letterSpacing := value}

@[noinline] private def Computed.withMaxHeight (s : Computed) (value : Length) : Computed :=
  {s with maxHeight := value}

@[noinline] private def Computed.withMaxWidth (s : Computed) (value : Length) : Computed :=
  {s with maxWidth := value}

@[noinline] private def Computed.withMinHeight (s : Computed) (value : Length) : Computed :=
  {s with minHeight := value}

@[noinline] private def Computed.withMinWidth (s : Computed) (value : Length) : Computed :=
  {s with minWidth := value}

@[noinline] private def Computed.withObjectFit (s : Computed) (value : ObjectFit) : Computed :=
  {s with objectFit := value}

@[noinline] private def Computed.withObjectPosition (s : Computed) (value : Option (Length × Length)) : Computed :=
  {s with objectPosition := value}

@[noinline] private def Computed.withOpacityZero (s : Computed) (value : Bool) : Computed :=
  {s with opacityZero := value}

@[noinline] private def Computed.withTableFixed (s : Computed) (value : Bool) : Computed :=
  {s with tableFixed := value}

@[noinline] private def Computed.withTextIndent (s : Computed) (value : Length) : Computed :=
  {s with textIndent := value}

@[noinline] private def Computed.withTextSizeAdjust (s : Computed) (value : Option Float) : Computed :=
  {s with textSizeAdjust := value}

@[noinline] private def Computed.withUnderline (s : Computed) (value : Bool) : Computed :=
  {s with underline := value}

@[noinline] private def Computed.withUnicodeBidi (s : Computed) (value : UnicodeBidi) : Computed :=
  {s with unicodeBidi := value}

@[noinline] private def Computed.withVisible (s : Computed) (value : Bool) : Computed :=
  {s with visible := value}

@[noinline] def Computed.withWidth (s : Computed) (value : Length) : Computed :=
  {s with width := value}

@[noinline] private def Computed.withWordSpacing (s : Computed) (value : Length) : Computed :=
  {s with wordSpacing := value}

@[noinline] def Computed.withDisplay (s : Computed) (display : Display)
    (pos : PositionStyle) : Computed :=
  {s with display, pos}

@[noinline] def Computed.withTextAlign (s : Computed) (textAlign : TextAlign)
    (centerBlocks : Bool) : Computed :=
  {s with textAlign, centerBlocks}

/-- Share the inline-fragment paint update while retaining every other computed field. -/
@[noinline] def Computed.withInlineFragment (s : Computed) (background : Option Color)
    (borderWidth : Edges) (cornerLengths : Option CornerLengths) : Computed :=
  {s with background, borderWidth, cornerLengths}

/-- Definitional equality.
Says: `withInlineFragment` is precisely the three-field inline-fragment paint update.
Does not say: that an inline box is a fragment or that layout can omit any paint. -/
theorem Computed.withInlineFragment_eq (s : Computed) (background : Option Color)
    (borderWidth : Edges) (cornerLengths : Option CornerLengths) :
    s.withInlineFragment background borderWidth cornerLengths =
      {s with background, borderWidth, cornerLengths} := rfl

/-- Definitional equality.
Says: `withBackground` is precisely the `background` record update.
Does not say: anything about parsing, layout or compiled size. -/
private theorem Computed.withBackground_eq (s : Computed) (value : Option Color) :
    s.withBackground value = {s with background := value} := rfl

/-- Definitional equality.
Says: `withBackgroundClip` is precisely the `backgroundClip` record update.
Does not say: anything about parsing, layout or compiled size. -/
private theorem Computed.withBackgroundClip_eq (s : Computed) (value : List Nat) :
    s.withBackgroundClip value = {s with backgroundClip := value} := rfl

/-- Definitional equality.
Says: `withBackgroundPositionX` is precisely the `backgroundPositionX` record update.
Does not say: anything about parsing, layout or compiled size. -/
private theorem Computed.withBackgroundPositionX_eq (s : Computed) (value : BackgroundOffset) :
    s.withBackgroundPositionX value = {s with backgroundPositionX := value} := rfl

/-- Definitional equality.
Says: `withBackgroundPositionY` is precisely the `backgroundPositionY` record update.
Does not say: anything about parsing, layout or compiled size. -/
private theorem Computed.withBackgroundPositionY_eq (s : Computed) (value : BackgroundOffset) :
    s.withBackgroundPositionY value = {s with backgroundPositionY := value} := rfl

/-- Definitional equality.
Says: `withBackgroundRepeat` is precisely the `backgroundRepeat` record update.
Does not say: anything about parsing, layout or compiled size. -/
private theorem Computed.withBackgroundRepeat_eq (s : Computed) (value : Bool × Bool) :
    s.withBackgroundRepeat value = {s with backgroundRepeat := value} := rfl

/-- Definitional equality.
Says: `withBackgroundSize` is precisely the `backgroundSize` record update.
Does not say: anything about parsing, layout or compiled size. -/
private theorem Computed.withBackgroundSize_eq (s : Computed) (value : BackgroundSize) :
    s.withBackgroundSize value = {s with backgroundSize := value} := rfl

/-- Definitional equality.
Says: `withBalanceText` is precisely the `balanceText` record update.
Does not say: anything about parsing, layout or compiled size. -/
private theorem Computed.withBalanceText_eq (s : Computed) (value : Bool) :
    s.withBalanceText value = {s with balanceText := value} := rfl

/-- Definitional equality.
Says: `withBalanceWrap` is precisely the `balanceWrap` record update.
Does not say: anything about parsing, layout or compiled size. -/
private theorem Computed.withBalanceWrap_eq (s : Computed) (value : Bool) :
    s.withBalanceWrap value = {s with balanceWrap := value} := rfl

/-- Definitional equality.
Says: `withBorderCollapse` is precisely the `borderCollapse` record update.
Does not say: anything about parsing, layout or compiled size. -/
private theorem Computed.withBorderCollapse_eq (s : Computed) (value : Bool) :
    s.withBorderCollapse value = {s with borderCollapse := value} := rfl

/-- Definitional equality.
Says: `withBorderColors` is precisely the `borderColors` record update.
Does not say: anything about parsing, layout or compiled size. -/
private theorem Computed.withBorderColors_eq (s : Computed) (value : Sides BorderColor) :
    s.withBorderColors value = {s with borderColors := value} := rfl

/-- Definitional equality.
Says: `withBorderStyles` is precisely the `borderStyles` record update.
Does not say: anything about parsing, layout or compiled size. -/
private theorem Computed.withBorderStyles_eq (s : Computed) (value : Sides BorderStyle) :
    s.withBorderStyles value = {s with borderStyles := value} := rfl

/-- Definitional equality.
Says: `withBorderWidth` is precisely the `borderWidth` record update.
Does not say: anything about parsing, layout or compiled size. -/
private theorem Computed.withBorderWidth_eq (s : Computed) (value : Edges) :
    s.withBorderWidth value = {s with borderWidth := value} := rfl

/-- Definitional equality.
Says: `withCaptionBottom` is precisely the `captionBottom` record update.
Does not say: anything about parsing, layout or compiled size. -/
private theorem Computed.withCaptionBottom_eq (s : Computed) (value : Bool) :
    s.withCaptionBottom value = {s with captionBottom := value} := rfl

/-- Definitional equality.
Says: `withColor` is precisely the `color` record update.
Does not say: anything about parsing, layout or compiled size. -/
private theorem Computed.withColor_eq (s : Computed) (value : Color) :
    s.withColor value = {s with color := value} := rfl

/-- Definitional equality.
Says: `withColumnCount` is precisely the `columnCount` record update.
Does not say: anything about parsing, layout or compiled size. -/
private theorem Computed.withColumnCount_eq (s : Computed) (value : Option Nat) :
    s.withColumnCount value = {s with columnCount := value} := rfl

/-- Definitional equality.
Says: `withColumnWidth` is precisely the `columnWidth` record update.
Does not say: anything about parsing, layout or compiled size. -/
private theorem Computed.withColumnWidth_eq (s : Computed) (value : Option Float) :
    s.withColumnWidth value = {s with columnWidth := value} := rfl

/-- Definitional equality.
Says: `withCornerLengths` is precisely the `cornerLengths` record update.
Does not say: anything about parsing, layout or compiled size. -/
private theorem Computed.withCornerLengths_eq (s : Computed) (value : Option CornerLengths) :
    s.withCornerLengths value = {s with cornerLengths := value} := rfl

/-- Definitional equality.
Says: `withDirection` is precisely the `direction` record update.
Does not say: anything about parsing, layout or compiled size. -/
private theorem Computed.withDirection_eq (s : Computed) (value : Direction) :
    s.withDirection value = {s with direction := value} := rfl

/-- Definitional equality.
Says: `withFontFamily` is precisely the `fontFamily` record update.
Does not say: anything about parsing, layout or compiled size. -/
private theorem Computed.withFontFamily_eq (s : Computed) (value : String) :
    s.withFontFamily value = {s with fontFamily := value} := rfl

/-- Definitional equality.
Says: `withFontWeight` is precisely the `fontWeight` record update.
Does not say: anything about parsing, layout or compiled size. -/
private theorem Computed.withFontWeight_eq (s : Computed) (value : Nat) :
    s.withFontWeight value = {s with fontWeight := value} := rfl

/-- Definitional equality.
Says: `withHeight` is precisely the `height` record update.
Does not say: anything about parsing, layout or compiled size. -/
private theorem Computed.withHeight_eq (s : Computed) (value : Length) :
    s.withHeight value = {s with height := value} := rfl

/-- Definitional equality.
Says: `withLetterSpacing` is precisely the `letterSpacing` record update.
Does not say: anything about parsing, layout or compiled size. -/
private theorem Computed.withLetterSpacing_eq (s : Computed) (value : Length) :
    s.withLetterSpacing value = {s with letterSpacing := value} := rfl

/-- Definitional equality.
Says: `withMaxHeight` is precisely the `maxHeight` record update.
Does not say: anything about parsing, layout or compiled size. -/
private theorem Computed.withMaxHeight_eq (s : Computed) (value : Length) :
    s.withMaxHeight value = {s with maxHeight := value} := rfl

/-- Definitional equality.
Says: `withMaxWidth` is precisely the `maxWidth` record update.
Does not say: anything about parsing, layout or compiled size. -/
private theorem Computed.withMaxWidth_eq (s : Computed) (value : Length) :
    s.withMaxWidth value = {s with maxWidth := value} := rfl

/-- Definitional equality.
Says: `withMinHeight` is precisely the `minHeight` record update.
Does not say: anything about parsing, layout or compiled size. -/
private theorem Computed.withMinHeight_eq (s : Computed) (value : Length) :
    s.withMinHeight value = {s with minHeight := value} := rfl

/-- Definitional equality.
Says: `withMinWidth` is precisely the `minWidth` record update.
Does not say: anything about parsing, layout or compiled size. -/
private theorem Computed.withMinWidth_eq (s : Computed) (value : Length) :
    s.withMinWidth value = {s with minWidth := value} := rfl

/-- Definitional equality.
Says: `withObjectFit` is precisely the `objectFit` record update.
Does not say: anything about parsing, layout or compiled size. -/
private theorem Computed.withObjectFit_eq (s : Computed) (value : ObjectFit) :
    s.withObjectFit value = {s with objectFit := value} := rfl

/-- Definitional equality.
Says: `withObjectPosition` is precisely the `objectPosition` record update.
Does not say: anything about parsing, layout or compiled size. -/
private theorem Computed.withObjectPosition_eq (s : Computed) (value : Option (Length × Length)) :
    s.withObjectPosition value = {s with objectPosition := value} := rfl

/-- Definitional equality.
Says: `withOpacityZero` is precisely the `opacityZero` record update.
Does not say: anything about parsing, layout or compiled size. -/
private theorem Computed.withOpacityZero_eq (s : Computed) (value : Bool) :
    s.withOpacityZero value = {s with opacityZero := value} := rfl

/-- Definitional equality.
Says: `withTableFixed` is precisely the `tableFixed` record update.
Does not say: anything about parsing, layout or compiled size. -/
private theorem Computed.withTableFixed_eq (s : Computed) (value : Bool) :
    s.withTableFixed value = {s with tableFixed := value} := rfl

/-- Definitional equality.
Says: `withTextIndent` is precisely the `textIndent` record update.
Does not say: anything about parsing, layout or compiled size. -/
private theorem Computed.withTextIndent_eq (s : Computed) (value : Length) :
    s.withTextIndent value = {s with textIndent := value} := rfl

/-- Definitional equality.
Says: `withTextSizeAdjust` is precisely the `textSizeAdjust` record update.
Does not say: anything about parsing, layout or compiled size. -/
private theorem Computed.withTextSizeAdjust_eq (s : Computed) (value : Option Float) :
    s.withTextSizeAdjust value = {s with textSizeAdjust := value} := rfl

/-- Definitional equality.
Says: `withUnderline` is precisely the `underline` record update.
Does not say: anything about parsing, layout or compiled size. -/
private theorem Computed.withUnderline_eq (s : Computed) (value : Bool) :
    s.withUnderline value = {s with underline := value} := rfl

/-- Definitional equality.
Says: `withUnicodeBidi` is precisely the `unicodeBidi` record update.
Does not say: anything about parsing, layout or compiled size. -/
private theorem Computed.withUnicodeBidi_eq (s : Computed) (value : UnicodeBidi) :
    s.withUnicodeBidi value = {s with unicodeBidi := value} := rfl

/-- Definitional equality.
Says: `withVisible` is precisely the `visible` record update.
Does not say: anything about parsing, layout or compiled size. -/
private theorem Computed.withVisible_eq (s : Computed) (value : Bool) :
    s.withVisible value = {s with visible := value} := rfl

/-- Definitional equality.
Says: `withWidth` is precisely the `width` record update.
Does not say: anything about parsing, layout or compiled size. -/
private theorem Computed.withWidth_eq (s : Computed) (value : Length) :
    s.withWidth value = {s with width := value} := rfl

/-- Definitional equality.
Says: `withWordSpacing` is precisely the `wordSpacing` record update.
Does not say: anything about parsing, layout or compiled size. -/
private theorem Computed.withWordSpacing_eq (s : Computed) (value : Length) :
    s.withWordSpacing value = {s with wordSpacing := value} := rfl

/-- Definitional equality.
Says: `withDisplay` is precisely the display and position record update.
Does not say: that a CSS display value is supported. -/
private theorem Computed.withDisplay_eq (s : Computed) (display : Display)
    (pos : PositionStyle) : s.withDisplay display pos = {s with display, pos} := rfl

/-- Definitional equality.
Says: `withDisplay` agrees with the former position update followed by display.
Does not say: that a CSS display value is supported. -/
private theorem Computed.withDisplay_eq_sequential (s : Computed) (display : Display)
    (pos : PositionStyle) : s.withDisplay display pos = {{s with pos} with display} := rfl

/-- Definitional equality.
Says: `withTextAlign` is precisely the alignment and centre-block record update.
Does not say: that a CSS alignment value is supported. -/
private theorem Computed.withTextAlign_eq (s : Computed) (textAlign : TextAlign)
    (centerBlocks : Bool) : s.withTextAlign textAlign centerBlocks =
      {s with textAlign, centerBlocks} := rfl

/-- Definitional equality.
Says: passing the existing centre-block flag changes only the text alignment.
Does not say: that declaration parsing and CSS-wide copying have the same rule. -/
private theorem Computed.withTextAlign_eq_copy (s : Computed) (textAlign : TextAlign) :
    s.withTextAlign textAlign s.centerBlocks = {s with textAlign} := rfl

private def apply (s : Computed) (d : Declaration) : Except String Computed := do
  match d.property with
  | "display" =>
    -- `flow-root` is a block that is the root of a block formatting context (`pos.flowRoot`)
    -- `contents`: no box of its own (`pos.contents`; `Generated.flattenContents`); what is
    -- left of it is an inline box that is never laid out
    let pos := { s.pos with
      flowRoot := d.value == "flow-root"
      contents := d.value == "contents"
      listItem := d.value == "list-item" }
    match (if d.value == "flow-root" then "block" else if d.value == "contents" then "inline" else d.value) with
    | "none" => return (s.withDisplay .none pos)
    | "block" | "list-item" => return (s.withDisplay .block pos)
    | "inline" => return (s.withDisplay .inline pos)
    | "inline-block" => return (s.withDisplay .inlineBlock pos)
    | "table" => return (s.withDisplay .table pos)
    | "inline-table" => return (s.withDisplay .inlineTable pos)
    | "table-row-group" => return (s.withDisplay .tableRowGroup pos)
    | "table-header-group" => return (s.withDisplay .tableHeaderGroup pos)
    | "table-footer-group" => return (s.withDisplay .tableFooterGroup pos)
    | "table-row" => return (s.withDisplay .tableRow pos)
    | "table-cell" => return (s.withDisplay .tableCell pos)
    | "table-caption" => return (s.withDisplay .tableCaption pos)
    | "table-column" => return (s.withDisplay .tableColumn pos)
    | "table-column-group" => return (s.withDisplay .tableColumnGroup pos)
    | "flex" => return (s.withDisplay .flex pos)
    | "inline-flex" => return (s.withDisplay .inlineFlex pos)
    | "grid" => return (s.withDisplay .grid pos)
    | "inline-grid" => return (s.withDisplay .inlineGrid pos)
    | _ => throw "unsupported CSS display"
  | "width" => return (s.withWidth (← sizeLength s.fontSize d.value))
  | "height" => return (s.withHeight (← sizeLength s.fontSize d.value))
  | "margin" => return {s with margin := ← marginValues d.value}
  | "padding" => return {s with padding := ← edgeValues d.value}
  | "margin-top" =>
    if (trim d.value).toLower == "auto" then
      let pos := (s.pos.withMarginOf 0 0).withViewportMargin 0 none
      return {s with margin := {s.margin with top := 0}, autoMarginTop := true, pos}
    let (px, of, viewport) ← marginParts d.value
    let pos := (s.pos.withMarginOf 0 of).withViewportMargin 0 viewport
    return {s with margin := {s.margin with top := px}, autoMarginTop := false, pos}
  | "margin-right" =>
    if (trim d.value).toLower == "auto" then
      let pos := (s.pos.withMarginOf 1 0).withViewportMargin 1 none
      return {s with margin := {s.margin with right := 0}, autoMarginRight := true, pos}
    let (px, of, viewport) ← marginParts d.value
    let pos := (s.pos.withMarginOf 1 of).withViewportMargin 1 viewport
    return {s with margin := {s.margin with right := px}, autoMarginRight := false, pos}
  | "margin-bottom" =>
    if (trim d.value).toLower == "auto" then
      let pos := (s.pos.withMarginOf 2 0).withViewportMargin 2 none
      return {s with margin := {s.margin with bottom := 0}, autoMarginBottom := true, pos}
    let (px, of, viewport) ← marginParts d.value
    let pos := (s.pos.withMarginOf 2 of).withViewportMargin 2 viewport
    return {s with margin := {s.margin with bottom := px}, autoMarginBottom := false, pos}
  | "margin-left" =>
    if (trim d.value).toLower == "auto" then
      let pos := (s.pos.withMarginOf 3 0).withViewportMargin 3 none
      return {s with margin := {s.margin with left := 0}, autoMarginLeft := true, pos}
    let (px, of, viewport) ← marginParts d.value
    let pos := (s.pos.withMarginOf 3 of).withViewportMargin 3 viewport
    return {s with margin := {s.margin with left := px}, autoMarginLeft := false, pos}
  | "letter-spacing" | "word-spacing" =>
    let v := (trim d.value).toLower
    -- a percentage is of the font size (CSS Text 4 §8.1, §8.2)
    -- em values become px here (`tableComputed`); a percentage stays relative
    let parsed := match length v with
      | .ok l => some l
      | .error _ => (tableComputed s.fontSize d.property v).bind fun t => (length t).toOption
    let n ← if v == "normal" then pure (Length.px 0) else match parsed with
      | some (.px n) => pure (Length.px n)
      | some (.percent f) => pure (Length.percent f)
      | some (.calc p n) => pure (Length.calc p n)
      | _ => throw "letter-spacing and word-spacing require a length"
    return if d.property == "letter-spacing" then (s.withLetterSpacing (n)) else (s.withWordSpacing (n))
  | "text-size-adjust" | "-webkit-text-size-adjust" =>
    let v := (trim d.value).toLower
    if v == "auto" then return (s.withTextSizeAdjust (none))
    else if v == "none" then return (s.withTextSizeAdjust (some 1))
    else if v.endsWith "%" then
      let p ← number ((v.dropEnd 1).toString)
      if p.isFinite && p >= 0 then return (s.withTextSizeAdjust (some (p / 100)))
      else throw "text-size-adjust requires a percentage of 0 or more"
    else throw "text-size-adjust requires auto, none or a percentage"
  | "text-indent" =>
    match ← length d.value with
    | .px n => return (s.withTextIndent (.px n))
    | .percent n => return (s.withTextIndent (.percent n))
    | .calc p n => return (s.withTextIndent (.calc p n))
    | _ => throw "text-indent requires a length or a percentage"
  | "text-align" => match (trim d.value).toLower with
    | "start" => return (s.withTextAlign .start false)
    | "left" => return (s.withTextAlign .left false)
    | "right" => return (s.withTextAlign .right false)
    | "end" => return (s.withTextAlign .end_ false)
    | "center" => return (s.withTextAlign .center false)
    -- the value of other engines for HTML's `align=center` (HTML §15.3.3): text centred,
    -- and block-level descendants too
    | "-webkit-center" => return (s.withTextAlign .center true)
    | _ => throw "unsupported CSS text-align"
  -- CSS Masking 1 §7.1: a mask layer whose image is not drawn here (a `url()` that is not a
  -- reference into the document) is a transparent black image: the element is not painted.
  -- `none` and the generated images (gradients) leave it painted, as before.
  | "mask-image" | "-webkit-mask-image" | "mask" | "-webkit-mask" =>
    return {s with masked := maskHides d.value}
  -- the visually hidden pattern (`clipHidden`, `finishEffects`)
  | "clip" => return {s with clipRectEmpty := clipRectEmpty d.value}
  | "clip-path" | "-webkit-clip-path" => return {s with clipPathEmpty := clipPathEmpty d.value}
  | "direction" => match (trim d.value).toLower with
    | "ltr" => return (s.withDirection (.ltr))
    | "rtl" => return (s.withDirection (.rtl))
    | _ => throw "unsupported CSS direction"
  | "unicode-bidi" => match (trim d.value).toLower with
    | "normal" => return (s.withUnicodeBidi (.normal))
    | "embed" => return (s.withUnicodeBidi (.embed))
    | "isolate" => return (s.withUnicodeBidi (.isolate))
    | "bidi-override" => return (s.withUnicodeBidi (.bidiOverride))
    | "isolate-override" => return (s.withUnicodeBidi (.isolateOverride))
    | "plaintext" => return (s.withUnicodeBidi (.plaintext))
    | _ => throw "unsupported CSS unicode-bidi"
  | "padding-top" =>
    let (px, of, viewport) ← paddingParts d.value
    let pos := (s.pos.withPaddingOf 0 of).withViewportPadding 0 viewport
    return {s with padding := {s.padding with top := px}, pos}
  | "padding-right" =>
    let (px, of, viewport) ← paddingParts d.value
    let pos := (s.pos.withPaddingOf 1 of).withViewportPadding 1 viewport
    return {s with padding := {s.padding with right := px}, pos}
  | "padding-bottom" =>
    let (px, of, viewport) ← paddingParts d.value
    let pos := (s.pos.withPaddingOf 2 of).withViewportPadding 2 viewport
    return {s with padding := {s.padding with bottom := px}, pos}
  | "padding-left" =>
    let (px, of, viewport) ← paddingParts d.value
    let pos := (s.pos.withPaddingOf 3 of).withViewportPadding 3 viewport
    return {s with padding := {s.padding with left := px}, pos}
  | "color" => return (s.withColor (← color d.value))
  | "background" | "background-color" =>
    let bg ← if d.value == "transparent" then pure none else some <$> color d.value
    return (s.withBackground (bg))
  | "column-count" =>
    let v := (trim d.value).toLower
    if v == "auto" then return (s.withColumnCount (none))
    let some n := v.toNat? | throw "column-count must be auto or a whole number"
    if n == 0 then throw "column-count must be at least 1"
    return (s.withColumnCount (some (min n 1000)))
  | "column-width" =>
    let v := (trim d.value).toLower
    if v == "auto" then return (s.withColumnWidth (none))
    match tableLength s.fontSize "column-width" v with
    | some (.px w) => if w < 0 then throw "column-width must not be negative" else return (s.withColumnWidth (some w))
    | _ => throw "column-width must be auto or a length"
  | "columns" =>
    -- CSS Multi-column Layout 1 §3.3: a width and a count, in either order, `auto` for either
    let words := ((trim d.value).toLower.splitOn " ").filter (· != "")
    if words.isEmpty || words.length > 2 then throw "columns takes one or two values"
    let mut count : Option Nat := none
    let mut width : Option Float := none
    for w in words do
      if w == "auto" then continue
      match w.toNat? with
      | some n => if n == 0 then throw "column-count must be at least 1" else count := some (min n 1000)
      | none => match tableLength s.fontSize "column-width" w with
        | some (.px x) => width := some (max 0 x)
        | _ => throw "columns: not a count or a length"
    return {s with columnCount := count, columnWidth := width}
  | "background-size" =>
    let parts := (CssValues.commaItems d.value).headD []
    let word := CssValues.serialize parts
    if word == "cover" then return (s.withBackgroundSize (.cover))
    if word == "contain" then return (s.withBackgroundSize (.contain))
    let read := fun cv =>
      let value := CssValues.serialize [cv]
      (length value).toOption.orElse fun _ => tableLength s.fontSize "width" value
    let size := match parts with
      | [a] => (read a).map fun x => BackgroundSize.dimensions x .auto
      | [a,b] => (read a).bind fun x => (read b).map fun y => BackgroundSize.dimensions x y
      | _ => none
    match size with
    | some v => return (s.withBackgroundSize (v))
    | none => throw "unsupported background size"
  | "background-clip" =>
    let clip : String → Except String Nat := fun v => match (trim v).toLower with
      | "border-box" => pure 0
      | "padding-box" => pure 1
      | "content-box" => pure 2
      | _ => throw "unsupported background clip"
    return (s.withBackgroundClip (← ((trim d.value).splitOn ",").mapM clip))
  | "background-repeat" =>
    let parts := (CssValues.commaItems d.value).headD []
    let value := String.intercalate " " (parts.map fun cv => CssValues.serialize [cv])
    let axes ← match value with
      | "repeat" | "repeat repeat" => pure (true,true)
      | "repeat-x" | "repeat no-repeat" => pure (true,false)
      | "repeat-y" | "no-repeat repeat" => pure (false,true)
      | "no-repeat" | "no-repeat no-repeat" => pure (false,false)
      | _ => throw "unsupported background repeat mode"
    return (s.withBackgroundRepeat (axes))
  | "background-position-x" | "background-position-y" =>
    let parts := (CssValues.commaItems d.value).headD []
    let value := String.intercalate " " (parts.map fun cv => CssValues.serialize [cv])
    let some canonical := CssValues.specified d.property value | throw "invalid background position"
    let components := CssValues.stripWs (CssValues.CV.parse (CssValues.computedForm d.property canonical))
    let offset : BackgroundOffset ← match components with
      | [cv@(.fn _ _)] =>
        let some expr := CssValues.Calc.parse cv | throw "unsupported background position calculation"
        pure (.calculation expr {fontSize := tableRat s.fontSize})
      | _ =>
        let some length := tableLength s.fontSize d.property value | throw "unsupported background position"
        pure (.length length)
    if d.property == "background-position-x" then return (s.withBackgroundPositionX (offset))
    return (s.withBackgroundPositionY (offset))
  | "background-image" =>
    let s := {s with backgroundLayers := max 1 (CssValues.commaItems d.value).length}
    if ((trim d.value).toLower.splitOn ",").all (fun v => trim v == "none") then
      return {s with backgroundGradient := none, backgroundImage := none}
    -- The first layer: an image URL (`url(...)`) or a linear gradient, whichever comes first.
    let urlFirst := match firstUrl? d.value, (d.value.toLower.splitOn "url(").head?, (d.value.toLower.splitOn "gradient(").head? with
      | some _, some a, some g => decide (a.length < g.length)
      | some _, _, _ => true
      | none, _, _ => false
    if urlFirst then
      let some u := firstUrl? d.value | throw "background-image: url() not read"
      return {s with backgroundImage := some u, backgroundGradient := none}
    let some args := gradientArgs d.value | throw "background-image: only linear-gradient() and url() are drawn"
    return {s with backgroundGradient := some (← parseLinearGradient args), backgroundImage := none}
  | "font-size" =>
    let v ← pixels d.value
    if v < 0 then throw "font-size must be non-negative"
    return {s with fontSize := v, lineHeight := s.lineHeightFactor.map (v*·) |>.getD s.lineHeight}
  | "line-height" =>
    if d.value == "0px" then
      return {s with lineHeight := 0, lineHeightFactor := none, lineHeightNormal := false}
    let factor ← if d.value.endsWith "px" then pure none
      else some <$> (if d.value == "normal" then pure 1.2 else number d.value)
    let v ← match factor with | none => pixels d.value | some n => pure (n*s.fontSize)
    if v < 0 then throw "line-height must be non-negative"
    return {s with lineHeight := v, lineHeightFactor := factor, lineHeightNormal := d.value == "normal"}
  | "text-wrap-style" =>
    match CssValues.specified d.property d.value with
    | some value => return (s.withBalanceText (value == "balance"))
    | none => throw "invalid text-wrap-style"
  | "text-wrap-mode" =>
    match CssValues.specified d.property d.value with
    | some value => return (s.withBalanceWrap (value != "nowrap"))
    | none => throw "invalid text-wrap-mode"
  | "white-space" | "white-space-collapse" =>
    let nowrap := d.property != "white-space" && s.pos.nowrap
    match (trim d.value).toLower with
    | "pre-line" | "preserve-breaks" =>
      return {s with preformatted := false, preserveSegmentBreaks := true, pos := {s.pos with nowrap}}
    | "pre" | "pre-wrap" | "break-spaces" | "preserve" | "preserve-spaces" =>
      return {s with preformatted := true, preserveSegmentBreaks := false, pos := {s.pos with nowrap}}
    | "nowrap" =>
      return {s with preformatted := false, preserveSegmentBreaks := false, pos := {s.pos with nowrap := true}}
    | "normal" | "collapse" =>
      return {s with preformatted := false, preserveSegmentBreaks := false, pos := {s.pos with nowrap}}
    | _ => throw "unsupported CSS white-space"
  | "opacity" =>
    let value := trim d.value
    let percent := value.endsWith "%"
    let opacity ← number (if percent then (value.dropEnd 1).toString else value)
    if opacity > 0 && opacity < (if percent then 100 else 1) then
      throw "partial CSS opacity needs group compositing"
    return (s.withOpacityZero (decide (opacity ≤ 0)))
  | "visibility" => match d.value with
    | "visible" => return (s.withVisible (true))
    | "hidden" | "collapse" => return (s.withVisible (false))
    | _ => throw "unsupported CSS visibility"
  | "overflow" =>
    if d.value == "visible" then
      return {s with clipOverflow := false, overflowClipOnly := false, pos := {s.pos with scrolls := false}}
    if d.value == "hidden" || d.value == "clip" then
      return {s with clipOverflow := true, overflowClipOnly := d.value == "clip", pos := {s.pos with scrolls := false}}
    -- A scroll container (`pos.scrolls`): nothing scrolls yet, so nothing is clipped away,
    -- but the box holds its floats and its children's margins.
    if d.value == "auto" || d.value == "scroll" || d.value == "overlay" then
      return {s with clipOverflow := false, overflowClipOnly := false, pos := {s.pos with scrolls := true}}
    throw "unsupported CSS overflow mode"
  | "text-decoration" | "text-decoration-line" =>
    if d.value == "underline" then return (s.withUnderline (true))
    if d.value == "none" then return (s.withUnderline (false))
    throw "unsupported CSS text decoration"
  | "border-style" =>
    match Sides.ofList (← (topWords d.value).mapM borderStyle) with
    | some st => return (s.withBorderStyles (st))
    | none => throw "border-style requires one to four styles"
  | "border-top-left-radius" =>
    return (s.withCornerLengths (some {(s.cornerLengths.getD {}) with topLeft := ← cornerPair s.fontSize d.value}))
  | "border-top-right-radius" =>
    return (s.withCornerLengths (some {(s.cornerLengths.getD {}) with topRight := ← cornerPair s.fontSize d.value}))
  | "border-bottom-right-radius" =>
    return (s.withCornerLengths (some {(s.cornerLengths.getD {}) with bottomRight := ← cornerPair s.fontSize d.value}))
  | "border-bottom-left-radius" =>
    return (s.withCornerLengths (some {(s.cornerLengths.getD {}) with bottomLeft := ← cornerPair s.fontSize d.value}))
  | "border-top-width" => return (s.withBorderWidth ({s.borderWidth with top := ← borderWidthPx s.fontSize d.value}))
  | "border-right-width" => return (s.withBorderWidth ({s.borderWidth with right := ← borderWidthPx s.fontSize d.value}))
  | "border-bottom-width" => return (s.withBorderWidth ({s.borderWidth with bottom := ← borderWidthPx s.fontSize d.value}))
  | "border-left-width" => return (s.withBorderWidth ({s.borderWidth with left := ← borderWidthPx s.fontSize d.value}))
  | "border-top-style" | "border-right-style" | "border-bottom-style" | "border-left-style" =>
    let side := ((d.property.drop 7).takeWhile (· != '-')).toString
    return (s.withBorderStyles (s.borderStyles.set side (← borderStyle d.value)))
  | "border-top-color" | "border-right-color" | "border-bottom-color" | "border-left-color" =>
    let side := ((d.property.drop 7).takeWhile (· != '-')).toString
    return (s.withBorderColors (s.borderColors.set side (← borderPaint d.value)))
  | "border-width" => return (s.withBorderWidth (← borderEdges s.fontSize d.value))
  | "border-color" =>
    match Sides.ofList (← (topWords d.value).mapM borderPaint) with
    | some c => return (s.withBorderColors (c))
    | none => throw "border-color requires one to four colours"
  | "border" =>
    -- CSS Backgrounds 3 §4.4: width, style and colour in any order; each omitted one is reset.
    let mut out := {s with borderWidth := ⟨3,3,3,3⟩, borderStyles := .all .none, borderColors := .all .current,
                           borderImage := {}}
    for part in topWords d.value do
      if let .ok style := borderStyle part then out := {out with borderStyles := .all style}
      else if let .ok w := borderWidthPx s.fontSize part then out := {out with borderWidth := ⟨w,w,w,w⟩}
      else out := {out with borderColors := .all (← borderPaint part)}
    return out
  | "border-image" => return s.withBorderImage (← borderImageShorthand s.fontSize d.value)
  | "border-image-source" =>
    return s.withBorderImage {s.borderImage with source := ← borderImageSource d.value}
  | "border-image-slice" =>
    let ws := topWords d.value
    let fill := ws.any fun w => (trim w).toLower == "fill"
    let amounts := ws.filter fun w => (trim w).toLower != "fill"
    let amounts := if amounts.isEmpty then ["100%"] else amounts
    return s.withBorderImage {s.borderImage with slice := ← borderImageSides s.fontSize true false false amounts, fill}
  | "border-image-width" =>
    return s.withBorderImage {s.borderImage with width := ← borderImageSides s.fontSize true true true (topWords d.value)}
  | "border-image-outset" =>
    return s.withBorderImage {s.borderImage with outset := ← borderImageSides s.fontSize false true false (topWords d.value)}
  | "border-image-repeat" =>
    let (a,b) ← borderImageModes (topWords d.value)
    return s.withBorderImage {s.borderImage with repeatX := a, repeatY := b}
  | "border-spacing" =>
    match ← (words d.value).mapM pixels with
    | [a] => if a < 0 then throw "negative border-spacing" else return {s with borderSpacingX := a, borderSpacingY := a}
    | [a,b] => if a < 0 || b < 0 then throw "negative border-spacing" else return {s with borderSpacingX := a, borderSpacingY := b}
    | _ => throw "border-spacing requires one or two lengths"
  | "border-collapse" => match d.value with
    | "collapse" => return (s.withBorderCollapse (true))
    | "separate" => return (s.withBorderCollapse (false))
    | _ => throw "unsupported CSS border-collapse"
  | "caption-side" => match d.value with
    | "top" => return (s.withCaptionBottom (false))
    | "bottom" => return (s.withCaptionBottom (true))
    | _ => throw "unsupported CSS caption-side"
  | "table-layout" => match d.value with
    | "fixed" => return (s.withTableFixed (true))
    | "auto" => return (s.withTableFixed (false))
    | _ => throw "unsupported CSS table-layout"
  | "vertical-align" => match d.value with
    | "top" | "text-top" => return {s with verticalAlign := .top, shift := 0}
    | "middle" => return {s with verticalAlign := .middle, shift := 0}
    | "bottom" | "text-bottom" => return {s with verticalAlign := .bottom, shift := 0}
    | "baseline" => return {s with verticalAlign := .baseline, shift := 0}
    | "super" => return {s with verticalAlign := .baseline, shift := 1}
    | "sub" => return {s with verticalAlign := .baseline, shift := -1}
    | _ => throw "unsupported CSS vertical-align"
  | "min-width" => return (s.withMinWidth (← limit s.fontSize d.value))
  | "max-width" => return (s.withMaxWidth (← limit s.fontSize d.value))
  | "min-height" => return (s.withMinHeight (← limit s.fontSize d.value))
  | "max-height" => return (s.withMaxHeight (← limit s.fontSize d.value))
  | "object-position" =>
    let some value := tableComputed s.fontSize d.property d.value | throw "invalid CSS object-position"
    let some (x,y) := CssValues.positionXY value | throw "unsupported CSS object-position"
    let some x := objectPositionAxis x | throw "unsupported horizontal object-position"
    let some y := objectPositionAxis y | throw "unsupported vertical object-position"
    return (s.withObjectPosition (some (x,y)))
  | "object-fit" => match (trim d.value).toLower with
    | "fill" => return (s.withObjectFit (.fill))
    | "contain" => return (s.withObjectFit (.contain))
    | "cover" => return (s.withObjectFit (.cover))
    | "none" => return (s.withObjectFit (.none))
    | "scale-down" => return (s.withObjectFit (.scaleDown))
    | _ => throw "unsupported CSS object-fit"
  | "font-weight" =>
    -- CSS Fonts 4 §2.2: a keyword or a number; `bolder` and `lighter` under the parent's weight.
    match FontSynthesis.weight? s.inheritedWeight d.value with
    | some weight => return (s.withFontWeight (weight))
    | none => throw "unsupported CSS font-weight"
  | "font-style" =>
    match FontSynthesis.oblique? d.value with
    | some oblique => return {s with oblique}
    | none => throw "unsupported CSS font-style"
  | "font-family" =>
    -- CSS Fonts 4 §2.1: a list of families, tried in order (`familyNames`).
    let some names := familyNames d.value | throw s!"unsupported font family syntax: {d.value}"
    if names.any (·.contains ',') then throw s!"unsupported font family syntax: {d.value}"
    return (s.withFontFamily (familyValue names))
  | property =>
    -- The values of flex and grid layout: each reader checks the property name first.
    if let some flex := s.flex.set s.fontSize property d.value then return {s with flex}
    if let some align := s.align.set s.fontSize property d.value then return {s with align}
    if let some pos := s.pos.set s.fontSize property d.value then return {s with pos}
    if let some grid := s.grid.set s.fontSize property d.value then return {s with grid}
    throw s!"unsupported CSS property: {d.property}"

/-! ### Values this profile's parsers do not read, through the property table

The parsers above read a small set of forms (`px`, `%`, nine colour names, hex and `rgb()`,
a few keywords). A declaration they refuse is given a second reading: the property table
(`CssValues`) reads the value in full CSS (every unit, `calc()` and the other math
functions, every colour syntax, keywords in any case), computes it against the element's
font size, and writes it in a form the parsers above do read. A declaration the parsers
read is never changed, so nothing that was laid out before is laid out differently; a
declaration neither reading understands is dropped as before. -/

/-- A colour as `#rrggbb` (the alpha is not kept: this profile has opaque colours), or
`transparent` when the alpha is 0; `none` when the value is not a colour with sRGB
coordinates (`currentcolor`, `lab()` ...). -/
def colorHex (value : String) : Option String :=
  match CssValues.specified "color" value with
  | none => none
  | some s =>
    let hex2 := fun (v : Rat) =>
      let n := min 255 (v.floor.toNat)
      String.ofList ((Nat.toDigits 16 (n / 16)) ++ (Nat.toDigits 16 (n % 16)))
    match CssValues.stripWs (CssValues.CV.parse (CssValues.computed {} "color" s)) with
    | [.fn name args] =>
      let nums := (CssValues.stripWs args).filterMap fun cv => match cv with
        | .tok (.num v _) => some v
        | _ => none
      match name, nums with
      | "rgb", [r, g, b] => some ("#" ++ hex2 r ++ hex2 g ++ hex2 b)
      | "rgba", [r, g, b, a] => if a == 0 then some "transparent" else some ("#" ++ hex2 r ++ hex2 g ++ hex2 b)
      | _, _ => none
    | _ => none

/-- The absolute font size keywords (CSS Fonts 4 §3.5, medium 16px) in px. -/
def fontSizeKeyword : String → Option Float
  | "xx-small" => some 9 | "x-small" => some 10 | "small" => some 13 | "medium" => some 16
  | "large" => some 18 | "x-large" => some 24 | "xx-large" => some 32 | "xxx-large" => some 48
  | _ => none

/-- A percentage text as a fraction. -/
def percentOf (text : String) : Option Float :=
  if text.endsWith "%" then (number (text.dropEnd 1).toString).toOption.map (· / 100) else none

/-- The properties whose reading by the table needs the style so far (the font size):
`tableDynamic` reads them; every other property is read by `tableStaticRead` from its name
and value alone. -/
def tableIsDynamic : String → Bool
  | "font-size" | "line-height" | "border" | "border-width"
  | "width" | "height" | "min-width" | "max-width" | "min-height" | "max-height"
  | "margin-top" | "margin-right" | "margin-bottom" | "margin-left"
  | "padding-top" | "padding-right" | "padding-bottom" | "padding-left" | "border-spacing"
  | "letter-spacing" | "word-spacing" | "text-indent" => true
  | _ => false

/-- The reading of a declaration that does not depend on the style: colours, keywords,
`display`, border styles. The same for every element, so a sheet reads each declaration
once (`TableMemo`). -/
def tableStaticRead (prop val : String) : Option String :=
  let value := fun (v : String) => some v
  match prop with
  | "color" | "border-color" => (colorHex val).bind fun h => if h == "transparent" then none else value h
  | "background-color" | "background" =>
    -- also the colour of a `background` shorthand (`declarations` reads it as the colour)
    match colorHex val with
    | some h => value h
    | none =>
      let parts := (CssValues.stripWs (CssValues.CV.parse val)).map fun cv => CssValues.serialize [cv]
      match parts.findSome? colorHex with
      | some h => value h
      | none =>
        -- a `background` with no colour sets the colour to its initial value (CSS
        -- Backgrounds 3 §3.10), when it is a background value at all
        -- (the colour that `declarationsOf` takes from a `background` is a `background-color`
        -- declaration with the shorthand's value)
        if (prop == "background" || prop == "background-color") &&
            (CssValues.specified "background-color" val).isNone && (CssValues.specified "background" val).isSome then
          value "transparent"
        else none
  | "border-top-style" | "border-right-style" | "border-bottom-style" | "border-left-style" =>
    match (CssValues.specified prop val) with
    | some w => value (if ["none", "hidden", "inset", "outset", "dotted", "dashed", "double", "groove", "ridge"].contains w then w else "solid")
    | none => none
  | "border-top-color" | "border-right-color" | "border-bottom-color" | "border-left-color" =>
    (colorHex val).bind fun h => if h == "transparent" then none else value h
  | "border-style" =>
    match (words val.toLower).head? with
    | some w => if (CssValues.specified "border-top-style" w).isSome then value (if ["none", "hidden", "inset", "outset", "dotted", "dashed", "double", "groove", "ridge"].contains w then w else "solid") else none
    | none => none
  | "display" =>
    match (CssValues.specified "display" val) with
    | none => none
    | some t =>
      if ["flex", "grid", "flow-root", "grid-lanes", "block ruby", "block math"].contains t then value "block"
      -- CSS Display 4 §2: `math` is `inline math`; MathML Core §4.1 lays out an inline math
      -- box as an atomic inline (`Rendering/MathLayout.lean`)
      else if ["inline-flex", "inline-grid", "inline-grid-lanes", "ruby", "inline list-item", "math", "inline math"].contains t then value "inline-block"
      else if t == "run-in" then value "inline"
      -- the legacy flexible boxes (CSS Display 3 §2.6 note: -webkit-box) as flex containers
      else if t == "-webkit-box" then value "flex"
      else if t == "-webkit-inline-box" then value "inline-flex"
      else value t
  | "text-align" =>
    match (CssValues.specified "text-align" val) with
    | some "justify" => value "start"
    | some "-webkit-center" => value "center"
    | some "-webkit-left" => value "left"
    | some "-webkit-right" => value "right"
    | some t => value t
    | none => none
  | "text-decoration" | "text-decoration-line" =>
    if (CssValues.specified "text-decoration" val).isSome then
      value (if (words val.toLower).contains "underline" then "underline" else "none")
    else none
  | _ =>
    -- a keyword property: the table's canonical form (lower case)
    (CssValues.specified prop val).bind fun t => if t == val then none else value t


/-- The reading of a declaration of a property in `tableIsDynamic`, against the font size of
the style `s`. -/
def tableDynamic (s : Computed) (d : Declaration) : Option String :=
  let value := fun (v : String) => some v
  let px := fun (x : Float) => CssValues.fmtRat (ratOfFloat x) ++ "px"
  match d.property with
  | "font-size" =>
    match (tableComputed s.fontSize "font-size" d.value).map (·.toLower) with
    | none => none
    | some t =>
      match fontSizeKeyword t, percentOf t with
      | some size, _ => value (px size)
      | _, some fraction => value (px (fraction * s.fontSize))
      | _, _ =>
        if t == "larger" then value (px (s.fontSize * 1.2))
        else if t == "smaller" then value (px (s.fontSize / 1.2))
        else value t
  | "line-height" =>
    match tableComputed s.fontSize "line-height" d.value with
    | none => none
    | some t =>
      match percentOf t with
      | some fraction => value (px (fraction * s.fontSize))
      | none => value t
  | "border" =>
    match CssValues.expand "border" d.value with
    | none => none
    | some ds =>
      let width := ((ds.lookup "border-top-width").bind (tableComputed s.fontSize "border-top-width")).getD "3px"
      let style := (ds.lookup "border-top-style").getD "none"
      let style := if ["none", "hidden", "solid", "inset", "outset"].contains style then style else "solid"
      let colour := ((ds.lookup "border-top-color").bind colorHex).filter (· != "transparent")
      value (" ".intercalate ([width, style] ++ colour.toList))
  | "border-width" =>
    (tableComputed s.fontSize "border-width" d.value).map fun t =>
      " ".intercalate ((words t).map fun w => (CssValues.lineWidthKeyword w).getD w)
  | "width" | "height" | "min-width" | "max-width" | "min-height" | "max-height"
  | "margin-top" | "margin-right" | "margin-bottom" | "margin-left"
  | "padding-top" | "padding-right" | "padding-bottom" | "padding-left" | "border-spacing"
  | "letter-spacing" | "word-spacing" | "text-indent" =>
    (tableComputed s.fontSize d.property d.value).bind value
  | _ => none

/-- A declaration this profile's parsers refused, written as they read it, when the
property table reads it: lengths in px, colours as hex, `display` as the nearest box this
profile lays out, border styles it does not draw as `solid`. `s` is the style so far (its
font size is the element's, or the parent's for `font-size` itself). -/
def tableValue (s : Computed) (d : Declaration) : Option String :=
  if tableIsDynamic d.property then tableDynamic s d else tableStaticRead d.property d.value

/-- The memo of declaration `d` (`TableMemo`): the reading is made when first asked for. A
property read against the font size has no style-independent reading, so its memo is none. -/
def TableMemo.make (d : Declaration) : TableMemo :=
  ⟨d.property, d.value, Thunk.mk fun _ => if tableIsDynamic d.property then none else tableStaticRead d.property d.value⟩

/-- `tableValue` reading the style-independent part from `memo` when `memo` is that of
this property and value (`tableValueM_eq`); a memo of another declaration is ignored. -/
def tableValueM (memo : Option TableMemo) (s : Computed) (d : Declaration) : Option String :=
  match memo with
  | some m =>
    if m.property == d.property && m.value == d.value then
      (if tableIsDynamic d.property then tableDynamic s d else m.result.get)
    else tableValue s d
  | none => tableValue s d

/-- A memo made by `TableMemo.make` for a declaration with the same property and value as
`d` gives `tableValue`. Kind: equivalence. -/
theorem tableValueM_make_eq (s : Computed) (d d0 : Declaration)
    (hp : d0.property = d.property) (hv : d0.value = d.value) :
    tableValueM (some (TableMemo.make d0)) s d = tableValue s d := by
  simp only [tableValueM, TableMemo.make, hp, hv, beq_self_eq_true, Bool.and_self, if_true, tableValue]
  by_cases h : tableIsDynamic d.property = true
  · simp [h]
  · simp [h, Thunk.get]

/-- The declaration with the value the table gives (`tableValue`): the same property. -/
def tableDeclaration (s : Computed) (d : Declaration) : Option Declaration :=
  (tableValue s d).map fun v => { d with value := v }

-- The readings of the table are those from before the split into a static and a dynamic
-- part (values from the previous `tableValue`), and a memo gives the same reading.
#guard tableValue {} ⟨"display", "flex", false⟩ == some "block"
#guard tableValue {} ⟨"display", "inline-grid", false⟩ == some "inline-block"
#guard tableValue {} ⟨"color", "rgb(1 2 3)", false⟩ == some "#010203"
#guard tableValue {} ⟨"border-top-style", "ridge", false⟩ == some "ridge"
#guard tableValue {} ⟨"border-top-style", "dotted", false⟩ == some "dotted"
#guard tableValue {} ⟨"width", "2em", false⟩ == some "32px"
#guard tableValue {} ⟨"font-size", "larger", false⟩ == tableValue {} ⟨"font-size", "larger", true⟩
#guard tableValue {fontSize := 10} ⟨"line-height", "150%", false⟩ == some "15px"
#guard tableValue {} ⟨"border", "2px dashed red", false⟩ == some "2px solid #ff0000"
#guard tableValue {} ⟨"visibility", "VISIBLE", false⟩ == some "visible"
#guard (["display","text-align","color","background","border-top-style","width","font-size","visibility"].all fun p =>
  ["flex","VISIBLE","rgb(1 2 3)","2em","larger","x y","dotted"].all fun v =>
    let d : Declaration := ⟨p, v, false⟩
    tableValueM (some (TableMemo.make d)) {} d == tableValue {} d &&
    -- a memo made for another value is ignored
    tableValueM (some (TableMemo.make ⟨p, "flex", false⟩)) {} d == tableValue {} d)

/-- `tableDeclaration` through a memo. -/
def tableDeclarationM (memo : Option TableMemo) (s : Computed) (d : Declaration) : Option Declaration :=
  (tableValueM memo s d).map fun v => { d with value := v }

theorem tableDeclarationM_make_eq (s : Computed) (d d0 : Declaration)
    (hp : d0.property = d.property) (hv : d0.value = d.value) :
    tableDeclarationM (some (TableMemo.make d0)) s d = tableDeclaration s d := by
  simp only [tableDeclarationM, tableDeclaration, tableValueM_make_eq s d d0 hp hv]

theorem tableDeclaration_property (s : Computed) (d d' : Declaration) (h : tableDeclaration s d = some d') :
    d'.property = d.property := by
  unfold tableDeclaration at h
  cases hv : tableValue s d with
  | none => simp [hv] at h
  | some v => simp only [hv, Option.map_some, Option.some.injEq] at h; rw [← h]

/-- The properties `apply` names in its own arms. -/
def ownProperties : List String :=
  ["display","width","height","margin","padding","margin-top","margin-right","margin-bottom","margin-left",
   "text-align","direction","unicode-bidi","padding-top","padding-right","padding-bottom","padding-left",
   "color","background","background-color","font-size","line-height","white-space","white-space-collapse",
   "text-wrap-style","text-wrap-mode",
   "visibility","opacity","overflow","text-decoration","text-decoration-line","border-style",
   "border-top-left-radius","border-top-right-radius","border-bottom-right-radius","border-bottom-left-radius",
   "border-top-width","border-right-width","border-bottom-width","border-left-width",
   "border-top-style","border-right-style","border-bottom-style","border-left-style",
   "border-top-color","border-right-color","border-bottom-color","border-left-color",
   "border-width","border-color","border","border-spacing","border-collapse","caption-side","table-layout",
   "vertical-align","min-width","max-width","min-height","max-height","object-fit","object-position","font-weight","font-style",
   "font-family","letter-spacing","word-spacing","text-indent","text-size-adjust","-webkit-text-size-adjust","background-image","background-clip","background-size","background-repeat",
   "background-position-x","background-position-y","border-image","border-image-source","border-image-slice","border-image-width","border-image-outset","border-image-repeat","column-count","column-width","columns","mask-image","mask","-webkit-mask-image","-webkit-mask","clip","clip-path","-webkit-clip-path"]

/-- A property `apply` may read: its own arms (`ownProperties`), the names the flex,
alignment, position and grid readers take, `content`, and the prefixed names those readers
map to a standard one (`-webkit-`, `-moz-`, `grid-`). For any other property `apply`
refuses every value (`apply_other`). -/
def appliedName (p : String) : Bool :=
  p.startsWith "-webkit-" || p.startsWith "-moz-" || p.startsWith "grid-" || p == "content" ||
    p == "counter-reset" || p == "counter-increment" || p == "counter-set" ||
    ownProperties.contains p || flexProperties.contains p || alignProperties.contains p ||
    positionProperties.contains p || gridProperties.contains p

/-- Kind: equivalence (the guard of a fast path). Says: `apply` refuses a declaration of a
property that `appliedName` does not name, whatever its value and the style. -/
theorem apply_other (s : Computed) (d : Declaration) (h : appliedName d.property = false) :
    ∃ e, apply s d = .error e := by
  simp only [appliedName, Bool.or_eq_false_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hw, hm⟩, hg⟩, hc⟩, hcr⟩, hci⟩, hcs⟩, hown⟩, hflex⟩, halign⟩, hpos⟩, hgrid⟩ := h
  have h1 : FlexStyle.set s.fontSize s.flex d.property d.value = none := by
    unfold FlexStyle.set
    simp only [hw, Bool.false_eq_true, if_false]
    rw [if_pos (by simpa using hflex)]
  have h2 : AlignStyle.set s.fontSize s.align d.property d.value = none := by
    unfold AlignStyle.set
    simp only [hw, hg, Bool.or_false, Bool.false_eq_true, if_false]
    rw [if_pos (by simpa using halign)]
  have h3 : PositionStyle.set s.fontSize s.pos d.property d.value = none := by
    unfold PositionStyle.set
    simp only [hw, hm, Bool.or_false, Bool.false_eq_true, if_false, hc, hcr, hci, hcs]
    rw [if_pos (by simpa using hpos)]
  have h4 : GridStyle.set s.fontSize s.grid d.property d.value = none := by
    unfold GridStyle.set
    rw [if_pos (by simpa using hgrid)]
  unfold apply
  split
  all_goals first
    | (rename_i heq; simp [heq, ownProperties] at hown; done)
    | (simp only [h1, h2, h3, h4]; exact ⟨_, rfl⟩)

/-- A value or property this profile can not use leaves the style as it was: after the
second reading through the property table (`tableDeclaration`). -/
private def applyOrKeepSlow (s : Computed) (d : Declaration) : Computed :=
  match apply s d with
  | .ok r => r
  | .error _ =>
    match tableDeclaration s d with
    | some d' => (apply s d').toOption.getD s
    | none => s

/-- `applyOrKeepSlow` with no reading at all for a property that `apply` never reads
(`appliedName`): on a documentation page with modern sheets the table's reading of such
declarations was a fifth of each layout. The same style (`applyOrKeep_eq`). -/
private def applyOrKeep (s : Computed) (d : Declaration) : Computed :=
  if appliedName d.property then applyOrKeepSlow s d else s

/-- Kind: equivalence (the fast path changes no style). -/
private theorem applyOrKeep_eq (s : Computed) (d : Declaration) : applyOrKeep s d = applyOrKeepSlow s d := by
  unfold applyOrKeep
  split
  · rfl
  · rename_i h
    have h : appliedName d.property = false := by simpa using h
    obtain ⟨e, he⟩ := apply_other s d h
    unfold applyOrKeepSlow
    rw [he]
    cases ht : tableDeclaration s d with
    | none => rfl
    | some d' =>
      have hp := tableDeclaration_property s d d' ht
      obtain ⟨e', he'⟩ := apply_other s d' (by rw [hp]; exact h)
      simp only [he']
      rfl

/-- `applyOrKeep` with the style-independent table reading of `d` taken from `memo`. -/
private def applyOrKeepM (memo : Option TableMemo) (s : Computed) (d : Declaration) : Computed :=
  if appliedName d.property then
    match apply s d with
    | .ok r => r
    | .error _ =>
      match tableDeclarationM memo s d with
      | some d' => (apply s d').toOption.getD s
      | none => s
  else s

/-- Kind: equivalence (a memo of the declaration changes no style). -/
private theorem applyOrKeepM_make_eq (s : Computed) (d d0 : Declaration)
    (hp : d0.property = d.property) (hv : d0.value = d.value) :
    applyOrKeepM (some (TableMemo.make d0)) s d = applyOrKeep s d := by
  unfold applyOrKeepM applyOrKeep applyOrKeepSlow
  rw [tableDeclarationM_make_eq s d d0 hp hv]

/-! ### CSS-wide keywords (CSS Cascade 4 §7.3) -/

/-- Style `s` with property `property` of this profile as `source` has it; none for a
property the profile does not have. The font size carries the line height with it, as a
declared font size does; `font` is the size, the family and the line height; `border` the
widths, the style and the colour. -/
def copyProperty (property : String) (source s : Computed) : Option Computed :=
  let lineHeightOf := fun (size : Float) (factor : Option Float) (height : Float) => (factor.map (size * ·)).getD height
  match property with
  | "display" =>
    let pos := {s.pos with contents := source.pos.contents, listItem := source.pos.listItem}
    some (s.withDisplay source.display pos)
  | "width" => some (s.withWidth (source.width))
  | "height" => some (s.withHeight (source.height))
  | "margin-top" =>
    let pos := s.pos.withViewportMargin 0 ((source.pos.viewportMargins.find? (fun (edge, _) => edge == 0)).map Prod.snd)
    some {s with margin := {s.margin with top := source.margin.top}, pos}
  | "margin-right" =>
    let pos := s.pos.withViewportMargin 1 ((source.pos.viewportMargins.find? (fun (edge, _) => edge == 1)).map Prod.snd)
    some {s with margin := {s.margin with right := source.margin.right}, autoMarginRight := source.autoMarginRight, pos}
  | "margin-bottom" =>
    let pos := s.pos.withViewportMargin 2 ((source.pos.viewportMargins.find? (fun (edge, _) => edge == 2)).map Prod.snd)
    some {s with margin := {s.margin with bottom := source.margin.bottom}, pos}
  | "margin-left" =>
    let pos := s.pos.withViewportMargin 3 ((source.pos.viewportMargins.find? (fun (edge, _) => edge == 3)).map Prod.snd)
    some {s with margin := {s.margin with left := source.margin.left}, autoMarginLeft := source.autoMarginLeft, pos}
  | "padding-top" =>
    let pos := s.pos.withViewportPadding 0 ((source.pos.viewportPadding.find? (fun (edge, _) => edge == 0)).map Prod.snd)
    some {s with padding := {s.padding with top := source.padding.top}, pos}
  | "padding-right" =>
    let pos := s.pos.withViewportPadding 1 ((source.pos.viewportPadding.find? (fun (edge, _) => edge == 1)).map Prod.snd)
    some {s with padding := {s.padding with right := source.padding.right}, pos}
  | "padding-bottom" =>
    let pos := s.pos.withViewportPadding 2 ((source.pos.viewportPadding.find? (fun (edge, _) => edge == 2)).map Prod.snd)
    some {s with padding := {s.padding with bottom := source.padding.bottom}, pos}
  | "padding-left" =>
    let pos := s.pos.withViewportPadding 3 ((source.pos.viewportPadding.find? (fun (edge, _) => edge == 3)).map Prod.snd)
    some {s with padding := {s.padding with left := source.padding.left}, pos}
  | "color" => some (s.withColor (source.color))
  | "background" | "background-color" => some (s.withBackground (source.background))
  | "background-image" => some {s with backgroundGradient := source.backgroundGradient, backgroundImage := source.backgroundImage}
  | "background-size" => some (s.withBackgroundSize (source.backgroundSize))
  | "background-repeat" => some (s.withBackgroundRepeat (source.backgroundRepeat))
  | "border-top-left-radius" => some (s.withCornerLengths (some {(s.cornerLengths.getD {}) with
      topLeft := (source.cornerLengths.getD {}).topLeft}))
  | "border-top-right-radius" => some (s.withCornerLengths (some {(s.cornerLengths.getD {}) with
      topRight := (source.cornerLengths.getD {}).topRight}))
  | "border-bottom-right-radius" => some (s.withCornerLengths (some {(s.cornerLengths.getD {}) with
      bottomRight := (source.cornerLengths.getD {}).bottomRight}))
  | "border-bottom-left-radius" => some (s.withCornerLengths (some {(s.cornerLengths.getD {}) with
      bottomLeft := (source.cornerLengths.getD {}).bottomLeft}))
  | "background-clip" => some (s.withBackgroundClip (source.backgroundClip))
  | "background-position-x" => some (s.withBackgroundPositionX (source.backgroundPositionX))
  | "background-position-y" => some (s.withBackgroundPositionY (source.backgroundPositionY))
  | "column-count" => some (s.withColumnCount (source.columnCount))
  | "column-width" => some (s.withColumnWidth (source.columnWidth))
  | "font-size" =>
    some {s with fontSize := source.fontSize, lineHeight := lineHeightOf source.fontSize s.lineHeightFactor s.lineHeight}
  | "font-family" => some (s.withFontFamily (source.fontFamily))
  | "font-weight" => some (s.withFontWeight (source.fontWeight))
  | "font-style" => some {s with oblique := source.oblique}
  | "line-height" =>
    some {s with lineHeightFactor := source.lineHeightFactor, lineHeightNormal := source.lineHeightNormal,
                 lineHeight := lineHeightOf s.fontSize source.lineHeightFactor source.lineHeight}
  | "font" =>
    some {s with fontSize := source.fontSize, fontFamily := source.fontFamily, lineHeightFactor := source.lineHeightFactor,
                 lineHeightNormal := source.lineHeightNormal,
                 lineHeight := lineHeightOf source.fontSize source.lineHeightFactor source.lineHeight,
                 fontWeight := source.fontWeight, oblique := source.oblique}
  | "visibility" => some (s.withVisible (source.visible))
  | "opacity" => some (s.withOpacityZero (source.opacityZero))
  | "text-wrap-style" => some (s.withBalanceText (source.balanceText))
  | "text-wrap-mode" => some (s.withBalanceWrap (source.balanceWrap))
  | "white-space" | "white-space-collapse" =>
    let nowrap := if property == "white-space" then source.pos.nowrap else s.pos.nowrap
    some {s with preformatted := source.preformatted, preserveSegmentBreaks := source.preserveSegmentBreaks,
                 pos := {s.pos with nowrap}}
  | "overflow" => some {s with clipOverflow := source.clipOverflow, overflowClipOnly := source.overflowClipOnly,
                               pos := {s.pos with scrolls := source.pos.scrolls}}
  | "text-decoration" | "text-decoration-line" => some (s.withUnderline (source.underline))
  | "border-width" => some (s.withBorderWidth (source.borderWidth))
  | "border-style" => some (s.withBorderStyles (source.borderStyles))
  | "border-color" => some (s.withBorderColors (source.borderColors))
  | "border" => some {s with borderWidth := source.borderWidth, borderStyles := source.borderStyles, borderColors := source.borderColors,
                              borderImage := source.borderImage}
  | "border-image" => some (s.withBorderImage source.borderImage)
  | "border-image-source" =>
    some (s.withBorderImage {s.borderImage with source := source.borderImage.source})
  | "border-image-slice" =>
    some (s.withBorderImage {s.borderImage with
      slice := source.borderImage.slice, fill := source.borderImage.fill})
  | "border-image-width" =>
    some (s.withBorderImage {s.borderImage with width := source.borderImage.width})
  | "border-image-outset" =>
    some (s.withBorderImage {s.borderImage with outset := source.borderImage.outset})
  | "border-image-repeat" =>
    some (s.withBorderImage {s.borderImage with repeatX := source.borderImage.repeatX, repeatY := source.borderImage.repeatY})
  | "border-spacing" => some {s with borderSpacingX := source.borderSpacingX, borderSpacingY := source.borderSpacingY}
  | "border-collapse" => some (s.withBorderCollapse (source.borderCollapse))
  | "caption-side" => some (s.withCaptionBottom (source.captionBottom))
  | "table-layout" => some (s.withTableFixed (source.tableFixed))
  | "vertical-align" => some {s with verticalAlign := source.verticalAlign}
  | "min-width" => some (s.withMinWidth (source.minWidth))
  | "max-width" => some (s.withMaxWidth (source.maxWidth))
  | "min-height" => some (s.withMinHeight (source.minHeight))
  | "max-height" => some (s.withMaxHeight (source.maxHeight))
  | "object-fit" => some (s.withObjectFit (source.objectFit))
  | "object-position" => some (s.withObjectPosition (source.objectPosition))
  | "text-align" => some (s.withTextAlign source.textAlign s.centerBlocks)
  | "letter-spacing" => some (s.withLetterSpacing (source.letterSpacing))
  | "word-spacing" => some (s.withWordSpacing (source.wordSpacing))
  | "text-indent" => some (s.withTextIndent (source.textIndent))
  | "text-size-adjust" | "-webkit-text-size-adjust" => some (s.withTextSizeAdjust (source.textSizeAdjust))
  | "direction" => some (s.withDirection (source.direction))
  | "unicode-bidi" => some (s.withUnicodeBidi (source.unicodeBidi))
  | _ => none

/-- The properties of this profile that are inherited (CSS 2 and the modules that define
them). -/
def inheritedProperties : List String :=
  ["color","font","font-size","font-family","font-weight","font-style","line-height","visibility","border-spacing","border-collapse",
   "caption-side","text-align","direction","white-space","white-space-collapse","text-wrap-style","text-wrap-mode",
   "text-size-adjust","-webkit-text-size-adjust"]

/-- The style a CSS-wide keyword takes the property from (CSS Cascade 4 §7.3): `inherit`
the parent's; `initial` the initial values (the fields of an empty `Computed`); `unset`
one or the other as the property is inherited or not; `revert` and `revert-layer` the
element's start, `start`: what the user agent gives the element before author rules
(this profile holds those as the start of `computedFrom`, not as declarations, and has no
user origin). None for any other value. -/
def wideSource (parent start : Computed) (d : Declaration) : Option Computed :=
  if d.value.utf8ByteSize > 14 then none
  else match (trim d.value).toLower with
    | "inherit" => some parent
    | "initial" => some {}
    | "unset" => some (if inheritedProperties.contains d.property then parent else {})
    | "revert" | "revert-layer" => some start
    | _ => none

/-- A winning declaration applied to the style so far: a CSS-wide keyword copies the
property from the style it names (`wideSource`); any other value is read by the profile
(`applyOrKeep`). A keyword on a property the profile does not have changes nothing. -/
private def applyWinner (parent start s : Computed) (d : Declaration) : Computed :=
  match wideSource parent start d with
  | some source => (copyProperty d.property source s).getD s
  | none => applyOrKeep s d

/-- `applyWinner` with the table reading of `d` taken from `memo` (`computedFrom`). -/
private def applyWinnerM (memo : Option TableMemo) (parent start s : Computed) (d : Declaration) : Computed :=
  match wideSource parent start d with
  | some source => (copyProperty d.property source s).getD s
  | none => applyOrKeepM memo s d

/-- Kind: equivalence (a memo of the declaration changes no style). -/
private theorem applyWinnerM_make_eq (parent start s : Computed) (d d0 : Declaration)
    (hp : d0.property = d.property) (hv : d0.value = d.value) :
    applyWinnerM (some (TableMemo.make d0)) parent start s d = applyWinner parent start s d := by
  unfold applyWinnerM applyWinner
  cases wideSource parent start d with
  | some source => rfl
  | none => exact applyOrKeepM_make_eq s d d0 hp hv

/-- The ordinary winning-declaration path sets a zero pixel line height and
clears the inherited unitless factor and `normal`, preserving the remaining style fields. -/
theorem applyWinner_lineHeight_zeroPx (parent start s : Computed) :
    applyWinner parent start s ⟨"line-height", "0px", false⟩ =
      {s with lineHeight := 0, lineHeightFactor := none, lineHeightNormal := false} := by
  have wide : wideSource parent start ⟨"line-height", "0px", false⟩ = none := by
    have spelling : (trim "0px").toLower = "0px" := by cbv
    simp [wideSource, spelling]
  have supported : appliedName "line-height" = true := by simp [appliedName, ownProperties]
  have value : apply s ⟨"line-height", "0px", false⟩ =
      .ok {s with lineHeight := 0, lineHeightFactor := none, lineHeightNormal := false} := rfl
  simp only [applyWinner, wide, applyOrKeep, supported, if_true, applyOrKeepSlow, value]

#print axioms applyWinner_lineHeight_zeroPx

/-- `inherit` gives the parent's value. -/
theorem copyProperty_color (source s : Computed) :
    (copyProperty "color" source s).map (·.color) = some source.color := rfl

theorem copyProperty_width (source s : Computed) :
    (copyProperty "width" source s).map (·.width) = some source.width := rfl

/-- A value longer than every CSS-wide keyword is read by the profile, not copied. -/
theorem wideSource_long (parent start : Computed) (d : Declaration) (h : d.value.utf8ByteSize > 14) :
    wideSource parent start d = none := by
  simp [wideSource, h]

/-- The declarations of `rules` and of `style` attributes that this profile can not
read, each once, in source order, as "property: value (reason)". Such a declaration is
dropped (`applyOrKeep`), as CSS error handling drops it; this list says which, so that
a page that renders wrong can be grouped by the feature it lacks. It reads each
declaration alone, with no cascade: a declaration that an overriding one hides is
listed too. -/
def droppedDeclarations (dom : Dom) (rules : List Rule) : Array String := Id.run do
  let mut seen : Std.TreeMap String Unit := {}
  let mut out : Array String := #[]
  let mut all : Array Declaration := #[]
  for rule in rules do all := all ++ rule.declarations.toArray
  for n in dom.nodes do
    if n.type == .element && hasAttribute n "style" then
      if let .ok ds := declarations (attrValue n "style") then all := all ++ ds.toArray
  for d in all do
    -- custom properties and declarations with `var()` are read by the cascade, not here
    if d.usesVars then continue
    match apply {} d with
    | .ok _ => pure ()
    | .error reason =>
      let line := s!"{d.property}: {d.value} ({reason})"
      if !seen.contains line && out.size < 1024 then
        seen := seen.insert line ()
        out := out.push line
  return out

/-- Whether an ancestor of `id` is a list (`dir`, `dl`, `menu`, `ol`, `ul`): HTML §15.3.8's
`:is(dir, dl, menu, ol, ul) :is(dir, dl, menu, ol, ul) { margin-block: 0 }`. The walk takes
at most as many steps as the arena has nodes. -/
def insideList (dom : Dom) (id : Nat) : Bool := Id.run do
  let mut cur := (dom.get id).parent
  for _ in [0:dom.size] do
    match cur with
    | none => return false
    | some k =>
      let a := dom.get k
      if ["dir","dl","menu","ol","ul"].contains a.lname then return true
      cur := a.parent
  return false

/-- The user agent's margins of an element whose font size is `size` (HTML §15.3.3, §15.3.6,
§15.3.7, §15.3.8): `margin-block: 1em` on `p`, `pre`, `listing`, `xmp`, `plaintext`,
`blockquote`, `figure`, `dl` and the lists (0 for a list or `dl` in a list: `nested`);
`blockquote` and `figure` 40 px inline; headings 0.67em to 2.33em; `dd` 40 px at the start;
`body` 8 px. These margins collapse (`Layout.collapsePx`). Before 2026-11-23 each was half
of this, from the time when margins here did not collapse: a `p` and a block after it stood
8 px apart, where browsers have 16 px. -/
def startMargin (tag : String) (size : Float) (nested : Bool := false) : Edges :=
  let em := size
  if tag == "body" then ⟨8,8,8,8⟩
  else if ["p","pre","listing","xmp","plaintext"].contains tag then ⟨em,0,em,0⟩
  else if tag == "dl" then (if nested then {} else ⟨em,0,em,0⟩)
  else if ["ul","ol","dir","menu"].contains tag then (if nested then ⟨0,0,0,40⟩ else ⟨em,0,em,40⟩)
  else if tag == "blockquote" || tag == "figure" then ⟨em,40,em,40⟩
  else if tag == "dd" then ⟨0,0,0,40⟩
  else match tag with
    | "h1" => ⟨0.67*em,0,0.67*em,0⟩ | "h2" => ⟨0.83*em,0,0.83*em,0⟩ | "h3" => ⟨em,0,em,0⟩
    | "h4" => ⟨1.33*em,0,1.33*em,0⟩ | "h5" => ⟨1.67*em,0,1.67*em,0⟩ | "h6" => ⟨2.33*em,0,2.33*em,0⟩
    | _ => {}

/-- HTML §15.3.4 (the user agent's rules `pre, listing, xmp, plaintext, code, kbd, samp, tt
{ font-family: monospace }`): elements that start in the monospace family, so that with
`serif` the initial family their text keeps the face it had. Author CSS wins. -/
def monospaceTags : List String := ["pre","listing","xmp","plaintext","code","kbd","samp","tt"]

private def headingScale : String → Float
  | "h1" => 2 | "h2" => 1.5 | "h3" => 1.17 | "h5" => 0.83 | "h6" => 0.67 | _ => 1

/-- HTML §3.2.6.4 `dir=auto`: the direction of the first character of bidi class
L, R or AL in the element's text, skipping `bdi`, `script`, `style` and
`textarea` elements and elements with their own `dir`; left to right if there is
none. One pass over a work list, at most the size of the arena. -/
def autoDirection (dom : Dom) (id : Nat) : Direction := Id.run do
  let mut pending : List Nat := (dom.get id).kids.toList
  for _ in [:dom.size+1] do
    match pending with
    | [] => return .ltr
    | k::rest =>
      let n := dom.get k
      pending := rest
      if n.type == .text then
        for c in n.data.toList do
          match Unicode.bidiClassOf c with
          | .L => return .ltr
          | .R | .AL => return .rtl
          | _ => pure ()
      else if n.type == .element && !["bdi","script","style","textarea"].contains n.lname &&
          !hasAttribute n "dir" then
        pending := n.kids.toList ++ pending
  return .ltr

/-- The HTML rendering section's display for table elements (HTML §15.3.8). -/
private def tableDisplay : String → Display
  | "table" => .table | "caption" => .tableCaption | "thead" => .tableHeaderGroup
  | "tbody" => .tableRowGroup | "tfoot" => .tableFooterGroup | "tr" => .tableRow
  | "td" | "th" => .tableCell | "col" => .tableColumn | "colgroup" => .tableColumnGroup
  | _ => .inline

/-- A dimension value (`HTML.Dimension`) as a length of this profile: px, or a percentage
as a fraction. -/
def dimLength (d : HTML.Dimension.Dim) : Length :=
  match d.kind with
  | .percentage => .percent (d.toFloat / 100)
  | .length => .px d.toFloat

/-- An attribute that "maps to the dimension property" (HTML §15.2): the rules for parsing
dimension values (§2.3.4.4), in this profile's lengths. -/
def dimensionAttribute (value : String) : Option Length := (HTML.Dimension.parse value).map dimLength

/-- An attribute that "maps to the dimension property (ignoring zero)": zero is no hint. -/
def nonzeroDimensionAttribute (value : String) : Option Length :=
  (HTML.Dimension.parseNonzero value).map dimLength

/-- An attribute that "maps to the pixel length property": a non-negative integer, in px. -/
def pixelLengthAttribute (value : String) : Option Float :=
  (HTML.Dimension.parseNonNegative value).map Float.ofNat

/-- The nearest table element above a cell, within three levels (row, row group). -/
private def tableAncestor (dom : Dom) (id : Nat) : Option DOM.Node := Id.run do
  let mut cursor := (dom.get id).parent
  for _ in [0:3] do
    match cursor with
    | none => return none
    | some p =>
      if (dom.get p).lname == "table" then return some (dom.get p)
      cursor := (dom.get p).parent
  return none

/-- Presentational hints and the user agent table rules of HTML §15.3.8 and §15.3.10:
`table { border-spacing: 2px }`, `td, th { padding: 1px }`, the `cellspacing`,
`cellpadding`, `width`, `height`, `bgcolor` and `valign` attributes, and the
`vertical-align: middle` of rows and row groups that cells inherit. Author CSS
overrides them all, as it does presentation attributes. -/
private def tableHints (dom : Dom) (id : Nat) (s parent : Computed) : Computed := Id.run do
  let n := dom.get id
  let mut s := s
  let tag := n.lname
  if !["table","caption","thead","tbody","tfoot","tr","td","th","col","colgroup"].contains tag then return s
  if tag == "table" then
    let spacing := (dimensionAttribute (attrValue n "cellspacing")).bind (resolve 0)
    let v := spacing.getD 2
    s := { s with
      borderSpacingX := v, borderSpacingY := v, borderCollapse := false, captionBottom := false
      pos := {s.pos with borderBox := true} }
  if ["thead","tbody","tfoot","tr"].contains tag then s := {s with verticalAlign := .middle}
  if tag == "td" || tag == "th" then
    let pad := ((tableAncestor dom id).bind fun t => (dimensionAttribute (attrValue t "cellpadding")).bind (resolve 0)).getD 1
    s := {s with padding := ⟨pad,pad,pad,pad⟩, verticalAlign := parent.verticalAlign}
  -- HTML §15.3.10: `table` width, `td`/`th` width and height ignore zero; `col` width,
  -- `table` and `tr` height map as they are.
  let widthHint := if ["table","td","th"].contains tag then nonzeroDimensionAttribute (attrValue n "width")
    else if tag == "col" then dimensionAttribute (attrValue n "width") else none
  if let some w := widthHint then s := {s with width := w}
  let heightHint := if ["td","th"].contains tag then nonzeroDimensionAttribute (attrValue n "height")
    else if ["table","tr"].contains tag then dimensionAttribute (attrValue n "height") else none
  if let some h := heightHint then s := {s with height := h}
  if ["table","thead","tbody","tfoot","tr","td","th"].contains tag then
    let bg := attrValue n "bgcolor"
    if !bg.isEmpty then if let .ok c := color bg then s := {s with background := some c}
  -- HTML §15.3.10: a `table`'s `bordercolor` maps to the four `border-*-color` properties
  if tag == "table" then
    let bc := attrValue n "bordercolor"
    if !bc.isEmpty then if let .ok c := color bc then s := {s with borderColors := .all (.solid c)}
  if ["tr","td","th","thead","tbody","tfoot"].contains tag then
    match (attrValue n "valign").toLower with
    | "top" => s := {s with verticalAlign := .top}
    | "middle" => s := {s with verticalAlign := .middle}
    | "bottom" => s := {s with verticalAlign := .bottom}
    | "baseline" => s := {s with verticalAlign := .baseline}
    | _ => pure ()
  return s

/-- A margin hint as its pixels and its percentage part. -/
def hintEdge : Option Length → Option (Float × Float)
  | some (.px v) => some (v, 0)
  | some (.percent p) => some (0, p)
  | _ => none

private def canvasHints (n : DOM.Node) (s : Computed) : Computed :=
  match HTML.Dimension.parseNonNegative (attrValue n "width"),
      HTML.Dimension.parseNonNegative (attrValue n "height") with
  | some w,some h => {s with pos := {s.pos with ratio := some (w,h), ratioAuto := true}}
  | _,_ => s

private theorem canvasHints_size (n : DOM.Node) (s : Computed) :
    (canvasHints n s).width = s.width ∧ (canvasHints n s).height = s.height := by
  unfold canvasHints
  split <;> exact ⟨rfl,rfl⟩

/-- HTML §15.4.3 and §15.3.13, §15.5.15: the `width` and `height` attributes of `img`,
`video`, `iframe`, `embed`, `object`, `marquee` and an image button map to the
`width` and `height` properties; `hr` width too. For `canvas`, the attributes give an
`auto <ratio>` hint, and the bitmap gives the natural size. `hspace` and `vspace` of
`img`, `embed`, `object`, `marquee` and an image button map to the horizontal and vertical margins; the
`border` of `img`, `object` and an image button to the border widths, with a solid border.
All below author CSS. A percentage height resolves against a definite containing height
(`Fragment.percentHeights`) and is read as `auto` otherwise. -/
def replacedHints (n : DOM.Node) (s : Computed) : Computed :=
  if DOM.Dom.isHtmlElement n "canvas" then canvasHints n s else Id.run do
  let tag := n.lname
  let imageInput := tag == "input" && (attrValue n "type").toLower == "image"
  let sized := imageInput || ["img","video","iframe","embed","object","marquee"].contains tag
  if !sized && tag != "hr" then return s
  -- HTML §15.4.1: the video box contains its poster at its intrinsic ratio.
  let mut s := if tag == "video" then {s with objectFit := .contain} else s
  if let some w := dimensionAttribute (attrValue n "width") then s := {s with width := w}
  if sized then
    if let some h := dimensionAttribute (attrValue n "height") then s := {s with height := h}
  if imageInput || ["img","embed","object","marquee"].contains tag then
    -- a dimension: pixels, or a percentage of the containing block's width (`marginOf`)
    if let some (h, ho) := hintEdge (dimensionAttribute (attrValue n "hspace")) then
      s := {s with margin := {s.margin with left := h, right := h}, pos := (s.pos.withMarginOf 1 ho).withMarginOf 3 ho}
    if let some (v, vo) := hintEdge (dimensionAttribute (attrValue n "vspace")) then
      s := {s with margin := {s.margin with top := v, bottom := v}, pos := (s.pos.withMarginOf 0 vo).withMarginOf 2 vo}
  if imageInput || tag == "img" || tag == "object" then
    if let some b := pixelLengthAttribute (attrValue n "border") then
      s := {s with borderWidth := ⟨b,b,b,b⟩, borderStyles := .all .solid}
  return s

/-- Canvas bitmap attributes leave the preferred CSS width and height unchanged. -/
theorem replacedHints_canvas_size (n : DOM.Node) (s : Computed) (h : DOM.Dom.isHtmlElement n "canvas" = true) :
    (replacedHints n s).width = s.width ∧ (replacedHints n s).height = s.height := by
  rw [replacedHints, if_pos h]
  exact canvasHints_size n s

#print axioms replacedHints_canvas_size

/-- HTML §15.4.3: an `img` in a `picture` takes its `width` and `height` hints from the
`source` element its image comes from (here: the first earlier `source` sibling with a
`srcset` and no `media` or `type`), when that source has them. -/
def sourceDimensionHints (dom : Dom) (id : Nat) (s : Computed) : Computed := Id.run do
  let n := dom.get id
  if n.lname != "img" then return s
  let some p := n.parent | return s
  if (dom.get p).lname != "picture" then return s
  let before := (dom.get p).kids.toList.takeWhile (· != id)
  match before.find? (fun k => let c := dom.get k
      c.type == .element && c.lname == "source" && hasAttribute c "srcset" && !hasAttribute c "media" && !hasAttribute c "type") with
  | none => return s
  | some k =>
    let src := dom.get k
    let mut s := s
    if let some w := dimensionAttribute (attrValue src "width") then s := {s with width := w}
    if let some h := dimensionAttribute (attrValue src "height") then s := {s with height := h}
    return s

/-- HTML §15.3.3: the margins of `body` from its `marginheight`, `topmargin`, `marginwidth`
and `leftmargin` attributes (pixel lengths; `marginheight` before `topmargin`, `marginwidth`
before `leftmargin`); `rightmargin` and `bottommargin` are not read in standards mode. -/
def bodyMarginHints (n : DOM.Node) (s : Computed) : Computed := Id.run do
  if n.lname != "body" then return s
  let first := fun (names : List String) => names.findSome? fun a => pixelLengthAttribute (attrValue n a)
  let mut m := s.margin
  if let some v := first ["marginheight", "topmargin"] then m := {m with top := v}
  if let some v := first ["marginheight"] then m := {m with bottom := v}
  if let some v := first ["marginwidth", "leftmargin"] then m := {m with left := v}
  if let some v := first ["marginwidth"] then m := {m with right := v}
  return {s with margin := m}

/-- The `align` attribute value `a` (trimmed, lower case) of an HTML element named `tag`
(HTML §15.3.3, §15.3.10): `div`, `caption`, `thead`, `tbody`, `tfoot`, `tr`, `td` and `th`
align their text and, for `center` and `middle`, centre their block-level descendants
(`centerBlocks`, the `-webkit-center` of other engines); `p` and `h1` to `h6` align their
text only; a `table` with `align=center` has auto inline margins. -/
def alignOf (tag a : String) (s : Computed) : Computed :=
  if a == "" then s
  else if ["div","caption","thead","tbody","tfoot","tr","td","th"].contains tag then
    if a == "left" then {s with textAlign := .left, centerBlocks := false}
    else if a == "right" then {s with textAlign := .right, centerBlocks := false}
    else if a == "center" || a == "middle" then {s with textAlign := .center, centerBlocks := true}
    else if a == "justify" then {s with textAlign := .start, centerBlocks := false}
    else s
  else if ["p","h1","h2","h3","h4","h5","h6"].contains tag then
    if a == "left" then {s with textAlign := .left, centerBlocks := false}
    else if a == "right" then {s with textAlign := .right, centerBlocks := false}
    else if a == "center" then {s with textAlign := .center, centerBlocks := false}
    else if a == "justify" then {s with textAlign := .start, centerBlocks := false}
    else s
  else if tag == "table" && a == "center" then {s with autoMarginLeft := true, autoMarginRight := true}
  else s

/-- The `align` attribute of `n`, trimmed and in lower case. -/
def alignValue (n : DOM.Node) : String := (attrValue n "align").trimAscii.toString.toLower

/-- Presentational hints of alignment, below author CSS (an author `text-align` or margin
wins): a block-level child of a parent that centres its blocks starts with auto inline
margins; the `center` element centres its text and its blocks (the user agent's
`center { text-align: -webkit-center }` of other engines); then the `align` attribute
(`alignOf`). A `table` under such a parent is centred and starts its own text at the
start: the legacy markup that centres blocks is that of pages in quirks mode, where other
engines reset `text-align` on tables (their quirks sheet's `table { text-align: start }`),
and this engine does not know the document's mode. An element outside the HTML namespace,
and any other node, is unchanged. -/
def alignHints (n : DOM.Node) (s parent : Computed) : Computed :=
  if n.type != .element || !(n.ns == some DOM.htmlNS || n.ns.isNone) then s else
  let s := if parent.centerBlocks && s.display != .inline && s.display != .none then
    {s with autoMarginLeft := true, autoMarginRight := true} else s
  let s := if parent.centerBlocks && n.lname == "table" then {s with textAlign := .start, centerBlocks := false} else s
  if n.lname == "center" then {s with textAlign := .center, centerBlocks := true}
  -- a `th` with no `align` is centred (the user agent's `th { text-align: -internal-center }`)
  else if n.lname == "th" && !hasAttribute n "align" then {s with textAlign := .center}
  else alignOf n.lname (alignValue n) s

/-- Kind: property. Says: an empty `align` value changes no style. -/
theorem alignOf_empty (tag : String) (s : Computed) : alignOf tag "" s = s := by
  simp [alignOf]

/-- Kind: property. Says: with no `align` attribute (or an empty one), a parent that does
not centre its blocks, and an element other than `center` and `th`, the hints change nothing. Does
not say: what an author rule does after them. -/
theorem alignHints_plain (n : DOM.Node) (s parent : Computed) (hp : parent.centerBlocks = false)
    (hc : n.lname ≠ "center") (ht : n.lname ≠ "th") (ha : alignValue n = "") :
    alignHints n s parent = s := by
  simp [alignHints, hp, hc, ht, ha, alignOf_empty]

/-- Whether the element itself is clipped to nothing: `clip` with no area on an absolutely
positioned box (CSS 2.1 §11.1.2 applies `clip` to those only), or `clip-path` with no area. -/
def Computed.clippedAway (s : Computed) : Bool := (s.clipRectEmpty && s.pos.isAbsolute) || s.clipPathEmpty

/-- After the cascade of an element: its text is raised by its own `super` (a third of the
parent's font size, CSS 2.1 §10.8.1, as other engines draw it) or lowered by its own `sub`
(a fifth), over what its ancestors raise; and when it or an ancestor is clipped to nothing
(`clippedAway`, the visually hidden pattern of skip links and screen reader text) it is
`clipHidden` and not painted, whatever its own `visibility`. -/
def finishEffects (parent s : Computed) : Computed :=
  -- Absolute and fixed boxes are out of flow. Their own vertical-align does not
  -- move their text relative to the box (CSS 2.2 §10.8.1).
  let own : Float := if s.pos.isAbsolute then 0
    else if s.shift == 1 then parent.fontSize/3 else if s.shift == -1 then -(parent.fontSize/5) else 0
  let hidden := parent.clipHidden || s.clippedAway
  {s with
    rise := parent.rise + own
    clipHidden := hidden
    visible := s.visible && !hidden
    transparent := parent.transparent || s.opacityZero}

/-- Descendant opacity cannot expose paint under a transparent ancestor. -/
theorem finishEffects_transparent_parent (parent s : Computed) (h : parent.transparent = true) :
    (finishEffects parent s).paintVisible = false := by
  simp [finishEffects, Computed.paintVisible, h]

#print axioms finishEffects_transparent_parent

/-- Kind: property (pages that hide nothing pay nothing). Says: with no clip to nothing on
the element or above it, its visibility is its own. -/
theorem finishEffects_visible (parent s : Computed) (hp : parent.clipHidden = false) (hs : s.clippedAway = false) :
    (finishEffects parent s).visible = s.visible := by
  simp [finishEffects, hp, hs]

/-- Kind: property. Says: everything under an element clipped to nothing is not painted,
whatever its own declarations (the text of a skip link stays hidden). Does not say:
anything about layout, which is unchanged. -/
theorem finishEffects_hidden_parent (parent s : Computed) (hp : parent.clipHidden = true) :
    (finishEffects parent s).clipHidden = true ∧ (finishEffects parent s).visible = false := by
  simp [finishEffects, hp]

/-- Kind: property. Says: an element that is neither `sub` nor `super` raises its text as
much as its parent does. Does not say: where the line box is (it is not grown). -/
theorem finishEffects_rise_plain (parent s : Computed) (h : s.shift = 0) :
    (finishEffects parent s).rise = parent.rise + 0 := by
  simp [finishEffects, h]

/-- A positioned element's own vertical alignment does not add to its baseline shift. -/
theorem finishEffects_rise_positioned (parent s : Computed) (h : s.pos.isAbsolute = true) :
    (finishEffects parent s).rise = parent.rise + 0 := by
  simp [finishEffects, h]

/-- Kind: property. Says: `finishEffects` keeps the display and the box sizes of the
cascade: it changes no layout. -/
theorem finishEffects_layout (parent s : Computed) :
    (finishEffects parent s).display = s.display ∧ (finishEffects parent s).width = s.width ∧
      (finishEffects parent s).height = s.height ∧ (finishEffects parent s).margin = s.margin := by
  simp [finishEffects]

/-- The properties that presentational hints changed from `before` to `after`: those the
cascade takes from no UA rule. -/
def hintedProperties (before after : Computed) : List String :=
  (if after.width.same before.width then [] else ["width"]) ++
  (if after.height.same before.height then [] else ["height"]) ++
  (if after.pos.ratio == before.pos.ratio && after.pos.ratioAuto == before.pos.ratioAuto then [] else ["aspect-ratio"]) ++
  (if after.margin.top == before.margin.top then [] else ["margin-top"]) ++
  (if after.margin.right == before.margin.right then [] else ["margin-right"]) ++
  (if after.margin.bottom == before.margin.bottom then [] else ["margin-bottom"]) ++
  (if after.margin.left == before.margin.left then [] else ["margin-left"]) ++
  (if after.pos.marginOf == before.pos.marginOf then [] else ["margin-top","margin-right","margin-bottom","margin-left"]) ++
  -- the `border` of an image button, `img` or `object` (HTML §15.4.3): the widths and the
  -- solid style it sets are above the user agent's `input` border
  (if after.borderStyle == before.borderStyle && after.borderWidth.top == before.borderWidth.top then [] else
    ["border","border-width","border-style","border-top-width","border-right-width","border-bottom-width",
     "border-left-width","border-top-style","border-right-style","border-bottom-style","border-left-style"])

/-- A hint that sets no width leaves the UA's `width` rules in force. -/
theorem hintedProperties_width (before after : Computed) (h : after.width.same before.width = true) :
    "width" ∉ hintedProperties before after := by
  simp [hintedProperties, h]

/-- HTML §15.3.3: the `body` of a document whose navigable's container is a `frame` or an
`iframe` takes its margins from the container's `marginheight` and `marginwidth` attributes
(pixel lengths), which win over the body's own attributes. -/
def containerMarginHints (marginwidth marginheight : String) (s : Computed) : Computed :=
  let m := s.margin
  let m := match pixelLengthAttribute marginheight with
    | some v => {m with top := v, bottom := v}
    | none => m
  let m := match pixelLengthAttribute marginwidth with
    | some v => {m with left := v, right := v}
    | none => m
  {s with margin := m}

/-- A container with neither attribute changes nothing. -/
theorem containerMarginHints_blank (s : Computed) : containerMarginHints "" "" s = s := by
  have h : HTML.Dimension.parseNonNegative "" = none := by decide
  simp [containerMarginHints, pixelLengthAttribute, h]

/-- A valid `marginwidth` sets both horizontal margins. -/
theorem containerMarginHints_width (mw mh : String) (s : Computed) (v : Float)
    (h : pixelLengthAttribute mw = some v) :
    (containerMarginHints mw mh s).margin.left = v ∧ (containerMarginHints mw mh s).margin.right = v := by
  simp [containerMarginHints, h]

/-- The order of cascade keys: lists of numbers, lexicographically; a list is not above
one it starts. -/
def lexLE : List Nat → List Nat → Bool
  | [], _ => true
  | _::_, [] => false
  | a::as, b::bs => if a == b then lexLE as bs else a < b

theorem lexLE_refl (a : List Nat) : lexLE a a = true := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [lexLE, ih]

/-- Any two keys are comparable: the cascade always has a winner. -/
theorem lexLE_total (a b : List Nat) : lexLE a b = true ∨ lexLE b a = true := by
  induction a generalizing b with
  | nil => exact .inl rfl
  | cons x xs ih =>
    cases b with
    | nil => exact .inr rfl
    | cons y ys =>
      simp only [lexLE]
      by_cases hxy : x = y
      · subst hxy
        simpa using ih ys
      · have hyx : ¬ y = x := fun h => hxy h.symm
        simp only [beq_iff_eq, hxy, hyx, if_false, decide_eq_true_eq]
        omega

theorem lexLE_trans (a b c : List Nat) : lexLE a b = true → lexLE b c = true → lexLE a c = true := by
  induction a generalizing b c with
  | nil => intros; rfl
  | cons x xs ih =>
    cases b with
    | nil => simp [lexLE]
    | cons y ys =>
      cases c with
      | nil => simp [lexLE]
      | cons z zs =>
        simp only [lexLE]
        by_cases hxy : x = y
        · subst hxy
          by_cases hxz : x = z
          · subst hxz
            simpa using ih ys zs
          · simp [hxz]
        · by_cases hyz : y = z
          · subst hyz
            simp only [beq_iff_eq, hxy, if_false, beq_self_eq_true, if_true, decide_eq_true_eq]
            intro h _
            exact h
          · by_cases hxz : x = z
            · subst hxz
              simp only [beq_iff_eq, hxy, hyz, if_false, decide_eq_true_eq]
              omega
            · simp only [beq_iff_eq, hxy, hyz, hxz, if_false, decide_eq_true_eq]
              omega

/-- Two keys that are each at most the other are one key: with the source order in every
key (`ruleKey`, `inlineKey`), two declarations never tie, so the winner does not depend on
the order in which they are met. -/
theorem lexLE_antisymm (a b : List Nat) : lexLE a b = true → lexLE b a = true → a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [lexLE]
  | cons x xs ih =>
    cases b with
    | nil => simp [lexLE]
    | cons y ys =>
      simp only [lexLE]
      by_cases hxy : x = y
      · subst hxy
        simp only [beq_self_eq_true, if_true]
        intro h1 h2
        rw [ih ys h1 h2]
      · have hyx : ¬ y = x := fun h => hxy h.symm
        simp only [beq_iff_eq, hxy, hyx, if_false, decide_eq_true_eq]
        omega

/-- The position of unlayered declarations among layer places: above every layer for
normal declarations (`SheetReader` keeps at most 4096 layers). -/
def unlayered : Nat := 1000000

/-- Where a declaration of a rule in layer place `layer` (0: no layer) stands among the
declarations of one origin and context (CSS Cascade 5 §6.4.3): for normal declarations a
later layer wins and unlayered declarations win over every layer; for important ones the
order is the reverse. -/
def layerPosition (important : Bool) (layer : Nat) : Nat :=
  if layer == 0 then (if important then 0 else unlayered)
  else if important then unlayered - layer else layer

theorem layerPosition_normal_unlayered (l : Nat) (h0 : 0 < l) (h : l < unlayered) :
    layerPosition false l < layerPosition false 0 := by
  have : l ≠ 0 := by omega
  simp [layerPosition, this, h]

theorem layerPosition_important_unlayered (l : Nat) (h0 : 0 < l) (h : l < unlayered) :
    layerPosition true 0 < layerPosition true l := by
  have : l ≠ 0 := by omega
  simp only [layerPosition, this, beq_self_eq_true, if_true, beq_iff_eq, if_false]
  omega

theorem layerPosition_normal_later (a b : Nat) (h0 : 0 < a) (h : a < b) :
    layerPosition false a < layerPosition false b := by
  have ha : a ≠ 0 := by omega
  have hb : b ≠ 0 := by omega
  simp [layerPosition, ha, hb, h]

theorem layerPosition_important_later (a b : Nat) (h0 : 0 < a) (h : a < b) (hb : b < unlayered) :
    layerPosition true b < layerPosition true a := by
  have ha : a ≠ 0 := by omega
  have hb' : b ≠ 0 := by omega
  simp only [layerPosition, ha, hb', beq_iff_eq, if_false, if_true]
  omega

/-- The cascade key of a declaration of a style rule (CSS Cascade 5 §6.1, most significant
first): importance; origin (0 user agent, 1 author) and context (a shadow tree's normal
declarations lose to the document's, its important ones win); 0 for "not attached to the
element"; the layer (`layerPosition`); the specificity of the selector that matched; the
order of appearance. The greatest key wins (`lexLE`). -/
def ruleKey (important : Bool) (origin : Nat) (inShadow : Bool) (layer : Nat)
    (specificity : Nat × Nat × Nat) (order : Nat) : List Nat :=
  let context := if (origin == 1 && inShadow) == important then 1 else 0
  [if important then 1 else 0, origin*2+context, 0, layerPosition important layer,
   specificity.1, specificity.2.1, specificity.2.2, order]

/-- The cascade key of a declaration of a `style` attribute: an author declaration of the
document, attached to the element (above every style rule of its importance, layered or
not: CSS Cascade 5 §6.1 "element-attached styles"). -/
def inlineKey (important : Bool) (order : Nat) : List Nat :=
  [if important then 1 else 0, 2+(if important then 0 else 1), 1, 0, 0, 0, 0, order]

/-- Declarations met at different places in the order of appearance have different keys:
no two declarations of an element tie. -/
theorem ruleKey_order (i i' : Bool) (o o' : Nat) (s s' : Bool) (l l' : Nat) (sp sp' : Nat × Nat × Nat)
    (n n' : Nat) (h : n ≠ n') : ruleKey i o s l sp n ≠ ruleKey i' o' s' l' sp' n' := by
  simp only [ruleKey, ne_eq, List.cons.injEq, and_true, not_and]
  intros
  exact h

/-- A normal declaration of a `style` attribute wins over a normal declaration of any
author rule of the document, and an important one over any important one. -/
theorem inlineKey_wins (important : Bool) (layer : Nat) (sp : Nat × Nat × Nat) (n n' : Nat) :
    lexLE (ruleKey important 1 false layer sp n) (inlineKey important n') = true := by
  cases important <;> simp [ruleKey, inlineKey, lexLE]

/-- The winning declarations of an element with those of flow-relative properties under
the physical names they stand for in `flow` (CSS Logical 1 §4.1): of the two declarations
for one physical property, the one with the greater cascade key stands. A list with no
flow-relative name is not changed. -/
def physicalWinners (flow : CssValues.Logical.Flow) (chosen : List (String × List Nat × Declaration)) :
    List (String × List Nat × Declaration) :=
  let logicals := chosen.filter fun e => (CssValues.Logical.physical flow e.1).isSome
  if logicals.isEmpty then chosen else
  let others : Std.TreeMap String (List Nat × Declaration) :=
    chosen.foldl (fun m (k, v) => if (CssValues.Logical.physical flow k).isSome then m else m.insert k v) {}
  (logicals.foldl (fun m (key, priority, d) =>
    match CssValues.Logical.physical flow key with
    | none => m
    | some name =>
      if (m.get? name).all (fun old => lexLE old.1 priority) then m.insert name (priority, {d with property := name})
      else m) others).toList

/-- Winners with no flow-relative name are what they were. -/
theorem physicalWinners_plain (flow : CssValues.Logical.Flow) (chosen : List (String × List Nat × Declaration))
    (h : ∀ e ∈ chosen, CssValues.Logical.physical flow e.1 = none) : physicalWinners flow chosen = chosen := by
  have : (chosen.filter fun e => (CssValues.Logical.physical flow e.1).isSome) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    simp [h e he]
  simp [physicalWinners, this]

/-- The user agent style sheet of this profile: HTML §15.3.4 (phrasing content:
hyperlink colours and underline) and §15.5.4 (the `button` element as an
inline-block with a raised border, sunken while it is `:active`), and the form controls
(`input`, `textarea`, `select`) as inline-blocks of a fixed size. The colours are
the ones that HTML gives (`#0000EE`, `#551A8B`, `#FF0000`); the button colours are
this profile's choice, since HTML leaves a button's look to the platform. -/
def userAgentSheet : String :=
  ":link{color:#0000ee}" ++
  ":visited{color:#551a8b}" ++
  -- `:link,:visited` in HTML; one `:any-link` rule, so that the `:visited` colour rule stays colour only.
  ":any-link{text-decoration:underline}" ++
  ":link:active,:visited:active{color:#ff0000}" ++
  -- HTML §15.3.1: ":focus-visible { outline: auto; }" (issue
  -- https://github.com/danbri/factoidal-core/issues/1545)
  ":focus-visible{outline:auto}" ++
  "button{display:inline-block;box-sizing:border-box;padding:1px 6px;border:2px outset #767676;background-color:#efefef;color:#000000}" ++
  "button:hover{background-color:#e5e5e5}" ++
  "button:active{border-style:inset;background-color:#c8c8c8}" ++
  -- form controls (HTML §15.5.x): inline-block widgets of a fixed size, as a text field of
  -- `size=20`, a `textarea` of 20 columns by 2 rows, a checkbox; the sizes are this
  -- profile's choice, near the platform's
  "input{display:inline-block;padding:1px 2px;border:2px inset #767676;width:147px;height:15px;background-color:#ffffff}" ++
  "input[type=hidden]{display:none}" ++
  -- a check box or radio button: a box with an edge, filled with the accent colour of other
  -- engines while it is checked (the mark itself is not drawn)
  "input[type=checkbox],input[type=radio]{width:13px;height:13px;margin:3px 3px 3px 4px;padding:0;border:1px solid #767676;box-sizing:border-box;background-color:#ffffff}" ++
  "input[type=checkbox]:checked,input[type=radio]:checked{background-color:#0075ff;border-color:#0075ff}" ++
  -- a push button made with `input` (HTML §4.10.5.1.18-20): sized by its label, as `button` is
  "input[type=submit],input[type=reset],input[type=button]{width:auto;height:auto;padding:1px 6px;border:2px outset #767676;background-color:#efefef;color:#000000;text-align:center}" ++
  "input[type=file]{width:auto;height:auto;padding:0;border-width:0;background-color:transparent}" ++
  -- form controls draw their text at the size of other engines' controls (13.33px)
  "input,select,textarea,button{font-size:13.333px}" ++
  "textarea{display:inline-block;padding:2px;border:1px solid #767676;width:176px;height:30px;background-color:#ffffff;white-space:pre-wrap}" ++
  -- a drop-down list shows its selected option (`Layout.controlItems`), with room for its arrow
  "select{display:inline-block;padding:1px 4px;border:1px solid #767676;background-color:#ffffff;white-space:nowrap}" ++
  "select>*{display:none}" ++
  -- HTML §15.3.7 and §15.5.5: a summary marker belongs to the first summary of details.
  "li{display:list-item}" ++
  "details>summary:first-of-type{display:list-item;list-style-type:disclosure-closed;list-style-position:inside}" ++
  "details[open]>summary:first-of-type{list-style-type:disclosure-open}" ++
  -- HTML §15.3.6
  "sub,sup{font-size:smaller}" ++
  -- HTML §15.4.1: `iframe { border: 2px inset; }`
  "iframe{border:2px inset}" ++
  -- HTML §15.3.3 (`dialog` is flow content: `display: block`) and the `dialog` rules of
  -- HTML §15.3 "Flow content": "dialog { position: absolute; inset-inline-start: 0;
  -- inset-inline-end: 0; width: fit-content; height: fit-content; margin: auto; border:
  -- solid; padding: 1em; background-color: Canvas; color: CanvasText; } dialog:modal {
  -- overflow: auto; position: fixed; inset-block: 0; max-width: calc(100% - 6px - 2em);
  -- max-height: calc(100% - 6px - 2em); }". `visibility: visible` on `:modal` is what Chrome
  -- and Firefox give and WPT `modal-dialog-in-visibility-hidden.html` asks for.
  -- `display: block` only with the `open` attribute: a closed `dialog popover` stays hidden
  -- (HTML §15.3.1 `dialog:not([open]) { display: none; }`, and the popover rule above)
  -- HTML §15.5 (widgets): form controls have `appearance: auto`; an image button, a file
  -- chooser and a hidden input do not (WPT `html/rendering/widgets/appearance/default-styles.html`)
  "input:not([type=image i]):not([type=file i]):not([type=hidden i]),select,button,textarea,meter,progress{appearance:auto}" ++
  -- HTML §15.3.1: "embed[hidden] { display: inline; height: 0; width: 0; }"
  "embed[hidden]{display:inline;height:0;width:0}" ++
  -- HTML §15.3.11: "hr { color: gray; border-style: inset; border-width: 1px; margin-block:
  -- 0.5em; margin-inline: auto; overflow: hidden; }"
  "hr{color:gray;border-style:inset;border-width:1px;margin-block:0.5em;margin-inline:auto;overflow:hidden}" ++
  "dialog[open]{display:block}" ++
  "dialog{position:absolute;inset-inline-start:0;inset-inline-end:0;width:fit-content;height:fit-content;margin:auto;border:solid;padding:1em;background-color:Canvas;color:CanvasText}" ++
  "dialog:modal{overflow:auto;position:fixed;inset-block:0;max-width:calc(100% - 6px - 2em);max-height:calc(100% - 6px - 2em);visibility:visible}"

def userAgentRules : List Rule := (parse userAgentSheet).toOption.getD []

-- the whole sheet parses, the `dialog` rules included
#guard (parse userAgentSheet).toOption.isSome && userAgentRules.length ≥ 20

/-- The text of an `option` as a drop-down list shows it (HTML §4.10.10): its `label`
attribute when that is not empty, else its text with the white space collapsed. -/
def optionLabel (dom : Dom) (o : Nat) : String :=
  let n := dom.get o
  let label := attrValue n "label"
  if !label.isEmpty then label else " ".intercalate (words ((dom.textContent o).getD ""))

/-- The options of a select from the same DOM collection exposed to scripts. -/
def selectOptions (dom : Dom) (sel : Nat) : List Nat :=
  (DOM.FormControls.optionList dom sel).toList

/-- A collapsed select shows the first currently selected option. It uses
the same list and selectedness logic as `select.selectedOptions` and form submission. -/
def shownOption (dom : Dom) (sel : Nat) : Option Nat :=
  (DOM.FormControls.selectedOptions dom sel)[0]?

/-- `input` types whose box shows a line of text (HTML §4.10.5): the textual states, and an
unknown or absent type (the Text state). -/
def textualInputTypes : List String := ["", "text", "search", "email", "url", "tel", "password", "number"]
/-- The known `input` types (HTML §4.10.5); any other value is the Text state. -/
def knownInputTypes : List String :=
  ["hidden", "text", "search", "tel", "url", "email", "password", "date", "month", "week",
   "time", "datetime-local", "number", "range", "color", "checkbox", "radio", "file",
   "submit", "image", "reset", "button"]

/-- What a form control shows inside its box, and whether it is a placeholder (HTML §4.10):
a text field its `value` (a password field a bullet for each character), else its
`placeholder`; a push button made with `input` its `value`, else the label of its type
(`Submit`, `Reset`); a file chooser its button and state; a drop-down list the label of the
option it shows (`shownOption`); a `textarea` with no text its `placeholder`. Line breaks in
a one-line control become spaces. `none` for every other node, and when there is nothing to
show. A text field uses its current value, including edits applied to the arena. -/
def controlText (dom : Dom) (id : Nat) : Option (String × Bool) :=
  let n := dom.get id
  let oneLine := fun (t : String) => String.ofList (t.toList.map fun c => if c == '\n' || c == '\r' || c == '\t' then ' ' else c)
  if n.type != .element || !(n.ns == some DOM.htmlNS || n.ns.isNone) then none
  else if n.lname == "input" then
    let t0 := (attrValue n "type").trimAscii.toString.toLower
    let t := if knownInputTypes.contains t0 then t0 else ""
    if t == "submit" || t == "reset" || t == "button" then
      let value := oneLine (attrValue n "value")
      if hasAttribute n "value" then (if value.isEmpty then none else some (value, false))
      else if t == "submit" then some ("Submit", false)
      else if t == "reset" then some ("Reset", false)
      else none
    else if t == "file" then some ("Choose File", false)
    else if textualInputTypes.contains t then
      let value := oneLine (Forms.inputValue dom id)
      if !value.isEmpty then some ((if t == "password" then String.ofList (value.toList.map fun _ => '•') else value), false)
      else
        let p := oneLine (attrValue n "placeholder")
        if p.isEmpty then none else some (p, true)
    else none
  else if n.lname == "select" then
    if hasAttribute n "multiple" then none
    else (shownOption dom id).bind fun o => let l := optionLabel dom o; if l.isEmpty then none else some (l, false)
  else if n.lname == "textarea" then
    -- HTML §4.10.11: with the dirty value flag set the control shows its raw value, not its
    -- children (`rawValueHides` keeps them out of the layout)
    if let some v := n.dirtyValue then
      if !v.isEmpty then some (v, false)
      else
        let p := attrValue n "placeholder"
        if p.isEmpty then none else some (p, true)
    else if n.kids.any (fun k => !(dom.get k).data.isEmpty) then none
    else
      let p := attrValue n "placeholder"
      if p.isEmpty then none else some (p, true)
  else none

/-- A text node that a `textarea`'s raw value hides (HTML §4.10.11): a child of a `textarea`
whose dirty value flag is set, which shows its raw value instead (`controlText`). -/
def rawValueHides (dom : Dom) (id : Nat) : Bool :=
  match (dom.get id).parent with
  | some p => let e := dom.get p; e.lname == "textarea" && (e.ns == some DOM.htmlNS || e.ns.isNone) && e.dirtyValue.isSome
  | none => false

/-- Kind: property (a page with no form controls pays one name test an element). Says: an
element that is not `input`, `select` or `textarea` shows no control text. -/
theorem controlText_other (dom : Dom) (id : Nat) (hi : (dom.get id).lname ≠ "input")
    (hs : (dom.get id).lname ≠ "select") (ht : (dom.get id).lname ≠ "textarea") :
    controlText dom id = none := by
  simp [controlText, hi, hs, ht]

/-- The control text of the first element named `tag` of `source` (a test helper). -/
private def controlTextOf (source tag : String) : Option (String × Bool) :=
  let dom := DOM.parseHtmlDocument source
  ((dom.treeOrder 0).find? fun k => (dom.get k).lname == tag).bind (controlText dom)

#guard controlTextOf "<input placeholder='Search'>" "input" == some ("Search", true)
#guard controlTextOf "<input value='hello' placeholder='Search'>" "input" == some ("hello", false)
#guard controlTextOf "<input type=password value='abc'>" "input" == some ("•••", false)
#guard
  let dom := DOM.parseHtmlDocument "<input id=p type=password value=old>"
  let id := (dom.getElementById 0 "p").getD 0
  controlText (dom.setNode id fun node => {node with dirtyValue := some "live"}) id == some ("••••", false)
#guard controlTextOf "<input type=submit>" "input" == some ("Submit", false)
#guard controlTextOf "<input type=submit value=Go>" "input" == some ("Go", false)
#guard controlTextOf "<input type=checkbox>" "input" == none
#guard controlTextOf "<input type=wibble placeholder=x>" "input" == some ("x", true)
#guard controlTextOf "<select><option>One<option selected>Two<option>Three</select>" "select" == some ("Two", false)
#guard controlTextOf "<select><optgroup label=g><option>  First   one </option></optgroup></select>" "select" == some ("First one", false)
#guard controlTextOf "<textarea placeholder='Write'></textarea>" "textarea" == some ("Write", true)
#guard controlTextOf "<textarea placeholder='Write'>x</textarea>" "textarea" == none
#guard controlTextOf "<p>text</p>" "p" == none

/-- A rule that matches only through `:visited` sets only colours (Selectors 4 §8.2,
the privacy restriction that browsers apply to visited links). -/
def visitedProperties : List String := ["color","background","background-color","border-color"]

/-- A rule that matches an element: its origin (0 the user agent, 1 the author), the rule,
and those of its selectors that match. -/
abbrev Match := Nat × Rule × List Selector

/-- The rule with the table reading of each declaration made ready (`TableMemo`): read at
most once, when an element first needs it, however many elements the rule matches. -/
def memoRule (r : Rule) : Rule :=
  -- a rule that has them keeps them, so that their thunks are shared by every cascade that
  -- reads the rule (a memo made for another declaration is ignored where it is read)
  let r := if r.expands.size == r.declarations.length then r
    else {r with expands := r.declarations.toArray.map ExpandMemo.make}
  if r.memos.size == r.declarations.length then r
  else {r with memos := r.declarations.toArray.map TableMemo.make}

/-- Every rule with its origin, the user agent's first, in sheet order. -/
def ruleEntries (rules : List Rule) : List (Nat × Rule) :=
  (userAgentRules.map memoRule).map (0,·) ++ (rules.map memoRule).map (1,·)

/-- The entry `e` as a match of element `id`, when one of its selectors matches. -/
def matchEntry (keys : Nat → ElemKey) (dom : Dom) (id : Nat) (state : ElementState) (e : Nat × Rule) : Option Match :=
  let m := e.2.selectors.filter (selectorMatchesK keys dom id · state)
  if m.isEmpty then none else some (e.1,e.2,m)

/-- The reference: every rule tried, in order. -/
def matchedRules (dom : Dom) (id : Nat) (rules : List Rule) (state : ElementState := {}) : List Match :=
  (ruleEntries rules).filterMap (matchEntry (readKeys dom) dom id state)

/-! ### Rule buckets

As browsers do, each selector goes in one bucket by its rightmost compound: its id, else
its first class, else its tag, else the bucket of every element. An element tries only
the rules of the buckets it is in (`RuleIndex.candidates`), in sheet order. A selector
outside those buckets can not match (`selectorMatchesK_admits`), so the rules matched
are those of the plain loop (`matchedRules`); `RuleIndex.matched_eq` checks this on
the test pages (`CascadeTests.lean`) and `computeAll_eq_linear` lifts it to the styles. -/
inductive Bucket where
  | id (s : String) | cls (s : String) | tag (s : String) | any
  /-- A selector no element of a tree without shadow scope matches: `:host` and `::slotted()`. -/
  | never
/-- The bucket of a compound by its fields alone. -/
def Compound.fieldBucket (c : Compound) : Bucket :=
  match c.id with
  | some i => .id i
  | none => match c.classes with
    | k :: _ => .cls k
    | [] => match c.tag with
      | some t => .tag t
      | none => .any
def Compound.bucket (c : Compound) : Bucket :=
  if c.host then .never else c.fieldBucket
def Selector.bucket (sel : Selector) : Bucket :=
  if sel.slotted.isSome then .never else
  match sel.parts with
  | [] => .any
  | c :: _ => c.bucket
/-- An element with keys `k` and local name `lname` is in bucket `b`. -/
def Bucket.admits (k : ElemKey) (lname : String) : Bucket → Bool
  | .id i => i == k.id
  | .cls c => k.classes.contains c
  | .tag t => t == lname
  | .any => true
  | .never => false

/-- A compound's fields that match an element have the element in the compound's bucket. -/
private theorem compoundFieldsK_admits (keys : Nat → ElemKey) (dom : Dom) (id : Nat) (c : Compound)
    (state : ElementState) (hc : compoundFieldsK keys dom state id c = true) :
    c.fieldBucket.admits (keys id) (dom.get id).lname = true := by
  unfold compoundFieldsK at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨_, htag⟩, hid⟩, hcls⟩, _⟩ := hc
  cases hi : c.id with
  | some i =>
    rw [hi] at hid
    simpa [Compound.fieldBucket, hi, Bucket.admits] using hid
  | none =>
    cases hk : c.classes with
    | cons k ks =>
      rw [hk] at hcls
      simp only [List.all_cons, Bool.and_eq_true] at hcls
      simpa [Compound.fieldBucket, hi, hk, Bucket.admits] using hcls.1
    | nil =>
      cases ht : c.tag with
      | some t =>
        rw [ht] at htag
        simpa [Compound.fieldBucket, hi, hk, ht, Bucket.admits] using htag
      | none => simp [Compound.fieldBucket, hi, hk, ht, Bucket.admits]

/-- A selector whose compounds match an element has the element in its bucket. -/
theorem selectorPartsMatchK_admits (keys : Nat → ElemKey) (dom : Dom) (id : Nat) (sel : Selector)
    (state : ElementState) (h : selectorPartsMatchK keys dom id sel state = true) :
    sel.bucket.admits (keys id) (dom.get id).lname = true := by
  unfold selectorPartsMatchK at h
  cases hp : sel.parts with
  | nil => simp [hp] at h
  | cons c rest =>
    rw [hp] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hs, hc⟩, _⟩ := h
    unfold compoundMatchesK at hc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    have hsome : sel.slotted.isSome = false := by
      cases hsl : sel.slotted with
      | none => rfl
      | some _ => rw [hsl] at hs; simp at hs
    have := compoundFieldsK_admits keys dom id c state hc.2
    simpa [Selector.bucket, hsome, hp, Compound.bucket, hc.1] using this

/-- A selector of tree `scope` that matches element `id` has it where the scoped index
(`ScopedIndex`) looks: under `::slotted(c)`, in the bucket of `c` with a slot of that tree
assigned; under a `:host` compound, as that tree's host; otherwise, in the bucket of the
rightmost compound and in that tree. -/
theorem selectorPartsMatchInK_admits (keys : Nat → ElemKey) (ts : TreeScope) (state : ElementState)
    (scope : Option Nat) (id : Nat) (sel : Selector)
    (h : selectorPartsMatchInK keys ts state scope id sel = true) :
    match sel.slotted, sel.parts with
    | some c, _ => c.fieldBucket.admits (keys id) (ts.tree.get id).lname = true ∧
        ∃ sl, ts.tree.findSlot id = some sl ∧ ts.scopeOf sl = scope
    | none, c :: _ =>
      if c.host then hostOfScope ts scope = some id
      else c.fieldBucket.admits (keys id) (ts.tree.get id).lname = true ∧ ts.scopeOf id = scope
    | none, [] => False := by
  unfold selectorPartsMatchInK at h
  cases hp : sel.parts with
  | nil => simp [hp] at h
  | cons c rest =>
    rw [hp] at h
    simp only at h
    cases hs : sel.slotted with
    | none =>
      simp only [hs, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hscope, hc⟩, _⟩ := h
      unfold compoundInK at hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hhost, hfields⟩, _⟩ := hc
      cases hh : c.host with
      | true =>
        simp only [hh, if_true]
        rw [hh] at hhost
        have : (hostOfScope ts scope == some id) = true := by simpa using hhost
        exact beq_iff_eq.mp this
      | false =>
        simp only [hh, Bool.false_eq_true, if_false]
        refine ⟨compoundFieldsK_admits keys ts.tree id c state hfields, ?_⟩
        rcases hscope with hb | hsc
        · rw [hh] at hb; cases hb
        · exact hsc
    | some cc =>
      simp only [hs, Bool.and_eq_true] at h
      obtain ⟨⟨_, hfields⟩, hslot⟩ := h
      refine ⟨compoundFieldsK_admits keys ts.tree id cc state hfields, ?_⟩
      cases hfs : ts.tree.findSlot id with
      | none => rw [hfs] at hslot; cases hslot
      | some sl =>
        rw [hfs] at hslot
        simp only [Bool.and_eq_true, beq_iff_eq] at hslot
        exact ⟨sl, rfl, hslot.1.1⟩

/-- A selector that matches an element has the element in its bucket: a selector with
`complex` matches only where its compounds do. -/
theorem selectorMatchesK_admits (keys : Nat → ElemKey) (dom : Dom) (id : Nat) (sel : Selector)
    (state : ElementState) (h : selectorMatchesK keys dom id sel state = true) :
    sel.bucket.admits (keys id) (dom.get id).lname = true := by
  unfold selectorMatchesK at h
  simp only [Bool.and_eq_true] at h
  exact selectorPartsMatchK_admits keys dom id sel state h.1

/-- The scoped form of `selectorMatchesK_admits`. -/
theorem selectorMatchesInK_admits (keys : Nat → ElemKey) (ts : TreeScope) (state : ElementState)
    (scope : Option Nat) (id : Nat) (sel : Selector)
    (h : selectorMatchesInK keys ts state scope id sel = true) :
    match sel.slotted, sel.parts with
    | some c, _ => c.fieldBucket.admits (keys id) (ts.tree.get id).lname = true ∧
        ∃ sl, ts.tree.findSlot id = some sl ∧ ts.scopeOf sl = scope
    | none, c :: _ =>
      if c.host then hostOfScope ts scope = some id
      else c.fieldBucket.admits (keys id) (ts.tree.get id).lname = true ∧ ts.scopeOf id = scope
    | none, [] => False := by
  unfold selectorMatchesInK at h
  simp only [Bool.and_eq_true] at h
  exact selectorPartsMatchInK_admits keys ts state scope id sel h.1

/-- The rules in buckets: `entries` is `ruleEntries`, and each bucket lists the entries
(by index, ascending, each once) with a selector in that bucket. -/
structure RuleIndex where
  entries : Array (Nat × Rule)
  byId : Std.HashMap String (Array Nat) := {}
  byClass : Std.HashMap String (Array Nat) := {}
  byTag : Std.HashMap String (Array Nat) := {}
  universal : Array Nat := #[]
  /-- For each entry, the keys that each of its selectors requires of the ancestors of an
  element it matches (`Selector.need`): `RuleIndexB.finish` makes it. -/
  needs : Array (List (List Nat)) := #[]

private def bucketAdd (m : Std.HashMap String (List Nat)) (k : String) (i : Nat) : Std.HashMap String (List Nat) :=
  match m.get? k with
  | some (j :: rest) => if j == i then m else m.insert k (i :: j :: rest)
  | _ => m.insert k [i]
private def bucketArrays (m : Std.HashMap String (List Nat)) : Std.HashMap String (Array Nat) :=
  m.map fun _ l => l.reverse.toArray

/-- Buckets being filled, descending by entry. -/
structure RuleIndexB where
  byId : Std.HashMap String (List Nat) := {}
  byClass : Std.HashMap String (List Nat) := {}
  byTag : Std.HashMap String (List Nat) := {}
  universal : List Nat := []
  deriving Inhabited

def RuleIndexB.add (b : RuleIndexB) (bk : Bucket) (i : Nat) : RuleIndexB :=
  match bk with
  | .id k => {b with byId := bucketAdd b.byId k i}
  | .cls k => {b with byClass := bucketAdd b.byClass k i}
  | .tag k => {b with byTag := bucketAdd b.byTag k i}
  | .any => if b.universal.head? != some i then {b with universal := i :: b.universal} else b
  | .never => b

def RuleIndexB.finish (b : RuleIndexB) (entries : Array (Nat × Rule)) : RuleIndex :=
  ⟨entries, bucketArrays b.byId, bucketArrays b.byClass, bucketArrays b.byTag, b.universal.reverse.toArray,
    entries.map fun e => e.2.selectors.map Selector.need⟩

/-- The buckets of the selectors of `entries`: one pass. -/
def RuleIndexB.ofEntries (entries : Array (Nat × Rule)) : RuleIndexB := Id.run do
  let mut b : RuleIndexB := {}
  for h : i in [:entries.size] do
    for sel in entries[i].2.selectors do
      b := b.add sel.bucket i
  return b

/-- The buckets of `rules` (and the user agent's): one pass over the selectors. -/
def RuleIndex.build (rules : List Rule) : RuleIndex :=
  let entries := (ruleEntries rules).toArray
  (RuleIndexB.ofEntries entries).finish entries

/-- The union of two ascending arrays, ascending, each value once: one pass, no recursion. -/
def RuleIndex.mergeAsc (a b : Array Nat) : Array Nat := Id.run do
  let mut out : Array Nat := Array.mkEmpty (a.size+b.size)
  let mut i := 0
  let mut j := 0
  for _ in [:a.size+b.size] do
    match a[i]?, b[j]? with
    | some x, some y =>
      if x < y then
        out := out.push x
        i := i+1
      else if y < x then
        out := out.push y
        j := j+1
      else
        out := out.push x
        i := i+1
        j := j+1
    | some x, none =>
      out := out.push x
      i := i+1
    | none, some y =>
      out := out.push y
      j := j+1
    | none, none => break
  return out

/-- The union of ascending arrays: pairs merged in passes, so that an element with many
classes costs its candidates times the logarithm of its classes. Loops only: a sort here
recursed as deep as its input. -/
def RuleIndex.mergeRuns (runs : Array (Array Nat)) : Array Nat := Id.run do
  let mut current := runs
  for _ in [:runs.size] do
    if current.size ≤ 1 then break
    let mut next : Array (Array Nat) := Array.mkEmpty (current.size/2+1)
    let mut k := 0
    for _ in [:current.size] do
      if k+1 < current.size then
        next := next.push (RuleIndex.mergeAsc (current.getD k #[]) (current.getD (k+1) #[]))
        k := k+2
      else if k < current.size then
        next := next.push (current.getD k #[])
        k := k+2
      else break
    current := next
  return current.getD 0 #[]

/-- The entries that element (keys `k`, local name `lname`) may match: those of its
buckets, ascending, each once. -/
def RuleIndex.candidates (ix : RuleIndex) (k : ElemKey) (lname : String) : Array Nat := Id.run do
  let mut runs : Array (Array Nat) := #[ix.universal]
  if let some a := ix.byTag[lname]? then runs := runs.push a
  if !k.id.isEmpty then
    if let some a := ix.byId[k.id]? then runs := runs.push a
  for cl in k.classes do
    if let some a := ix.byClass[cl]? then runs := runs.push a
  return RuleIndex.mergeRuns runs

/-- The rules that match element `id`, from its buckets: the reference (`matched` adds the
ancestor filter). -/
def RuleIndex.matchedPlain (ix : RuleIndex) (keys : Nat → ElemKey) (dom : Dom) (id : Nat) (state : ElementState := {}) : List Match :=
  (ix.candidates (keys id) (dom.get id).lname).toList.filterMap fun i =>
    match ix.entries[i]? with
    | some e => matchEntry keys dom id state e
    | none => none

/-- The selectors of a list that match element `id`, each tried only when the ancestor
filter `anc` admits the keys that it requires (`needs`, one list for each selector). -/
def matchSelsA (keys : Nat → ElemKey) (dom : Dom) (id : Nat) (state : ElementState) (anc : Array Nat) :
    List Selector → List (List Nat) → List Selector
  | s :: ss, n :: ns =>
    if ancAdmits anc n && selectorMatchesK keys dom id s state then s :: matchSelsA keys dom id state anc ss ns
    else matchSelsA keys dom id state anc ss ns
  | _, _ => []

/-- `matchSelsA` in reverse order onto `acc`, as a loop: one frame for any number of
selectors in a rule's selector list. -/
def matchSelsARev (keys : Nat → ElemKey) (dom : Dom) (id : Nat) (state : ElementState) (anc : Array Nat) :
    List Selector → List (List Nat) → List Selector → List Selector
  | s :: ss, n :: ns, acc =>
    if ancAdmits anc n && selectorMatchesK keys dom id s state then matchSelsARev keys dom id state anc ss ns (s :: acc)
    else matchSelsARev keys dom id state anc ss ns acc
  | _, _, acc => acc

theorem matchSelsARev_eq (keys : Nat → ElemKey) (dom : Dom) (id : Nat) (state : ElementState) (anc : Array Nat) :
    ∀ (sels : List Selector) (needs : List (List Nat)) (acc : List Selector),
      matchSelsARev keys dom id state anc sels needs acc =
        (matchSelsA keys dom id state anc sels needs).reverse ++ acc
  | [], _, _ => by simp [matchSelsARev, matchSelsA]
  | _ :: _, [], _ => by simp [matchSelsARev, matchSelsA]
  | s :: ss, n :: ns, acc => by
    have ih := matchSelsARev_eq keys dom id state anc ss ns
    by_cases h : (ancAdmits anc n && selectorMatchesK keys dom id s state) = true
    · simp [matchSelsARev, matchSelsA, h, ih]
    · simp only [Bool.not_eq_true] at h
      simp [matchSelsARev, matchSelsA, h, ih]

/-- `matchSelsA` as a loop (`matchSelsA_eq_loop` is the `@[csimp]` equation). -/
def matchSelsALoop (keys : Nat → ElemKey) (dom : Dom) (id : Nat) (state : ElementState) (anc : Array Nat)
    (sels : List Selector) (needs : List (List Nat)) : List Selector :=
  (matchSelsARev keys dom id state anc sels needs []).reverse

@[csimp] theorem matchSelsA_eq_loop : @matchSelsA = @matchSelsALoop := by
  funext keys dom id state anc sels needs
  simp [matchSelsALoop, matchSelsARev_eq]

/-- `matchEntry` with the ancestor filter: `needs` are the `Selector.need` of its selectors. -/
def matchEntryA (keys : Nat → ElemKey) (dom : Dom) (id : Nat) (state : ElementState) (e : Nat × Rule)
    (needs : List (List Nat)) : Option Match :=
  let m := matchSelsA keys dom id state (keys id).anc e.2.selectors needs
  if m.isEmpty then none else some (e.1,e.2,m)

/-- The rules that match element `id`, from its buckets and the ancestor filter of its keys. -/
def RuleIndex.matched (ix : RuleIndex) (keys : Nat → ElemKey) (dom : Dom) (id : Nat) (state : ElementState := {}) : List Match :=
  (ix.candidates (keys id) (dom.get id).lname).toList.filterMap fun i =>
    match ix.entries[i]?, ix.needs[i]? with
    | some e, some ns => matchEntryA keys dom id state e ns
    | some e, none => matchEntry keys dom id state e
    | none, _ => none

/-! ### The ancestor filter is a necessary condition

The facts about the bit sets, then: a selector of compounds that matches an element needs
only keys that the ancestors have (`selectorPartsMatchK_need`), the table of `ElemKeys.of`
has each ancestor's keys in each element's filter (`ElemKeys.get_covers`), and so the
filtered matches are the plain ones (`RuleIndex.matched_eq_plain`). For a selector with
`complex` the necessary condition is the premise `NeedSound` of that theorem, which
`CascadeTests` checks on many pages; it is not proved here (the matcher of
`DOM.Selectors` walks ancestors in `for` loops). -/

theorem ancSet_size (a : Array Nat) (b : Nat) : (ancSet a b).size = a.size := by simp [ancSet]

theorem foldl_ancSet_size (l : List Nat) : ∀ (a : Array Nat), (l.foldl ancSet a).size = a.size := by
  induction l with
  | nil => intro a; rfl
  | cons x xs ih => intro a; simp only [List.foldl_cons]; rw [ih, ancSet_size]

private theorem getD_set_self (a : Array Nat) (i : Nat) (hi : i < a.size) (v : Nat) :
    (a.set! i v).getD i 0 = v := by
  simp [Array.set!, Array.getD, hi]

private theorem getD_set_ne (a : Array Nat) (i j : Nat) (hij : i ≠ j) (v : Nat) :
    (a.set! i v).getD j 0 = a.getD j 0 := by
  simp only [Array.set!, Array.getD, Array.size_setIfInBounds]
  by_cases h : j < a.size
  · simp [h, hij]
  · simp [h]

theorem ancTest_ancSet_self (a : Array Nat) (b : Nat) (hs : a.size = 9) : ancTest (ancSet a b) b = true := by
  unfold ancTest ancSet ancSlots
  rw [getD_set_self a _ (by omega)]
  simp [Nat.testBit_or, Nat.testBit_shiftLeft]

theorem ancTest_ancSet_mono (a : Array Nat) (b b' : Nat) (hs : a.size = 9) (h : ancTest a b = true) :
    ancTest (ancSet a b') b = true := by
  unfold ancTest ancSet ancSlots at *
  by_cases hw : (b' % 540) / 60 = (b % 540) / 60
  · rw [hw, getD_set_self a _ (by omega), Nat.testBit_or, h, Bool.true_or]
  · rw [getD_set_ne a _ _ hw]
    exact h

theorem ancTest_foldl_mono (l : List Nat) : ∀ (a : Array Nat) (b : Nat), a.size = 9 → ancTest a b = true →
    ancTest (l.foldl ancSet a) b = true := by
  induction l with
  | nil => intro a b _ h; exact h
  | cons x xs ih =>
    intro a b hs h
    simp only [List.foldl_cons]
    exact ih _ _ (by rw [ancSet_size]; exact hs) (ancTest_ancSet_mono a b x hs h)

theorem ancTest_foldl_mem (l : List Nat) : ∀ (a : Array Nat) (b : Nat), a.size = 9 → b ∈ l →
    ancTest (l.foldl ancSet a) b = true := by
  induction l with
  | nil => intro a b _ h; simp at h
  | cons x xs ih =>
    intro a b hs hb
    simp only [List.foldl_cons]
    have hs' : (ancSet a x).size = 9 := by rw [ancSet_size]; exact hs
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ancTest_foldl_mono xs _ _ hs' (ancTest_ancSet_self a _ hs)
    · exact ih _ _ hs' hb

/-- Node `a` is `start`, or an ancestor of it on the parent chain. -/
inductive Reach (dom : Dom) : Option Nat → Nat → Prop
  | here (a : Nat) : Reach dom (some a) a
  | up (x a : Nat) : Reach dom (dom.get x).parent a → Reach dom (some x) a

theorem Reach.trans {dom : Dom} {s : Option Nat} {x a : Nat} (hx : Reach dom s x)
    (h : Reach dom (dom.get x).parent a) : Reach dom s a := by
  induction hx with
  | here _ => exact Reach.up _ _ h
  | up y x' _ ih => exact Reach.up y a (ih h)

/-- The filter `r` has the keys (type, `id`, classes) of every node from `start` up. -/
def Cov (keys : Nat → ElemKey) (dom : Dom) (r : Array Nat) (start : Option Nat) : Prop :=
  ∀ a, Reach dom start a → ancTest r (ancBit (dom.get a).lname) = true ∧
    (∀ c ∈ (keys a).classes, ancTest r (ancBit c) = true) ∧ ancTest r (ancBit (keys a).id) = true

/-- The filter of `keys id` is empty (admits all) or has the keys of the ancestors of `id`. -/
def AncCovers (keys : Nat → ElemKey) (dom : Dom) (id : Nat) : Prop :=
  (keys id).anc.isEmpty = true ∨ Cov keys dom (keys id).anc (dom.get id).parent

private theorem matchAncestorsK_reach (keys : Nat → ElemKey) (dom : Dom) (state : ElementState) (sel : Compound) :
    ∀ (f : Nat) (anc : Option Nat) (id' : Nat), matchAncestorsK keys dom state f anc sel = some id' →
      Reach dom anc id' ∧ compoundMatchesK keys dom state id' sel = true
  | 0, _, _, h => by simp [matchAncestorsK] at h
  | _+1, none, _, h => by simp [matchAncestorsK] at h
  | f+1, some id, id', h => by
    by_cases hc : compoundMatchesK keys dom state id sel = true
    · simp only [matchAncestorsK, hc, if_true, Option.some.injEq] at h
      subst h
      exact ⟨Reach.here _, hc⟩
    · simp only [matchAncestorsK, hc, if_false] at h
      obtain ⟨hr, hm⟩ := matchAncestorsK_reach keys dom state sel f _ id' h
      exact ⟨Reach.up _ _ hr, hm⟩

private theorem compoundMatchesK_need (keys : Nat → ElemKey) (dom : Dom) (state : ElementState) (id : Nat)
    (c : Compound) (h : compoundMatchesK keys dom state id c = true) :
    ∀ b ∈ needOfCompound c, b = ancBit (dom.get id).lname ∨ b = ancBit (keys id).id ∨
      ∃ cl ∈ (keys id).classes, b = ancBit cl := by
  unfold compoundMatchesK compoundFieldsK at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨_, ⟨⟨⟨⟨_, htag⟩, hid⟩, hcls⟩, _⟩⟩ := h
  intro b hb
  unfold needOfCompound at hb
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · cases ht : c.tag with
      | none => simp [ht] at hx
      | some t =>
        simp only [ht, Option.toList_some, List.mem_singleton] at hx
        subst hx
        simp only [ht, Option.map_some, Option.getD_some, beq_iff_eq] at htag
        exact Or.inl (by rw [htag])
    · cases hi : c.id with
      | none => simp [hi] at hx
      | some i =>
        simp only [hi, Option.toList_some, List.mem_singleton] at hx
        subst hx
        simp only [hi, Option.map_some, Option.getD_some, beq_iff_eq] at hid
        exact Or.inr (Or.inl (by rw [hid]))
  · have := List.all_eq_true.mp hcls x hx
    exact Or.inr (Or.inr ⟨x, List.contains_iff_mem.mp this, rfl⟩)

private theorem partsMatchK_need (keys : Nat → ElemKey) (dom : Dom) (state : ElementState) (r : Array Nat) :
    ∀ (parts : List Compound) (anc : Option Nat), Cov keys dom r anc →
      partsMatchK keys dom state parts anc = true → ∀ b ∈ parts.flatMap needOfCompound, ancTest r b = true
  | [], _, _, _, b, hb => by simp at hb
  | c :: rest, anc, hcov, h, b, hb => by
    simp only [partsMatchK] at h
    cases hm : matchAncestorsK keys dom state (dom.size+1) anc c with
    | none => rw [hm] at h; simp at h
    | some id' =>
      rw [hm] at h
      obtain ⟨hr, hcm⟩ := matchAncestorsK_reach keys dom state c _ anc id' hm
      have ih := partsMatchK_need keys dom state r rest (dom.get id').parent
        (fun a ha => hcov a (hr.trans ha)) h
      rcases List.mem_append.mp (by simpa only [List.flatMap_cons] using hb) with hb | hb
      · obtain ⟨h1, h2, h3⟩ := hcov id' hr
        rcases compoundMatchesK_need keys dom state id' c hcm b hb with e | e | ⟨cl, hcl, e⟩
        · rw [e]; exact h1
        · rw [e]; exact h3
        · rw [e]; exact h2 cl hcl
      · exact ih b hb

/-- **Kind: implication.** Says: a selector of compounds (no `complex`) that matches an
element has, in the element's ancestor filter, every key that it requires of ancestors, when the
filter covers the element's ancestors. Does not say: anything about a selector with `complex`,
nor that a page's rules should avoid ancestor combinators. -/
theorem selectorPartsMatchK_need (keys : Nat → ElemKey) (dom : Dom) (id : Nat) (sel : Selector)
    (state : ElementState) (hn : sel.complex = none) (hc : AncCovers keys dom id)
    (h : selectorPartsMatchK keys dom id sel state = true) :
    ancAdmits (keys id).anc (Selector.need sel) = true := by
  unfold ancAdmits
  rcases hc with he | hcov
  · simp [he]
  · simp only [Bool.or_eq_true, List.all_eq_true]
    right
    intro b hb
    unfold selectorPartsMatchK at h
    cases hp : sel.parts with
    | nil => rw [hp] at h; simp at h
    | cons head rest =>
      rw [hp] at h
      simp only [Bool.and_eq_true] at h
      simp only [Selector.need, hn, hp, List.drop_succ_cons, List.drop_zero] at hb
      exact partsMatchK_need keys dom state _ rest _ hcov h.2 b hb

theorem ancWalk_spec (dom : Dom) (own : Nat → List Nat) :
    ∀ (f : Nat) (start : Option Nat) (acc : Array Nat), acc.size = 9 →
      (ancWalk dom own f start acc).isEmpty = true ∨
      ((ancWalk dom own f start acc).size = 9 ∧
        (∀ b, ancTest acc b = true → ancTest (ancWalk dom own f start acc) b = true) ∧
        ∀ a, Reach dom start a → ∀ b ∈ own a, ancTest (ancWalk dom own f start acc) b = true)
  | 0, none, acc, hs => by
    right
    refine ⟨hs, fun b h => h, fun a ha => ?_⟩
    cases ha
  | 0, some _, acc, _ => by left; simp [ancWalk]
  | f+1, none, acc, hs => by
    right
    refine ⟨hs, fun b h => h, fun a ha => ?_⟩
    cases ha
  | f+1, some p, acc, hs => by
    have hs' : ((own p).foldl ancSet acc).size = 9 := by rw [foldl_ancSet_size]; exact hs
    have ih := ancWalk_spec dom own f (dom.get p).parent ((own p).foldl ancSet acc) hs'
    simp only [ancWalk]
    rcases ih with he | ⟨hsz, hmono, hcov⟩
    · left; exact he
    · right
      refine ⟨hsz, fun b h => hmono b (ancTest_foldl_mono _ acc b hs h), fun a ha b hb => ?_⟩
      cases ha with
      | here =>
        exact hmono b (ancTest_foldl_mem _ acc b hs hb)
      | up _ _ hr => exact hcov a hr b hb

theorem ownGet_eq (dom : Dom) (p : Nat) : ownGet (ownTable dom) dom p = ownOf (dom.get p) := by
  unfold ownGet ownTable Dom.get
  rw [Array.getElem?_map]
  cases h : dom.nodes[p]? with
  | none => simp [Array.getD]
  | some n =>
    have hi := (Array.getElem?_eq_some_iff.mp h)
    simp [Array.getD, hi.1, hi.2]

/-- The filter of a key of the table is empty or `ancOf`. -/
theorem ElemKeys.get_anc (dom : Dom) (id : Nat) :
    ((ElemKeys.of dom).get dom id).anc = #[] ∨
    ((ElemKeys.of dom).get dom id).anc = ancOf dom (ownGet (ownTable dom) dom) id := by
  unfold ElemKeys.get ElemKeys.of
  rw [Array.getElem?_mapIdx]
  cases h : (dom.nodes.map ElemKey.read)[id]? with
  | none => left; rfl
  | some k => right; rfl

/-- **Kind: implication.** Says: the table of `ElemKeys.of` gives each element a filter that
has the type, `id` and classes of each of its ancestors. Does not say: that the filter has no
other key. -/
theorem ElemKeys.get_covers (dom : Dom) (id : Nat) : AncCovers ((ElemKeys.of dom).get dom) dom id := by
  unfold AncCovers
  rcases ElemKeys.get_anc dom id with h | h
  · left; rw [h]; rfl
  · rw [h]
    unfold ancOf
    by_cases he : (dom.get id).type == .element
    · simp only [he, if_true]
      rcases ancWalk_spec dom (ownGet (ownTable dom) dom) (dom.size + 1) (dom.get id).parent
        (Array.replicate 9 0) (by simp) with hE | ⟨_, _, hcov⟩
      · left; exact hE
      · right
        intro a ha
        have hm : ∀ b ∈ ownOf (dom.get a), ancTest (ancWalk dom (ownGet (ownTable dom) dom) (dom.size + 1)
            (dom.get id).parent (Array.replicate 9 0)) b = true :=
          fun b hb => hcov a ha b (by rw [ownGet_eq]; exact hb)
        have hk := ElemKeys.get_of dom a
        refine ⟨hm _ ?_, fun c hc => hm _ ?_, ?_⟩
        · simp [ownOf]
        · rw [hk.1] at hc
          simp only [ownOf, List.mem_append, List.mem_cons, List.mem_map]
          exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr ⟨c, hc, rfl⟩))))
        · rw [hk.2]
          apply hm
          simp [ownOf, readKeys, ElemKey.read]
    · simp [he]

/-- The filter's necessary condition holds for the selector on this element: if it matches,
the filter admits it. -/
def NeedSound (keys : Nat → ElemKey) (dom : Dom) (id : Nat) (state : ElementState) (sel : Selector) : Prop :=
  selectorMatchesK keys dom id sel state = true → ancAdmits (keys id).anc (Selector.need sel) = true

/-- **Kind: implication.** Says: a selector of compounds satisfies the necessary condition on an
element whose filter covers its ancestors. -/
theorem needSound_plain (keys : Nat → ElemKey) (dom : Dom) (id : Nat) (state : ElementState)
    (sel : Selector) (hn : sel.complex = none) (hc : AncCovers keys dom id) : NeedSound keys dom id state sel := by
  intro h
  unfold selectorMatchesK at h
  simp only [Bool.and_eq_true] at h
  exact selectorPartsMatchK_need keys dom id sel state hn hc h.1

/-- **Kind: equivalence.** Says: the selectors of a list that the filter admits and the matcher
accepts are those that the matcher accepts, in order, when the filter's necessary condition
holds for each. Does not say: anything about the cost of either. -/
theorem matchSelsA_eq (keys : Nat → ElemKey) (dom : Dom) (id : Nat) (state : ElementState) (anc : Array Nat) :
    ∀ (sels : List Selector),
      (∀ s ∈ sels, selectorMatchesK keys dom id s state = true → ancAdmits anc (Selector.need s) = true) →
      matchSelsA keys dom id state anc sels (sels.map Selector.need) =
        sels.filter (selectorMatchesK keys dom id · state)
  | [], _ => rfl
  | s :: ss, h => by
    have ih := matchSelsA_eq keys dom id state anc ss (fun t ht => h t (List.mem_cons_of_mem _ ht))
    simp only [List.map_cons, matchSelsA, List.filter_cons]
    by_cases hm : selectorMatchesK keys dom id s state = true
    · have hadm := h s (List.mem_cons_self) hm
      simp [hm, hadm, ih]
    · have hm' : selectorMatchesK keys dom id s state = false := by simpa using hm
      simp [hm', ih]

/-- **Kind: equivalence.** Says: `matchEntryA` is `matchEntry` when the necessary condition
holds for each selector of the rule. -/
theorem matchEntryA_eq (keys : Nat → ElemKey) (dom : Dom) (id : Nat) (state : ElementState) (e : Nat × Rule)
    (hs : ∀ s ∈ e.2.selectors, NeedSound keys dom id state s) :
    matchEntryA keys dom id state e (e.2.selectors.map Selector.need) = matchEntry keys dom id state e := by
  unfold matchEntryA matchEntry
  rw [matchSelsA_eq keys dom id state _ _ hs]

/-- **Kind: equivalence.** Says: `RuleIndex.matched` (with the ancestor filter) gives the matches
of `RuleIndex.matchedPlain` when the index's `needs` are those of its selectors and the
necessary condition holds for each selector of each entry. By `needSound_plain` and
`ElemKeys.get_covers` that holds for each selector of compounds on the key table; for a
selector with `complex` it is checked (`CascadeTests`), not proved. Does not say: that the
filter admits no selector that fails. -/
theorem RuleIndex.matched_eq_plain (ix : RuleIndex) (keys : Nat → ElemKey) (dom : Dom) (id : Nat)
    (state : ElementState)
    (hwf : ix.needs = ix.entries.map fun e => e.2.selectors.map Selector.need)
    (hs : ∀ e ∈ ix.entries, ∀ s ∈ e.2.selectors, NeedSound keys dom id state s) :
    ix.matched keys dom id state = ix.matchedPlain keys dom id state := by
  unfold RuleIndex.matched RuleIndex.matchedPlain
  congr 1
  funext i
  cases he : ix.entries[i]? with
  | none => simp [he]
  | some e =>
    have hn : ix.needs[i]? = some (e.2.selectors.map Selector.need) := by
      rw [hwf, Array.getElem?_map, he]; rfl
    have hmem : e ∈ ix.entries := by
      obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp he
      exact Array.getElem_mem hi
    simp only [he, hn]
    exact matchEntryA_eq keys dom id state e (hs e hmem)

/-- The index made by `RuleIndex.build` has the needs of its selectors. -/
theorem RuleIndex.build_needs (rules : List Rule) :
    (RuleIndex.build rules).needs = (RuleIndex.build rules).entries.map fun e => e.2.selectors.map Selector.need := rfl

/-- **Kind: equivalence.** Says: on the key table of a page, the filtered matches of the buckets
of `rules` are the plain ones when every selector of the rules that has `complex` satisfies the
necessary condition on that element. -/
theorem RuleIndex.build_matched_eq_plain (rules : List Rule) (dom : Dom) (id : Nat) (state : ElementState)
    (hx : ∀ e ∈ (RuleIndex.build rules).entries, ∀ s ∈ e.2.selectors, s.complex ≠ none →
      NeedSound ((ElemKeys.of dom).get dom) dom id state s) :
    (RuleIndex.build rules).matched ((ElemKeys.of dom).get dom) dom id state =
      (RuleIndex.build rules).matchedPlain ((ElemKeys.of dom).get dom) dom id state :=
  RuleIndex.matched_eq_plain _ _ dom id state (RuleIndex.build_needs rules) fun e he s hse => by
    cases hc : s.complex with
    | none => exact needSound_plain _ dom id state s hc (ElemKeys.get_covers dom id)
    | some c => exact hx e he s hse (by rw [hc]; simp)

/-! ### Rule buckets on a page with shadow trees

The same buckets, one set per tree: an element tries the user agent's rules, the rules
of its own tree, the `:host` rules of the tree it hosts, and the `::slotted()` rules of the
tree its parent hosts (the shadow root its slot is in). Numbers index the one entry
array of `ruleEntries`, so the union stays in sheet order as in `RuleIndex.matched`.
Nothing here runs on a page with no shadow host (`computeFor`, `computeAll`). -/

/-- The buckets of the rules of one tree. -/
structure TreeRules where
  normal : RuleIndex
  /-- Rules with a `:host` compound rightmost: tried only on that tree's host. -/
  hostRules : Array Nat := #[]
  slotted : RuleIndex

/-- A tree's rules while being filled. -/
structure TreeRulesB where
  normal : RuleIndexB := {}
  hostRules : List Nat := []
  slotted : RuleIndexB := {}
  deriving Inhabited

/-- The rules of each tree, in buckets: `doc` the document's, `shadow` by shadow root. -/
structure ScopedIndex where
  entries : Array (Nat × Rule)
  ua : RuleIndex
  doc : TreeRules
  shadow : Std.HashMap Nat TreeRules := {}
  empty : TreeRules

private def TreeRulesB.add (b : TreeRulesB) (sel : Selector) (i : Nat) : TreeRulesB :=
  match sel.slotted with
  | some c => {b with slotted := b.slotted.add c.fieldBucket i}
  | none => match sel.parts with
    | [] => b
    | c :: _ => if c.host then
        (if b.hostRules.head? != some i then {b with hostRules := i :: b.hostRules} else b)
      else {b with normal := b.normal.add c.fieldBucket i}

private def TreeRulesB.finish (b : TreeRulesB) (entries : Array (Nat × Rule)) : TreeRules :=
  {normal := b.normal.finish entries, hostRules := b.hostRules.reverse.toArray, slotted := b.slotted.finish entries}

/-- The scoped buckets of `rules` (and the user agent's): one pass over the selectors. -/
def ScopedIndex.build (rules : List Rule) : ScopedIndex := Id.run do
  let entries := (ruleEntries rules).toArray
  let mut ua : RuleIndexB := {}
  let mut doc : TreeRulesB := {}
  let mut shadow : Std.HashMap Nat TreeRulesB := {}
  for h : i in [:entries.size] do
    let (origin,rule) := entries[i]
    for sel in rule.selectors do
      if origin == 0 then
        ua := ua.add sel.bucket i
      else match rule.scope with
        | none => doc := doc.add sel i
        | some r => shadow := shadow.insert r ((shadow.getD r {}).add sel i)
  let none_ : TreeRulesB := {}
  return {entries, ua := ua.finish entries, doc := doc.finish entries,
          shadow := shadow.map fun _ b => b.finish entries, empty := none_.finish entries}

/-- The rules of tree `scope`. -/
def ScopedIndex.treeOf (ix : ScopedIndex) (scope : Option Nat) : TreeRules :=
  match scope with
  | none => ix.doc
  | some r => ix.shadow.getD r ix.empty

/-- The entries that element `id` (keys `k`) may match: those of the buckets above,
ascending, each once. -/
def ScopedIndex.candidates (ix : ScopedIndex) (ts : TreeScope) (k : ElemKey) (id : Nat) : Array Nat := Id.run do
  let n := ts.tree.get id
  let scope := ts.scopeOf id
  let own := ix.treeOf scope
  let mut runs : Array (Array Nat) := #[ix.ua.candidates k n.lname, own.normal.candidates k n.lname]
  if let some r := n.shadow then
    runs := runs.push (ix.treeOf (some r)).hostRules
  if let some p := n.parent then
    if let some r := (ts.tree.get p).shadow then
      runs := runs.push ((ix.treeOf (some r)).slotted.candidates k n.lname)
  return RuleIndex.mergeRuns runs

/-- The entry `e` as a match of element `id` in its tree: the user agent's rules match in
the element's tree, an author rule in the tree of its sheet. -/
def matchEntryIn (keys : Nat → ElemKey) (ts : TreeScope) (id : Nat) (state : ElementState) (e : Nat × Rule) : Option Match :=
  let scope := if e.1 == 0 then ts.scopeOf id else e.2.scope
  let m := e.2.selectors.filter (selectorMatchesInK keys ts state scope id ·)
  if m.isEmpty then none else some (e.1,e.2,m)

/-- The reference on a page with shadow trees: every rule tried, in order. -/
def matchedRulesIn (ts : TreeScope) (id : Nat) (rules : List Rule) (state : ElementState := {}) : List Match :=
  (ruleEntries rules).filterMap (matchEntryIn (readKeys ts.tree) ts id state)

/-- The rules that match element `id`, from its buckets. -/
def ScopedIndex.matched (ix : ScopedIndex) (keys : Nat → ElemKey) (ts : TreeScope) (id : Nat) (state : ElementState := {}) : List Match :=
  (ix.candidates ts (keys id) id).toList.filterMap fun i =>
    match ix.entries[i]? with
    | some e => matchEntryIn keys ts id state e
    | none => none

/-- Most children of a `details` among which its `summary` is looked for. The bound makes the
work for each child of a `details` constant: without it a page with one `details` of n
children, half of them `summary` elements after the other half, cost n squared steps. -/
def summarySearch : Nat := 64

/-- The first `summary` child of a `details` with children `kids`, among the first
`summarySearch` of them; none when there is none there. -/
def firstSummary (dom : Dom) (kids : Array Nat) : Option Nat :=
  (kids.extract 0 summarySearch).toList.find? fun k => (dom.get k).type == .element && (dom.get k).lname == "summary"

/-- Kind: resource bound. Says: the search for a `details` element's summary reads at most
`summarySearch` children, however many the page gives the element. Does not say: that a
`summary` after the first `summarySearch` children is found (it is not: it is content). -/
theorem firstSummary_work (kids : Array Nat) : (kids.extract 0 summarySearch).toList.length ≤ summarySearch := by
  simp [summarySearch]
  omega

/-- The content of a `details` element that is not open, all but its first `summary` child
(HTML §15.5.4): not rendered. -/
def closedDetailsContent (dom : Dom) (id : Nat) : Bool :=
  match (dom.get id).parent with
  | some p =>
    let d := dom.get p
    d.ns == some DOM.htmlNS && d.lname == "details" && !(d.attrs.any fun a => a.ns.isNone && a.lname == "open") &&
      !((dom.get id).lname == "summary" && firstSummary dom d.kids == some id)
  | none => false

/-- Kind: property. Says: a node with no parent (the root) is never the content of a closed
`details`. -/
theorem closedDetailsContent_root (dom : Dom) (id : Nat) (h : (dom.get id).parent = none) :
    closedDetailsContent dom id = false := by
  simp [closedDetailsContent, h]

/-- Kind: property. Says: the content of a `details` with the `open` attribute is rendered,
whatever it is. Does not say: anything of author rules (they are applied after). -/
theorem closedDetailsContent_open (dom : Dom) (id p : Nat) (hp : (dom.get id).parent = some p)
    (ho : ((dom.get p).attrs.any fun a => a.ns.isNone && a.lname == "open") = true) :
    closedDetailsContent dom id = false := by
  simp [closedDetailsContent, hp, ho]

/-- Kind: property. Says: a child of an element that is not a `details` is never hidden by
this rule. -/
theorem closedDetailsContent_other (dom : Dom) (id p : Nat) (hp : (dom.get id).parent = some p)
    (hn : ((dom.get p).lname == "details") = false) : closedDetailsContent dom id = false := by
  simp [closedDetailsContent, hp, hn]

/-- The elements the user agent sheet isolates (HTML §15.3.5, "Bidirectional text"). -/
def isolatedTags : List String :=
  ["address","blockquote","center","div","figure","figcaption","footer","form","header","hr",
   "legend","listing","main","p","plaintext","pre","summary","xmp","article","aside","h1","h2",
   "h3","h4","h5","h6","hgroup","nav","section","search","table","caption","colgroup","col",
   "thead","tbody","tfoot","tr","td","th","dir","dd","dl","dt","menu","ol","ul","li","bdi","output"]

/-- The `unicode-bidi` of the user agent sheet (HTML §15.3.5) for an HTML element `tag` with the
`dir` attribute `dir` (ASCII lower case, "" when absent) and, for an `input`, the `type`
attribute `type` (lower case): `bdo` is `isolate-override`; an `input` of type search, tel,
url or email, a `textarea` and a `pre` with `dir=auto` are `plaintext`; the listed elements and
an element with a valid `dir` are `isolate`; else none (the initial `normal`). -/
def uaUnicodeBidi (tag dir type : String) : Option UnicodeBidi :=
  if tag == "bdo" then some .isolateOverride
  else if dir == "auto" && (tag == "textarea" || tag == "pre" ||
      (tag == "input" && ["search","tel","url","email"].contains type)) then some .plaintext
  else if ["rtl","ltr","auto"].contains dir || isolatedTags.contains tag then some .isolate
  else none

/-- Kind: property. Says: `bdo` is `isolate-override`, whatever its `dir`. -/
theorem uaUnicodeBidi_bdo (dir type : String) : uaUnicodeBidi "bdo" dir type = some .isolateOverride := by
  simp [uaUnicodeBidi]

/-- Kind: property. Says: an element with `dir=ltr` or `dir=rtl` is isolated, unless it is a `bdo`
(which overrides as well). -/
theorem uaUnicodeBidi_dir (tag dir type : String) (hd : dir = "ltr" ∨ dir = "rtl") (ht : tag ≠ "bdo") :
    uaUnicodeBidi tag dir type = some .isolate := by
  rcases hd with rfl | rfl <;> simp [uaUnicodeBidi, ht]

#guard uaUnicodeBidi "div" "" "" == some .isolate
#guard uaUnicodeBidi "span" "" "" == none
#guard uaUnicodeBidi "span" "invalid" "" == none
#guard uaUnicodeBidi "input" "auto" "email" == some .plaintext
#guard uaUnicodeBidi "input" "auto" "text" == some .isolate
#guard uaUnicodeBidi "input" "" "email" == none
#guard uaUnicodeBidi "textarea" "auto" "" == some .plaintext
#guard uaUnicodeBidi "pre" "" "" == some .isolate

/-- `math-style` (§4.3) of `id`: `true` for `normal` (display style), `false` for `compact`.
The user agent rules of Appendix A: `math` is `compact`, or `normal` with `display="block"`;
the children of `mfrac`, of the scripted elements after their base, and the index of
`mroot` are `compact`; the `displaystyle` attribute (§2.1.6) sets it. A loop up the
ancestors, at most 256 steps. -/
def mathDisplayStyle (dom : Dom) (id : Nat) : Bool := Id.run do
  let mut cur := id
  for _ in [0:256] do
    let n := dom.get cur
    if !(n.type == .element && n.ns == some DOM.mathmlNS) then return false
    let attr := (attrValue n "displaystyle").toLower
    if attr == "true" then return true
    if attr == "false" then return false
    if n.lname == "math" then return (attrValue n "display").toLower == "block"
    match n.parent with
    | none => return false
    | some p =>
      let q := dom.get p
      let elems := q.kids.filter fun k => (dom.get k).type == .element
      let first := elems[0]? == some cur
      if q.ns == some DOM.mathmlNS && (q.lname == "mfrac" || ((["msub", "msup", "msubsup", "munder", "mover", "munderover", "mmultiscripts", "mroot"].contains q.lname) && !first)) then
        return false
      cur := p
  return false

/-- The `display` that MathML Core §3.1.1 and Appendix A give the MathML element `id`:
`inline math` for `math`, `block math` with `display="block"`; `inline-table`, `table-row`
and `table-cell` for `mtable`, `mtr`, `mtd`; `none` for the children of `semantics` and
`maction` after the first; `block math` for every other MathML element. -/
def mathDisplay (dom : Dom) (id : Nat) (n : DOM.Node) : String :=
  let name := n.lname
  let firstElement := fun (p : Nat) => ((dom.get p).kids.find? fun k => (dom.get k).type == .element) == some id
  let hiddenChild := (n.parent.map fun p =>
      let q := dom.get p
      q.ns == some DOM.mathmlNS && (q.lname == "semantics" || q.lname == "maction") && !firstElement p).getD false
  if hiddenChild then "none"
  else if name == "math" then (if (attrValue n "display").toLower == "block" then "block math" else "inline math")
  else if name == "mtable" then "inline-table"
  else if name == "mtr" then "table-row"
  else if name == "mtd" then "table-cell"
  else "block math"

/-- The declarations of the user agent style sheet of MathML Core (Appendix A) that apply to
the MathML element `id`, as `(property, value, important)`: the cascade of
`getComputedStyle` (`ComputedGeneric.cascadedAll`) takes them as user agent declarations.
Longhands only; `mfrac`'s `padding-inline` is written as the physical paddings of a
left-to-right line. -/
def mathUserAgent (dom : Dom) (id : Nat) : List (String × String × Bool) :=
  let n := dom.get id
  let name := n.lname
  -- the table parts keep the display of the cascade (its blockification of floats and
  -- absolutely positioned boxes included)
  let display := mathDisplay dom id n
  let common := [("writing-mode", "horizontal-tb", true)] ++
    (if ["inline-table", "table-row", "table-cell"].contains display then [] else [("display", display, false)])
  let own : List (String × String × Bool) :=
    if name == "math" then
      -- a valid `dir` is a presentational hint above the sheet's `direction: ltr`
      [("direction", if (attrValue n "dir").toLower == "rtl" then "rtl" else "ltr", false), ("text-indent", "0px", false), ("letter-spacing", "normal", false),
       ("line-height", "normal", false), ("word-spacing", "normal", false), ("font-style", "normal", false),
       ("font-weight", "normal", false), ("math-shift", "normal", false), ("math-depth", "0", false),
       ("math-style", if (attrValue n "display").toLower == "block" then "normal" else "compact", false)]
    else if name == "mi" then [("text-transform", "math-auto", false)]
    else if name == "mphantom" then [("visibility", "hidden", false)]
    else if name == "merror" then [("background-color", "lightyellow", false)]
    else if name == "mtable" then [("math-style", "compact", false)]
    else if name == "mtd" then
      [("text-align", "center", false), ("padding-top", "0.5ex", false), ("padding-bottom", "0.5ex", false),
       ("padding-left", "0.4em", false), ("padding-right", "0.4em", false)]
    else if name == "mfrac" then [("padding-left", "1px", false), ("padding-right", "1px", false)]
    else []
  common ++ own

/-- The user agent styles of MathML elements (MathML Core Appendix A) that this profile
reads, and the presentational hints of `mspace` (§3.2.5), applied to the style `s` of the
MathML element `id` before the author's rules. `display` (§3.1.1): `math` is `inline math`,
or `block math` with `display="block"`; `mtable`, `mtr` and `mtd` are table boxes; the
children of `semantics` and `maction` after the first are not rendered; every other MathML
element is `block math`. `block math` and `inline math` are `block` and `inline-block` here,
and `Layout` lays out their contents with `MathLayout`. -/
def mathDefaults (dom : Dom) (id : Nat) (n : DOM.Node) (s : Computed) : Computed := Id.run do
  if s.display == .none then return s
  let name := n.lname
  let display := match mathDisplay dom id n with
    | "block math" => "block"
    | "inline math" => "inline-block"
    | d => d
  let mut s := applyOrKeep s ⟨"display", display, false⟩
  if name == "math" then
    -- `direction: ltr` of the user agent sheet; a valid `dir` attribute is a hint above it
    let dir := (attrValue n "dir").toLower
    s := {s with direction := if dir == "rtl" then .rtl else .ltr, oblique := false, fontWeight := 400, textIndent := .px 0}
  -- `math-depth` (§4.5): `font-size: math` scales by 0.71 for each level that a script, the
  -- index of `mroot` or a compact fraction's part adds (`add(1)`, `add(2)`, `auto-add`)
  if let some p := n.parent then
    let q := dom.get p
    if q.ns == some DOM.mathmlNS then
      let elems := q.kids.filter fun k => (dom.get k).type == .element
      let first := elems[0]? == some id
      let levels : Nat :=
        if ["msub", "msup", "msubsup", "munder", "mover", "munderover", "mmultiscripts"].contains q.lname && !first then 1
        else if q.lname == "mroot" && !first then 2
        else if q.lname == "mfrac" && !mathDisplayStyle dom p then 1
        else 0
      if levels > 0 then
        let size := s.fontSize * (if levels == 1 then 0.71 else 0.5041)
        s := {s with fontSize := size, lineHeight := s.lineHeightFactor.map (size*·) |>.getD s.lineHeight}
  if name == "mphantom" then s := applyOrKeep s ⟨"visibility", "hidden", false⟩
  if name == "merror" then
    s := applyOrKeep s ⟨"border", "1px solid red", false⟩
    s := applyOrKeep s ⟨"background-color", "lightyellow", false⟩
  if name == "mfrac" then
    s := {s with padding := {s.padding with left := 1, right := 1}}
  if name == "mtd" then
    s := {s with padding := {top := 0.25*s.fontSize, bottom := 0.25*s.fontSize, left := 0.4*s.fontSize, right := 0.4*s.fontSize},
                 textAlign := .center}
  -- §3.2.5: `width` of `mspace` sets `width`; `height` and `depth` set `height` (their sum)
  if name == "mspace" then
    let px := fun (attr : String) => match mathLength (attrValue n attr) s.fontSize with
      | some (.px v) => some v
      | _ => none
    if let some w := px "width" then s := {s with width := .px (max 0 w)}
    match px "height", px "depth" with
    | some h, some d => s := {s with height := .px (max 0 (h + d))}
    | some h, none => s := {s with height := .px (max 0 h)}
    | none, some d => s := {s with height := .px (max 0 d)}
    | none, none => pure ()
  return s

/-- Winning declarations are keyed by property, with importance, origin, specificity
and source order compared lexicographically (CSS Cascade 4 §6.1). The user agent
origin (`userAgentRules`) is below the author origin. Inheritance is applied first.
`matched` are the rules that match the element, in sheet order (`matchedRules`). In one
list position with the origin, a shadow tree's normal declarations lose to the document's
and its important ones win (CSS Cascade 4 §6.1 "context"), above the style attribute. -/
def computedFrom (dom : Dom) (id : Nat) (matched : List Match) (parent : Computed) : Except String Computed := do
  let n := dom.get id
  let block := ["html","body","div","p","section","main","article","header","footer","nav","aside",
    "h1","h2","h3","h4","h5","h6","ul","ol","li","dir","menu","dl","dt","dd","pre","listing","xmp","plaintext",
    "blockquote","address","center","hr","form","fieldset","legend","figure","figcaption",
    "details","summary","hgroup","search"].contains n.lname
  -- HTML §15.3.1 and §6.12 (the user agent's `dialog:not([open])` and
  -- `[popover]:not(:popover-open)` rules, `display: none`): a dialog that is not open and a
  -- popover that is not showing (`Node.states` bit 1) start as not rendered, as the elements
  -- of `head` do; an author rule for `display` still wins.
  let hasAttr := fun (name : String) => n.attrs.any fun a => a.ns.isNone && a.lname == name
  -- `noscript`: scripts run in this engine, so what it holds is not rendered (HTML §15.3.1,
  -- `noscript { display: none }` with scripting enabled; `SfntProfile.unrenderedText` already
  -- shapes none of its text). It was laid out: lean-lang.org began with its noscript notice.
  -- HTML §15.3.1: "area, base, basefont, datalist, head, link, meta, noembed, noframes, param,
  -- rp, script, style, template, title { display: none; }"
  let hidden := ["head","style","script","title","meta","link","template","base","area","param","noscript",
      "basefont","datalist","noembed","noframes","rp"].contains n.lname ||
    -- the `hidden` attribute (HTML §15.3.1, the user agent's `[hidden] { display: none }`; an
    -- author rule for `display` wins, as over any user agent rule). It was not read: gov.uk's
    -- cookie notice showed the paragraphs of both of its answers.
    -- (`dialog:popover-open { display: block }`: a dialog showing as a popover is rendered)
    (n.ns == some DOM.htmlNS && ((n.lname == "dialog" && !hasAttr "open" && !(hasAttr "popover" && n.states % 2 == 1)) || (hasAttr "popover" && n.states % 2 == 0) ||
      -- `[hidden]:not(embed)`: a hidden `embed` is an empty inline box (the sheet's
      -- `embed[hidden]` rule)
      (hasAttr "hidden" && n.lname != "embed"))) ||
    -- the content of a `details` that is not open (it was drawn open)
    closedDetailsContent dom id ||
    -- HTML §15.3.8, in an HTML document: "table > form, thead > form, tbody > form, tfoot >
    -- form, tr > form { display: none !important; }" (a `form` that the HTML parser left in
    -- a table part; an XML document keeps it, WPT `form-in-tables-xhtml.xhtml`). The
    -- `!important` is not kept: an author `display` still wins here.
    (n.ns == some DOM.htmlNS && n.lname == "form" && (dom.get n.doc).htmlDoc &&
      (n.parent.map fun p => let q := dom.get p
        q.ns == some DOM.htmlNS && ["table","thead","tbody","tfoot","tr"].contains q.lname).getD false)
  let svgDescendant := n.ns == some DOM.svgNS &&
    (n.parent.map (fun p => (dom.get p).ns == some DOM.svgNS)).getD false
  let svgViewport := n.ns == some DOM.svgNS && n.lname == "svg" && !svgDescendant
  let svgOverflow := attrValue n "overflow"
  let scale := headingScale n.lname
  let fontSize := if scale == 1 then parent.fontSize else (parent.fontSize*scale).round
  -- HTML §15.3.4 and §15.3.6: headings and `th` are bold, `b` and `strong` bolder than their
  -- parent, `i`, `em`, `cite`, `var`, `dfn` and `address` italic. Author CSS wins.
  let html := n.ns == some DOM.htmlNS || n.ns.isNone
  let fontWeight := if html && ["b","strong"].contains n.lname then FontSynthesis.bolder parent.fontWeight
    else if html && FontSynthesis.boldTags.contains n.lname then FontSynthesis.boldWeight
    else parent.fontWeight
  let mut initial : Computed := {
    fontWeight, inheritedWeight := parent.fontWeight,
    oblique := parent.oblique || (html && FontSynthesis.italicTags.contains n.lname),
    color := parent.color,
    clipOverflow := svgViewport && svgOverflow != "visible", fontSize,
    fontFamily := if html && monospaceTags.contains n.lname then "monospace" else parent.fontFamily,
    lineHeight := parent.lineHeightFactor.map (fontSize*·) |>.getD parent.lineHeight,
    lineHeightFactor := parent.lineHeightFactor, lineHeightNormal := parent.lineHeightNormal, visible := parent.visible,
    rise := parent.rise, centerBlocks := parent.centerBlocks,
    -- HTML §15.3.6: `sub { vertical-align: sub }`, `sup { vertical-align: super }`
    shift := if html && n.lname == "sup" then 1 else if html && n.lname == "sub" then -1 else 0,
    preformatted := parent.preformatted || ["pre","listing","xmp","plaintext"].contains n.lname,
    preserveSegmentBreaks := parent.preserveSegmentBreaks,
    display := if hidden then .none else if block then .block else tableDisplay n.lname,
    margin := startMargin n.lname fontSize (insideList dom id),
    borderSpacingX := parent.borderSpacingX, borderSpacingY := parent.borderSpacingY,
    borderCollapse := parent.borderCollapse, captionBottom := parent.captionBottom,
    textAlign := parent.textAlign, direction := parent.direction, vars := parent.vars,
    balanceText := parent.balanceText, balanceWrap := parent.balanceWrap,
    letterSpacing := parent.letterSpacing, wordSpacing := parent.wordSpacing, textIndent := parent.textIndent,
    textSizeAdjust := parent.textSizeAdjust,
    -- `writing-mode` and `list-style-type` are inherited (CSS Writing Modes 4 §3.2, CSS
    -- Lists 3 §3.1); the rest of `pos` is not
    pos := {writingMode := parent.pos.writingMode, listStyle := parent.pos.listStyle,
            listInside := parent.pos.listInside, nowrap := parent.pos.nowrap,
            -- CSS Shadow 1 §4.1.1: the HTML slot has no box by default.
            contents := DOM.Dom.isHtmlElement n "slot" && !hidden,
            textTransform := parent.pos.textTransform, lineBreak := parent.pos.lineBreak}}
  -- HTML §3.2.6.4 and §15.3.5: the `dir` attribute sets `direction` and isolates the
  -- element; `bdi` isolates, and `bdo` overrides with isolation. Author CSS wins.
  if n.ns == some DOM.htmlNS || n.ns.isNone then
    let dirAttr := (attrValue n "dir").toLower
    if dirAttr == "rtl" then initial := {initial with direction := .rtl}
    else if dirAttr == "ltr" then initial := {initial with direction := .ltr}
    else if dirAttr == "auto" || (n.lname == "bdi" && !hasAttribute n "dir") then
      initial := {initial with direction := autoDirection dom id}
    if let some b := uaUnicodeBidi n.lname dirAttr (attrValue n "type").toLower then
      initial := {initial with unicodeBidi := b}
  let preHint := initial
  -- MathML Core §2.1.2 and §2.1.3: on a MathML element `dir` is a presentational hint for
  -- `direction` (`ltr` or `rtl`, ASCII case-insensitive; any other value none), and
  -- `mathcolor`, `mathbackground` and `mathsize` for `color`, `background-color` and
  -- `font-size`. The deprecated MathML 3 attributes (`color`, `background`, `fontsize` ...)
  -- are not mapped.
  if n.ns == some DOM.mathmlNS then
    let dirAttr := (attrValue n "dir").toLower
    if dirAttr == "rtl" then initial := {initial with direction := .rtl}
    else if dirAttr == "ltr" then initial := {initial with direction := .ltr}
    for (attr, property) in [("mathcolor", "color"), ("mathbackground", "background-color"), ("mathsize", "font-size")] do
      let value := attrValue n attr
      if !value.isEmpty then initial := applyOrKeep initial ⟨property, value, false⟩
    initial := mathDefaults dom id n initial
  if n.ns == some DOM.htmlNS || n.ns.isNone then
    initial := alignHints n (bodyMarginHints n (sourceDimensionHints dom id (replacedHints n (tableHints dom id initial parent)))) parent
  let legacyFontHint := if html && n.lname == "font" then
      (HTML.Dimension.legacyFontSize (attrValue n "size")).bind fontSizeKeyword
    else none
  if let some size := legacyFontHint then
    initial := {initial with fontSize := size, lineHeight := initial.lineHeightFactor.map (size*·) |>.getD initial.lineHeight}
  let legacyColorHint := if html && n.lname == "font" then
      CssValues.Color.legacyHTMLColor (attrValue n "color")
    else none
  if let some (r,g,b) := legacyColorHint then
    let channel := fun n => Float.ofNat n / 255
    initial := {initial with color := ⟨channel r, channel g, channel b⟩}
  -- HTML §15.1: presentational hints sit above the user agent's rules (below the author's):
  -- a property a hint sets here takes no value from a rule of the UA sheet (`input` has
  -- `width: 147px` there; `<input type=image width=40>` is 40px wide)
  let hinted := (if legacyFontHint.isSome then ["font-size"] else []) ++
    (if legacyColorHint.isSome then ["color"] else []) ++ hintedProperties preHint initial
  -- SVG presentation attributes have lower priority than author CSS.
  -- These properties affect HTML layout/inheritance, so compute them here.
  if svgViewport then
    for property in ["color","visibility","display"] do
      let value := attrValue n property
      if !value.isEmpty then initial := applyOrKeep initial ⟨property,value,false⟩
    for property in ["width","height"] do
      let value := trim (attrValue n property)
      if !value.isEmpty then
        -- `em` is the font size of the element (CSS Values 4 §6.1.1; BBC News draws its icons
        -- with width="1em"), `rem` that of the initial 16 px.
        let dimension ← if value == "auto" || value.endsWith "px" || value.endsWith "%" || value.endsWith "vw" || value.endsWith "vh" then length value
          else if value.endsWith "rem" then pure (.px ((← number (value.dropEnd 3).toString) * 16))
          else if value.endsWith "em" then pure (.px ((← number (value.dropEnd 2).toString) * initial.fontSize))
          else pure (.px (← number value))
        initial := if property == "width" then {initial with width := dimension}
          else {initial with height := dimension}
  let mut winners : Std.TreeMap String (List Nat × Declaration) := {}
  -- the table readings of the declarations of the rules (`memoRule`), by property
  let mut memos : Std.TreeMap String TableMemo := {}
  let mut order : Nat := 0
  -- a matched rule or the `style` attribute has a custom property or a `var()`
  let mut usesVars := false
  -- a matched rule or the `style` attribute may have a flow-relative property
  let mut usesLogical := false
  for (origin,rule,matched) in matched do
    let specificity := matched.foldl (fun m s => if lexLE [m.1,m.2.1,m.2.2] [s.specificity.1,s.specificity.2.1,s.specificity.2.2] then s.specificity else m) (0,0,0)
    let onlyVisited := matched.all (·.visitedDependent)
    if rule.usesVars then usesVars := true
    if rule.usesLogical then usesLogical := true
    for d in rule.declarations, di in [0:rule.declarations.length] do
      if (!onlyVisited || visitedProperties.contains d.property) && !(origin == 0 && !d.important && hinted.contains d.property) then
        let key := ruleKey d.important origin rule.scope.isSome rule.layer specificity order
        -- a side shorthand kept whole (it mentions `var()`) stands for each of its sides
        let sides := if rule.usesVars && CssVars.mentions d.value then sidesOf d.property else []
        if sides.isEmpty then
          if (winners.get? d.property).all (fun old => lexLE old.1 key) then
            winners := winners.insert d.property (key,d)
            -- its table reading, made once for the rule (used only for this property and value)
            if let some m := rule.memos[di]? then memos := memos.insert d.property m
        else
          for side in sides do
            if (winners.get? side).all (fun old => lexLE old.1 key) then winners := winners.insert side (key,d)
      order := order+1
  for d in ← declarations (attrValue n "style") do
    let key := inlineKey d.important order
    if d.usesVars then usesVars := true
    if CssValues.Logical.mentions d.property then usesLogical := true
    let sides := if CssVars.mentions d.value then sidesOf d.property else []
    if sides.isEmpty then
      if (winners.get? d.property).all (fun old => lexLE old.1 key) then winners := winners.insert d.property (key,d)
    else
      for side in sides do
        if (winners.get? side).all (fun old => lexLE old.1 key) then winners := winners.insert side (key,d)
    order := order+1
  let mut result := initial
  let mut chosen := winners.toList
  if usesVars then
    -- CSS Variables 1: the element's custom properties first (its own winning
    -- declarations over the inherited ones), then every other winner with its `var()`
    -- references replaced; one that is invalid at computed-value time is left out
    let own := chosen.filterMap fun (key,(_,d)) => if key.startsWith "--" then some (key,d.value) else none
    let vars := CssVars.resolve parent.vars own
    result := {result with vars}
    chosen := chosen.filterMap fun (key,(priority,d)) =>
      if key.startsWith "--" then none else (substituted vars key d).map fun d' => (key,(priority,d'))
  if usesLogical then
    -- CSS Logical 1 §4: a flow-relative property and the physical property it stands for
    -- in the element's flow are one property in the cascade. This profile lays out
    -- horizontal lines, so the flow is the element's direction: its own winning
    -- declaration, else the inherited one or the `dir` attribute.
    let rtl := match chosen.find? (·.1 == "direction") with
      | some (_,(_,d)) =>
        let v := (trim d.value).toLower
        if v == "rtl" then true else if v == "ltr" then false else initial.direction == .rtl
      | none => initial.direction == .rtl
    chosen := physicalWinners {rtl} chosen
  -- Font size precedes line-height and inheritance-sensitive dependent values.
  if let some (_,(_,d)) := chosen.find? (·.1 == "font-size") then
    -- `em`, `%`, `larger` and `smaller` in `font-size` are of the parent's font size (CSS
    -- Fonts 4 §2.5), not of the size the user agent gives the element: `h1 {font-size: 4em}`
    -- in a 16 px body is 64 px, not 4 × 32 px. A value that does not read keeps the user
    -- agent's size. (Until 2026-11-23 the base was the element's start, so every heading
    -- with an `em` or `%` size was twice as large, or as the user agent scales it.)
    let base := match wideSource parent initial d with
      | some _ => result
      | none => if (CssValues.specified "font-size" d.value).isSome || (apply result d).toOption.isSome
          then {result with fontSize := parent.fontSize} else result
    result := applyWinnerM (memos.get? "font-size") parent initial base d
    -- the user agent's margins are in em of the element's own font size (`startMargin`); an
    -- author `margin` below still wins
    -- (only when the margins are still the user agent's: no presentational hint set them)
    let ua := startMargin n.lname initial.fontSize (insideList dom id)
    if html && result.fontSize != initial.fontSize && (let a := result.margin
        a.top == ua.top && a.right == ua.right && a.bottom == ua.bottom && a.left == ua.left) &&
        ua.top + ua.bottom > 0 then
      result := {result with margin := startMargin n.lname result.fontSize (insideList dom id)}
  if n.ns == some DOM.svgNS then
    result := {result with svgAuthor := chosen.filterMap fun (key,(priority,d)) =>
      let author := (priority[1]?.getD 0) ≥ 2
      let outerDimension := svgViewport && (key == "width" || key == "height")
      if author && svgAuthorProperties.contains key && !outerDimension then some (key,d.value)
      else none}
  for (key,(priority,d)) in chosen do
    if key != "font-size" then
      -- SVG paint goes to the SVG renderer; the root's layout-related properties stay here.
      if n.ns == some DOM.svgNS && priority[2]? == some 1 && !htmlProperties.contains key then pure ()
      else result := applyWinnerM (memos.get? key) parent initial result d
  -- A root or body never clips here: the window scrolls instead.
  if ["html","body"].contains n.lname then result := {result with clipOverflow := false}
  -- The children of a flex or grid container are its items: blockified.
  if parent.display.isFlex || parent.display.isGrid then result := {result with display := result.display.blockified}
  -- CSS 2.1 §9.7: an absolutely positioned or floated box is a block.
  if result.pos.isAbsolute || result.pos.float != .none then result := {result with display := result.display.blockified}
  let decoration := parent.decorationColor.orElse (fun _ => if result.underline then some result.color else none)
  return finishEffects parent {result with underline := decoration.isSome, decorationColor := decoration}

/-- The style of element `id` with every rule tried (`matchedRules`): the reference. -/
def computed (dom : Dom) (id : Nat) (rules : List Rule) (parent : Computed)
    (state : ElementState := {}) : Except String Computed :=
  computedFrom dom id (matchedRules dom id rules state) parent

/-- Reader text scaling is applied once after inheritance/cascade. Pixel sizes
are rounded to match the supplied-font raster contract; explicit line heights
scale too. Geometry, SVG viewports and DOM source are unchanged. -/
def Computed.scaleText (s : Computed) (scale : Float) : Computed :=
  if scale == 1 then s else
  let size := if s.fontSize == 0 then s.fontSize else max 1 (s.fontSize*scale).round
  let height := (s.lineHeightFactor.map (size*·)).getD (s.lineHeight*scale)
  {s with fontSize := size, lineHeight := height}

/-- Reader text scaling preserves a computed zero font size. -/
theorem Computed.scaleText_fontSize_zero (s : Computed) (scale : Float) (h : (s.fontSize == 0) = true) :
    (s.scaleText scale).fontSize = s.fontSize := by
  unfold Computed.scaleText
  split
  · rfl
  · rfl

#print axioms Computed.scaleText_fontSize_zero

/-- The style of node `id` under the style `parent` of its parent: an element's cascade
(`computedFrom`). SVG descendants keep the HTML inherited box style but also
resolve their own author winners and variables for SVG rendering.
The step of `computeAllWith` and of `restyleWith`. -/
def styleOfNode (matchesOf : Nat → List Match) (dom : Dom) (id : Nat) (parent : Computed) : Except String Computed := do
  let n := dom.get id
  let svgDescendant := n.ns == some DOM.svgNS && (n.parent.map (fun p => (dom.get p).ns == some DOM.svgNS)).getD false
  if n.type == .element && !svgDescendant then
    let c ← computedFrom dom id (matchesOf id) parent
    -- MathML Core Appendix A: `writing-mode: horizontal-tb !important` on MathML elements
    return if n.ns == some DOM.mathmlNS then {c with pos := {c.pos with writingMode := .horizontalTb}} else c
  let inherited : Computed := {parent with
    svgAuthor := [], display := .inline, width := .auto, height := .auto,
    margin := {}, padding := {}, background := none, backgroundGradient := none, borderImage := {}, clipOverflow := false,
    columnCount := none, columnWidth := none,
    borderStyles := .all .none, borderWidth := ⟨3,3,3,3⟩, borderColors := .all .current, cornerLengths := none,
    autoMarginLeft := false, autoMarginRight := false, unicodeBidi := .normal,
    autoMarginTop := false, autoMarginBottom := false, align := {}, flex := {},
        -- a text node keeps what its text is set by
        pos := {nowrap := parent.pos.nowrap, textTransform := parent.pos.textTransform,
                lineBreak := parent.pos.lineBreak}}
  if n.type == .element && svgDescendant then
    let cascade ← computedFrom dom id (matchesOf id) parent
    return {inherited with svgAuthor := cascade.svgAuthor, vars := cascade.vars}
  return inherited

/-- Visit parents before children, using a work list and bounded arena size.
`matchesOf id` are the rules that match element `id`, in sheet order. `root` is the
document styled: the page's (node 0), or the document of a frame in the same arena. -/
def computeAllWith (matchesOf : Nat → List Match) (dom : Dom) (textScale : Float := 1) (root : Nat := 0) : Except String (Array Computed) := do
  if !textScale.isFinite || textScale < 0.5 then throw "text scale must be finite and at least 50%"
  let mut pending := [root]
  let mut styles := Array.replicate dom.size ({} : Computed)
  for _ in [:dom.size+1] do
    match pending with
    | [] => return styles.map (·.scaleText textScale)
    | id::rest =>
      let n := dom.get id
      let parent := (n.parent.bind (styles[·]?)).getD {}
      let style ← styleOfNode matchesOf dom id parent
      styles := styles.set! id style
      pending := n.kids.toList ++ rest
  throw "DOM style traversal exceeds arena bound"

/-! ### Styles again for part of the tree

A write of an element's `style` attribute, or a new animated value of an element,
changes the declarations of that element alone: the styles that can differ are its own
and those of its descendants (by inheritance). `restyleWith` gives the styles of the
whole tree from the styles before the change by styling those subtrees again, so a
script that writes one element's style and reads a computed value pays for one subtree,
not for the document. This holds only when the text scale is 1 (`computeAllWith` scales
at its end; `WebDocument.measure` checks it), and, when a rule reads the `style` attribute
(`readsStyleAttribute`), only with the subtree of the element's parent as the root, since
its later siblings may then match other rules (`Page.Host.measureNow` does this). -/

/-- The styles `base` with the subtrees of `roots` styled again, parents before children
(the step of `computeAllWith`). `base` must be the styles of the same tree with text
scale 1, or of that tree before nodes were added to its arena: a node `base` has no
style for takes the style of a node no cascade reaches (as `computeAllWith` leaves a node
that is in no document), until a root's subtree styles it. A root inside another root's
subtree is styled twice, last with its new parent. -/
def restyleWith (matchesOf : Nat → List Match) (dom : Dom) (base : Array Computed) (roots : List Nat) :
    Except String (Array Computed) :=
  if base.size > dom.size then .error "styles of another tree"
  else
  -- nodes made since `base` (the arena only grows)
  let base := if base.size < dom.size then base ++ Array.replicate (dom.size - base.size) ({} : Computed) else base
  if roots.isEmpty then .ok base
  else Id.run do
    let mut pending := roots
    let mut styles := base
    for _ in [:(dom.size + 1) * (roots.length + 1)] do
      match pending with
      | [] => return .ok styles
      | id::rest =>
        let n := dom.get id
        let parent := (n.parent.bind (styles[·]?)).getD {}
        match styleOfNode matchesOf dom id parent with
        | .ok style =>
          styles := styles.set! id style
          pending := n.kids.toList ++ rest
        | .error e => return .error e
    return .error "DOM style traversal exceeds arena bound"

/-- Kind: correctness (the empty case). Says: with no subtree to style again, the styles
are the ones given, for every tree and rule set. Does not say: that the styles of the
subtrees styled again are those of the whole cascade (`computeAllWith`) after the change;
that is tested on pages (`Animation.Computed`), not proved. -/
theorem restyleWith_nil (matchesOf : Nat → List Match) (dom : Dom) (base : Array Computed)
    (h : base.size = dom.size) : restyleWith matchesOf dom base [] = .ok base := by
  simp [restyleWith, h]

/-- Kind: totality of the answer. Says: with no subtree to style again, the styles of an
arena that grew are the styles before with one style for each new node, so the answer
has a style for every node. Does not say: more of the new nodes' styles than that they
are those of a node no cascade reached. -/
theorem restyleWith_nil_size (matchesOf : Nat → List Match) (dom : Dom) (base : Array Computed)
    (h : base.size ≤ dom.size) :
    (restyleWith matchesOf dom base []).toOption.map (·.size) = some dom.size := by
  have h1 : ¬ (base.size > dom.size) := by omega
  by_cases h2 : base.size < dom.size
  · have hs : (base ++ Array.replicate (dom.size - base.size) ({} : Computed)).size = dom.size := by
      rw [Array.size_append, Array.size_replicate]; omega
    simp [restyleWith, h1, h2, Except.toOption, hs]
  · have h3 : base.size = dom.size := by omega
    simp [restyleWith, h3, Except.toOption]

/-- A selector of `sels` tests the attribute `name`, also inside `:not()`, `:is()` and
`:nth-child(… of …)`. A work list, bounded: past the bound the answer is yes. -/
def selectorsReadAttr (name : String) (sels : List DOM.Selectors.Complex) : Bool := Id.run do
  let mut pending := sels
  for _ in [:4096] do
    match pending with
    | [] => return false
    | .mk parts :: rest =>
      let mut more := rest
      for (_, simples) in parts do
        for s in simples do
          match s with
          | .attr _ n _ _ _ _ => if n.toLower == name then return true
          | .nth _ _ _ (some inner) => more := inner ++ more
          | .not inner => more := inner ++ more
          | .is inner => more := inner ++ more
          | .has inner => more := inner ++ more
          | _ => pure ()
      pending := more
  return true

/-- A rule's selector tests the `style` attribute: a write of that attribute can then
change which rules match, and the styles are not those of `restyleWith`. -/
def readsStyleAttribute (rules : List Rule) : Bool :=
  rules.any fun r => r.selectors.any fun s =>
    match s.complex with
    | some c => selectorsReadAttr "style" [c]
    | none => false

/-- A selector of `sels` has `:has()`, also inside `:not()`, `:is()` and
`:nth-child(… of …)`. A work list, bounded: past the bound the answer is yes. -/
def selectorsUseHas (sels : List DOM.Selectors.Complex) : Bool := Id.run do
  let mut pending := sels
  for _ in [:4096] do
    match pending with
    | [] => return false
    | .mk parts :: rest =>
      let mut more := rest
      for (_, simples) in parts do
        for s in simples do
          match s with
          | .has _ => return true
          -- a `:has()` compound worked out against a document (`resolveHas`): as `:has()`
          | .anchors _ => return true
          | .nth _ _ _ (some inner) => more := inner ++ more
          | .not inner => more := inner ++ more
          | .is inner => more := inner ++ more
          | _ => pure ()
      pending := more
  return true

/-- The pseudo-classes whose match on an element can change when the value of a form
control changes (HTML §4.16.3, Selectors 4 §14 and §15): the control's own validity and
range states, `:placeholder-shown`, `:autofill`, `:indeterminate`, `:blank`, and those of
its form owner and its `fieldset` ancestors (`:valid`, `:invalid`, `FormValidity.selectorValidity`),
and the directionality pseudo-class `:dir()`, which an auto-directionality control reads
from its value. -/
def valueStatePseudo (n : String) : Bool :=
  ["valid", "invalid", "user-valid", "user-invalid", "in-range", "out-of-range", "placeholder-shown",
   "autofill", "indeterminate", "blank"].contains n || n.startsWith "dir("

/-- A selector of `sels` has a pseudo-class of `valueStatePseudo`, also inside `:not()`,
`:is()`, `:has()` and `:nth-child(… of …)`. A `:has()` already worked out against a document
(`Simple.anchors`) counts as one. A work list, bounded: past the bound the answer is yes. -/
def selectorsReadValueState (sels : List DOM.Selectors.Complex) : Bool := Id.run do
  let mut pending := sels
  for _ in [:4096] do
    match pending with
    | [] => return false
    | .mk parts :: rest =>
      let mut more := rest
      for (_, simples) in parts do
        for s in simples do
          match s with
          | .pseudo n => if valueStatePseudo n then return true
          | .anchors _ => return true
          | .nth _ _ _ (some inner) => more := inner ++ more
          | .not inner => more := inner ++ more
          | .is inner => more := inner ++ more
          | .has inner => more := inner ++ more
          | _ => pure ()
      pending := more
  return true

/-- A rule's selector reads a state that the value of a form control decides
(`valueStatePseudo`). When none does, a write of a control's value changes no computed
style: only the layout of the control's text (`Hosts.Page.nodeQueryWrote`). -/
def readsValueState (rules : List Rule) : Bool :=
  rules.any fun r => r.selectors.any fun s =>
    match s.complex with
    | some c => selectorsReadValueState [c]
    | none => false

/-- No selector of the rules has `:has()`. The matching of an element then reads, of the
other elements, only its ancestors, the earlier siblings of itself and of its ancestors,
and (for `:nth-child(… of …)`) the siblings of those: an attribute of an element is read
only for the elements of its parent's subtree. A write of an element's `class` can then
change the rules that match in that subtree and nowhere else, so the styles after it are
those of `restyleWith` from the parent (`Hosts.Page.Reads.wrote`). -/
def attributesReachParentOnly (rules : List Rule) : Bool :=
  !rules.any fun r => r.selectors.any fun s =>
    match s.complex with
    | some c => selectorsUseHas [c]
    | none => false

/-- What the arguments of the rules' `:has()`s read of an element: its class names
(lower case), its attribute names (lower case; `id`, `lang`, `dir` for those selectors),
and whether a pseudo-class there reads more (`:checked`, `:disabled`, ... : `anyAttr`). -/
structure HasReads where
  classes : List String := []
  attrs : List String := []
  anyAttr : Bool := false
  /-- Every compound of every `:has()` argument has a class, an id or an attribute selector
  that is not under `:not()`, its combinators are descendant or child only, and no
  `:nth-*()` or structural pseudo-class is in an argument: an element that has none of
  `classes` and `attrs` then matches no compound of an argument (`HasReads.childWriteOk`). -/
  childSafe : Bool := true
  deriving Inhabited, BEq

/-- The pseudo-classes that read the place of an element among its siblings or its
children only: an attribute write changes none of them. -/
def structuralPseudo (n : String) : Bool :=
  ["root", "empty", "first-child", "last-child", "only-child", "first-of-type", "last-of-type",
   "only-of-type", "scope"].contains n || n.startsWith "heading("

/-- `HasReads` of the rules: the simple selectors inside each `:has()`, also inside
`:not()`, `:is()` and `:nth-child(… of …)` there, and `:has()`s found inside those lists
outside a `:has()`. A work list, bounded: past the bound, or with a `:has()` already worked
out against a document (`Simple.anchors`, whose arguments are gone), none. -/
def hasArgumentReads (rules : List Rule) : Option HasReads := Id.run do
  let mut pending : List (Bool × DOM.Selectors.Complex) :=
    rules.flatMap fun r => r.selectors.filterMap fun s => s.complex.map ((false, ·))
  let mut out : HasReads := {}
  for _ in [:1048576] do
    match pending with
    | [] => return some { out with classes := out.classes.eraseDups, attrs := out.attrs.eraseDups }
    | (inHas, .mk parts) :: rest =>
      let mut more := rest
      for (comb, simples) in parts do
        if inHas then
          let positive := simples.any fun s => match s with
            | .cls _ | .id _ | .attr .. => true
            | _ => false
          if !positive || !(comb == ' ' || comb == '>') then out := { out with childSafe := false }
        for s in simples do
          match s with
          | .has l => more := l.map ((true, ·)) ++ more
          | .anchors _ => return none
          | .nth _ _ _ l =>
            if inHas then out := { out with childSafe := false }
            if let some l := l then more := l.map ((inHas, ·)) ++ more
          | .not l => more := l.map ((inHas, ·)) ++ more
          | .is l => more := l.map ((inHas, ·)) ++ more
          | .cls v => if inHas then out := { out with classes := v.toLower :: out.classes }
          | .id _ => if inHas then out := { out with attrs := "id" :: out.attrs }
          | .attr _ name _ _ _ _ => if inHas then out := { out with attrs := name.toLower :: out.attrs }
          | .lang _ => if inHas then out := { out with attrs := "lang" :: out.attrs }
          | .pseudo n =>
            if inHas && structuralPseudo n then out := { out with childSafe := false }
            if inHas && !structuralPseudo n then
              if n.startsWith "dir(" then out := { out with attrs := "dir" :: out.attrs }
              else out := { out with anyAttr := true }
          | _ => pure ()
      pending := more
  return none

/-- The class names of a `class` attribute value (split at ASCII whitespace), lower case. -/
def classTokens (s : String) : List String :=
  ((s.map fun c => if c == '\t' || c == '\n' || c == '\r' || c == '\x0c' then ' ' else c).splitOn " ").filterMap
    fun t => if t.isEmpty then none else some t.toLower

/-- A write of attribute `name` of an element from `old` to `new` changes no class name and
no attribute that the `:has()` arguments read (`hasArgumentReads`): every `:has()` of the
document then holds where it held before the write, and the matching of the other
selectors reads the written element only in its parent's subtree, as with no `:has()`
(`attributesReachParentOnly`). Class names compare in lower case, so a quirks-mode page
is covered too. -/
def HasReads.unaffected (r : HasReads) (name old new : String) : Bool :=
  let name := name.toLower
  if name == "class" then
    let o := classTokens old
    let n := classTokens new
    !r.attrs.contains "class" &&
      !((o.filter (!n.contains ·)) ++ (n.filter (!o.contains ·))).any r.classes.contains
  else !r.anyAttr && !r.attrs.contains name

/-- A child write: elements are added or removed, and `x` is one of them or of their
descendants. With `childSafe`, when no such `x` has a class in `classes` or an attribute in
`attrs`, no added or removed element matches a compound of a `:has()` argument, and the
descendant and child relations between the other elements do not change: every `:has()`
of the document holds where it held before the write. Attribute names compare in lower
case, whatever their namespace. -/
def HasReads.childWriteOk (r : HasReads) (attrs : Array (String × String)) : Bool :=
  r.childSafe && attrs.all fun (name, value) =>
    let name := name.toLower
    !r.attrs.contains name && !(name == "class" && (classTokens value).any r.classes.contains)

#guard (match parse ".a:has(.b, [data-x]) .c { color: red } .d:has(> p:dir(rtl)) { color: blue }" with
  | .ok rules => match hasArgumentReads rules with
    | some r => r.classes == ["b"] && r.attrs.length == 2 && r.attrs.contains "data-x" &&
        r.attrs.contains "dir" && !r.anyAttr
    | none => false
  | .error _ => false)
#guard (match parse ".a:has(.b) { color: red }" with
  | .ok rules => match hasArgumentReads rules with
    | some r => r.unaffected "class" "x y" "x y z" && !r.unaffected "class" "x" "x B" &&
        !r.unaffected "class" "b x" "x" && r.unaffected "aria-expanded" "false" "true"
    | none => false
  | .error _ => false)
#guard (match parse ".a:has(:checked) { color: red }" with
  | .ok rules => match hasArgumentReads rules with
    | some r => !r.unaffected "aria-expanded" "false" "true" && r.unaffected "class" "" "q"
    | none => false
  | .error _ => false)

-- `childSafe`: positive class, id or attribute in every compound, descendant and child only
#guard (match parse ".a:has(.b > [data-x].c) .d { color: red } #e:has(#f) { color: blue }" with
  | .ok rules => match hasArgumentReads rules with
    | some r => r.childSafe && r.childWriteOk #[("class", "x y"), ("title", "z")] &&
        !r.childWriteOk #[("CLASS", "B")] && !r.childWriteOk #[("data-x", "")] && !r.childWriteOk #[("id", "q")]
    | none => false
  | .error _ => false)
#guard ["a:has(p)", "a:has(+ .b)", "a:has(.b ~ .c)", "a:has(.b:empty)",
    "a:has(.b:nth-child(2))", "a:has(:not(.b))", "a:has(:is(.b, .c))", "a:has(.b:not(:first-child))"].all
  fun sel => match parse (sel ++ " { color: red }") with
    | .ok rules => rules.length == 1 && match hasArgumentReads rules with
      | some r => !r.childSafe
      | none => true
    | .error _ => false
#guard (match parse ".a:not(:nth-child(2)) .b { color: red } .c:has(.d:hover) { color: blue }" with
  | .ok rules => (hasArgumentReads rules).map (·.childSafe) == some true
  | .error _ => false)

/-! ### Animated values in the cascade

CSS Cascade 4 §6.1: animation declarations override the author's normal declarations
(also those of the `style` attribute) and are overridden by `!important` ones;
transition declarations override everything. The animated values of an element
(`ElementState.animated`) are one match of origin 2 for its animations and one of origin
3, marked important, for its transitions: the keys of `computedFrom` then order them as
the cascade says (an animation's key is `[0, 5, …]`, above the `style` attribute's
`[0, 3, …]` and below any `[1, …]`; a transition's is `[1, 6, …]`). -/

/-- The animated values as matches, by element. -/
def animatedIndex (animated : List (Nat × String × String × Bool)) : Std.HashMap Nat (List Match) :=
  let any : Selector := { parts := [], specificity := (0,0,0) }
  animated.foldl (fun m (id, property, value, transition) =>
    let old := m.getD id []
    let origin := if transition then 3 else 2
    -- as the declarations of a style sheet: a shorthand of the profile is its longhands
    -- (a custom property keeps its name as written)
    let ds : List Declaration :=
      if property.startsWith "--" then [⟨property, value, transition⟩]
      else match declarations (property ++ ":" ++ value) with
        | .ok ds => if ds.isEmpty then [⟨property, value, transition⟩] else ds.map fun d => { d with important := transition }
        | .error _ => [⟨property, value, transition⟩]
    let (mine, others) := old.partition (·.1 == origin)
    let rule : Rule := match mine with
      | (_, r, _) :: _ => { r with declarations := r.declarations ++ ds }
      | [] => { selectors := [any], declarations := ds }
    m.insert id (others ++ [(origin, rule, [any])])) {}

/-- `matchesOf` with the animated values of `state` after the rules of each element. A
state with none is `matchesOf` itself: no table is built. -/
def withAnimated (state : ElementState) (matchesOf : Nat → List Match) : Nat → List Match :=
  if state.animated.isEmpty then matchesOf else
  -- the values by element once; an element's are read as declarations when it is styled
  -- (a page with many animations pays that for the elements a cascade visits)
  let groups : Std.HashMap Nat (List (Nat × String × String × Bool)) :=
    state.animated.foldl (fun m item => m.insert item.1 (item :: m.getD item.1 [])) {}
  fun id => match groups[id]? with
    | some items => matchesOf id ++ (animatedIndex items.reverse).getD id []
    | none => matchesOf id

/-- With no animated value the cascade is that of the rules alone. -/
theorem withAnimated_none (state : ElementState) (matchesOf : Nat → List Match) (h : state.animated = []) :
    withAnimated state matchesOf = matchesOf := by
  simp [withAnimated, h]

/-- The styles of every node with every rule tried for every element: the reference. -/
def computeAllLinear (dom : Dom) (rules : List Rule) (textScale : Float := 1)
    (state : ElementState := {}) : Except String (Array Computed) :=
  computeAllWith (withAnimated state fun id => matchedRules dom id rules state) dom textScale

/-- The styles of every node: the element keys read once, the rules in buckets. -/
def computeAll (dom : Dom) (rules : List Rule) (textScale : Float := 1)
    (state : ElementState := {}) : Except String (Array Computed) :=
  let ix := RuleIndex.build rules
  let ks := ElemKeys.of dom
  computeAllWith (withAnimated state fun id => ix.matched (ks.get dom) dom id state) dom textScale

/-- The styles on a page with shadow trees, laid out on `dom` (its flat tree): the element
keys read once, the rules in buckets per tree. -/
def computeAllIn (ts : TreeScope) (dom : Dom) (rules : List Rule) (textScale : Float := 1)
    (state : ElementState := {}) : Except String (Array Computed) :=
  let ix := ScopedIndex.build rules
  let ks := ElemKeys.of ts.tree
  computeAllWith (withAnimated state fun id => ix.matched (ks.get ts.tree) ts id state) dom textScale

/-- The reference for `computeAllIn`: every rule tried for every element. -/
def computeAllInLinear (ts : TreeScope) (dom : Dom) (rules : List Rule) (textScale : Float := 1)
    (state : ElementState := {}) : Except String (Array Computed) :=
  computeAllWith (withAnimated state fun id => matchedRulesIn ts id rules state) dom textScale

/-- The `:has()` argument lists in the compounds of a complex selector (not inside other
functional pseudo-classes). -/
def hasLists : DOM.Selectors.Complex → List (List DOM.Selectors.Complex)
  | .mk parts => parts.flatMap fun (_, c) => c.filterMap fun s => match s with
    | .has l => some l
    | _ => none

/-- A selector with a `:has()` whose relative selectors no element of the document matches
even without their anchor can match nothing: such a `:has()` is false everywhere. -/
def hasNoMatch (dom : Dom) (l : List DOM.Selectors.Complex) : Bool :=
  !((List.range dom.size).any fun k =>
    (dom.get k).type == .element && l.any fun c => DOM.Selectors.matchComplex dom none DOM.Selectors.matchFuel k c)

/-- The rules without the selectors that a `:has()` false everywhere keeps from matching
(one pass over the document for each `:has()`), so that matching does not search a
large subtree once for each element (selectors/invalidation/has-complexity.html). Rules
with no `:has()` are as they were. Pseudo-element selector lists survive the ordinary
selector pruning, and a page with no ordinary `:has()` pays one test per ordinary selector. -/
def pruneHas (dom : Dom) (rules : List Rule) : List Rule :=
  if !(rules.any fun r => r.selectors.any fun sel => (sel.complex.map (fun c => !(hasLists c).isEmpty)).getD false) then rules
  else rules.filterMap fun r =>
    let sels := r.selectors.filter fun sel => match sel.complex with
      | some c => !((hasLists c).any (hasNoMatch dom))
      | none => true
    if sels.isEmpty && (r.before.isEmpty && r.after.isEmpty && r.firstLetter.isEmpty) then none
    else some { r with selectors := sels }

/-- Pruning ordinary selectors preserves a rule that contains only generated pseudo-element
selectors. This holds even when another rule activates the pruning pass. -/
theorem pruneHas_keeps_pseudo (dom : Dom) (rules : List Rule) (r : Rule)
    (hr : r ∈ rules) (hs : r.selectors = [])
    (hp : (r.before.isEmpty && r.after.isEmpty && r.firstLetter.isEmpty) = false) :
    r ∈ pruneHas dom rules := by
  unfold pruneHas
  split
  · exact hr
  · apply List.mem_filterMap.mpr
    refine ⟨r, hr, ?_⟩
    simp [hs, hp] <;> cases r <;> simp_all

#guard match parse ".row::after{content:'';display:block;clear:both}.unrelated:has(.missing){color:red}" with
  | .ok rules =>
    let dom := DOM.parseHtmlDocument "<div class=row></div>"
    (pruneHas dom rules).map (·.after.length) == [1]
  | .error _ => false

/-- A complex selector with each compound that has a `:has()` matched once against every
element of the document: the compound becomes its other simple selectors and the elements
where it held (`Simple.anchors`), so that matching an element does not search a subtree
again (selectors/invalidation/has-complexity.html: a `main:has(span) span` rule over many
spans). One pass over the document for each such compound. -/
def resolveHasIn (dom : Dom) : Nat → DOM.Selectors.Complex → DOM.Selectors.Complex
  | 0, c => c
  | fuel + 1, .mk parts => .mk (parts.map fun (comb, simples) =>
      -- the selector lists inside `:is()`, `:not()`, `:where()` and `:nth-child(of ...)`
      -- first: a `:has()` there is anchored at the element the inner compound is tried on
      let simples := simples.map fun (s : DOM.Selectors.Simple) => match s with
        | .is l => .is (l.map (resolveHasIn dom fuel))
        | .not l => .not (l.map (resolveHasIn dom fuel))
        | .nth k a b (some l) => .nth k a b (some (l.map (resolveHasIn dom fuel)))
        | s => s
      let isHas := fun (s : DOM.Selectors.Simple) => match s with
        | .has _ => true
        | _ => false
      if !(simples.any isHas) then (comb, simples)
      else
        let ids := ((List.range dom.size).filter fun k =>
          DOM.Selectors.matchCompound dom none DOM.Selectors.matchFuel k simples).toArray
        (comb, simples.filter (!isHas ·) ++ [.anchors ids]))

/-- Whether a selector has a `:has()`, at the top or inside `:is()`, `:not()`, `:where()` or
an `of` list (the nesting read to `fuel` levels). -/
def mentionsHas : Nat → DOM.Selectors.Complex → Bool
  | 0, _ => false
  | fuel + 1, .mk parts => parts.any fun (_, simples) => simples.any fun s => match s with
    | .has _ => true
    | .is l | .not l | .nth _ _ _ (some l) => l.any (mentionsHas fuel)
    | _ => false

/-- The rules with their `:has()` compounds resolved against the document (`resolveHasIn`);
rules with no `:has()` are as they were. -/
def resolveHas (dom : Dom) (rules : List Rule) : List Rule :=
  if !(rules.any fun r => r.selectors.any fun sel => (sel.complex.map (mentionsHas 16)).getD false) then rules
  else rules.map fun r =>
    { r with selectors := r.selectors.map fun sel => match sel.complex with
      | some c => if !mentionsHas 16 c then sel else { sel with complex := some (resolveHasIn dom 16 c) }
      | none => sel }

#guard (match DOM.Selectors.parse ":is(main:has(span)) .s" with
  | some [c] =>
    let d := DOM.parseHtmlDocument "<main><div><span></span></div><p class=s></p></main><p class=s></p>"
    let c' := resolveHasIn d 16 c
    ((List.range d.size).filter fun k => DOM.Selectors.matchComplex d none DOM.Selectors.matchFuel k c') ==
      ((List.range d.size).filter fun k => DOM.Selectors.matchComplex d none DOM.Selectors.matchFuel k c)
  | _ => false)
#guard (match DOM.Selectors.parse "main:has(span) .s" with
  | some [c] =>
    let d := DOM.parseHtmlDocument "<main><div><span></span></div><p class=s></p></main><p class=s></p>"
    let c' := resolveHasIn d 16 c
    ((List.range d.size).filter fun k => DOM.Selectors.matchComplex d none DOM.Selectors.matchFuel k c') ==
      ((List.range d.size).filter fun k => DOM.Selectors.matchComplex d none DOM.Selectors.matchFuel k c)
  | _ => false)

/-- A rule list with no `:has()` is left as it is. -/
theorem resolveHas_plain (dom : Dom) (rules : List Rule)
    (h : (rules.any fun r => r.selectors.any fun sel => (sel.complex.map (mentionsHas 16)).getD false) = false) :
    resolveHas dom rules = rules := by
  simp [resolveHas, h]

/-- Where each element is among its element siblings, for the whole document in one pass
over every child list: its place from the start and from the end, and among the siblings of
its type from the start and from the end (0 for a node that is no element or has no
parent). -/
structure SibPlaces where
  first : Array Nat
  last : Array Nat
  typeFirst : Array Nat
  typeLast : Array Nat

def SibPlaces.of (dom : Dom) : SibPlaces := Id.run do
  let n := dom.size
  let mut first := Array.replicate n 0
  let mut last := Array.replicate n 0
  let mut typeFirst := Array.replicate n 0
  let mut typeLast := Array.replicate n 0
  for p in [0:n] do
    let kids := ((dom.get p).kids.filter fun c => (dom.get c).type == .element)
    let m := kids.size
    let mut seen : Std.HashMap (String × Option String) Nat := {}
    for h : i in [0:m] do
      let c := kids[i]
      first := first.set! c (i + 1)
      last := last.set! c (m - i)
      let key := ((dom.get c).lname, (dom.get c).ns)
      let t := (seen.getD key 0) + 1
      seen := seen.insert key t
      typeFirst := typeFirst.set! c t
    -- the places among the siblings of each type from the end: the counts less the place
    for h : i in [0:m] do
      let c := kids[i]
      let key := ((dom.get c).lname, (dom.get c).ns)
      typeLast := typeLast.set! c ((seen.getD key 0) + 1 - typeFirst[c]!)
  return { first, last, typeFirst, typeLast }

/-- The elements, ascending, whose places satisfy `ok` (one pass over the nodes). -/
def SibPlaces.where_ (sp : SibPlaces) (ok : Nat → Bool) : Array Nat :=
  ((List.range sp.first.size).filter fun k => sp.first[k]! != 0 && ok k).toArray

/-- A structural pseudo-class (`:first-child` ... `:only-of-type`, `:nth-child(An+B)` and its
kin without `of`) as the elements where it holds, worked out from the sibling places;
`none` for any other simple selector. -/
def structuralAnchors (sp : SibPlaces) : DOM.Selectors.Simple → Option (Array Nat)
  | .pseudo "first-child" => some (sp.where_ fun k => sp.first[k]! == 1)
  | .pseudo "last-child" => some (sp.where_ fun k => sp.last[k]! == 1)
  | .pseudo "only-child" => some (sp.where_ fun k => sp.first[k]! == 1 && sp.last[k]! == 1)
  | .pseudo "first-of-type" => some (sp.where_ fun k => sp.typeFirst[k]! == 1)
  | .pseudo "last-of-type" => some (sp.where_ fun k => sp.typeLast[k]! == 1)
  | .pseudo "only-of-type" => some (sp.where_ fun k => sp.typeFirst[k]! == 1 && sp.typeLast[k]! == 1)
  | .nth kind a b none =>
    let pos := fun (k : Nat) => match kind with
      | .child => sp.first[k]! | .lastChild => sp.last[k]!
      | .ofType => sp.typeFirst[k]! | .lastOfType => sp.typeLast[k]!
    some (sp.where_ fun k => DOM.Selectors.nthOk a b (pos k))
  | _ => none

/-- A complex selector with its structural pseudo-classes, also inside `:is()`, `:not()`,
`:where()` and `of` lists, as the elements where they hold (`Simple.anchors`): matching
then looks an element up instead of reading its parent's child list each time. -/
def resolveStructuralIn (sp : Thunk SibPlaces) : Nat → DOM.Selectors.Complex → DOM.Selectors.Complex
  | 0, c => c
  | fuel + 1, .mk parts => .mk (parts.map fun (comb, simples) =>
      (comb, simples.map fun (s : DOM.Selectors.Simple) => match s with
        | .is l => .is (l.map (resolveStructuralIn sp fuel))
        | .not l => .not (l.map (resolveStructuralIn sp fuel))
        | .nth k a b (some l) => .nth k a b (some (l.map (resolveStructuralIn sp fuel)))
        | s => match structuralAnchors sp.get s with
          | some ids => .anchors ids
          | none => s))

/-- Whether a selector has a structural pseudo-class (the nesting read to `fuel` levels). -/
def mentionsStructural : Nat → DOM.Selectors.Complex → Bool
  | 0, _ => false
  | fuel + 1, .mk parts => parts.any fun (_, simples) => simples.any fun s => match s with
    | .pseudo n => ["first-child", "last-child", "only-child", "first-of-type", "last-of-type", "only-of-type"].contains n
    | .nth _ _ _ none => true
    | .is l | .not l | .nth _ _ _ (some l) => l.any (mentionsStructural fuel)
    | _ => false

/-- The rules with their structural pseudo-classes worked out for the document (one pass
over its child lists, made only when a rule has one); other rules are as they were. -/
def resolveStructural (dom : Dom) (rules : List Rule) : List Rule :=
  if !(rules.any fun r => r.selectors.any fun sel => (sel.complex.map (mentionsStructural 16)).getD false) then rules
  else
    let sp : Thunk SibPlaces := Thunk.mk fun _ => SibPlaces.of dom
    rules.map fun r =>
      { r with selectors := r.selectors.map fun sel => match sel.complex with
        | some c => if !mentionsStructural 16 c then sel else { sel with complex := some (resolveStructuralIn sp 16 c) }
        | none => sel }

/-- The rules as a document with no shadow tree matches them: a `:has()` nothing satisfies
dropped (`pruneHas`), each `:has()` compound and each structural pseudo-class worked out
once for the document (`resolveHas`, `resolveStructural`). -/
def forDocument (dom : Dom) (rules : List Rule) : List Rule :=
  resolveStructural dom (resolveHas dom (pruneHas dom rules))

#guard ["li:first-child", "li:last-child", "li:only-child", "p:first-of-type", "p:last-of-type", "span:only-of-type",
    "li:nth-child(2n+1)", "li:nth-last-child(2)", "p:nth-of-type(2)", "p:nth-last-of-type(1)", ":not(:first-child) > span",
    "ul > :is(li:last-child, p:first-of-type)"].all fun t =>
  match DOM.Selectors.parse t with
  | some [c] =>
    let d := DOM.parseHtmlDocument "<ul> <li>a</li> x <li>b</li><p>c</p> <li>d</li><p>e<span>s</span></p></ul><div><span>t</span><b>u</b></div>"
    let c' := resolveStructuralIn (Thunk.mk fun _ => SibPlaces.of d) 16 c
    ((List.range d.size).filter fun k => DOM.Selectors.matchComplex d none DOM.Selectors.matchFuel k c') ==
      ((List.range d.size).filter fun k => DOM.Selectors.matchComplex d none DOM.Selectors.matchFuel k c)
  | _ => false

/-- A rule list with no structural pseudo-class is left as it is. -/
theorem resolveStructural_plain (dom : Dom) (rules : List Rule)
    (h : (rules.any fun r => r.selectors.any fun sel => (sel.complex.map (mentionsStructural 16)).getD false) = false) :
    resolveStructural dom rules = rules := by
  simp [resolveStructural, h]

/-- `forDocument` for the tree the rules are matched on: the page's, or with shadow trees the
tree of the scope (`TreeScope.tree`, where complex selectors are matched with no scope
element, as `resolveHas` and `resolveStructural` match them); `:has()` that nothing in the
page satisfies is dropped against the page as before. -/
def forTree (treeScope : Option TreeScope) (dom : Dom) (rules : List Rule) : List Rule :=
  match treeScope with
  | none => forDocument dom rules
  | some ts => resolveStructural ts.tree (resolveHas ts.tree (pruneHas dom rules))

/-- `computeAll` for a page with no shadow tree; `computeAllIn` for one with shadow trees. -/
def computeFor (treeScope : Option TreeScope) (dom : Dom) (rules : List Rule) (textScale : Float := 1)
    (state : ElementState := {}) : Except String (Array Computed) :=
  match treeScope with
  | none => computeAll dom (forDocument dom rules) textScale state
  | some ts => computeAllIn ts dom (forTree treeScope dom rules) textScale state

/-- The buckets give the styles of the plain loop wherever they give its matches. -/
theorem computeAll_eq_linear (dom : Dom) (rules : List Rule) (textScale : Float) (state : ElementState)
    (h : ∀ id, (RuleIndex.build rules).matched ((ElemKeys.of dom).get dom) dom id state = matchedRules dom id rules state) :
    computeAll dom rules textScale state = computeAllLinear dom rules textScale state := by
  unfold computeAll computeAllLinear
  simp only []
  rw [show (fun id => (RuleIndex.build rules).matched ((ElemKeys.of dom).get dom) dom id state) =
    (fun id => matchedRules dom id rules state) from funext h]

/-- Scoped buckets give the styles of the plain loop wherever they give its matches. -/
theorem computeAllIn_eq_linear (ts : TreeScope) (dom : Dom) (rules : List Rule) (textScale : Float) (state : ElementState)
    (h : ∀ id, (ScopedIndex.build rules).matched ((ElemKeys.of ts.tree).get ts.tree) ts id state = matchedRulesIn ts id rules state) :
    computeAllIn ts dom rules textScale state = computeAllInLinear ts dom rules textScale state := by
  unfold computeAllIn computeAllInLinear
  simp only []
  rw [show (fun id => (ScopedIndex.build rules).matched ((ElemKeys.of ts.tree).get ts.tree) ts id state) =
    (fun id => matchedRulesIn ts id rules state) from funext h]

/-- With no shadow tree, nothing about the cascade differs (but for the selectors whose
`:has()` nothing satisfies, `pruneHas`, and the `:has()` compounds worked out once,
`resolveHas`). -/
theorem computeFor_none (dom : Dom) (rules : List Rule) (textScale : Float) (state : ElementState) :
    computeFor none dom rules textScale state = computeAll dom (forDocument dom rules) textScale state := rfl

/-- A page whose rules have no `:has()` is matched against its rules as they are. -/
theorem pruneHas_plain (dom : Dom) (rules : List Rule)
    (h : (rules.any fun r => r.selectors.any fun sel => (sel.complex.map (fun c => !(hasLists c).isEmpty)).getD false) = false) :
    pruneHas dom rules = rules := by
  simp [pruneHas, h]

end L4Factoidal.Rendering.CSS

namespace L4Factoidal.Rendering.CSS
/-- `CSS.supports(property, value)` (CSS Conditional 3 §8.1): the declaration parses under
the grammar of the property table (`CssValues.supports`, the function that the style
declaration block and computed values use). Until 2026-11-14 this answered for the layout
profile alone (`apply`); it now answers for the parser, as the standard says, so a
property that parses and is not yet laid out is supported here. -/
def supportsDeclaration (property value : String) : Bool :=
  CssValues.supports (property.trimAscii.toString) value

/-! ### Tests: a dialog that is not open and a popover that is not showing are not rendered -/

private def hiddenDoc : DOM.Dom :=
  DOM.parseHtmlDocument "<dialog>x</dialog><dialog open>y</dialog><div popover>z</div><div>w</div>"

/-- The initial `display` of the nodes named `lname`, in tree order: `true` for `none`. -/
private def displayNone (d : DOM.Dom) (lname : String) : List (Option Bool) :=
  (d.nodes.toList.zipIdx.filter fun (n, _) => n.lname == lname).map fun (_, i) =>
    (computedFrom d i [] {}).toOption.map (·.display == .none)

#guard displayNone hiddenDoc "dialog" == [some true, some false]
#guard displayNone hiddenDoc "div" == [some true, some false]
-- a showing popover (`Node.states` bit 1) is rendered
#guard displayNone ({ nodes := hiddenDoc.nodes.map fun n => if n.lname == "div" then { n with states := 1 } else n } : DOM.Dom) "div" ==
  [some false, some false]

/-- The computed style `s` with one more declaration applied, as the cascade applies it
(`apply`); none when the profile does not read the declaration. For the computed value
of a keyframe's specified value in an element's context (`Rendering.Animation`). -/
def applyDeclaration (s : Computed) (property value : String) : Option Computed :=
  match declarations (property ++ ":" ++ value) with
  | .ok ds => if ds.isEmpty then none else ds.foldlM (fun acc d => (apply acc d).toOption) s
  | .error _ => none

#guard (applyDeclaration {} "opacity" "-0.5").map (·.opacityZero) == some true
#guard (applyDeclaration {} "opacity" "0%").map (·.opacityZero) == some true
#guard (applyDeclaration {opacityZero := true} "opacity" "100%").map (·.opacityZero) == some false
#guard (finishEffects {transparent := true} {opacityZero := false}).visible
#guard !(finishEffects {transparent := true} {opacityZero := false}).paintVisible

-- `background-image: url(...)` (issue 704): the first layer's URL, case kept, quoted or not.
#guard firstUrl? "url(a.png)" == some "a.png"
#guard firstUrl? "URL( 'Images/B.PNG' ) no-repeat" == some "Images/B.PNG"
#guard firstUrl? "url(\"x y.png\"), linear-gradient(red, blue)" == some "x y.png"
#guard firstUrl? "linear-gradient(red, blue)" == none
#guard firstUrl? "url(a.png" == none
#guard (applyDeclaration ({} : Computed) "background-image" "url(/i/a.png)").map (·.backgroundImage) == some (some "/i/a.png")
#guard (applyDeclaration ({} : Computed) "background-image" "none").map (·.backgroundImage) == some none
#guard match applyDeclaration ({} : Computed) "background-size" "50% auto" with
  | some style =>
    match style.backgroundSize with
    | BackgroundSize.dimensions (Length.percent value) Length.auto => value == 0.5
    | _ => false
  | none => false
#guard (applyDeclaration ({} : Computed) "background-repeat" "repeat-y").map (·.backgroundRepeat) == some (false,true)
#guard ((applyDeclaration ({} : Computed) "background-position" "right 10px bottom 5px").bind
  (fun s => s.backgroundPositionX.resolve 80)) == some 70
#guard ((applyDeclaration ({} : Computed) "background-position" "right 10px bottom 5px").bind
  (fun s => s.backgroundPositionY.resolve 30)) == some 25
#guard ((applyDeclaration ({} : Computed) "background-position-x" "center, left").bind
  (fun s => s.backgroundPositionX.resolve (-20))) == some (-10)
#guard ((applyDeclaration ({} : Computed) "background-position" "min(0%, 100%) max(0%, 100%)").map
  (fun s => (s.backgroundPositionX.resolve (-50),s.backgroundPositionY.resolve (-50)))) == some (some (-50),some 0)
#guard ((applyDeclaration ({} : Computed) "background-position-y" "max(5px, 50%)").bind
  (fun s => s.backgroundPositionY.resolve 40)) == some 20
#guard ((applyDeclaration ({} : Computed) "background-position-x" "calc(25% + 10vw)").bind
  (fun s => (s.backgroundPositionX.atViewport 200 100).resolve 40)) == some 30
#guard (applyDeclaration ({} : Computed) "background-image" "linear-gradient(red, blue), url(a.png)").map (·.backgroundImage) == some none

-- Border widths in every length unit and keyword (`borderWidthPx`; WPT css/CSS2/borders).
private def borderLeft (property value : String) : Option Float :=
  (applyDeclaration ({} : Computed) property value).map (·.borderWidth.left)
#guard borderLeft "border-left-width" "1in" == some 96
#guard borderLeft "border-left-width" "2.54cm" == some 96
#guard borderLeft "border-left-width" "25.4mm" == some 96
#guard borderLeft "border-left-width" "72pt" == some 96
#guard borderLeft "border-left-width" "+6pc" == some 96
#guard borderLeft "border-left-width" "1em" == some 16
#guard borderLeft "border-left-width" "-0pt" == some 0
#guard borderLeft "border-left-width" "thin" == some 1
#guard borderLeft "border-left-width" "thick" == some 5
#guard borderLeft "border-left-width" "7px" == some 7
#guard borderLeft "border-left-width" "-1pt" == none
#guard borderLeft "border" "1in solid red" == some 96
#guard borderLeft "border-width" "1pt 2pt 3pt 6pt" == some 8

-- `border-image` (CSS Backgrounds 3 §6; issue 874): the shorthand, its parts and the longhands.
private def showAmount : BorderImageAmount → String
  | .number n => s!"n{(n*1000).round.toUInt64}" | .length v => s!"px{(v*1000).round.toUInt64}" | .percent p => s!"%{(p*1000).round.toUInt64}" | .auto => "auto"
private def showSides (x : Sides BorderImageAmount) : List String := x.toList.map showAmount
private def borderImageOf (property value : String) : Option BorderImage :=
  (applyDeclaration ({} : Computed) property value).map (·.borderImage)
-- initial values: no source, slice 100%, width 1, outset 0, stretch
#guard (({} : Computed).borderImage.source.isNone && !({} : Computed).borderImage.fill)
#guard showSides ({} : BorderImage).slice == ["%1000","%1000","%1000","%1000"]
#guard showSides ({} : BorderImage).width == ["n1000","n1000","n1000","n1000"]
#guard showSides ({} : BorderImage).outset == ["n0","n0","n0","n0"]
-- jvns.ca: `border-image: url("stripes.png") 0 35 0 0 repeat`
#guard (borderImageOf "border-image" "url(\"stripes.png\") 0 35 0 0 repeat").map
  (fun b => (b.source, showSides b.slice, b.repeatX == .tile, b.repeatY == .tile, b.fill)) ==
  some (some "stripes.png", ["n0","n35000","n0","n0"], true, true, false)
-- slice / width / outset, `fill`, two repeat keywords, in any order of the parts
#guard (borderImageOf "border-image" "url(a.png) 30% fill / 10px 2 auto / 1 5px round space").map
  (fun b => (showSides b.slice, b.fill, showSides b.width, showSides b.outset, b.repeatX == .round, b.repeatY == .space)) ==
  some (["%300","%300","%300","%300"], true, ["px10000","n2000","auto","n2000"], ["n1000","px5000","n1000","px5000"], true, true)
#guard (borderImageOf "border-image" "round url(a.png) 7/3").map
  (fun b => (b.source, showSides b.slice, showSides b.width, b.repeatX == .round)) ==
  some (some "a.png", ["n7000","n7000","n7000","n7000"], ["n3000","n3000","n3000","n3000"], true)
#guard (borderImageOf "border-image" "none").map (·.source) == some none
-- the longhands
#guard (borderImageOf "border-image-source" "url(x.png)").map (·.source) == some (some "x.png")
#guard (borderImageOf "border-image-slice" "fill 2 4").map (fun b => (showSides b.slice, b.fill)) ==
  some (["n2000","n4000","n2000","n4000"], true)
#guard (borderImageOf "border-image-width" "auto 1 5px").map (fun b => showSides b.width) ==
  some ["auto","n1000","px5000","n1000"]
#guard (borderImageOf "border-image-outset" "1 2px").map (fun b => showSides b.outset) == some ["n1000","px2000","n1000","px2000"]
#guard (borderImageOf "border-image-repeat" "stretch repeat").map (fun b => (b.repeatX == .stretch, b.repeatY == .tile)) ==
  some (true, true)
-- refused values: a negative slice, a gradient (not drawn), an unknown keyword, five values
#guard (borderImageOf "border-image-slice" "-1").isNone
#guard (borderImageOf "border-image-source" "linear-gradient(red, blue)").isNone
#guard (borderImageOf "border-image-repeat" "wobble").isNone
#guard (borderImageOf "border-image-slice" "1 2 3 4 5").isNone
#guard (borderImageOf "border-image-width" "10%").isSome && (borderImageOf "border-image-outset" "10%").isNone
-- the `border` shorthand resets the border image (CSS Backgrounds 3 §4.4)
#guard ((applyDeclaration ({} : Computed) "border-image-source" "url(x.png)").bind fun s =>
  applyDeclaration s "border" "1px solid red").map (·.borderImage.source) == some none
-- it is not inherited from a parent, and `inherit` copies it
#guard ((copyProperty "border-image-source" ((applyDeclaration ({} : Computed) "border-image-source" "url(x.png)").getD {}) {}).map
  (·.borderImage.source)) == some (some "x.png")

end L4Factoidal.Rendering.CSS
