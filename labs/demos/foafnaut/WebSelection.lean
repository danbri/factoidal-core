import L4Factoidal.Rendering.Scene
import L4Factoidal.Text.CaseMap
-- The `csimp` theorems of `Prim.FloatOfNat` make this module's `Float.ofNat`, `Float.ofInt` and
-- `n.toFloat` calls the fast twins (no decimal parse of 2^53 at each call, Lean 4.33.1): keep
-- this import.
import L4Factoidal.Prim.FloatOfNat

/-! Text selection, zoom steps and window commands of the browser. The host
sends pointer positions and command numbers. It holds no selection logic. -/
namespace WebSelection
open L4Factoidal.Rendering

/-- One selectable glyph, in reading order. -/
structure Cell where
  run : Nat
  source : Nat
  x : Float
  y : Float
  width : Float
  height : Float
  text : String
  /-- The glyph is in a right-to-left run: its logical end is its left edge. -/
  rtl : Bool := false
  deriving Repr, Inhabited

/-- What a press selects, by its click count (issue 1031): one press selects from caret to
caret, a double click whole words, a triple click whole lines, as in Chrome, Firefox and
Safari. -/
inductive Granularity where
  | character
  | word
  | line
  deriving Repr, BEq, DecidableEq

/-- The granularity of a press with `clicks` clicks (the window's click count; 0 for a host
that sends none). Four clicks and more stay lines. -/
def granularity (clicks : Nat) : Granularity :=
  if clicks ≥ 3 then .line else if clicks == 2 then .word else .character

theorem granularity_single : granularity 1 = .character := by decide
theorem granularity_double : granularity 2 = .word := by decide
theorem granularity_many (n : Nat) (h : 3 ≤ n) : granularity n = .line := by
  simp [granularity, h]

inductive Selection where
  | all
  | span (anchorX anchorY focusX focusY : Float)
  /-- A span grown to whole words or whole lines at both ends (a double or triple click, and
  the drag after it). -/
  | spanBy (unit : Granularity) (anchorX anchorY focusX focusY : Float)
  deriving Repr

/-- The selection of a press and drag with `clicks` clicks, between two points. -/
def Selection.ofClicks (clicks : Nat) (ax ay fx fy : Float) : Selection :=
  match granularity clicks with
  | .character => .span ax ay fx fy
  | unit => .spanBy unit ax ay fx fy

/-- The two endpoints may have been sampled at different scroll positions. -/
def shiftBetween (s : Selection) (anchorTop focusTop : Float) : Selection :=
  match s with
  | .all => .all
  | .span ax ay fx fy => .span ax (ay-anchorTop) fx (fy-focusTop)
  | .spanBy u ax ay fx fy => .spanBy u ax (ay-anchorTop) fx (fy-focusTop)

/-- Move a selection up, from window coordinates into page coordinates. -/
def shift (s : Selection) (top : Float) : Selection := shiftBetween s top top

theorem shiftBetween_span (ax ay fx fy anchorTop focusTop : Float) :
    shiftBetween (.span ax ay fx fy) anchorTop focusTop =
      .span ax (ay-anchorTop) fx (fy-focusTop) := rfl

#print axioms shiftBetween_span

/-- Layout emits runs in document (logical) order, one for each word or each piece
of a word at one bidi level. The clusters of a run count characters from the start
of its text node, so the lowest cluster is the base of the run text. A right-to-left
run has its glyphs in drawing order, so its clusters fall along it: its cells are
taken from the end, so that cells are in logical order
(https://github.com/danbri/factoidal/issues/1275). -/
def cells (runs : Array GlyphRun) : Array Cell := Id.run do
  let mut out := #[]
  for (run,index) in runs.zipIdx do
    let chars := run.text.toList.toArray
    let base := run.glyphs.foldl (fun low g => min low g.clusterStart)
      ((run.glyphs[0]?).map (·.clusterStart) |>.getD 0)
    let rtl := match run.glyphs[0]?, run.glyphs.back? with
      | some a, some b => a.clusterStart > b.clusterStart
      | _, _ => false
    -- The first glyph of a cluster holds its text and the others none: a base and its marks
    -- are copied once, and a cluster's text is read once (it was read for each of its glyphs).
    let mut last : Option Nat := none
    for g in (if rtl then run.glyphs.reverse else run.glyphs) do
      let text := if last == some g.clusterStart then "" else
        String.ofList (chars.extract (g.clusterStart-base) (g.clusterEnd-base)).toList
      last := some g.clusterStart
      out := out.push {run:=index,source:=run.source,x:=g.x,y:=g.y,width:=g.advance,height:=run.fontSize,text,rtl}
  return out

-- A base and its mark are one cluster: the text is copied once.
#guard (cells #[⟨0,"f",16,"n\u0308a",#[⟨1,0,0,8,0,2⟩,⟨2,4,0,0,0,2⟩,⟨3,8,0,8,2,3⟩]⟩]).toList.map (·.text) == ["n\u0308","","a"]

/-- A glyph is before a point when its line is above the point, or when the
point is on its line and past the middle of the glyph in the glyph's direction:
to its right, or to its left for a right-to-left glyph. -/
private def Cell.before (c : Cell) (x y : Float) : Bool :=
  c.y+c.height <= y || (c.y <= y && (if c.rtl then x <= c.x+c.width/2 else c.x+c.width/2 <= x))

/-- The caret position of a point: one past the last glyph before the point. -/
def caret (items : Array Cell) (x y : Float) : Nat :=
  items.zipIdx.foldl (fun at_ (c,i) => if c.before x y then i+1 else at_) 0

/-- White space for find: space, tab, line breaks and no-break space. -/
def findSpace (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r' || c.toNat == 0xA0

private def sameLine (a b : Cell) : Bool :=
  a.y < b.y+b.height && b.y < a.y+a.height

/-! ### Words and lines (double and triple click; issue 1031)

Two glyphs next to each other are in one word when they are on one line and `text` puts no
space between them: one run, or two runs with no gap (`a<b>b</b>`). A glyph is a word glyph
unless its text starts with white space or ASCII punctuation, or is in the General Punctuation
or CJK Symbols and Punctuation blocks. The second glyph of a cluster (no text) is a word glyph,
so a mark stays with its base. -/

/-- The glyphs `a` and `b`, in this order, join with no space between them. -/
private def joined (a b : Cell) : Bool :=
  sameLine a b && (a.run == b.run || !(b.x > a.x+a.width+0.5 || a.x > b.x+b.width+0.5))

def wordChar (c : Char) : Bool :=
  let n := c.toNat
  !(findSpace c || c.isWhitespace) &&
    !(n < 0x80 && !c.isAlphanum && c != '_') && !(0x2000 ≤ n && n ≤ 0x206F) && !(0x3000 ≤ n && n ≤ 0x303F)

private def wordCell (c : Cell) : Bool :=
  match c.text.toList.head? with
  | some ch => wordChar ch
  | none => true

/-- The glyph under a point: the first whose box holds it, else the glyph just before the
caret of the point, else the first. None on a page with no glyph. -/
def glyphAt (items : Array Cell) (x y : Float) : Option Nat :=
  if items.isEmpty then none else
  match items.findIdx? (fun c => c.x ≤ x && x < c.x+c.width && c.y ≤ y && y < c.y+c.height) with
  | some i => some i
  | none => some (min (caret items x y - 1) (items.size-1))

/-- The word of glyph `g`: the glyphs `low .. high` (high not included). A glyph that is not
a word glyph is a word of its own. -/
def wordRange (items : Array Cell) (g : Nat) : Nat × Nat := Id.run do
  let some here := items[g]? | return (g,g)
  if !wordCell here then return (g,g+1)
  let mut low := g
  for _ in [0:g] do
    match items[low-1]?, items[low]? with
    | some a, some b => if wordCell a && joined a b then low := low-1 else break
    | _, _ => break
  let mut high := g+1
  for _ in [g+1:items.size] do
    match items[high-1]?, items[high]? with
    | some a, some b => if wordCell b && joined a b then high := high+1 else break
    | _, _ => break
  return (low,high)

/-- The line of glyph `g`: the glyphs next to it on its line, `low .. high`. -/
def lineRange (items : Array Cell) (g : Nat) : Nat × Nat := Id.run do
  let some here := items[g]? | return (g,g)
  let mut low := g
  for _ in [0:g] do
    match items[low-1]? with
    | some a => if sameLine a here then low := low-1 else break
    | none => break
  let mut high := g+1
  for _ in [g+1:items.size] do
    match items[high]? with
    | some b => if sameLine here b then high := high+1 else break
    | none => break
  return (low,high)

/-- The word or the line under a point. -/
def unitAt (items : Array Cell) (unit : Granularity) (x y : Float) : Option (Nat × Nat) :=
  (glyphAt items x y).map fun g =>
    match unit with
    | .line => lineRange items g
    | .word => wordRange items g
    | .character => (g,g+1)

/-- The glyph range of a selection, `low` included and `high` not included. -/
def range (items : Array Cell) : Selection → Nat × Nat
  | .all => (0,items.size)
  | .span ax ay fx fy =>
    let a := caret items ax ay
    let f := caret items fx fy
    (min a f,max a f)
  | .spanBy unit ax ay fx fy =>
    match unitAt items unit ax ay, unitAt items unit fx fy with
    | some (a0,a1), some (f0,f1) => (min a0 f0,max a1 f1)
    | _, _ => (0,0)

/-- Selected text. A soft line wrap becomes a space and a new block becomes a
new line. Words of the same line keep the gap that layout gave them. -/
def text (items : Array Cell) (selection : Selection) : String := Id.run do
  let (low,high) := range items selection
  let mut out := ""
  let mut previous : Option Cell := none
  for c in (items.extract low high) do
    if let some p := previous then
      if !sameLine p c then out := out ++ (if p.source == c.source then " " else "\n")
      else if p.run != c.run && (c.x > p.x+p.width+0.5 || p.x > c.x+c.width+0.5) then out := out ++ " "
    out := out ++ c.text
    previous := some c
  return out

/-- One rectangle for each line of the glyphs `low .. high`: x, y, width, height. -/
def rangeRects (items : Array Cell) (low high : Nat) : Array (Float × Float × Float × Float) := Id.run do
  let mut out : Array (Float × Float × Float × Float) := #[]
  let mut line : Option Cell := none
  for c in (items.extract low high) do
    match line, out.back? with
    | some first, some (x,y,w,h) =>
      if sameLine first c then
        let top := min y c.y
        let bottom := max (y+h) (c.y+c.height)
        -- Right-to-left glyphs extend the rectangle to the left.
        let left := min x c.x
        let right := max (x+w) (c.x+c.width)
        out := out.pop.push (left,top,right-left,bottom-top)
      else
        out := out.push (c.x,c.y,c.width,c.height)
        line := some c
    | _,_ =>
      out := out.push (c.x,c.y,c.width,c.height)
      line := some c
  return out

/-- One rectangle for each selected line: x, y, width, height. -/
def lineRects (items : Array Cell) (selection : Selection) : Array (Float × Float × Float × Float) :=
  let (low,high) := range items selection
  rangeRects items low high

/-- The active selection colours of the common desktop browsers (the CSS `::selection`
default, CSS Pseudo-Elements 4 §3.1): white text on blue. The address bar uses both. -/
def selectionBackground : Color := ⟨0,99/255,225/255⟩
def selectionText : Color := ⟨1,1,1⟩

/-- Translucent marks of the selection colour over the text, drawn after the page. The
glyphs keep their colour: https://github.com/danbri/factoidal/issues/1281 -/
def highlight (items : Array Cell) (selection : Selection) : List Node :=
  (lineRects items selection).toList.map fun (x,y,w,h) =>
    .paint ⟨none,{geometry := .rect x y w h,style := {fill := .solid selectionBackground,fillOpacity := 0.35}}⟩

/-! ### Find in page (Command-F)

The find text of a page is the text of its laid-out glyphs in reading order, with a space
where `text` puts a space or a new line: between lines, between blocks, and between runs of
one line with a gap between them. Runs with no gap (`a<b>b</b>`) join, so a query matches
across inline elements. Every character is case folded (Unicode simple case folding,
CaseFolding.txt statuses C and S, one character for one), and white space is one space. -/

/-- A character as find compares it. -/
def foldChar (c : Char) : Char := Char.ofNat (L4Factoidal.Text.CaseMap.caseFoldCp c.toNat)


/-- One space, unless the text is empty or already ends with one. -/
private def pushSpace (out : Array (Char × Nat)) (cell : Nat) : Array (Char × Nat) :=
  if out.isEmpty || (out.back?.map (·.1)) == some ' ' then out else out.push (' ',cell)

/-- The find text: each character folded, with the index of the glyph cell it came from. -/
def findText (items : Array Cell) : Array (Char × Nat) := Id.run do
  let mut out : Array (Char × Nat) := #[]
  let mut previous : Option Cell := none
  for (c,i) in items.zipIdx do
    if let some p := previous then
      if !sameLine p c || (p.run != c.run && (c.x > p.x+p.width+0.5 || p.x > c.x+c.width+0.5)) then
        out := pushSpace out i
    for ch in c.text.toList do
      out := if findSpace ch then pushSpace out i else out.push (foldChar ch,i)
    previous := some c
  return out

/-- A query as find compares it: folded, white space as one space, none at either end. -/
def findQuery (query : String) : Array Char := Id.run do
  let mut out : Array Char := #[]
  for ch in query.toList do
    if findSpace ch then
      if !out.isEmpty && out.back? != some ' ' then out := out.push ' '
    else out := out.push (foldChar ch)
  return if out.back? == some ' ' then out.pop else out

/-- Most matches that find reports on one page. -/
def maxMatches : Nat := 1000

/-- The matches of `query` on the page, left to right and not overlapping, at most
`maxMatches`: each is the glyph range `(low, high)`, `high` not included. An empty query
matches nothing. -/
def findMatches (items : Array Cell) (query : String) : Array (Nat × Nat) := Id.run do
  let q := findQuery query
  if q.isEmpty then return #[]
  let t := findText items
  let mut out : Array (Nat × Nat) := #[]
  let mut free := 0
  for i in [0:t.size] do
    if out.size >= maxMatches then break
    if i < free || i+q.size > t.size then continue
    let mut same := true
    for k in [0:q.size] do
      if (t[i+k]?.map (·.1)) != q[k]? then
        same := false
        break
    if same then
      out := out.push ((t[i]?.map (·.2)).getD 0,((t[i+q.size-1]?.map (·.2)).getD 0)+1)
      free := i+q.size
  return out

/-- The colours of find (as Safari and Chrome): yellow for every match, orange for the current one. -/
def findColor : Color := ⟨1,1,0⟩
def findCurrentColor : Color := ⟨1,150/255,50/255⟩

/-- Marks of the matches over the text, drawn after the page: the current match (`current`,
from 0) in its own colour. The glyphs keep their colour, as with the selection. -/
def findHighlight (items : Array Cell) (found : Array (Nat × Nat)) (current : Nat) : List Node :=
  found.toList.zipIdx.flatMap fun ((low,high),k) =>
    (rangeRects items low high).toList.map fun (x,y,w,h) =>
      .paint ⟨none,{geometry := .rect x y w h,style := {fill := .solid (if k == current then findCurrentColor else findColor),fillOpacity := 0.45}}⟩

/-- Test cells: one run for each word, on one line, each word `gap` after the one before. -/
private def cellsOf (words : List (Float × String)) : Array Cell :=
  (words.zipIdx.foldl (fun (out : Array Cell × Float) ((gap,word),run) =>
    word.toList.foldl (fun (a : Array Cell × Float) ch =>
      (a.1.push {run,source := 0,x := a.2,y := 0,width := 8,height := 16,text := ch.toString},a.2+8)) (out.1,out.2+gap)) (#[],0)).1

-- Case folding, a match across two runs with no gap (an inline element), and a word gap as a space.
#guard findMatches (cellsOf [(0,"Hel"),(0,"lo"),(8,"World")]) "LLOWO" == #[]
#guard findMatches (cellsOf [(0,"Hel"),(0,"lo"),(8,"World")]) "hello world" == #[(0,10)]
#guard findMatches (cellsOf [(0,"Hel"),(0,"lo"),(8,"World")]) "elLo" == #[(1,5)]
#guard findMatches (cellsOf [(0,"abc"),(8,"ABC")]) "ABC" == #[(0,3),(3,6)]
#guard findMatches (cellsOf [(0,"aaaa")]) "aa" == #[(0,2),(2,4)]
#guard findMatches (cellsOf [(0,"one"),(8,"two")]) "" == #[]
#guard findMatches (cellsOf [(0,"a"),(12,"b")]) " A   b " == #[(0,2)]
#guard foldChar 'Σ' == 'σ' && foldChar 'É' == 'é'

-- Double click: the word under the point, across runs with no gap, and not past a gap or a
-- punctuation mark. Triple click: the whole line. A drag after either grows by whole units.
private def wordCells : Array Cell := cellsOf [(0,"Hel"),(0,"lo,"),(8,"big"),(8,"world")]
#guard range wordCells (.spanBy .word 12 4 12 4) == (0,5)
#guard text wordCells (.spanBy .word 12 4 12 4) == "Hello"
#guard text wordCells (.spanBy .word 76 4 76 4) == "big"
#guard text wordCells (.spanBy .word 44 4 44 4) == ","
#guard text wordCells (.spanBy .word 12 4 76 4) == "Hello, big"
#guard text wordCells (shiftBetween (.spanBy .word 12 104 76 44) 100 40) == "Hello, big"
#guard text wordCells (.spanBy .line 76 4 76 4) == "Hello, big world"
#guard text wordCells (Selection.ofClicks 3 76 4 76 4) == "Hello, big world"
#guard text wordCells (Selection.ofClicks 1 0 4 19 4) == "He"
#guard range #[] (.spanBy .word 0 0 0 0) == (0,0)

/-- A pointer that moves less than this many backing pixels is a click. -/
def clickSlop : Float := 4

def isClick (ax ay fx fy : Float) : Bool :=
  (ax-fx).abs < clickSlop && (ay-fy).abs < clickSlop

/-- The smallest text scale. There is no largest: layout cost depends on the
content, and the window shows only the glyphs near it. -/
def minPercent : Nat := 50

/-- A zoom step multiplies by about 1.1, rounded to a multiple of 5, and always moves. -/
def zoomIn (percent : Nat) : Nat :=
  max (percent+1) ((percent*11+25)/50*5)

def zoomOut (percent : Nat) : Nat :=
  if percent <= minPercent then percent
  else max minPercent (min (percent-1) ((percent*20+55)/110*5))

/-- Window commands by the number that the native menu sends. -/
def commandName : Nat → String
  | 1 => "zoomIn"
  | 2 => "zoomOut"
  | 3 => "zoomReset"
  | 4 => "copy"
  | 5 => "selectAll"
  | 6 => "back"
  | 7 => "forward"
  | 8 => "reload"
  | 9 => "focusAddress"
  | 10 => "newTab"
  | 11 => "closeTab"
  | 12 => "settings"
  | 13 => "viewSource"
  | 14 => "paste"
  | 15 => "cut"
  | 16 => "undo"
  | 17 => "redo"
  | 18 => "print"
  | 19 => "pageSetup"
  | 20 => "reopenTab"
  | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 => "selectTab"
  | 30 => "nextTab"
  | 31 => "previousTab"
  | 32 => "find"
  | 33 => "pageDown"
  | 34 => "pageUp"
  | 35 => "top"
  | 36 => "bottom"
  | 37 => "lineDown"
  | 38 => "lineUp"
  | 39 => "stop"
  | 40 => "console"
  | 41 => "about"
  | 42 => "findNext"
  | 43 => "findPrevious"
  | 44 => "openFile"
  | 45 => "savePage"
  | _ => "none"

/-! ### Text size as the reader sees it

The text zoom (`textScalePercent`) is device pixels of text for each CSS pixel, in percent.
A host whose screen has `unit`/100 device pixels to its CSS pixel (`zoomUnit`: 100 on a 1x
screen, 300 on a 3x phone; the native window keeps 100) shows the reader the zoom divided
by that: the text size, 100 being the size a usual browser gives. The settings page steps
and sets the text size; the host gets the zoom back. -/

/-- Text size of a new window, in percent of a usual browser's: 100. -/
def defaultPercent : Nat := 100

/-- The largest text size the settings page and a pinch reach. -/
def maxShown : Nat := 1000

/-- One step of A+ or A−: 25 points of text size, on the multiples of 25. -/
def textStep : Nat := 25

/-- The text size the reader sees for a zoom on a screen of `unit`, to the nearest 5. -/
def shownPercent (percent unit : Nat) : Nat :=
  (percent*200 + 5*max 1 unit) / (10*max 1 unit) * 5

/-- The zoom for a text size on a screen of `unit`, on multiples of 5, at least `minPercent`. -/
def unitPercent (shown unit : Nat) : Nat :=
  max minPercent ((shown*max 1 unit + 250)/500*5)

/-- A text size within the settings range. -/
def clampShown (n : Nat) : Nat := max minPercent (min maxShown n)

/-- A+: the next multiple of `textStep` above. -/
def stepUp (s : Nat) : Nat := clampShown ((s/textStep + 1)*textStep)

/-- A−: the multiple of `textStep` below. -/
def stepDown (s : Nat) : Nat := clampShown ((s + textStep - 1)/textStep*textStep - textStep)

/-- What a `foafnaut://zoom/ARGUMENT` link asks. -/
inductive ZoomAsk where
  | up
  | down
  | reset
  | to (shown : Nat)
  deriving Repr, DecidableEq

/-- `up`, `down`, `reset` or a whole number of percent; anything else is not a size. -/
def ZoomAsk.parse (argument : String) : Option ZoomAsk :=
  if argument == "up" then some .up
  else if argument == "down" then some .down
  else if argument == "reset" then some .reset
  else if !argument.isEmpty && argument.length <= 6 && argument.all Char.isDigit then argument.toNat?.map .to
  else none

/-- The text size an ask gives, from the text size `s`. -/
def zoomShown : ZoomAsk → Nat → Nat
  | .up, s => stepUp s
  | .down, s => stepDown s
  | .reset, _ => defaultPercent
  | .to n, _ => clampShown n

/-- The zoom an ask gives, from the zoom `percent` on a screen of `unit`. -/
def textZoom (ask : ZoomAsk) (percent unit : Nat) : Nat :=
  unitPercent (zoomShown ask (shownPercent percent unit)) unit

theorem clampShown_bounds (n : Nat) : minPercent ≤ clampShown n ∧ clampShown n ≤ maxShown := by
  unfold clampShown minPercent maxShown; omega

theorem zoomShown_bounds (ask : ZoomAsk) (s : Nat) :
    minPercent ≤ zoomShown ask s ∧ zoomShown ask s ≤ maxShown := by
  cases ask with
  | up => exact clampShown_bounds _
  | down => exact clampShown_bounds _
  | reset => simp only [zoomShown, defaultPercent, minPercent, maxShown]; omega
  | to n => exact clampShown_bounds _

/-- A+ always grows a text size below the largest; A− always shrinks one above the smallest. -/
theorem stepUp_grows (s : Nat) (h : s < maxShown) : s < stepUp s := by
  unfold stepUp clampShown textStep minPercent maxShown at *; omega

theorem stepDown_shrinks (s : Nat) (h : minPercent < s) : stepDown s < s := by
  unfold stepDown clampShown textStep minPercent maxShown at *; omega

/-- The zoom of a link is never below the smallest that layout takes (`scalePercent`). -/
theorem textZoom_min (ask : ZoomAsk) (percent unit : Nat) : minPercent ≤ textZoom ask percent unit := by
  unfold textZoom unitPercent; omega

/-- Carry an explicit native text zoom onto a screen at another backing scale. -/
def scaleAtUnit (percent previous next : Nat) : Nat :=
  max minPercent (percent * next / max 1 previous)

theorem scaleAtUnit_min (percent previous next : Nat) :
    minPercent ≤ scaleAtUnit percent previous next := Nat.le_max_left _ _

theorem scaleAtUnit_same (percent unit : Nat) (hu : 0 < unit) (hp : minPercent ≤ percent) :
    scaleAtUnit percent unit unit = percent := by
  simp [scaleAtUnit, Nat.max_eq_right hu, Nat.mul_div_cancel _ hu, Nat.max_eq_right hp]

#print axioms scaleAtUnit_min
#print axioms scaleAtUnit_same
#guard scaleAtUnit 265 200 200 == 265 && scaleAtUnit 265 200 100 == 132

/-- Window command 3 (zoom reset) gives the default text size on a screen of `unit`. -/
def commandPercent (command percent : Nat) (unit : Nat := 100) : Nat :=
  match command with
  | 1 => zoomIn percent
  | 2 => zoomOut percent
  | 3 => unitPercent defaultPercent unit
  | _ => percent

#guard zoomIn 100 == 110 && zoomIn 105 == 115 && zoomIn 150 == 165 && zoomIn 250 == 275
#guard zoomIn 2000 == 2200 && zoomIn 1 == 2
#guard zoomOut 100 == 90 && zoomOut 50 == 50 && zoomOut 105 == 95 && zoomOut 165 == 150
#guard zoomOut 51 == 50 && zoomOut 10 == 10 && zoomOut 2200 == 2000
/-- The reset command and an explicit 100% selection use the same backing-scale conversion. -/
theorem reset_eq_normal_text (percent unit : Nat) :
    commandPercent 3 percent unit = textZoom (.to 100) percent unit := rfl

#guard commandPercent 3 175 == 100 && commandPercent 4 175 == 175
#guard commandPercent 3 400 200 == 200 && commandPercent 3 175 300 == 300
-- At an explicit 200% on a 3x screen, A+ gives 225% (675), A− 175% (525).
#guard shownPercent 600 300 == 200 && textZoom .up 600 300 == 675 && textZoom .down 600 300 == 525
#guard textZoom (.to 400) 600 300 == 1200 && textZoom (.to 5000) 100 100 == 1000 && textZoom (.to 10) 300 300 == 150
#guard textZoom .reset 450 300 == 300 && textZoom .reset 150 100 == 100 && textZoom .reset 330 263 == 265
-- Off the steps (a pinch left 210%), A+ and A− go to the steps beside it.
#guard textZoom .up 210 100 == 225 && textZoom .down 210 100 == 200 && textZoom .down 50 100 == 50 && textZoom .up 1000 100 == 1000
#guard ZoomAsk.parse "up" == some .up && ZoomAsk.parse "150" == some (.to 150) && ZoomAsk.parse "" == none && ZoomAsk.parse "1e3" == none
-- Every text size on the steps of 5 comes back as itself on 1x, 1.5x, 2x, 2.625x and 3x screens.
#guard [100,150,200,263,300].all fun u => (List.range 191).all fun i => let s := 50+5*i;
  shownPercent (unitPercent s u) u == s
-- Zoom in then out comes back on the steps from 100 up.
#guard (List.range 40).all fun i => let p := 100+5*i; zoomOut (zoomIn p) == p || p % 10 != 0
#guard (List.range 2000).all fun p => zoomIn p > p && (p <= minPercent || (zoomOut p < p && zoomOut p >= minPercent))
#guard isClick 10 10 12 8 && !isClick 10 10 14 10

/-! ### Text size on a phone (issue https://github.com/danbri/factoidal-core/issues/1568)

Owner, 2026-12-09: "Please set ios and moto settings pages up with a font size scale and a default
bassd on this". The text size is a percent of the default size, as the reader sees it. The steps are
those of Safari's page zoom (the "AA" menu of Safari on iOS: 50, 75, 85, 100, 115, 125, 150, 175,
200, 250 and 300%). Safari keeps a size for each website; Settings sets the size of a site that has
none. The size the engine draws is the chosen size times the system text size (`osTextPercent`):
iOS Dynamic Type, Android's font scale. A host passes the system fact; it decides nothing. -/

/-- The text sizes of Safari's page zoom, in percent. -/
def safariSteps : List Nat := [50, 75, 85, 100, 115, 125, 150, 175, 200, 250, 300]

/-- The step above `s` (the largest step stays). -/
def safariUp (s : Nat) : Nat := (safariSteps.find? (· > s)).getD 300

/-- The step below `s` (the smallest step stays). -/
def safariDown (s : Nat) : Nat := (safariSteps.reverse.find? (· < s)).getD 50

private def gap (a b : Nat) : Nat := if a ≤ b then b - a else a - b

/-- The step nearest to `s` (between two steps, the larger one). A pinch ends on a step. -/
def safariNearest (s : Nat) : Nat :=
  safariSteps.foldl (fun best k => if gap k s < gap best s || (gap k s == gap best s && k > best) then k else best) 50

/-- A text size as stored: a Safari step, else the nearest one. -/
def textSizeSetting (s : Nat) : Nat := safariNearest s

/-- The state label of the text size (the form "name: value", owner, 2026-12-03). -/
def textSizeLabel (s : Nat) : String := s!"Text size: {s}%"

/-- What a `foafnaut://text-size/ARGUMENT` link asks, from the size `s`: "up", "down", "reset"
(100%), or a step. Anything else is not a size. -/
def textSizeAsk (argument : String) (s : Nat) : Option Nat :=
  if argument == "up" then some (safariUp s)
  else if argument == "down" then some (safariDown s)
  else if argument == "reset" then some 100
  else match argument.toNat? with
    | some n => if safariSteps.contains n then some n else none
    | none => none

#guard safariUp 100 == 115 && safariUp 300 == 300 && safariUp 90 == 100 && safariDown 100 == 85 && safariDown 50 == 50
#guard safariNearest 100 == 100 && safariNearest 160 == 150 && safariNearest 163 == 175 && safariNearest 10 == 50
#guard safariNearest 1000 == 300 && safariNearest 80 == 85 && safariSteps.all (fun s => safariNearest s == s)
#guard textSizeLabel 100 == "Text size: 100%"
#guard textSizeAsk "up" 100 == some 115 && textSizeAsk "125" 100 == some 125 && textSizeAsk "120" 100 == none
#guard textSizeAsk "reset" 250 == some 100 && textSizeAsk "x" 100 == none

/-- Every size that a link or a pinch gives is a Safari step. -/
theorem safariUp_step (s : Nat) : safariUp s ∈ safariSteps := by
  unfold safariUp
  cases h : safariSteps.find? (· > s) with
  | none => decide
  | some k => exact List.mem_of_find?_eq_some h

#print axioms safariUp_step

/-- The body text point size of an iOS Dynamic Type category (`UIContentSizeCategory`, its raw
string value): Apple Human Interface Guidelines, Typography, "Dynamic Type sizes", style Body:
xSmall 14, Small 15, Medium 16, Large 17 (the default), xLarge 19, xxLarge 21, xxxLarge 23, and the
accessibility sizes AX1 to AX5: 28, 33, 40, 47, 53. -/
def dynamicTypeBodyPoints (category : String) : Option Nat :=
  match category with
  | "UICTContentSizeCategoryXS" => some 14
  | "UICTContentSizeCategoryS" => some 15
  | "UICTContentSizeCategoryM" => some 16
  | "UICTContentSizeCategoryL" => some 17
  | "UICTContentSizeCategoryXL" => some 19
  | "UICTContentSizeCategoryXXL" => some 21
  | "UICTContentSizeCategoryXXXL" => some 23
  | "UICTContentSizeCategoryAccessibilityM" => some 28
  | "UICTContentSizeCategoryAccessibilityL" => some 33
  | "UICTContentSizeCategoryAccessibilityXL" => some 40
  | "UICTContentSizeCategoryAccessibilityXXL" => some 47
  | "UICTContentSizeCategoryAccessibilityXXXL" => some 53
  | _ => none

/-- The system text size in percent of the default, from the facts a host gives: on iOS the
Dynamic Type category (`osTextCategory`; Body points over 17), on Android the font scale in
thousandths (`osFontScale`, `Configuration.fontScale`; 1000 is the default). Unknown or absent
facts give 100. Between 50 and 400. -/
def osTextPercent (category : String) (fontScale : Option Nat) : Nat :=
  let p := match dynamicTypeBodyPoints category, fontScale with
    | some pt, _ => (pt * 200 + 17) / 34
    | none, some t => if t == 0 then 100 else (t + 5) / 10
    | none, none => 100
  max 50 (min 400 p)

#guard osTextPercent "UICTContentSizeCategoryL" none == 100
#guard osTextPercent "UICTContentSizeCategoryXL" none == 112 && osTextPercent "UICTContentSizeCategoryXS" none == 82
#guard osTextPercent "UICTContentSizeCategoryAccessibilityXXXL" none == 312
#guard osTextPercent "" (some 1000) == 100 && osTextPercent "" (some 1300) == 130 && osTextPercent "" (some 850) == 85
#guard osTextPercent "" none == 100 && osTextPercent "other" (some 9000) == 400

/-- The system text size as Settings names it, from the same facts; "" when the host gives none. -/
def osTextLabel (category : String) (fontScale : Option Nat) : String :=
  let p := osTextPercent category fontScale
  if (dynamicTypeBodyPoints category).isSome then s!"iOS Dynamic Type: {p}%"
  else if fontScale.isSome then s!"Android font size: {p}%"
  else ""

#guard osTextLabel "UICTContentSizeCategoryXL" none == "iOS Dynamic Type: 112%" && osTextLabel "" (some 1150) == "Android font size: 115%"
#guard osTextLabel "" none == ""

/-- The text size the engine draws for a page, in percent of the default: the site's size (or the
default of Settings) times the system text size. -/
def drawnTextSize (chosen osPercent : Nat) : Nat := max minPercent ((chosen * osPercent + 50) / 100)

#guard drawnTextSize 100 100 == 100 && drawnTextSize 125 112 == 140 && drawnTextSize 50 82 == 50

/-- The zoom (`textScalePercent`) for a page on a screen of `unit`: `drawnTextSize` as a zoom. -/
def textSizeZoom (chosen osPercent unit : Nat) : Nat := unitPercent (drawnTextSize chosen osPercent) unit

#guard textSizeZoom 100 100 300 == 300 && textSizeZoom 125 100 300 == 375 && textSizeZoom 100 112 300 == 335

/-- The site's size after a pinch by `factor` (thousandths; 1000 is no change) from `s`: the step
nearest to the size times the factor. -/
def pinchTextSize (s factor : Nat) : Nat := safariNearest ((s * factor + 500) / 1000)

#guard pinchTextSize 100 1000 == 100 && pinchTextSize 100 1500 == 150 && pinchTextSize 100 1050 == 100 && pinchTextSize 100 1080 == 115
#guard pinchTextSize 100 1100 == 115 && pinchTextSize 300 2000 == 300 && pinchTextSize 100 100 == 50
/-- Every size that a pinch gives is a Safari step. -/
theorem safariNearest_step (t : Nat) : safariNearest t ∈ safariSteps := by
  unfold safariNearest
  suffices ∀ (l : List Nat) (b : Nat), b ∈ safariSteps → (∀ k ∈ l, k ∈ safariSteps) →
      l.foldl (fun best k => if gap k t < gap best t || (gap k t == gap best t && k > best) then k else best) b
        ∈ safariSteps by
    exact this safariSteps 50 (by decide) (fun _ h => h)
  intro l
  induction l with
  | nil => intro b hb _; simpa using hb
  | cons k rest ih =>
    intro b hb hall
    simp only [List.foldl_cons]
    apply ih
    · split
      · exact hall k (List.mem_cons_self ..)
      · exact hb
    · intro x hx; exact hall x (List.mem_cons_of_mem _ hx)

theorem pinchTextSize_step (s factor : Nat) : pinchTextSize s factor ∈ safariSteps :=
  safariNearest_step _

#print axioms safariNearest_step
#print axioms pinchTextSize_step

/-! ### The pinch gesture (issue 1568, item 3)

Owner, 2026-12-09: "pinch and stretch for resizing is slow. You have to guess and let go before it
eventually redraws whole page". While the fingers move, the host scales the frame on the screen on
the GPU (a compositor transform about the point between the fingers): no layout, no new raster.
At the end the text size is the step nearest to the size times the pinch scale (`pinchTextSize`),
and one layout and raster at that size follow. This rule gives the host the limits of the scale:
the scale that takes the size to the smallest and the largest step. -/

/-- The scale limits of a pinch from the size `s`, in thousandths: (smallest, largest). -/
def pinchScaleLimits (s : Nat) : Nat × Nat :=
  let s := max 1 s
  ((50 * 1000 + s - 1) / s, 300 * 1000 / s)

#guard pinchScaleLimits 100 == (500, 3000) && pinchScaleLimits 300 == (167, 1000) && pinchScaleLimits 50 == (1000, 6000)

/-- What the host does while a pinch moves, as JSON: scale the frame on the screen about the
focus (`transform: "scaleAboutFocus"`), with no layout and no raster, and the scale limits. -/
def pinchPlan (s : Nat) : String :=
  let (lo, hi) := pinchScaleLimits s
  s!"\{\"during\":\"scaleAboutFocus\",\"layout\":false,\"raster\":false,\"minScale\":{lo},\"maxScale\":{hi},\"textSize\":{s},\"after\":\"layoutOnce\"}"

#guard pinchPlan 100 == "{\"during\":\"scaleAboutFocus\",\"layout\":false,\"raster\":false,\"minScale\":500,\"maxScale\":3000,\"textSize\":100,\"after\":\"layoutOnce\"}"

private def sampleRun (source : Nat) (text : String) (x y : Float) (start : Nat := 0) : GlyphRun :=
  ⟨source,"test",10,text,text.toList.toArray.mapIdx fun i _ =>
    ({index := 0,x := x+Float.ofNat i*6,y,advance := 6,clusterStart := start+i,clusterEnd := start+i+1} : Glyph)⟩
private def sample := cells #[sampleRun 1 "one" 0 0,sampleRun 1 "two" 24 0 4,sampleRun 1 "three" 0 12 8,sampleRun 2 "four" 0 30]
#guard text sample .all == "one two three\nfour"
#guard text sample (.span 7 5 38 5) == "ne tw"
#guard text sample (.span 38 5 7 5) == "ne tw"
#guard text sample (.span 25 5 13 16) == "two th"
#guard text sample (.span 500 500 500 500) == ""
#guard (lineRects sample .all).size == 3
#guard (lineRects sample (.span 5 5 5 5)).size == 0
-- A right-to-left run: glyphs in drawing order, clusters falling. Cells and the selected
-- text are in logical order, and a drag from the right edge selects from the start.
private def rtlRun : GlyphRun := ⟨1,"test",10,"abc",#[
  ({index := 0,x := 0,y := 0,advance := 6,clusterStart := 2,clusterEnd := 3} : Glyph),
  {index := 0,x := 6,y := 0,advance := 6,clusterStart := 1,clusterEnd := 2},
  {index := 0,x := 12,y := 0,advance := 6,clusterStart := 0,clusterEnd := 1}]⟩
#guard text (cells #[rtlRun]) .all == "abc"
#guard text (cells #[rtlRun]) (.span 18 5 5 5) == "ab"
#guard (lineRects (cells #[rtlRun]) .all) == #[(0,0,18,10)]
-- Expected failure, https://github.com/danbri/factoidal/issues/1281: the page selection is
-- marks over the text only, one rectangle for each line; no glyph is drawn again in
-- `selectionText`. When the glyphs get the selection text colour, this fails: change it.
#guard (highlight sample .all).length == (lineRects sample .all).size
/-- `caretPositionFromPoint` (CSSOM View §5.1, "caret position"): the glyph run text under a
point and the caret's place in it. A glyph is on the point's line when its top is at or above
the point and its bottom (the run's font size) below it; of those, the one nearest the point
across. Its caret is the start of its cluster when the point is before the glyph's middle (in
the run's direction: a right-to-left run reads from the right), else the end. Answer: the run's
source node, the caret's character offset from the node's text start (the run's clusters
count from there), the caret's x, and the line's top and height. `none` when no glyph is on the
point's line. -/
def caretAt (runs : Array GlyphRun) (x y : Float) : Option (Nat × Nat × Float × Float × Float) := Id.run do
  let mut best : Option (Float × Nat × Nat × Float × Float × Float) := none
  for gr in runs do
    let rtl : Bool := match gr.glyphs[0]?, gr.glyphs.back? with
      | some a, some b => decide (a.clusterStart > b.clusterStart)
      | _, _ => false
    for g in gr.glyphs do
      if g.y ≤ y && y < g.y + gr.fontSize then
        let left : Float := g.x
        let right : Float := g.x + g.advance
        let dist : Float := if x < left then left - x else if x ≥ right then x - right else 0
        let mid : Float := left + g.advance / 2
        let atStart : Bool := cond rtl (decide (x > mid)) (decide (x < mid))
        let offset : Nat := cond atStart g.clusterStart g.clusterEnd
        let cx : Float := cond atStart (cond rtl right left) (cond rtl left right)
        let better : Bool := match best with
          | some (d, _, _, _, _, _) => decide (dist < d)
          | none => true
        if better then best := some (dist, gr.source, offset, cx, g.y, gr.fontSize)
  return best.map fun (_, src, off, cx, top, h) => (src, off, cx, top, h)

/-- The boxes of the characters `[low, high)` of text node `node` (character offsets from the
node's text start, as the runs' clusters count): for each line, one box from the left of the
first selected glyph to the right of the last, the run's font size high (CSSOM View §6.1
`getClientRects` of a range, its text part). A glyph is selected when its cluster overlaps the
range; glyphs on one line (one top) join. -/
def textRects (runs : Array GlyphRun) (node low high : Nat) : Array (Float × Float × Float × Float) := Id.run do
  let mut out : Array (Float × Float × Float × Float) := #[]
  for gr in runs do
    if gr.source == node then
      for g in gr.glyphs do
        if g.clusterStart < high && g.clusterEnd > low then
          let l : Float := g.x
          let r : Float := g.x + g.advance
          match out.findIdx? (fun (_, y, _, _) => y == g.y) with
          | some i =>
            let (x0, y, w, h) := out[i]!
            let nx := min x0 l
            out := out.set! i (nx, y, max (x0 + w) r - nx, h)
          | none => out := out.push (l, g.y, r - l, gr.fontSize)
  return out

#guard textRects #[⟨7,"f",10,"abc",#[⟨1,0,0,10,0,1⟩,⟨2,10,0,10,1,2⟩,⟨3,20,0,10,2,3⟩]⟩] 7 1 3 == #[(10, 0, 20, 10)]
#guard textRects #[⟨7,"f",10,"abc",#[⟨1,0,0,10,0,1⟩,⟨2,10,0,10,1,2⟩,⟨3,20,0,10,2,3⟩]⟩] 8 0 3 == #[]

private def caretRun : GlyphRun := ⟨7,"f",10,"abc",#[⟨1,0,0,10,0,1⟩,⟨2,10,0,10,1,2⟩,⟨3,20,0,10,2,3⟩]⟩
#guard (caretAt #[caretRun] 4 5).map (·.2.1) == some 0
#guard (caretAt #[caretRun] 6 5).map (·.2.1) == some 1
#guard (caretAt #[caretRun] 29 5).map (·.2.1) == some 3
#guard (caretAt #[caretRun] 99 5).map (·.2.1) == some 3
#guard (caretAt #[caretRun] 4 15).isNone
#guard (caretAt #[caretRun] 4 5).map (·.1) == some 7

end WebSelection
