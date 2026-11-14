import L4Factoidal.Rendering.Style
import L4Factoidal.DOM.Selectors

/-! Checks of the cascade's rule buckets and element-key table (realperf, record
docs/designissues/2026-11-09-real-site-layout-speed.md).

* `RuleIndex.matched` gives, for every node of each test page, the matches of the plain
  loop `matchedRules` (the premise of `CSS.computeAll_eq_linear`), and `computeAll`
  gives the styles of `computeAllLinear`.
* Cost: the candidates an element tries are those of its buckets. With N one-class rules
  and M elements of two classes each, the buckets give 2·M candidates in all, where the
  plain loop tries N·M rules. -/
namespace L4Factoidal.Rendering.CascadeTests
open DOM CSS

private def fingerprint (ms : List Match) : String :=
  reprStr (ms.map fun (o,r,sel) => (o,reprStr r,reprStr sel))

/-- Every node of the page: the buckets' matches are the plain loop's. -/
def agrees (html css : String) (state : ElementState := {}) : Bool :=
  match CSS.parse css with
  | .error _ => false
  | .ok rules =>
    let dom := DOM.parseHtmlDocument html
    let ix := RuleIndex.build rules
    let ks := ElemKeys.of dom
    (List.range dom.size).all fun id =>
      fingerprint (ix.matched (ks.get dom) dom id state) == fingerprint (matchedRules dom id rules state)

/-- And the styles agree, compared by their `Repr`. -/
def stylesAgree (html css : String) (state : ElementState := {}) : Bool :=
  match CSS.parse css with
  | .error _ => false
  | .ok rules =>
    let dom := DOM.parseHtmlDocument html
    match computeAll dom rules 1 state, computeAllLinear dom rules 1 state with
    | .ok a, .ok b => reprStr a == reprStr b
    | .error a, .error b => a == b
    | _, _ => false

private def page :=
  "<html><body id='top' class='skin'><div id='x' class='a b'><p class='b'>one <a href='/u'>link</a></p>" ++
  "<ul class='list a'><li class='item'>i</li><li class='item b a'>j <span>k</span></li></ul></div>" ++
  "<section><div class='a'><span class='c' id='y'>s</span></div><a href='#v' class='b'>v</a><a>no</a></section>" ++
  "<button>go</button><svg width='10' height='10'><rect class='a'/></svg></body></html>"
private def sheet :=
  "div{color:#010101}*{margin:0}.a{color:#020202}#x{color:#030303}div.a{padding:1px}" ++
  ".a .b{color:#040404}p:hover{color:#050505}a:link{color:#060606}.a.b{color:#070707}" ++
  "ul li{color:#080808}#x .a span{color:#090909}:visited{color:#0a0a0a}.b,.c,#y{margin:2px}" ++
  "section a.b{color:#0b0b0b}.item:hover span{color:#0c0c0c}body .skin{color:#0d0d0d}" ++
  "li.item.b.a{color:#0e0e0e}span#y.c{color:#0f0f0f}:any-link{color:#101010}button:active{color:#111111}"

#guard agrees page sheet
#guard agrees page sheet {hover := some 9, active := some 20}
#guard agrees page sheet {visited := [7, 19]}
#guard stylesAgree page sheet
#guard stylesAgree page sheet {hover := some 9, visited := [7]}
#guard agrees page ""
#guard agrees "<p class=' a\tb\n a '>x</p>" ".a{color:red}.b.a{color:blue}"

#guard RuleIndex.mergeRuns #[] == #[]
#guard RuleIndex.mergeRuns #[#[1,3]] == #[1,3]
#guard RuleIndex.mergeRuns #[#[1,3,9],#[2,3],#[],#[0,9,10],#[3]] == #[0,1,2,3,9,10]
#guard RuleIndex.mergeRuns ((List.range 33).toArray.map fun i => #[i,40+i%3]) ==
  ((List.range 33) ++ [40,41,42]).toArray

/-- The candidates all elements try. -/
def candidateTotal (html css : String) : Nat :=
  match CSS.parse css with
  | .error _ => 0
  | .ok rules =>
    let dom := DOM.parseHtmlDocument html
    let ix := RuleIndex.build rules
    let ks := ElemKeys.of dom
    let author := userAgentRules.length
    (List.range dom.size).foldl (fun n id =>
      if (dom.get id).type == .element then
        n + ((ix.candidates (ks.get dom id) (dom.get id).lname).filter (· ≥ author)).size
      else n) 0

private def manyRules (n : Nat) : String :=
  String.join ((List.range n).map fun i => s!".c{i}\{color:#000001}")
private def manyElements (m : Nat) : String :=
  "<div>" ++ String.join ((List.range m).map fun i => s!"<i class='c{i % 97} c{100 + i % 89}'></i>") ++ "</div>"

-- N = 400 one-class rules, M = 300 elements: 600 author candidates (2·M), not 120,000 (N·M).
#guard candidateTotal (manyElements 300) (manyRules 400) == 600
-- The author candidates grow with M, not with N.
#guard candidateTotal (manyElements 300) (manyRules 2000) == 600
#guard agrees (manyElements 60) (manyRules 200)

/-! `parseIn` (the sheet read once, `parseRawKept`, then filtered by the media queries)
gives the rules of `parseInBlocks` (the blocks read in place for one environment). -/
private def mediaSheet :=
  "p{color:red}@media (min-width: 600px){p{color:blue}.a{margin:1px}}@media print{p{color:green}}" ++
  "@media screen and (max-width: 400px){div{padding:2px}}@media (prefers-color-scheme: dark){a{color:#fff}}" ++
  "@media (hover: hover){b{color:red}}@font-face{font-family:x}@media all{@media screen{i{color:red}}em{color:red}}" ++
  "@media only screen{q{color:red}}@media not print{s{color:red}}"
private def sameRules (env : MediaQuery.Env) (source : String) : Bool :=
  match parseIn env source, parseInBlocks env source with
  | .ok a, .ok b => reprStr a == reprStr b
  | .error a, .error b => a == b
  | _, _ => false
#guard sameRules {} mediaSheet
#guard sameRules {width := some 800, height := some 600, dark := some false} mediaSheet
#guard sameRules {width := some 300, height := some 600, dark := some true} mediaSheet
#guard sameRules {medium := "print"} mediaSheet
#guard sameRules {width := some 800} sheet
#guard ((parseIn {width := some 800} mediaSheet).toOption.map List.length) == some 6

/-! Pages with shadow trees: the scoped buckets (`ScopedIndex`) against the plain loop
(`matchedRulesIn`, the premise of `CSS.computeAllIn_eq_linear`), on every node, and the
styles of `computeAllIn` against `computeAllInLinear`. -/
private def scopedRules (dom : DOM.Dom) (docCss shadowCss : String) : Except String (List Rule) := do
  let doc ← CSS.parse docCss
  let sr := ((List.range dom.size).filter (dom.isShadowRoot ·))
  let inner ← CSS.parse shadowCss
  return doc ++ sr.foldr (fun r acc => inner.map (fun x => {x with scope := some r}) ++ acc) []

def agreesIn (html docCss shadowCss : String) (state : ElementState := {}) : Bool :=
  let dom := DOM.parseHtmlDocument html
  match scopedRules dom docCss shadowCss with
  | .error _ => false
  | .ok rules =>
    let ts := TreeScope.of dom
    let ix := ScopedIndex.build rules
    let ks := ElemKeys.of dom
    (List.range dom.size).all fun id =>
      fingerprint (ix.matched (ks.get dom) ts id state) == fingerprint (matchedRulesIn ts id rules state)

def stylesAgreeIn (html docCss shadowCss : String) (state : ElementState := {}) : Bool :=
  let dom := DOM.parseHtmlDocument html
  match scopedRules dom docCss shadowCss with
  | .error _ => false
  | .ok rules =>
    let ts := TreeScope.of dom
    match computeAllIn ts dom.flat rules 1 state, computeAllInLinear ts dom.flat rules 1 state with
    | .ok a, .ok b => reprStr a == reprStr b
    | .error a, .error b => a == b
    | _, _ => false

private def shadowPage :=
  "<html><body><div id='h' class='a'><template shadowrootmode='open'><style></style><p id='in' class='b'>s <span class='c'>t</span></p>" ++
  "<slot></slot><slot name='n'></slot><div id='h2'><template shadowrootmode='open'><p class='b'>u</p><slot></slot></template><i class='b' slot='q'>v</i></div></template>" ++
  "<b id='lt' class='a'>x</b><em slot='n'>y</em></div><p id='out' class='b'>o</p></body></html>"
private def shadowDocCss :=
  "p{color:#010101}.b{color:#020202}#h{color:#030303}.a{margin:0}*{padding:0}#out .b{color:#040404}" ++
  ":host{color:#050505}::slotted(b){color:#060606}"
private def shadowInnerCss :=
  ".b{color:#070707}p span{color:#080808}:host{color:#090909}:host(.a){color:#0a0a0a}:host #in{color:#0b0b0b}" ++
  "::slotted(b){color:#0c0c0c}::slotted(*){margin:1px}slot::slotted(.a){color:#0d0d0d}.c:hover{color:#0e0e0e}"

#guard agreesIn shadowPage shadowDocCss shadowInnerCss
#guard agreesIn shadowPage shadowDocCss shadowInnerCss {hover := some 8, active := some 12}
#guard agreesIn shadowPage shadowDocCss ""
#guard agreesIn shadowPage "" shadowInnerCss
#guard stylesAgreeIn shadowPage shadowDocCss shadowInnerCss
#guard stylesAgreeIn shadowPage shadowDocCss shadowInnerCss {hover := some 8}

-- A page with no shadow tree never takes the scoped path: `:host` and `::slotted()` rules
-- go in no bucket, and match nothing.
#guard ((CSS.parse ":host{color:red}::slotted(b){color:red}").toOption.map fun rs =>
  let ix := RuleIndex.build rs
  (ix.universal.size, ix.byTag.size, ix.byClass.size, ix.byId.size)) == some ((RuleIndex.build []).universal.size, (RuleIndex.build []).byTag.size, 0, (RuleIndex.build []).byId.size)

/-! Presentational hints (HTML §15; html/rendering/dimension-attributes.html and
pixel-length-attributes.html): the computed style of the first element named `tag`. -/
private def hinted (html css tag : String) (f : Computed → Bool) : Bool :=
  match CSS.parse css with
  | .error _ => false
  | .ok rules =>
    let dom := DOM.parseHtmlDocument html
    match computeAll dom rules 1 {} with
    | .ok styles => match (List.range dom.size).find? (fun i => (dom.get i).lname == tag) with
      | some i => (styles[i]?.map f).getD false
      | none => false
    | .error _ => false

private def isPx (v : Float) : CSS.Length → Bool
  | .px x => x == v
  | _ => false

#guard hinted "<img width='200.25' height='20.25e2'>" "" "img" fun s => isPx 200.25 s.width && isPx 20.25 s.height
#guard hinted "<hr width='50%'>" "" "hr" fun s => match s.width with | .percent p => p == 0.5 | _ => false
#guard hinted "<iframe width=300 height=100></iframe>" "" "iframe" fun s => isPx 300 s.width && isPx 100 s.height
#guard hinted "<embed hspace=7 vspace='3.5'>" "" "embed" fun s => s.margin.left == 7 && s.margin.right == 7 && s.margin.top == 3.5
#guard hinted "<img border=4>" "" "img" fun s => s.borderStyle == .solid && s.borderWidth.top == 4
#guard hinted "<img border=4 width=+5>" "img{border-width:1px;width:9px}" "img" fun s => s.borderWidth.left == 1 && isPx 9 s.width
#guard hinted "<table><tr><td width=0 height='0%'>x</table>" "" "td" fun s => match s.width, s.height with | .auto, .auto => true | _, _ => false
#guard hinted "<table width=0 height=0><tr><td>x</table>" "" "table" fun s => (match s.width with | .auto => true | _ => false) && isPx 0 s.height
#guard hinted "<body marginwidth=3 topmargin=4 marginheight=5>" "" "body" fun s => s.margin.left == 3 && s.margin.right == 3 && s.margin.top == 5 && s.margin.bottom == 5
#guard hinted "<body leftmargin=-1 topmargin=2>" "" "body" fun s => s.margin.left == 8 && s.margin.top == 2
#guard hinted "<input type=image width=40 hspace=2>" "" "input" fun s => isPx 40 s.width && s.margin.left == 2
#guard hinted "<input width=40>" "" "input" fun s => match s.width with | .auto => true | _ => false

/-! Heading levels and `:heading` (html/semantics/sections/headingoffset-and-headingreset.html). -/
private def levels (html : String) : List (Option Nat) :=
  let d := DOM.parseHtmlDocument html
  ((List.range d.size).filter fun i => L4Factoidal.DOM.Selectors.headingRank (d.get i) != 0).map (L4Factoidal.DOM.Selectors.headingLevel d)

private def heads (html sel : String) : List Bool :=
  let d := DOM.parseHtmlDocument html
  match L4Factoidal.DOM.Selectors.parse sel with
  | some l => ((List.range d.size).filter fun i => (d.get i).lname.startsWith "h" && (d.get i).lname.length == 2).map
      fun i => L4Factoidal.DOM.Selectors.matchList d none L4Factoidal.DOM.Selectors.matchFuel i l
  | none => []

#guard levels "<div headingoffset=1><h1></h1><h3></h3><div headingoffset=2><h1></h1><div headingreset><h1></h1></div></div></div>" ==
  [some 2, some 4, some 4, some 1]
#guard levels "<div headingoffset=8><h1></h1><h6></h6></div><div headingoffset=-3><h2></h2></div><h1 headingoffset=3></h1>" ==
  [some 9, some 9, some 2, some 4]
#guard heads "<h1></h1><div headingoffset=1><h1></h1></div><p></p>" ":heading(2)" == [false, true]
#guard heads "<h1></h1><h2></h2>" ":heading" == [true, true] && heads "<h1></h1><h2></h2>" ":heading(1, 3)" == [true, false]
#guard (L4Factoidal.DOM.Selectors.parse ":heading(a)").isNone && (L4Factoidal.DOM.Selectors.parse ":heading()").isNone

/-! `:read-write` and `:read-only` (html/semantics/selectors/pseudo-classes/readwrite-readonly.html). -/
private def matching (html sel : String) (tags : List String) : List Bool :=
  let d := DOM.parseHtmlDocument html
  match L4Factoidal.DOM.Selectors.parse sel with
  | some l => ((List.range d.size).filter fun i => tags.contains (d.get i).lname).map
      fun i => L4Factoidal.DOM.Selectors.matchList d none L4Factoidal.DOM.Selectors.matchFuel i l
  | none => []

#guard matching "<input><input readonly><input disabled><input type=checkbox><textarea></textarea><textarea readonly></textarea>"
  ":read-write" ["input", "textarea"] == [true, false, false, false, true, false]
#guard matching "<div contenteditable><p>x</p><span contenteditable=false>y</span></div><p>z</p>" ":read-write" ["div", "p", "span"] ==
  [true, true, false, false]
#guard matching "<input readonly><p>z</p>" ":read-only" ["input", "p"] == [true, true]

-- `:dir()` (html/dom/elements/global-attributes/dir-assorted.window.html)
#guard matching "<div dir=rtl><p>x</p><span dir=ltr>y</span></div><p>z</p>" ":dir(rtl)" ["div", "p", "span"] == [true, true, false, false]
#guard matching "<div dir=auto>א</div><div dir=auto>aא</div><bdi>א</bdi><div dir=auto><b dir=rtl>x</b>a</div>" ":dir(rtl)" ["div", "bdi"] ==
  [true, false, true, false]
#guard matching "<div dir=rtl><input type=tel></div>" ":dir(ltr)" ["input"] == [true]
#guard (L4Factoidal.DOM.Selectors.parse ":dir(up)").isNone && (L4Factoidal.DOM.Selectors.parse ":dir(LTR)").isSome

-- `:indeterminate` (html/semantics/selectors/pseudo-classes/indeterminate.html)
#guard matching "<input type=radio name=a><input type=radio name=a><input type=radio name=b checked><input type=radio name=b><progress></progress><progress value=1></progress>"
  ":indeterminate" ["input", "progress"] == [true, true, false, false, true, false]

end L4Factoidal.Rendering.CascadeTests
