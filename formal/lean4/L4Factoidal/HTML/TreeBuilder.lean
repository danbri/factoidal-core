/-
L4Factoidal.HTML.TreeBuilder — tree construction of the WHATWG HTML Living
Standard, §13.2.6 "Tree construction", over the tokens of
`HTML/Tokenizer.lean`.

The DOM is an arena (`TB.dom`, an array of `DNode`; index 0 is the Document).
The stack of open elements and the list of active formatting elements hold
indexes into it. Each insertion mode is a function `Token → P Act`, where
`Act` says what the dispatcher does next: the token is done, the token is
reprocessed in the (new) current mode, or it is processed "using the rules
for" another mode. The dispatcher is a loop bounded by fuel.

Specification: HTML Living Standard, whatwg/html commit `93967771` (26 October
2026), §13.2.6 and the HTML fragment parsing algorithm of §13.4
(`parseFragmentState`). Changes of 2025 and 2026 that this code follows:
customizable `select` (whatwg/html `172cccf`: no "in select" insertion modes;
`select` is a default scope boundary), processing instruction tokens (`320c05f`,
`255188e`), frameset-ok reset when `body` is implied (`83c0aa8`), the form
element pointer ignored throughout template contents (`9ed7f27`), DOCTYPE
missing and empty identifiers handled alike (`e7318c5`).

Implemented: all 21 insertion modes; the tree construction dispatcher with the
adjusted current node, MathML and HTML integration points, and the rules for
foreign content (§13.2.6.5) with the SVG and MathML adjustments; implied tags;
the list of active formatting elements and the adoption agency algorithm;
foster parenting; `template` (its children are the children of the `template`
element in the arena: there is no separate template contents fragment);
"reset the insertion mode appropriately"; quirks mode from the DOCTYPE (the full
list; limited-quirks mode is not distinguished, and no rule of §13.2.6 reads
it); the scripting flag (`scripting`; `noscript` is raw text when it is on).

Not implemented: script execution (`document.write`, the parser pause; 6 WPT
cases, https://github.com/danbri/factoidal/issues/1205); the DOM steps that
keep `selectedcontent` up to date (4 WPT cases,
https://github.com/danbri/factoidal/issues/1206); the parser sanitizer
configuration (no test in the vendored suites uses it); `<meta charset>` change
of encoding (the caller sniffs first). `<template for>` is applied when its end
tag closes it (`patchFor`, WICG declarative partial updates); the streaming form
that parses the template's content into the target as it arrives is not, and a
page or frame load does not patch (`TB.templateFor` is off), because this parser
does not run scripts as it reaches them (https://github.com/danbri/factoidal-core/issues/1601).

Tests: web-platform-tests tree construction `.dat` files
(`tests/html5lib/run.sh`): 1963 pass, 0 fail (out of 1963), plus the 10
expected failures above. Speed: https://github.com/danbri/factoidal/issues/1208.
-/
import L4Factoidal.HTML.Tokenizer

namespace L4Factoidal.HTML

inductive NS where
  | html | svg | math
deriving BEq, Inhabited

inductive DKind where
  | doc | elem | text | comment | doctype | pi
deriving BEq, Inhabited

structure DNode where
  kind : DKind := .elem
  ns : NS := .html
  name : String := ""
  attrs : Array (String × String) := #[]
  data : String := ""
  /-- A DOCTYPE node's public and system identifiers (`doctype` only). -/
  pubId : String := ""
  sysId : String := ""
  parent : Option Nat := none
  kids : Array Nat := #[]

instance : Inhabited DNode := ⟨{}⟩

inductive Mode where
  | initial | beforeHtml | beforeHead | inHead | inHeadNoscript | afterHead | inBody | text
  | inTable | inTableText | inCaption | inColumnGroup | inTableBody | inRow | inCell
  | inTemplate | afterBody | inFrameset | afterFrameset
  | afterAfterBody | afterAfterFrameset
deriving BEq, Inhabited

structure TB where
  dom : Array DNode := #[{ kind := .doc }]
  stack : Array Nat := #[]
  afe : Array (Option Nat) := #[]
  mode : Mode := .initial
  orig : Mode := .initial
  tmodes : Array Mode := #[]
  headPtr : Option Nat := none
  formPtr : Option Nat := none
  framesetOk : Bool := true
  quirks : Bool := false
  foster : Bool := false
  ack : Bool := false
  pend : Array Char := #[]
  skipLF : Bool := false
  errs : Array String := #[]
  tk : Tok
  done : Bool := false
  /-- The scripting flag (§13.2.4.5). -/
  scripting : Bool := false
  /-- Whether a closed `template for` patches its marker in a document parse (`patchFor`):
  on for a document no script runs in as it is parsed (`DOMParser`), off for a page or frame
  load, whose scripts this parser does not run as it reaches them. Fragments always patch. -/
  templateFor : Bool := false
  /-- The context element of the HTML fragment parsing algorithm (§13.4): an
  arena node that is not a child of the Document. -/
  ctx : Option Nat := none
  /-- The target of the processing instruction token being processed. The tree
  construction rules for a processing instruction token are those for a comment
  token, with "insert a processing instruction" for "insert a comment"; `process`
  dispatches a PI token as a comment token with this field set. -/
  piTarget : Option String := none

abbrev P := StateM TB

inductive Act where
  | done | reprocess | via (m : Mode)

/-! ## Arrays and nodes -/

def arrRemove {α : Type} (a : Array α) (i : Nat) : Array α := a.extract 0 i ++ a.extract (i + 1) a.size
def arrInsert {α : Type} (a : Array α) (i : Nat) (x : α) : Array α := (a.extract 0 i).push x ++ a.extract i a.size

def DNode.is (n : DNode) (nm : String) : Bool := n.kind == .elem && n.ns == .html && n.name == nm
def DNode.isAny (n : DNode) (nms : List String) : Bool := n.kind == .elem && n.ns == .html && nms.contains n.name

def specialHtml : List String :=
  ["address", "applet", "area", "article", "aside", "base", "basefont", "bgsound", "blockquote", "body", "br",
   "button", "caption", "center", "col", "colgroup", "dd", "details", "dir", "div", "dl", "dt", "embed",
   "fieldset", "figcaption", "figure", "footer", "form", "frame", "frameset", "h1", "h2", "h3", "h4", "h5",
   "h6", "head", "header", "hgroup", "hr", "html", "iframe", "img", "input", "keygen", "li", "link", "listing",
   "main", "marquee", "menu", "meta", "nav", "noembed", "noframes", "noscript", "object", "ol", "p", "param",
   "plaintext", "pre", "script", "search", "section", "select", "source", "style", "summary", "table", "tbody",
   "td", "template", "textarea", "tfoot", "th", "thead", "title", "tr", "track", "ul", "wbr", "xmp"]

def mathTextNames : List String := ["mi", "mo", "mn", "ms", "mtext"]
def svgHtmlIPNames : List String := ["foreignObject", "desc", "title"]

def isSpecial (n : DNode) : Bool :=
  n.kind == .elem && match n.ns with
    | .html => specialHtml.contains n.name
    | .math => mathTextNames.contains n.name || n.name == "annotation-xml"
    | .svg => svgHtmlIPNames.contains n.name

def mathTextIP (n : DNode) : Bool := n.kind == .elem && n.ns == .math && mathTextNames.contains n.name

def htmlIP (n : DNode) : Bool :=
  n.kind == .elem &&
  ((n.ns == .math && n.name == "annotation-xml" &&
      n.attrs.any (fun a => a.1 == "encoding" && (lowerStr a.2 == "text/html" || lowerStr a.2 == "application/xhtml+xml")))
    || (n.ns == .svg && svgHtmlIPNames.contains n.name))

inductive Scope where
  | default | listItem | button | table
deriving BEq

def defaultBoundary (n : DNode) : Bool :=
  match n.ns with
  | .html => n.isAny ["applet", "caption", "html", "table", "td", "th", "marquee", "object", "select", "template"]
  | .math => mathTextNames.contains n.name || n.name == "annotation-xml"
  | .svg => svgHtmlIPNames.contains n.name

def boundary (n : DNode) (s : Scope) : Bool :=
  match s with
  | .default => defaultBoundary n
  | .listItem => defaultBoundary n || n.isAny ["ol", "ul"]
  | .button => defaultBoundary n || n.is "button"
  | .table => n.isAny ["html", "table", "template"]

def isTreeWs (c : Char) : Bool := c == '\t' || c == '\n' || c == '\x0C' || c == '\r' || c == ' '

/-! ## Monadic helpers -/

def getN (i : Nat) : P DNode := do return (← get).dom[i]!
def modN (i : Nat) (f : DNode → DNode) : P Unit := modify fun tb => { tb with dom := tb.dom.modify i f }
def perr (s : String) : P Unit := modify fun tb => { tb with errs := tb.errs.push s }
def curNode : P DNode := do
  let tb ← get
  match tb.stack.back? with
  | some i => return tb.dom[i]!
  | none => return default
/-- The adjusted current node (§13.2.4.1): the context element when the stack
holds only the root `html` element of a fragment parse. -/
def adjustedIdx (tb : TB) : Option Nat :=
  match tb.ctx with
  | some c => if tb.stack.size == 1 then some c else tb.stack.back?
  | none => tb.stack.back?

def adjustedCur : P DNode := do
  let tb ← get
  match adjustedIdx tb with
  | some i => return tb.dom[i]!
  | none => return default

/-- The parser's fragment context element is a `select` element (fragment case). -/
def ctxIsSelect : P Bool := do
  let tb ← get
  match tb.ctx with
  | some c => return tb.dom[c]!.is "select"
  | none => return false

/-- "Parsing template contents" (§13.2.4.5): a `template` element is on the
stack of open elements, or the fragment context element is a `template`. -/
def parsingTemplate : P Bool := do
  let tb ← get
  let ctxT := match tb.ctx with
    | some c => tb.dom[c]!.is "template"
    | none => false
  return ctxT || tb.stack.any (fun i => tb.dom[i]!.is "template")

def setMode (m : Mode) : P Unit := modify fun tb => { tb with mode := m }
def popCur : P Unit := modify fun tb => { tb with stack := tb.stack.pop }

/-- Append a node to the arena and return its index. `modifyGet` keeps the
arena unshared, so `push` does not copy it. -/
def newNode (n : DNode) : P Nat :=
  modifyGet fun tb => (tb.dom.size, { tb with dom := tb.dom.push n })

/-- Insert `child` into `parent` before `before` (or at the end). `Array.modify`
takes the parent out of the arena, and `add` takes the child list out of the
parent before it changes, so neither array is copied. -/
def insertAt (parent : Nat) (before : Option Nat) (child : Nat) : P Unit := modify fun tb =>
  let add (p : DNode) : DNode :=
    let old := p.kids
    let p := { p with kids := #[] }
    let kids := match before with
      | none => old.push child
      | some b => match old.findIdx? (· == b) with
        | some k => arrInsert old k child
        | none => old.push child
    { p with kids }
  { tb with dom := (tb.dom.modify parent add).modify child (fun c => { c with parent := some parent }) }

/-- Remove `child` from its parent. A node is in one child list at most, once:
`insertAt` takes a new node or a detached node. So when it is the last child,
which is the usual case, `pop` removes it with no walk of the list. -/
def detach (child : Nat) : P Unit := modify fun tb =>
  match tb.dom[child]!.parent with
  | none => tb
  | some p =>
    let d1 := tb.dom.modify p (fun pn =>
      let old := pn.kids
      let pn := { pn with kids := #[] }
      { pn with kids := if old.back? == some child then old.pop else old.filter (· != child) })
    { tb with dom := d1.modify child (fun c => { c with parent := none }) }

/-- Move every child of `src` to the end of the child list of `dst`, in order:
`detach` and `insertAt` for each child, with one pass over the list. -/
def moveKids (src dst : Nat) : P Unit := modify fun tb =>
  let moved := tb.dom[src]!.kids
  let d1 := tb.dom.modify src (fun n => { n with kids := #[] })
  let d2 := d1.modify dst (fun n =>
    let old := n.kids
    let n := { n with kids := #[] }
    { n with kids := old ++ moved })
  { tb with dom := moved.foldl (fun d k => d.modify k (fun c => { c with parent := some dst })) d2 }

def lastIdx (tb : TB) (pred : DNode → Bool) : Option Nat := Id.run do
  let mut r : Option Nat := none
  for i in [0:tb.stack.size] do
    if pred tb.dom[tb.stack[i]!]! then r := some i
  return r

def tablePlace (tb : TB) (b : Nat) : Nat × Option Nat :=
  let tid := tb.stack[b]!
  match tb.dom[tid]!.parent with
  | some p => (p, some tid)
  | none => (tb.stack[b - 1]!, none)

/-- "The appropriate place for inserting a node" (§13.2.6.1), with foster parenting. -/
def appropriatePlace (override : Option Nat := none) : P (Nat × Option Nat) := do
  let tb ← get
  let target := match override with
    | some o => o
    | none => tb.stack.back?.getD 0
  let tn := tb.dom[target]!
  if tb.foster && tn.isAny ["table", "tbody", "tfoot", "thead", "tr"] then
    let lt := lastIdx tb (·.is "template")
    let lb := lastIdx tb (·.is "table")
    match lt, lb with
    | some t, some b => return (if t > b then (tb.stack[t]!, none) else tablePlace tb b)
    | some t, none => return (tb.stack[t]!, none)
    | none, some b => return tablePlace tb b
    | none, none => return (tb.stack[0]!, none)
  else return (target, none)

def insertChar (c : Char) : P Unit := do
  let (par, before) ← appropriatePlace
  if par == 0 then return
  let tb ← get
  let pn := tb.dom[par]!
  let prev : Option Nat := match before with
    | none => pn.kids.back?
    | some b => match pn.kids.findIdx? (· == b) with
      | some k => if k == 0 then none else some pn.kids[k - 1]!
      | none => none
  match prev with
  | some pv =>
    if tb.dom[pv]!.kind == .text then
      modN pv (fun n => { n with data := n.data.push c })
    else
      let id ← newNode { kind := .text, data := c.toString }
      insertAt par before id
  | none =>
    let id ← newNode { kind := .text, data := c.toString }
    insertAt par before id

def insertComment (data : String) (target : Option Nat := none) : P Unit := do
  let (par, before) ← appropriatePlace target
  let id ← match (← get).piTarget with
    | some t => newNode { kind := .pi, name := t, data }
    | none => newNode { kind := .comment, data }
  insertAt par before id

def insertElement (ns : NS) (name : String) (attrs : Array (String × String)) : P Nat := do
  let id ← newNode { kind := .elem, ns, name, attrs }
  let (par, before) ← appropriatePlace
  insertAt par before id
  modify fun tb => { tb with stack := tb.stack.push id }
  return id

def insertHtml (name : String) (attrs : List (String × String) := []) : P Nat :=
  insertElement .html name attrs.toArray

def hasScope (pred : DNode → Bool) (s : Scope) : P Bool := do
  let tb ← get
  let mut i := tb.stack.size
  for _ in [0:tb.stack.size] do
    if i == 0 then break
    i := i - 1
    let n := tb.dom[tb.stack[i]!]!
    if pred n then return true
    if boundary n s then return false
  return false

def hasNamed (nm : String) (s : Scope) : P Bool := hasScope (·.is nm) s

def hasOnStack (pred : DNode → Bool) : P Bool := do
  let tb ← get
  return tb.stack.any (fun i => pred tb.dom[i]!)

def popUntil (pred : DNode → Bool) : P Unit := do
  for _ in [0:(← get).stack.size] do
    let tb ← get
    match tb.stack.back? with
    | none => return
    | some i =>
      let hit := pred tb.dom[i]!
      set { tb with stack := tb.stack.pop }
      if hit then return

def popUntilId (id : Nat) : P Unit := do
  for _ in [0:(← get).stack.size] do
    let tb ← get
    match tb.stack.back? with
    | none => return
    | some i =>
      set { tb with stack := tb.stack.pop }
      if i == id then return

/-! ## `<template for>`: declarative partial updates

WICG declarative partial updates (https://github.com/WICG/declarative-partial-updates), as
WPT `html/semantics/scripting-1/the-template-element/template-for/` tests it. When the
parser closes a `template` element with a non-empty `for` attribute, the first marker
processing instruction (`<?marker name=N>`, or `<?start name=N>` with its range) of that
name, in tree order in the template's parent (the document's `html` element when the
parent is the document's `body`), takes the template's children; the template leaves the
tree. A `start` range is its following siblings up to the `end` processing instruction
that closes it (`start` and `end` nest; their names do not matter), or to the end of the
parent. With no marker, the template stays a template. -/

/-- XML 1.0 §2.3 NameStartChar and NameChar (the ranges above U+007F as one class). -/
def xmlNameStartChar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c == '_' || c == ':' || c.toNat ≥ 0xC0

def xmlNameChar (c : Char) : Bool :=
  xmlNameStartChar c || ('0' ≤ c && c ≤ '9') || c == '-' || c == '.' || c.toNat == 0xB7

/-- One step of reading the pseudo-attributes of a processing instruction's data
(`name="p" other='q'`): mode 0 between attributes (`sep`: whitespace or the start was
seen since the last one), 1 in a name, 2 after a name, 3 before a value, 4 and 5 in a
double- or single-quoted value, 6 malformed (a name with no `=` and quoted value,
an unquoted value, or two attributes with no whitespace between them). -/
structure PiAttrSt where
  mode : Nat := 0
  sep : Bool := true
  key : String := ""
  val : String := ""
  out : Array (String × String) := #[]

def piAttrStep (s : PiAttrSt) (c : Char) : PiAttrSt :=
  let ws := isTreeWs c
  let done (s : PiAttrSt) : PiAttrSt := { mode := 0, sep := false, out := s.out.push (s.key, s.val) }
  match s.mode with
  | 0 => if ws then { s with sep := true } else if !s.sep || !xmlNameStartChar c then { s with mode := 6 }
         else { s with mode := 1, key := c.toString, val := "" }
  | 1 => if ws then { s with mode := 2 } else if c == '=' then { s with mode := 3 }
         else if xmlNameChar c then { s with key := s.key.push c } else { s with mode := 6 }
  | 2 => if ws then s else if c == '=' then { s with mode := 3 } else { s with mode := 6 }
  | 3 => if ws then s else if c == '"' then { s with mode := 4 } else if c == '\'' then { s with mode := 5 }
         else { s with mode := 6 }
  | 4 => if c == '"' then done s else { s with val := s.val.push c }
  | 5 => if c == '\'' then done s else { s with val := s.val.push c }
  | _ => s

/-- The pseudo-attributes of a processing instruction's data, in order; none when the data
is not a whitespace-separated list of `name="value"` with distinct names. -/
def piAttrs (data : String) : Option (Array (String × String)) :=
  let s := data.foldl piAttrStep {}
  if s.mode != 0 then none
  else if (s.out.toList.map (·.1)).eraseDups.length != s.out.size then none
  else some s.out

/-- The `name` pseudo-attribute of a processing instruction's data (none when the data is
malformed). -/
def piName (data : String) : Option String :=
  (piAttrs data).bind fun xs => (xs.find? (·.1 == "name")).map (·.2)

#guard piName "name=\"p\"" == some "p"
#guard piName "name='a b'" == some "a b"
#guard piName "x=\"1\" name=\"q\"" == some "q"
#guard piName "name=\"\"" == some ""
#guard piName "" == none
#guard piName "name=\"p\" name=\"q\"" == none
#guard piName "name=\"j\" junk" == none
#guard piName "junk name=\"k\"" == none
#guard piName "name=\"n\"other=\"1\"" == none
#guard piName "name=p" == none
#guard piName "name=\"e\" 1x=\"y\"" == none
#guard piName "name=\"f\" -x=\"y\"" == none
#guard piName "name=\"a\" ><lol" == none

/-- The first marker named `nm` under `scope`, in tree order: a `marker` or `start`
processing instruction. `template` elements are not entered (their children are template
contents, not in the tree). Each node is visited once, so `dom.size` steps suffice. -/
def findMarker (dom : Array DNode) (scope : Nat) (nm : String) : Option Nat := Id.run do
  let mut todo : Array Nat := (dom[scope]!.kids).reverse
  for _ in [0:dom.size] do
    match todo.back? with
    | none => return none
    | some k =>
      todo := todo.pop
      let x := dom[k]!
      if x.kind == .pi && (x.name == "marker" || x.name == "start") && piName x.data == some nm then
        return some k
      if x.kind == .elem && !(x.is "template") then todo := todo ++ x.kids.reverse
  return none

/-- The end (exclusive) of the range of the `start` processing instruction at `pos` in
`kids`: after the `end` that closes it, or the end of the list. -/
def startRangeEnd (dom : Array DNode) (kids : Array Nat) (pos : Nat) : Nat := Id.run do
  let mut depth := 1
  for i in [pos + 1:kids.size] do
    let x := dom[kids[i]!]!
    if x.kind == .pi && x.name == "start" then depth := depth + 1
    else if x.kind == .pi && x.name == "end" then
      depth := depth - 1
      if depth == 0 then return i + 1
  return kids.size

/-- The patch of a closed `template for` element `t` (see the section comment). -/
def patchFor (t : Nat) : P Unit := do
  let tb ← get
  -- a page or frame load runs scripts as the parser reaches them; this parser does not pause
  -- for them, so a patch here would remove a script before it runs
  -- (template-for-scripting-nested.html): only fragments, and documents with `templateFor`
  if tb.ctx.isNone && !tb.templateFor then return
  let tn := tb.dom[t]!
  if !(tn.is "template") then return
  -- `shadowrootmode` takes precedence (template-for-superseded-by-shadowrootmode.html)
  if tn.attrs.any (·.1 == "shadowrootmode") then return
  let some nm := (tn.attrs.find? (·.1 == "for")).map (·.2) | return
  if nm == "" then return
  let some par := tn.parent | return
  -- the body element of the document (not a fragment's context): the html element
  let scope := match tb.ctx, tb.dom[par]!.parent with
    | none, some h => if tb.dom[par]!.is "body" && tb.dom[h]!.is "html" && tb.dom[h]!.parent == some 0 then h else par
    | _, _ => par
  let some m := findMarker tb.dom scope nm | return
  detach t
  let tb ← get
  let some mp := tb.dom[m]!.parent | return
  let kids := tb.dom[mp]!.kids
  let some pos := kids.findIdx? (· == m) | return
  let stop := if tb.dom[m]!.name == "marker" then pos + 1 else startRangeEnd tb.dom kids pos
  let before := kids[stop]?
  for k in kids.extract pos stop do detach k
  let content := (← get).dom[t]!.kids
  for k in content do
    detach k
    insertAt mp before k

def impliedNames : List String := ["dd", "dt", "li", "optgroup", "option", "p", "rb", "rp", "rt", "rtc"]
def impliedThoroughNames : List String :=
  impliedNames ++ ["caption", "colgroup", "tbody", "td", "tfoot", "th", "thead", "tr"]

/-- Generate implied end tags (§13.2.6.3); `except` is a name that is not popped. -/
def genImplied (thorough : Bool := false) (except : String := "") : P Unit := do
  for _ in [0:(← get).stack.size] do
    let n ← curNode
    if n.isAny (if thorough then impliedThoroughNames else impliedNames) && n.name != except then popCur
    else return

def closeP : P Unit := do
  if ← hasNamed "p" .button then
    genImplied false "p"
    if !(← curNode).is "p" then perr "end-tag-implied-p"
    popUntil (·.is "p")

def clearToContext (names : List String) : P Unit := do
  for _ in [0:(← get).stack.size] do
    let n ← curNode
    if n.isAny names || n.isAny ["template", "html"] then return
    popCur

/-! ## List of active formatting elements -/

def sameEl (a b : DNode) : Bool :=
  a.ns == b.ns && a.name == b.name && a.attrs.size == b.attrs.size && a.attrs.all (fun x => b.attrs.contains x)

def afePush (id : Nat) : P Unit := modify fun tb =>
  let n := tb.dom[id]!
  let ms : List Nat := Id.run do
    let mut r : List Nat := []
    let mut i := tb.afe.size
    for _ in [0:tb.afe.size] do
      if i == 0 then break
      i := i - 1
      match tb.afe[i]! with
      | none => break
      | some e => if sameEl tb.dom[e]! n then r := i :: r
    return r
  let afe := match ms with
    | k :: _ => if ms.length ≥ 3 then arrRemove tb.afe k else tb.afe
    | [] => tb.afe
  { tb with afe := afe.push (some id) }

def clearAfeToMarker : P Unit := do
  for _ in [0:(← get).afe.size] do
    let tb ← get
    match tb.afe.back? with
    | none => return
    | some e =>
      set { tb with afe := tb.afe.pop }
      if e.isNone then return

/-- The entry after the last marker that is an `a`-like element named `nm`. -/
def afeFind (tb : TB) (nm : String) : Option (Nat × Nat) := Id.run do
  let mut i := tb.afe.size
  for _ in [0:tb.afe.size] do
    if i == 0 then break
    i := i - 1
    match tb.afe[i]! with
    | none => return none
    | some e => if tb.dom[e]!.is nm then return some (i, e)
  return none

def reconstructAfe : P Unit := do
  let tb ← get
  let n := tb.afe.size
  if n == 0 then return
  match tb.afe[n - 1]! with
  | none => return
  | some e =>
    if tb.stack.contains e then return
    let mut i := n - 1
    for _ in [0:n] do
      if i == 0 then break
      match tb.afe[i - 1]! with
      | none => break
      | some e2 => if tb.stack.contains e2 then break else i := i - 1
    for k in [i:n] do
      match (← get).afe[k]! with
      | none => pure ()
      | some e3 =>
        let nd := (← get).dom[e3]!
        let id ← insertElement nd.ns nd.name nd.attrs
        modify fun tb => { tb with afe := tb.afe.set! k (some id) }

/-- "Any other end tag" of the in body mode. -/
def anyOtherEnd (name : String) : P Unit := do
  let tb ← get
  let mut i := tb.stack.size
  for _ in [0:tb.stack.size] do
    if i == 0 then break
    i := i - 1
    let id := tb.stack[i]!
    let n := tb.dom[id]!
    if n.is name then
      genImplied false name
      if (← get).stack.back? != some id then perr "end-tag-mismatch"
      popUntilId id
      return
    else if isSpecial n then
      perr "unexpected-end-tag"
      return

def cloneEl (id : Nat) : P Nat := do
  let n ← getN id
  newNode { kind := .elem, ns := n.ns, name := n.name, attrs := n.attrs }

/-- The adoption agency algorithm (§13.2.6.4.7). -/
def adoption (subject : String) : P Unit := do
  let tb0 ← get
  let cn := tb0.dom[tb0.stack.back?.getD 0]!
  if cn.is subject && !(tb0.afe.contains tb0.stack.back?) then
    popCur
    return
  for _ in [0:8] do
    let tb ← get
    match afeFind tb subject with
    | none => anyOtherEnd subject; return
    | some (feA, fe) =>
    match tb.stack.findIdx? (· == fe) with
    | none =>
      perr "adoption-formatting-element-not-open"
      modify fun tb => { tb with afe := arrRemove tb.afe feA }
      return
    | some feS =>
    -- in scope?
    let mut inScope := true
    for j in [feS + 1:tb.stack.size] do
      if defaultBoundary tb.dom[tb.stack[j]!]! then inScope := false
    if !inScope then perr "adoption-formatting-element-not-in-scope"; return
    let notCurrent := tb.stack.back? != some fe
    let mut fbS : Option Nat := none
    for j in [feS + 1:tb.stack.size] do
      if fbS.isNone && isSpecial tb.dom[tb.stack[j]!]! then fbS := some j
    -- All reads of `tb` come first: a state still in use here would make
    -- `perr` copy the error list.
    let stackSize := tb.stack.size
    let fbCommon := fbS.map fun fbi => (fbi, tb.stack[fbi]!, tb.stack[feS - 1]!)
    if notCurrent then perr "adoption-formatting-element-not-current"
    match fbCommon with
    | none =>
      popUntilId fe
      modify fun tb => { tb with afe := tb.afe.filter (· != some fe) }
      return
    | some (fbi, fb, common) =>
    let mut bookmark := feA
    let mut nodeIdx := fbi
    let mut last := fb
    let mut counter := 0
    for _ in [0:stackSize + 1] do
      counter := counter + 1
      if nodeIdx == 0 then break
      nodeIdx := nodeIdx - 1
      let st ← get
      let nodeId := st.stack[nodeIdx]!
      if nodeId == fe then break
      let afeIdx := st.afe.findIdx? (· == some nodeId)
      if counter > 3 then
        match afeIdx with
        | some k =>
          modify fun tb => { tb with afe := arrRemove tb.afe k }
          if k < bookmark then bookmark := bookmark - 1
        | none => pure ()
      let afeIdx := (← get).afe.findIdx? (· == some nodeId)
      match afeIdx with
      | none => modify fun tb => { tb with stack := arrRemove tb.stack nodeIdx }
      | some k =>
        let nw ← cloneEl nodeId
        modify fun tb => { tb with afe := tb.afe.set! k (some nw), stack := tb.stack.set! nodeIdx nw }
        if last == fb then bookmark := k + 1
        detach last
        insertAt nw none last
        last := nw
    detach last
    let (par, before) ← appropriatePlace (some common)
    insertAt par before last
    let nw ← cloneEl fe
    moveKids fb nw
    insertAt fb none nw
    -- list of active formatting elements
    let st ← get
    match st.afe.findIdx? (· == some fe) with
    | some k =>
      let bm := if k < bookmark then bookmark - 1 else bookmark
      modify fun tb => { tb with afe := arrInsert (arrRemove tb.afe k) bm (some nw) }
    | none => modify fun tb => { tb with afe := arrInsert tb.afe (min bookmark tb.afe.size) (some nw) }
    -- stack of open elements
    let st ← get
    match st.stack.findIdx? (· == fe) with
    | some k => modify fun tb => { tb with stack := arrRemove tb.stack k }
    | none => pure ()
    let st ← get
    match st.stack.findIdx? (· == fb) with
    | some k => modify fun tb => { tb with stack := arrInsert tb.stack (k + 1) nw }
    | none => pure ()

/-! ## Reset the insertion mode -/

def resetMode : P Unit := do
  let tb ← get
  let n := tb.stack.size
  let mut m : Mode := .inBody
  for k in [0:n] do
    let i := n - 1 - k
    let last := (i == 0)
    let nd := match tb.ctx with
      | some c => if last then tb.dom[c]! else tb.dom[tb.stack[i]!]!
      | none => tb.dom[tb.stack[i]!]!
    let r : Option Mode :=
      if (nd.is "td" || nd.is "th") && !last then some .inCell
      else if nd.is "tr" then some .inRow
      else if nd.isAny ["tbody", "thead", "tfoot"] then some .inTableBody
      else if nd.is "caption" then some .inCaption
      else if nd.is "colgroup" then some .inColumnGroup
      else if nd.is "table" then some .inTable
      else if nd.is "template" then some (tb.tmodes.back?.getD .inTemplate)
      else if nd.is "head" && !last then some .inHead
      else if nd.is "body" then some .inBody
      else if nd.is "frameset" then some .inFrameset
      else if nd.is "html" then some (if tb.headPtr.isNone then .beforeHead else .afterHead)
      else none
    match r with
    | some mm =>
      m := mm
      break
    | none => pure ()
  setMode m

/-! ## Foreign content tables -/

def svgTagNames : List String :=
  ["altGlyph", "altGlyphDef", "altGlyphItem", "animateColor", "animateMotion", "animateTransform", "clipPath",
   "feBlend", "feColorMatrix", "feComponentTransfer", "feComposite", "feConvolveMatrix", "feDiffuseLighting",
   "feDisplacementMap", "feDistantLight", "feDropShadow", "feFlood", "feFuncA", "feFuncB", "feFuncG", "feFuncR",
   "feGaussianBlur", "feImage", "feMerge", "feMergeNode", "feMorphology", "feOffset", "fePointLight",
   "feSpecularLighting", "feSpotLight", "feTile", "feTurbulence", "foreignObject", "glyphRef", "linearGradient",
   "radialGradient", "textPath"]

def svgAttrNames : List String :=
  ["attributeName", "attributeType", "baseFrequency", "baseProfile", "calcMode", "clipPathUnits",
   "diffuseConstant", "edgeMode", "filterUnits", "glyphRef", "gradientTransform", "gradientUnits",
   "kernelMatrix", "kernelUnitLength", "keyPoints", "keySplines", "keyTimes", "lengthAdjust",
   "limitingConeAngle", "markerHeight", "markerUnits", "markerWidth", "maskContentUnits", "maskUnits",
   "numOctaves", "pathLength", "patternContentUnits", "patternTransform", "patternUnits", "pointsAtX",
   "pointsAtY", "pointsAtZ", "preserveAlpha", "preserveAspectRatio", "primitiveUnits", "refX", "refY",
   "repeatCount", "repeatDur", "requiredExtensions", "requiredFeatures", "specularConstant",
   "specularExponent", "spreadMethod", "startOffset", "stdDeviation", "stitchTiles", "surfaceScale",
   "systemLanguage", "tableValues", "targetX", "targetY", "textLength", "viewBox", "viewTarget",
   "xChannelSelector", "yChannelSelector", "zoomAndPan"]

def adjustName (tbl : List String) (n : String) : String := (tbl.find? (fun s => lowerStr s == n)).getD n

/-- A name table with each key lowered once. `adjustName` lowers the whole table for
each name, which was 36% of the frame of a page with a large SVG. -/
def loweredNames (tbl : List String) : List (String × String) := tbl.map (fun s => (lowerStr s,s))
def adjustLowered (tbl : List (String × String)) (n : String) : String :=
  ((tbl.find? (fun entry => entry.1 == n)).map Prod.snd).getD n

theorem adjustLowered_eq (tbl : List String) (n : String) :
    adjustLowered (loweredNames tbl) n = adjustName tbl n := by
  induction tbl with
  | nil => rfl
  | cons head rest ih =>
    unfold adjustLowered adjustName loweredNames at *
    simp only [List.map_cons,List.find?_cons]
    cases h : lowerStr head == n with
    | true => simp
    | false => simpa using ih

def svgTagLowered : List (String × String) := loweredNames svgTagNames
def svgAttrLowered : List (String × String) := loweredNames svgAttrNames

def fontBreakoutAttr (attrs : List (String × String)) : Bool :=
  attrs.any (fun a => a.1 == "color" || a.1 == "face" || a.1 == "size")

def breakoutTags : List String :=
  ["b", "big", "blockquote", "body", "br", "center", "code", "dd", "div", "dl", "dt", "em", "embed", "h1", "h2",
   "h3", "h4", "h5", "h6", "head", "hr", "i", "img", "li", "listing", "menu", "meta", "nobr", "ol", "p", "pre",
   "ruby", "s", "small", "span", "strong", "strike", "sub", "sup", "table", "tt", "u", "ul", "var"]

/-! ## Insertion modes -/

def mergeAttrs (id : Nat) (attrs : List (String × String)) : P Unit :=
  modN id fun n => { n with attrs := attrs.foldl (fun a x => if a.any (·.1 == x.1) then a else a.push x) n.attrs }

def genericRaw (name : String) (attrs : List (String × String)) (st : TS) : P Unit := do
  let _ ← insertHtml name attrs
  modify fun tb => { tb with tk := { tb.tk with st }, orig := tb.mode, mode := .text }

def setAck : P Unit := modify fun tb => { tb with ack := true }

/-- The public identifier prefixes of the quirks mode list of the "initial"
insertion mode (§13.2.6.4.1), lowercased. -/
def quirkyPrefixes : List String :=
  ["+//silmaril//dtd html pro v0r11 19970101//",
   "-//as//dtd html 3.0 aswedit + extensions//",
   "-//advasoft ltd//dtd html 3.0 aswedit + extensions//",
   "-//ietf//dtd html 2.0 level 1//",
   "-//ietf//dtd html 2.0 level 2//",
   "-//ietf//dtd html 2.0 strict level 1//",
   "-//ietf//dtd html 2.0 strict level 2//",
   "-//ietf//dtd html 2.0 strict//",
   "-//ietf//dtd html 2.0//",
   "-//ietf//dtd html 2.1e//",
   "-//ietf//dtd html 3.0//",
   "-//ietf//dtd html 3.2 final//",
   "-//ietf//dtd html 3.2//",
   "-//ietf//dtd html 3//",
   "-//ietf//dtd html level 0//",
   "-//ietf//dtd html level 1//",
   "-//ietf//dtd html level 2//",
   "-//ietf//dtd html level 3//",
   "-//ietf//dtd html strict level 0//",
   "-//ietf//dtd html strict level 1//",
   "-//ietf//dtd html strict level 2//",
   "-//ietf//dtd html strict level 3//",
   "-//ietf//dtd html strict//",
   "-//ietf//dtd html//",
   "-//metrius//dtd metrius presentational//",
   "-//microsoft//dtd internet explorer 2.0 html strict//",
   "-//microsoft//dtd internet explorer 2.0 html//",
   "-//microsoft//dtd internet explorer 2.0 tables//",
   "-//microsoft//dtd internet explorer 3.0 html strict//",
   "-//microsoft//dtd internet explorer 3.0 html//",
   "-//microsoft//dtd internet explorer 3.0 tables//",
   "-//netscape comm. corp.//dtd html//",
   "-//netscape comm. corp.//dtd strict html//",
   "-//o'reilly and associates//dtd html 2.0//",
   "-//o'reilly and associates//dtd html extended 1.0//",
   "-//o'reilly and associates//dtd html extended relaxed 1.0//",
   "-//sq//dtd html 2.0 hotmetal + extensions//",
   "-//softquad software//dtd hotmetal pro 6.0::19990601::extensions to html 4.0//",
   "-//softquad//dtd hotmetal pro 4.0::19971010::extensions to html 4.0//",
   "-//spyglass//dtd html 2.0 extended//",
   "-//sun microsystems corp.//dtd hotjava html//",
   "-//sun microsystems corp.//dtd hotjava strict html//",
   "-//w3c//dtd html 3 1995-03-24//",
   "-//w3c//dtd html 3.2 draft//",
   "-//w3c//dtd html 3.2 final//",
   "-//w3c//dtd html 3.2//",
   "-//w3c//dtd html 3.2s draft//",
   "-//w3c//dtd html 4.0 frameset//",
   "-//w3c//dtd html 4.0 transitional//",
   "-//w3c//dtd html experimental 19960712//",
   "-//w3c//dtd html experimental 970421//",
   "-//w3c//dtd w3 html//",
   "-//w3o//dtd w3 html 3.0//",
   "-//webtechs//dtd mozilla html 2.0//",
   "-//webtechs//dtd mozilla html//"]

/-- The DOCTYPE token conditions that set the Document to quirks mode
(§13.2.6.4.1); identifiers are compared ASCII case-insensitively. -/
def doctypeQuirks (name pub sys : Option String) (fq : Bool) : Bool :=
  let p := (pub.map lowerStr).getD ""
  let hasPub := pub.isSome
  let sysEmpty := (sys.getD "").isEmpty
  fq || name != some "html"
    || (hasPub && (p == "-//w3o//dtd w3 html strict 3.0//en//" || p == "-/w3c/dtd html 4.0 transitional/en" || p == "html"))
    || (sys.map lowerStr) == some "http://www.ibm.com/data/dtd/v11/ibmxhtml1-transitional.dtd"
    || (hasPub && quirkyPrefixes.any (fun x => p.startsWith x))
    || (hasPub && sysEmpty && (p.startsWith "-//w3c//dtd html 4.01 frameset//" || p.startsWith "-//w3c//dtd html 4.01 transitional//"))

def initialH (tok : Token) : P Act := do
  match tok with
  | .char c =>
    if isTreeWs c then return .done else
    modify fun tb => { tb with quirks := true }
    perr "expected-doctype-but-got-chars"
    setMode .beforeHtml
    return .reprocess
  | .comment d => insertComment d (some 0); return .done
  | .doctype name pub sys fq =>
    if name != some "html" || pub.isSome || (sys.isSome && sys != some "about:legacy-compat") then
      perr "unexpected-doctype"
    let q := doctypeQuirks name pub sys fq
    let id ← newNode { kind := .doctype, name := name.getD "", pubId := pub.getD "", sysId := sys.getD "" }
    insertAt 0 none id
    modify fun tb => { tb with quirks := q }
    setMode .beforeHtml
    return .done
  | _ =>
    modify fun tb => { tb with quirks := true }
    perr "expected-doctype-but-got-other"
    setMode .beforeHtml
    return .reprocess

def beforeHtmlH (tok : Token) : P Act := do
  let anything : P Act := do
    let _ ← insertHtml "html"
    setMode .beforeHead
    return .reprocess
  match tok with
  | .doctype .. => perr "unexpected-doctype"; return .done
  | .comment d => insertComment d (some 0); return .done
  | .char c => if isTreeWs c then return .done else anything
  | .startTag "html" attrs _ =>
    let _ ← insertHtml "html" attrs
    setMode .beforeHead
    return .done
  | .endTag n =>
    if ["head", "body", "html", "br"].contains n then anything
    else perr "unexpected-end-tag"; return .done
  | _ => anything

def beforeHeadH (tok : Token) : P Act := do
  let anything : P Act := do
    let id ← insertHtml "head"
    modify fun tb => { tb with headPtr := some id }
    setMode .inHead
    return .reprocess
  match tok with
  | .char c => if isTreeWs c then return .done else anything
  | .comment d => insertComment d; return .done
  | .doctype .. => perr "unexpected-doctype"; return .done
  | .startTag "html" _ _ => return .via .inBody
  | .startTag "head" attrs _ =>
    let id ← insertHtml "head" attrs
    modify fun tb => { tb with headPtr := some id }
    setMode .inHead
    return .done
  | .endTag n =>
    if ["head", "body", "html", "br"].contains n then anything
    else perr "unexpected-end-tag"; return .done
  | _ => anything

def inHeadH (tok : Token) : P Act := do
  let anything : P Act := do
    popCur
    setMode .afterHead
    return .reprocess
  match tok with
  | .char c => if isTreeWs c then insertChar c; return .done else anything
  | .comment d => insertComment d; return .done
  | .doctype .. => perr "unexpected-doctype"; return .done
  | .startTag n attrs _ =>
    if n == "html" then return .via .inBody
    else if ["base", "basefont", "bgsound", "link", "meta"].contains n then
      let _ ← insertHtml n attrs
      popCur
      setAck
      return .done
    else if n == "title" then genericRaw n attrs .rcdata; return .done
    else if n == "noscript" then
      if (← get).scripting then genericRaw n attrs .rawtext; return .done
      let _ ← insertHtml n attrs
      setMode .inHeadNoscript
      return .done
    else if n == "noframes" || n == "style" then genericRaw n attrs .rawtext; return .done
    else if n == "script" then genericRaw n attrs .scriptData; return .done
    else if n == "template" then
      let _ ← insertHtml n attrs
      modify fun tb => { tb with afe := tb.afe.push none, framesetOk := false, mode := .inTemplate,
                                  tmodes := tb.tmodes.push .inTemplate }
      return .done
    else if n == "head" then perr "unexpected-head"; return .done
    else anything
  | .endTag n =>
    if n == "head" then
      popCur
      setMode .afterHead
      return .done
    else if n == "template" then
      if !(← hasOnStack (·.is "template")) then perr "unexpected-end-tag"; return .done
      genImplied true
      if !(← curNode).is "template" then perr "unclosed-element-in-template"
      let tb ← get
      let closing := (lastIdx tb (·.is "template")).map (tb.stack[·]!)
      popUntil (·.is "template")
      clearAfeToMarker
      modify fun tb => { tb with tmodes := tb.tmodes.pop }
      resetMode
      if let some t := closing then patchFor t
      return .done
    else if n == "body" || n == "html" || n == "br" then anything
    else perr "unexpected-end-tag"; return .done
  | _ => anything

def inHeadNoscriptH (tok : Token) : P Act := do
  let anything : P Act := do
    perr "unexpected-token-in-noscript"
    popCur
    setMode .inHead
    return .reprocess
  match tok with
  | .doctype .. => perr "unexpected-doctype"; return .done
  | .startTag "html" _ _ => return .via .inBody
  | .endTag "noscript" => popCur; setMode .inHead; return .done
  | .char c => if isTreeWs c then return .via .inHead else anything
  | .comment _ => return .via .inHead
  | .startTag n _ _ =>
    if ["basefont", "bgsound", "link", "meta", "noframes", "style"].contains n then return .via .inHead
    else if n == "head" || n == "noscript" then perr "unexpected-start-tag"; return .done
    else anything
  | .endTag n => if n == "br" then anything else perr "unexpected-end-tag"; return .done
  | _ => anything

def afterHeadH (tok : Token) : P Act := do
  let anything : P Act := do
    let _ ← insertHtml "body"
    -- whatwg/html 83c0aa8: the frameset-ok flag is "ok" again when body is implied
    modify fun tb => { tb with framesetOk := true }
    setMode .inBody
    return .reprocess
  match tok with
  | .char c => if isTreeWs c then insertChar c; return .done else anything
  | .comment d => insertComment d; return .done
  | .doctype .. => perr "unexpected-doctype"; return .done
  | .startTag n attrs _ =>
    if n == "html" then return .via .inBody
    else if n == "body" then
      let _ ← insertHtml "body" attrs
      modify fun tb => { tb with framesetOk := false, mode := .inBody }
      return .done
    else if n == "frameset" then
      let _ ← insertHtml "frameset" attrs
      setMode .inFrameset
      return .done
    else if ["base", "basefont", "bgsound", "link", "meta", "noframes", "script", "style", "template", "title"].contains n then
      perr "unexpected-start-tag-in-head"
      let tb ← get
      match tb.headPtr with
      | none => return .done
      | some h =>
        modify fun tb => { tb with stack := tb.stack.push h }
        let act ← inHeadH tok
        -- act is .done for these tags except `genericRaw`, which already set the mode
        modify fun tb => { tb with stack := tb.stack.filter (· != h) }
        let _ := act
        return .done
    else if n == "head" then perr "unexpected-head"; return .done
    else anything
  | .endTag n =>
    if n == "template" then return .via .inHead
    else if n == "body" || n == "html" || n == "br" then anything
    else perr "unexpected-end-tag"; return .done
  | _ => anything

def textH (tok : Token) : P Act := do
  match tok with
  | .char c => insertChar c; return .done
  | .eof =>
    perr "eof-in-text"
    popCur
    modify fun tb => { tb with mode := tb.orig }
    return .reprocess
  | .endTag _ =>
    popCur
    modify fun tb => { tb with mode := tb.orig }
    return .done
  | _ => return .done

def allowedAtEnd : List String :=
  ["dd", "dt", "li", "optgroup", "option", "p", "rb", "rp", "rt", "rtc", "tbody", "td", "tfoot", "th", "thead", "tr",
   "body", "html"]

def checkUnclosed : P Unit := do
  if ← hasOnStack (fun n => !(n.isAny allowedAtEnd)) then perr "unclosed-elements"

def isVoidInBody (n : String) : Bool := ["area", "br", "embed", "img", "keygen", "wbr"].contains n

def inBodyH (tok : Token) : P Act := do
  match tok with
  | .pi .. => return .done  -- `process` dispatches a PI token as a comment token
  | .char c =>
    if c == '\x00' then perr "unexpected-null-character"; return .done
    reconstructAfe
    insertChar c
    if !isTreeWs c then modify fun tb => { tb with framesetOk := false }
    return .done
  | .comment d => insertComment d; return .done
  | .doctype .. => perr "unexpected-doctype"; return .done
  | .eof =>
    let tb ← get
    if !tb.tmodes.isEmpty then return .via .inTemplate
    checkUnclosed
    modify fun tb => { tb with done := true }
    return .done
  | .startTag n0 attrs sc =>
    let n := if n0 == "image" then "img" else n0
    if n0 == "image" then perr "image-start-tag"
    if n == "html" then
      perr "unexpected-html-start-tag"
      if !(← hasOnStack (·.is "template")) then
        let tb ← get
        match tb.stack[0]? with
        | some h => mergeAttrs h attrs
        | none => pure ()
      return .done
    else if ["base", "basefont", "bgsound", "link", "meta", "noframes", "script", "style", "template", "title"].contains n then
      return .via .inHead
    else if n == "body" then
      perr "unexpected-body-start-tag"
      let tb ← get
      match tb.stack[1]? with
      | some b =>
        if tb.dom[b]!.is "body" && !(← hasOnStack (·.is "template")) then
          modify fun tb => { tb with framesetOk := false }
          mergeAttrs b attrs
      | none => pure ()
      return .done
    else if n == "frameset" then
      perr "unexpected-frameset-start-tag"
      let tb ← get
      match tb.stack[1]? with
      | some b =>
        if tb.dom[b]!.is "body" && tb.framesetOk then
          detach b
          modify fun tb => { tb with stack := tb.stack.extract 0 1 }
          let _ ← insertHtml "frameset" attrs
          setMode .inFrameset
      | none => pure ()
      return .done
    else if ["address", "article", "aside", "blockquote", "center", "details", "dialog", "dir", "div", "dl",
        "fieldset", "figcaption", "figure", "footer", "header", "hgroup", "main", "menu", "nav", "ol", "p",
        "search", "section", "summary", "ul"].contains n then
      closeP
      let _ ← insertHtml n attrs
      return .done
    else if ["h1", "h2", "h3", "h4", "h5", "h6"].contains n then
      closeP
      if (← curNode).isAny ["h1", "h2", "h3", "h4", "h5", "h6"] then
        perr "nested-heading"
        popCur
      let _ ← insertHtml n attrs
      return .done
    else if n == "pre" || n == "listing" then
      closeP
      let _ ← insertHtml n attrs
      modify fun tb => { tb with skipLF := true, framesetOk := false }
      return .done
    else if n == "form" then
      let tb ← get
      if tb.formPtr.isSome && !(← parsingTemplate) then
        perr "unexpected-form-start-tag"
        return .done
      closeP
      let id ← insertHtml n attrs
      if !(← parsingTemplate) then modify fun tb => { tb with formPtr := some id }
      return .done
    else if n == "li" || n == "dd" || n == "dt" then
      modify fun tb => { tb with framesetOk := false }
      let tb ← get
      let mut i := tb.stack.size
      for _ in [0:tb.stack.size] do
        if i == 0 then break
        i := i - 1
        let nd := tb.dom[tb.stack[i]!]!
        let hit := if n == "li" then nd.is "li" else nd.is "dd" || nd.is "dt"
        if hit then
          genImplied false nd.name
          if (← curNode).name != nd.name then perr "unclosed-element-before-list-item"
          popUntil (·.is nd.name)
          break
        else if isSpecial nd && !nd.isAny ["address", "div", "p"] then break
      closeP
      let _ ← insertHtml n attrs
      return .done
    else if n == "plaintext" then
      closeP
      let _ ← insertHtml n attrs
      modify fun tb => { tb with tk := { tb.tk with st := .plaintext } }
      return .done
    else if n == "button" then
      if ← hasNamed "button" .default then
        perr "nested-button"
        genImplied
        popUntil (·.is "button")
      reconstructAfe
      let _ ← insertHtml n attrs
      modify fun tb => { tb with framesetOk := false }
      return .done
    else if n == "a" then
      let tb ← get
      match afeFind tb "a" with
      | some (_, e) =>
        perr "nested-a"
        adoption "a"
        modify fun tb => { tb with afe := tb.afe.filter (· != some e), stack := tb.stack.filter (· != e) }
      | none => pure ()
      reconstructAfe
      let id ← insertHtml n attrs
      afePush id
      return .done
    else if ["b", "big", "code", "em", "font", "i", "s", "small", "strike", "strong", "tt", "u"].contains n then
      reconstructAfe
      let id ← insertHtml n attrs
      afePush id
      return .done
    else if n == "nobr" then
      reconstructAfe
      if ← hasNamed "nobr" .default then
        perr "nested-nobr"
        adoption "nobr"
        reconstructAfe
      let id ← insertHtml n attrs
      afePush id
      return .done
    else if n == "applet" || n == "marquee" || n == "object" then
      reconstructAfe
      let _ ← insertHtml n attrs
      modify fun tb => { tb with afe := tb.afe.push none, framesetOk := false }
      return .done
    else if n == "table" then
      if !(← get).quirks then closeP
      let _ ← insertHtml n attrs
      modify fun tb => { tb with framesetOk := false, mode := .inTable }
      return .done
    else if isVoidInBody n then
      reconstructAfe
      let _ ← insertHtml n attrs
      popCur
      setAck
      modify fun tb => { tb with framesetOk := false }
      return .done
    else if n == "input" then
      if ← ctxIsSelect then perr "unexpected-input-in-select"; return .done
      if ← hasNamed "select" .default then
        perr "unexpected-input-in-select"
        popUntil (·.is "select")
      reconstructAfe
      let _ ← insertHtml n attrs
      popCur
      setAck
      if !(attrs.any (fun a => a.1 == "type" && lowerStr a.2 == "hidden")) then
        modify fun tb => { tb with framesetOk := false }
      return .done
    else if n == "param" || n == "source" || n == "track" then
      let _ ← insertHtml n attrs
      popCur
      setAck
      return .done
    else if n == "hr" then
      closeP
      if ← hasNamed "select" .default then
        genImplied
        if (← hasNamed "option" .default) || (← hasNamed "optgroup" .default) then perr "unexpected-hr-in-option"
      let _ ← insertHtml n attrs
      popCur
      setAck
      modify fun tb => { tb with framesetOk := false }
      return .done
    else if n == "textarea" then
      let _ ← insertHtml n attrs
      modify fun tb => { tb with skipLF := true, framesetOk := false, tk := { tb.tk with st := .rcdata },
                                  orig := tb.mode, mode := .text }
      return .done
    else if n == "xmp" then
      closeP
      reconstructAfe
      modify fun tb => { tb with framesetOk := false }
      genericRaw n attrs .rawtext
      return .done
    else if n == "iframe" then
      modify fun tb => { tb with framesetOk := false }
      genericRaw n attrs .rawtext
      return .done
    else if n == "noembed" || (n == "noscript" && (← get).scripting) then genericRaw n attrs .rawtext; return .done
    else if n == "select" then
      -- the customizable select content model: there is no "in select" mode
      if ← ctxIsSelect then perr "unexpected-select-in-select"; return .done
      if ← hasNamed "select" .default then
        perr "unexpected-select-in-select"
        popUntil (·.is "select")
        return .done
      reconstructAfe
      let _ ← insertHtml n attrs
      modify fun tb => { tb with framesetOk := false }
      return .done
    else if n == "option" then
      if ← hasNamed "select" .default then
        genImplied false "optgroup"
        if ← hasNamed "option" .default then perr "unexpected-option-in-option"
      else if (← curNode).is "option" then popCur
      reconstructAfe
      let _ ← insertHtml n attrs
      return .done
    else if n == "optgroup" then
      if ← hasNamed "select" .default then
        genImplied
        if (← hasNamed "option" .default) || (← hasNamed "optgroup" .default) then perr "unexpected-optgroup-in-option"
      else if (← curNode).is "option" then popCur
      reconstructAfe
      let _ ← insertHtml n attrs
      return .done
    else if n == "rb" || n == "rtc" then
      if ← hasNamed "ruby" .default then
        genImplied
        if !(← curNode).is "ruby" then perr "unclosed-in-ruby"
      let _ ← insertHtml n attrs
      return .done
    else if n == "rp" || n == "rt" then
      if ← hasNamed "ruby" .default then
        genImplied false "rtc"
        if !(← curNode).isAny ["ruby", "rtc"] then perr "unclosed-in-ruby"
      let _ ← insertHtml n attrs
      return .done
    else if n == "math" || n == "svg" then
      reconstructAfe
      let ns := if n == "math" then NS.math else NS.svg
      let ats := if n == "math" then attrs.map (fun a => (if a.1 == "definitionurl" then "definitionURL" else a.1, a.2))
        else attrs.map (fun a => (adjustLowered svgAttrLowered a.1, a.2))
      let _ ← insertElement ns n ats.toArray
      if sc then
        popCur
        setAck
      return .done
    else if ["caption", "col", "colgroup", "frame", "head", "tbody", "td", "tfoot", "th", "thead", "tr"].contains n then
      perr "unexpected-start-tag"
      return .done
    else
      reconstructAfe
      let _ ← insertHtml n attrs
      return .done
  | .endTag n =>
    if n == "body" then
      if !(← hasNamed "body" .default) then perr "unexpected-end-tag"; return .done
      checkUnclosed
      setMode .afterBody
      return .done
    else if n == "html" then
      if !(← hasNamed "body" .default) then perr "unexpected-end-tag"; return .done
      checkUnclosed
      setMode .afterBody
      return .reprocess
    else if n == "template" then return .via .inHead
    else if ["address", "article", "aside", "blockquote", "button", "center", "details", "dialog", "dir", "div",
        "dl", "fieldset", "figcaption", "figure", "footer", "header", "hgroup", "listing", "main", "menu", "nav",
        "ol", "pre", "search", "section", "select", "summary", "ul"].contains n then
      if !(← hasNamed n .default) then perr "unexpected-end-tag"; return .done
      genImplied
      if !(← curNode).is n then perr "end-tag-mismatch"
      popUntil (·.is n)
      return .done
    else if n == "form" then
      if !(← parsingTemplate) then
        let tb ← get
        let node := tb.formPtr
        modify fun tb => { tb with formPtr := none }
        match node with
        | none => perr "unexpected-end-tag"; return .done
        | some f =>
          let inScope ← hasScope (fun _ => false) .default
          let _ := inScope
          -- the form element must be in scope
          let tb ← get
          let mut ok := false
          let mut i := tb.stack.size
          for _ in [0:tb.stack.size] do
            if i == 0 then break
            i := i - 1
            if tb.stack[i]! == f then
              ok := true
              break
            if defaultBoundary tb.dom[tb.stack[i]!]! then break
          if !ok then perr "unexpected-end-tag"; return .done
          genImplied
          if tb.stack.back? != some f then perr "end-tag-mismatch"
          modify fun tb => { tb with stack := tb.stack.filter (· != f) }
          return .done
      else
        if !(← hasNamed "form" .default) then perr "unexpected-end-tag"; return .done
        genImplied
        if !(← curNode).is "form" then perr "end-tag-mismatch"
        popUntil (·.is "form")
        return .done
    else if n == "p" then
      if !(← hasNamed "p" .button) then
        perr "unexpected-end-tag-p"
        let _ ← insertHtml "p"
        pure ()
      closeP
      return .done
    else if n == "li" then
      if !(← hasNamed "li" .listItem) then perr "unexpected-end-tag"; return .done
      genImplied false "li"
      if !(← curNode).is "li" then perr "end-tag-mismatch"
      popUntil (·.is "li")
      return .done
    else if n == "dd" || n == "dt" then
      if !(← hasNamed n .default) then perr "unexpected-end-tag"; return .done
      genImplied false n
      if !(← curNode).is n then perr "end-tag-mismatch"
      popUntil (·.is n)
      return .done
    else if ["h1", "h2", "h3", "h4", "h5", "h6"].contains n then
      if !(← hasScope (·.isAny ["h1", "h2", "h3", "h4", "h5", "h6"]) .default) then
        perr "unexpected-end-tag"
        return .done
      genImplied
      if !(← curNode).is n then perr "end-tag-mismatch"
      popUntil (·.isAny ["h1", "h2", "h3", "h4", "h5", "h6"])
      return .done
    else if ["a", "b", "big", "code", "em", "font", "i", "nobr", "s", "small", "strike", "strong", "tt", "u"].contains n then
      adoption n
      return .done
    else if n == "applet" || n == "marquee" || n == "object" then
      if !(← hasNamed n .default) then perr "unexpected-end-tag"; return .done
      genImplied
      if !(← curNode).is n then perr "end-tag-mismatch"
      popUntil (·.is n)
      clearAfeToMarker
      return .done
    else if n == "br" then
      perr "end-tag-br"
      reconstructAfe
      let _ ← insertHtml "br"
      popCur
      modify fun tb => { tb with framesetOk := false }
      return .done
    else
      anyOtherEnd n
      return .done

def foreignH (tok : Token) : P Act := do
  match tok with
  | .pi .. => return .done  -- `process` dispatches a PI token as a comment token
  | .char c =>
    if c == '\x00' then
      perr "unexpected-null-character"
      insertChar '�'
    else
      insertChar c
      if !isTreeWs c then modify fun tb => { tb with framesetOk := false }
    return .done
  | .comment d => insertComment d; return .done
  | .doctype .. => perr "unexpected-doctype"; return .done
  | .startTag n attrs sc =>
    if breakoutTags.contains n || (n == "font" && fontBreakoutAttr attrs) then
      perr "unexpected-html-element-in-foreign-content"
      for _ in [0:(← get).stack.size] do
        let tb ← get
        match tb.stack.back? with
        | none => break
        | some i =>
          let nd := tb.dom[i]!
          if nd.ns == .html || mathTextIP nd || htmlIP nd then break
          popCur
      -- "according to the rules ... corresponding to the current insertion mode in
      -- HTML content": not the dispatcher, whose adjusted current node may still be
      -- a foreign context element (fragment case)
      return .via (← get).mode
    else
      let cn ← adjustedCur
      let ns := cn.ns
      let name := if ns == .svg then adjustLowered svgTagLowered n else n
      let ats := if ns == .svg then attrs.map (fun a => (adjustLowered svgAttrLowered a.1, a.2))
        else attrs.map (fun a => (if a.1 == "definitionurl" then "definitionURL" else a.1, a.2))
      let _ ← insertElement ns name ats.toArray
      if sc then
        popCur
        setAck
      return .done
  | .endTag n =>
    if n == "br" || n == "p" then
      perr "unexpected-html-element-in-foreign-content"
      for _ in [0:(← get).stack.size] do
        let tb ← get
        match tb.stack.back? with
        | none => break
        | some i =>
          let nd := tb.dom[i]!
          if nd.ns == .html || mathTextIP nd || htmlIP nd then break
          popCur
      return .via (← get).mode
    let tb ← get
    let top := tb.dom[tb.stack.back?.getD 0]!
    if top.ns == .svg && top.name == "script" && n == "script" then
      popCur
      return .done
    if lowerStr top.name != n then perr "end-tag-mismatch"
    let mut i := tb.stack.size
    for _ in [0:tb.stack.size] do
      if i == 0 then break
      i := i - 1
      if i == 0 then return .done
      let nd := tb.dom[tb.stack[i]!]!
      if lowerStr nd.name == n then
        popUntilId tb.stack[i]!
        return .done
      let below := tb.dom[tb.stack[i - 1]!]!
      if below.ns == .html then return .via tb.mode
    return .done
  | .eof => return .done

def tableStartContext : List String := ["table", "template", "html"]

def inTableH (tok : Token) : P Act := do
  let anything : P Act := do
    perr "foster-parenting"
    modify fun tb => { tb with foster := true }
    let a ← inBodyH tok
    -- "process using the rules for in head" happens while foster parenting is on
    let a ← match a with
      | .via .inHead => inHeadH tok
      | a => pure a
    modify fun tb => { tb with foster := false }
    return a
  match tok with
  | .pi .. => return .done  -- `process` dispatches a PI token as a comment token
  | .char _ =>
    if (← curNode).isAny ["table", "tbody", "template", "tfoot", "thead", "tr"] then
      modify fun tb => { tb with pend := #[], orig := tb.mode, mode := .inTableText }
      return .reprocess
    else anything
  | .comment d => insertComment d; return .done
  | .doctype .. => perr "unexpected-doctype"; return .done
  | .startTag n attrs _ =>
    if n == "caption" then
      clearToContext ["table"]
      modify fun tb => { tb with afe := tb.afe.push none }
      let _ ← insertHtml n attrs
      setMode .inCaption
      return .done
    else if n == "colgroup" then
      clearToContext ["table"]
      let _ ← insertHtml n attrs
      setMode .inColumnGroup
      return .done
    else if n == "col" then
      clearToContext ["table"]
      let _ ← insertHtml "colgroup"
      setMode .inColumnGroup
      return .reprocess
    else if n == "tbody" || n == "tfoot" || n == "thead" then
      clearToContext ["table"]
      let _ ← insertHtml n attrs
      setMode .inTableBody
      return .done
    else if n == "td" || n == "th" || n == "tr" then
      clearToContext ["table"]
      let _ ← insertHtml "tbody"
      setMode .inTableBody
      return .reprocess
    else if n == "table" then
      perr "unexpected-table-in-table"
      if !(← hasNamed "table" .table) then return .done
      popUntil (·.is "table")
      resetMode
      return .reprocess
    else if n == "style" || n == "script" || n == "template" then return .via .inHead
    else if n == "input" then
      if attrs.any (fun a => a.1 == "type" && lowerStr a.2 == "hidden") then
        perr "unexpected-hidden-input-in-table"
        let _ ← insertHtml n attrs
        popCur
        setAck
        return .done
      else anything
    else if n == "form" then
      perr "unexpected-form-in-table"
      let pt ← parsingTemplate
      if (← get).formPtr.isSome && !pt then return .done
      let id ← insertHtml n attrs
      if !pt then modify fun tb => { tb with formPtr := some id }
      popCur
      return .done
    else anything
  | .endTag n =>
    if n == "table" then
      if !(← hasNamed "table" .table) then perr "unexpected-end-tag"; return .done
      popUntil (·.is "table")
      resetMode
      return .done
    else if ["body", "caption", "col", "colgroup", "html", "tbody", "td", "tfoot", "th", "thead", "tr"].contains n then
      perr "unexpected-end-tag"
      return .done
    else if n == "template" then return .via .inHead
    else anything
  | .eof => return .via .inBody

def inTableTextH (tok : Token) : P Act := do
  match tok with
  | .char c =>
    if c == '\x00' then perr "unexpected-null-character"
    else modify fun tb => { tb with pend := tb.pend.push c }
    return .done
  | _ =>
    let tb ← get
    if tb.pend.any (fun c => !isTreeWs c) then
      perr "foster-parenting-text"
      modify fun tb => { tb with foster := true }
      for c in tb.pend do
        reconstructAfe
        insertChar c
        modify fun tb => { tb with framesetOk := false }
      modify fun tb => { tb with foster := false }
    else
      for c in tb.pend do insertChar c
    modify fun tb => { tb with pend := #[], mode := tb.orig }
    return .reprocess

def inCaptionH (tok : Token) : P Act := do
  let closeCaption : P Bool := do
    if !(← hasNamed "caption" .table) then perr "unexpected-end-tag"; return false
    genImplied
    if !(← curNode).is "caption" then perr "end-tag-mismatch"
    popUntil (·.is "caption")
    clearAfeToMarker
    setMode .inTable
    return true
  match tok with
  | .endTag "caption" => let _ ← closeCaption; return .done
  | .startTag n _ _ =>
    if ["caption", "col", "colgroup", "tbody", "td", "tfoot", "th", "thead", "tr"].contains n then
      return (if ← closeCaption then .reprocess else .done)
    else return .via .inBody
  | .endTag n =>
    if n == "table" then return (if ← closeCaption then .reprocess else .done)
    else if ["body", "col", "colgroup", "html", "tbody", "td", "tfoot", "th", "thead", "tr"].contains n then
      perr "unexpected-end-tag"
      return .done
    else return .via .inBody
  | _ => return .via .inBody

def inColumnGroupH (tok : Token) : P Act := do
  let anything : P Act := do
    if !(← curNode).is "colgroup" then perr "unexpected-token"; return .done
    popCur
    setMode .inTable
    return .reprocess
  match tok with
  | .pi .. => return .done  -- `process` dispatches a PI token as a comment token
  | .char c => if isTreeWs c then insertChar c; return .done else anything
  | .comment d => insertComment d; return .done
  | .doctype .. => perr "unexpected-doctype"; return .done
  | .startTag n attrs _ =>
    if n == "html" then return .via .inBody
    else if n == "col" then
      let _ ← insertHtml n attrs
      popCur
      setAck
      return .done
    else if n == "template" then return .via .inHead
    else anything
  | .endTag n =>
    if n == "colgroup" then
      if !(← curNode).is "colgroup" then perr "unexpected-end-tag"; return .done
      popCur
      setMode .inTable
      return .done
    else if n == "col" then perr "unexpected-end-tag"; return .done
    else if n == "template" then return .via .inHead
    else anything
  | .eof => return .via .inBody

def inTableBodyH (tok : Token) : P Act := do
  match tok with
  | .startTag n attrs _ =>
    if n == "tr" then
      clearToContext ["tbody", "tfoot", "thead"]
      let _ ← insertHtml n attrs
      setMode .inRow
      return .done
    else if n == "th" || n == "td" then
      perr "unexpected-cell-in-table-body"
      clearToContext ["tbody", "tfoot", "thead"]
      let _ ← insertHtml "tr"
      setMode .inRow
      return .reprocess
    else if ["caption", "col", "colgroup", "tbody", "tfoot", "thead"].contains n then
      if !(← hasScope (·.isAny ["tbody", "thead", "tfoot"]) .table) then perr "unexpected-start-tag"; return .done
      clearToContext ["tbody", "tfoot", "thead"]
      popCur
      setMode .inTable
      return .reprocess
    else return .via .inTable
  | .endTag n =>
    if n == "tbody" || n == "tfoot" || n == "thead" then
      if !(← hasNamed n .table) then perr "unexpected-end-tag"; return .done
      clearToContext ["tbody", "tfoot", "thead"]
      popCur
      setMode .inTable
      return .done
    else if n == "table" then
      if !(← hasScope (·.isAny ["tbody", "thead", "tfoot"]) .table) then perr "unexpected-end-tag"; return .done
      clearToContext ["tbody", "tfoot", "thead"]
      popCur
      setMode .inTable
      return .reprocess
    else if ["body", "caption", "col", "colgroup", "html", "td", "th", "tr"].contains n then
      perr "unexpected-end-tag"
      return .done
    else return .via .inTable
  | _ => return .via .inTable

def inRowH (tok : Token) : P Act := do
  let closeRow : P Bool := do
    if !(← hasNamed "tr" .table) then perr "unexpected-end-tag"; return false
    clearToContext ["tr"]
    popCur
    setMode .inTableBody
    return true
  match tok with
  | .startTag n attrs _ =>
    if n == "th" || n == "td" then
      clearToContext ["tr"]
      let _ ← insertHtml n attrs
      setMode .inCell
      modify fun tb => { tb with afe := tb.afe.push none }
      return .done
    else if ["caption", "col", "colgroup", "tbody", "tfoot", "thead", "tr"].contains n then
      return (if ← closeRow then .reprocess else .done)
    else return .via .inTable
  | .endTag n =>
    if n == "tr" then let _ ← closeRow; return .done
    else if n == "table" then return (if ← closeRow then .reprocess else .done)
    else if n == "tbody" || n == "tfoot" || n == "thead" then
      if !(← hasNamed n .table) then perr "unexpected-end-tag"; return .done
      return (if ← closeRow then .reprocess else .done)
    else if ["body", "caption", "col", "colgroup", "html", "td", "th"].contains n then
      perr "unexpected-end-tag"
      return .done
    else return .via .inTable
  | _ => return .via .inTable

def closeCell : P Unit := do
  genImplied
  if !(← curNode).isAny ["td", "th"] then perr "end-tag-mismatch"
  popUntil (·.isAny ["td", "th"])
  clearAfeToMarker
  setMode .inRow

def inCellH (tok : Token) : P Act := do
  match tok with
  | .endTag n =>
    if n == "td" || n == "th" then
      if !(← hasNamed n .table) then perr "unexpected-end-tag"; return .done
      genImplied
      if !(← curNode).is n then perr "end-tag-mismatch"
      popUntil (·.is n)
      clearAfeToMarker
      setMode .inRow
      return .done
    else if ["body", "caption", "col", "colgroup", "html"].contains n then
      perr "unexpected-end-tag"
      return .done
    else if ["table", "tbody", "tfoot", "thead", "tr"].contains n then
      if !(← hasNamed n .table) then perr "unexpected-end-tag"; return .done
      closeCell
      return .reprocess
    else return .via .inBody
  | .startTag n _ _ =>
    if ["caption", "col", "colgroup", "tbody", "td", "tfoot", "th", "thead", "tr"].contains n then
      if !(← hasScope (·.isAny ["td", "th"]) .table) then perr "unexpected-start-tag"; return .done
      closeCell
      return .reprocess
    else return .via .inBody
  | _ => return .via .inBody

def inTemplateH (tok : Token) : P Act := do
  let switch (m : Mode) : P Act := do
    modify fun tb => { tb with tmodes := (tb.tmodes.pop).push m, mode := m }
    return .reprocess
  match tok with
  | .pi .. => return .done  -- `process` dispatches a PI token as a comment token
  | .char _ | .comment _ | .doctype .. => return .via .inBody
  | .startTag n _ _ =>
    if ["base", "basefont", "bgsound", "link", "meta", "noframes", "script", "style", "template", "title"].contains n then
      return .via .inHead
    else if ["caption", "colgroup", "tbody", "tfoot", "thead"].contains n then switch .inTable
    else if n == "col" then switch .inColumnGroup
    else if n == "tr" then switch .inTableBody
    else if n == "td" || n == "th" then switch .inRow
    else switch .inBody
  | .endTag n =>
    if n == "template" then return .via .inHead
    else perr "unexpected-end-tag"; return .done
  | .eof =>
    if !(← hasOnStack (·.is "template")) then
      modify fun tb => { tb with done := true }
      return .done
    perr "eof-in-template"
    popUntil (·.is "template")
    clearAfeToMarker
    modify fun tb => { tb with tmodes := tb.tmodes.pop }
    resetMode
    return .reprocess

def afterBodyH (tok : Token) : P Act := do
  match tok with
  | .char c => if isTreeWs c then return .via .inBody else
    perr "unexpected-char-after-body"
    setMode .inBody
    return .reprocess
  | .comment d =>
    let tb ← get
    insertComment d (tb.stack[0]?)
    return .done
  | .doctype .. => perr "unexpected-doctype"; return .done
  | .startTag "html" _ _ => return .via .inBody
  | .endTag "html" =>
    if (← get).ctx.isSome then perr "unexpected-end-tag"; return .done  -- fragment case
    setMode .afterAfterBody; return .done
  | .eof => modify fun tb => { tb with done := true }; return .done
  | _ =>
    perr "unexpected-token-after-body"
    setMode .inBody
    return .reprocess

def afterAfterBodyH (tok : Token) : P Act := do
  match tok with
  | .comment d => insertComment d (some 0); return .done
  | .doctype .. => return .via .inBody
  | .char c => if isTreeWs c then return .via .inBody else
    perr "unexpected-char-after-body"
    setMode .inBody
    return .reprocess
  | .startTag "html" _ _ => return .via .inBody
  | .eof => modify fun tb => { tb with done := true }; return .done
  | _ =>
    perr "unexpected-token-after-body"
    setMode .inBody
    return .reprocess

def inFramesetH (tok : Token) : P Act := do
  match tok with
  | .pi .. => return .done  -- `process` dispatches a PI token as a comment token
  | .char c =>
    if isTreeWs c then insertChar c else perr "unexpected-char-in-frameset"
    return .done
  | .comment d => insertComment d; return .done
  | .doctype .. => perr "unexpected-doctype"; return .done
  | .startTag n attrs _ =>
    if n == "html" then return .via .inBody
    else if n == "frameset" then let _ ← insertHtml n attrs; return .done
    else if n == "frame" then
      let _ ← insertHtml n attrs
      popCur
      setAck
      return .done
    else if n == "noframes" then return .via .inHead
    else perr "unexpected-start-tag-in-frameset"; return .done
  | .endTag n =>
    if n == "frameset" then
      if (← get).stack.size ≤ 1 then perr "unexpected-end-tag"; return .done
      popCur
      if !(← curNode).is "frameset" then setMode .afterFrameset
      return .done
    else perr "unexpected-end-tag"; return .done
  | .eof =>
    if (← get).stack.size > 1 then perr "eof-in-frameset"
    modify fun tb => { tb with done := true }
    return .done

def afterFramesetH (tok : Token) : P Act := do
  match tok with
  | .pi .. => return .done  -- `process` dispatches a PI token as a comment token
  | .char c =>
    if isTreeWs c then insertChar c else perr "unexpected-char-after-frameset"
    return .done
  | .comment d => insertComment d; return .done
  | .doctype .. => perr "unexpected-doctype"; return .done
  | .startTag n _ _ =>
    if n == "html" then return .via .inBody
    else if n == "noframes" then return .via .inHead
    else perr "unexpected-start-tag"; return .done
  | .endTag n =>
    if n == "html" then setMode .afterAfterFrameset; return .done
    else perr "unexpected-end-tag"; return .done
  | .eof => modify fun tb => { tb with done := true }; return .done

def afterAfterFramesetH (tok : Token) : P Act := do
  match tok with
  | .comment d => insertComment d (some 0); return .done
  | .doctype .. => return .via .inBody
  | .char c => if isTreeWs c then return .via .inBody else perr "unexpected-char"; return .done
  | .startTag n _ _ =>
    if n == "html" then return .via .inBody
    else if n == "noframes" then return .via .inHead
    else perr "unexpected-start-tag"; return .done
  | .eof => modify fun tb => { tb with done := true }; return .done
  | _ => perr "unexpected-token"; return .done

def handler (m : Mode) (tok : Token) : P Act :=
  match m with
  | .initial => initialH tok
  | .beforeHtml => beforeHtmlH tok
  | .beforeHead => beforeHeadH tok
  | .inHead => inHeadH tok
  | .inHeadNoscript => inHeadNoscriptH tok
  | .afterHead => afterHeadH tok
  | .inBody => inBodyH tok
  | .text => textH tok
  | .inTable => inTableH tok
  | .inTableText => inTableTextH tok
  | .inCaption => inCaptionH tok
  | .inColumnGroup => inColumnGroupH tok
  | .inTableBody => inTableBodyH tok
  | .inRow => inRowH tok
  | .inCell => inCellH tok
  | .inTemplate => inTemplateH tok
  | .afterBody => afterBodyH tok
  | .inFrameset => inFramesetH tok
  | .afterFrameset => afterFramesetH tok
  | .afterAfterBody => afterAfterBodyH tok
  | .afterAfterFrameset => afterAfterFramesetH tok

/-- The tree construction dispatcher (§13.2.6.1). -/
def useHtmlRules (tb : TB) (tok : Token) : Bool :=
  match adjustedIdx tb with
  | none => true
  | some i =>
    let n := tb.dom[i]!
    if n.ns == .html then true
    else match tok with
      | .eof => true
      | .startTag nm _ _ =>
        if mathTextIP n && nm != "mglyph" && nm != "malignmark" then true
        else if n.ns == .math && n.name == "annotation-xml" && nm == "svg" then true
        else htmlIP n
      | .char _ => mathTextIP n || htmlIP n
      | _ => false

def dispatch : Nat → Option Mode → Token → P Unit
  | 0, _, _ => pure ()
  | f + 1, force, tok => do
    let tb ← get
    let act ← match force with
      | some m => handler m tok
      | none => if useHtmlRules tb tok then handler tb.mode tok else foreignH tok
    match act with
    | .done => pure ()
    | .reprocess => dispatch f none tok
    | .via m => dispatch f (some m) tok

/-- Process one token: the LF after `pre`, the self-closing flag. -/
def process (tok : Token) : P Unit := do
  let tb ← get
  if tb.skipLF then
    modify fun tb => { tb with skipLF := false }
    match tok with
    | .char '\n' => return
    | _ => pure ()
  modify fun tb => { tb with ack := false }
  match tok with
  | .pi t d =>
    modify fun tb => { tb with piTarget := some t }
    dispatch 32 none (.comment d)
    modify fun tb => { tb with piTarget := none }
  | _ => dispatch 32 none tok
  match tok with
  | .startTag _ _ true =>
    if !(← get).ack then perr "non-void-html-element-start-tag-with-trailing-solidus"
  | _ => pure ()

/-! ## Driver and output -/

inductive HNode where
  | element (ns : NS) (name : String) (attrs : List (String × String)) (kids : List HNode)
  | text (s : String)
  | comment (s : String)
  /-- A processing instruction: target and data. -/
  | pi (target data : String)

structure Parsed where
  children : List HNode
  errors : Array String

def buildTree (dom : Array DNode) : Nat → Nat → List HNode
  | 0, _ => []
  | f + 1, id =>
    let n := dom[id]!
    n.kids.toList.filterMap fun k =>
      let c := dom[k]!
      match c.kind with
      | .text => some (HNode.text c.data)
      | .comment => some (HNode.comment c.data)
      | .pi => some (HNode.pi c.name c.data)
      | .elem => some (HNode.element c.ns c.name c.attrs.toList (buildTree dom f k))
      | .doc | .doctype => none

/-- From `i`, the end of the characters that the tokenizer emits one by one
with no other effect (no NUL; no `<` when `lt`, no `&` when `amp`), and whether
all of them are ASCII white space, given `ws` so far. -/
def plainRunEnd (inp : Array Char) (amp lt : Bool) : Nat → Nat → Bool → Nat × Bool
  | 0, i, ws => (i, ws)
  | f + 1, i, ws =>
    if h : i < inp.size then
      let c := inp[i]
      if c == '\x00' || (lt && c == '<') || (amp && c == '&') then (i, ws)
      else plainRunEnd inp amp lt f (i + 1) (ws && isTreeWs c)
    else (i, ws)

/-- `s` with the characters of `inp` from `i` to `e` appended. -/
def pushRange (inp : Array Char) (s : String) : Nat → Nat → String
  | 0, _ => s
  | f + 1, i => pushRange inp (s.push inp[i]!) f (i + 1)

/-- A run of plain characters in one step, when the last child of the current
node is a text node. The result is the state after the same characters one
token at a time through `Tok.pull` and `process`: the tokenizer only moves `pos`
for these characters (§13.2.5.1 to §13.2.5.5), and in "in body" and "text" each
one only appends to that text node (§13.2.6.4.7, §13.2.6.4.8), when the active
formatting elements need no reconstruction and foster parenting is off. In any
other case the state is unchanged, and the loop takes the token path. -/
def textRun (tb : TB) : TB :=
  let stops : Option (Bool × Bool) := match tb.tk.st with
    | .data | .rcdata => some (true, true)
    | .rawtext | .scriptData => some (false, true)
    | .plaintext => some (false, false)
    | _ => none
  let modeOk := match tb.mode with
    | .text => true
    | .inBody => match tb.afe.back? with
      | none | some none => true
      | some (some e) => tb.stack.contains e
    | _ => false
  match stops, tb.stack.back?, modeOk && !tb.skipLF && !tb.foster && tb.tk.out.isEmpty with
  | some (amp, lt), some par, true =>
    match tb.dom[par]!.kids.back? with
    | none => tb
    | some pv =>
      if par == 0 || tb.dom[pv]!.kind != .text || !useHtmlRules tb (.char 'x') then tb else
      let pos := tb.tk.pos
      let inp := tb.tk.inp
      let (e, ws) := plainRunEnd inp amp lt (inp.size - pos) pos true
      if e == pos then tb else
      { tb with
        dom := tb.dom.modify pv (fun n => { n with data := pushRange inp n.data (e - pos) pos })
        tk := { tb.tk with pos := e }
        ack := false
        framesetOk := tb.framesetOk && (ws || tb.mode != .inBody) }
  | _, _, _ => tb

def runAll : P Unit := do
  let n := (← get).tk.inp.size
  for _ in [0:3 * n + 100] do
    if (← get).done then break
    modify textRun
    let tb ← get
    let foreign := match adjustedIdx tb with
      | some i => tb.dom[i]!.ns != .html
      | none => false
    -- The tokenizer leaves the state while it runs: it is then unshared, so a
    -- token does not copy its fields, its buffers or its error list.
    let tk := tb.tk
    let tb := { tb with tk := default }
    let (tok, tk) := ({ tk with foreign }).pull
    set { tb with tk }
    process tok

/-- Parse a whole document (§13.2) and return the final parser state; its
`dom` is the document arena (index 0 is the Document). -/
def parseDocumentState (src : String) (scripting : Bool := false) (templateFor : Bool := false) : TB :=
  let inp := normalizeNewlines src
  let tb0 : TB := { tk := { inp }, errs := inputErrors inp, scripting, templateFor }
  (runAll.run tb0).2

/-- Parse a whole document (§13.2). -/
def parseHtml (src : String) : Parsed :=
  let tb := parseDocumentState src
  { children := buildTree tb.dom (tb.dom.size + 1) 0, errors := tb.errs ++ tb.tk.errs }

/-- The HTML fragment parsing algorithm (§13.4) for a context element with
namespace `ns` and local name `name`. Returns the final state and the arena
index of the root `html` element, whose children are the result. -/
def parseFragmentState (ns : NS) (name : String) (src : String) (scripting : Bool := false) : TB × Nat :=
  let inp := normalizeNewlines src
  let st : TS :=
    if ns != .html then .data
    else if name == "title" || name == "textarea" then .rcdata
    else if ["style", "xmp", "iframe", "noembed", "noframes"].contains name then .rawtext
    else if name == "script" then .scriptData
    else if name == "noscript" then (if scripting then .rawtext else .data)
    else if name == "plaintext" then .plaintext
    else .data
  -- arena: 0 Document, 1 root html, 2 the context element (not in the tree)
  let dom : Array DNode := #[{ kind := .doc, kids := #[1] }, { kind := .elem, name := "html", parent := some 0 },
    { kind := .elem, ns, name }]
  -- no appropriate end tag exists in the fragment case (§13.4 note): `lastStart` stays empty
  let tb0 : TB := { dom, stack := #[1], tk := { inp, st }, errs := inputErrors inp, scripting,
                    ctx := some 2, tmodes := if ns == .html && name == "template" then #[.inTemplate] else #[] }
  let ((), tb1) := resetMode.run tb0
  let ((), tb) := runAll.run tb1
  (tb, 1)

end L4Factoidal.HTML
