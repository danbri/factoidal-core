/-
L4Factoidal.WasmVM.Hosts.DomOps: the DOM operations of page scripts that keep state beyond
the arena: live ranges (DOM §5), the selection (Selection API), NodeIterator and
TreeWalker (DOM §6), and the CharacterData changes that move live ranges (DOM §4.10,
§4.11).

They are `node_query` ops from 100 (`Hosts.Page.serveExtra` sends them here, with the
page's DOM state): `n.query(id, op, s)` in prelude.js, so neither QuickJS-NG in WasmVM
nor BubblePopJS needs a new native. Each change of the tree is a typed `Hosts.Dom.Command`
(`exec`), recorded as every other change is, so a host that replays the commands gets the
same arena; the live ranges and iterators move with each command (`Command.live`). An op
that changes the tree answers a short string (a number, or nothing): the QuickJS guest's
first buffer holds it, so the import runs once.

Answers: "" or a number as text; errors are negative codes: -2 not a node or range, -4
HierarchyRequestError, -5 over a budget, -9 NotFoundError, -10 NotSupportedError, -13
InvalidNodeTypeError, -14 IndexSizeError, -15 WrongDocumentError, -16 InvalidStateError.
-/
import L4Factoidal.WasmVM.Hosts.Dom
import L4Factoidal.DOM.Reflect
import L4Factoidal.DOM.XPath.Evaluate
import L4Factoidal.DOM.XPath.Xslt
import L4Factoidal.DOM.XmlSerialize
import L4Factoidal.Rendering.CssSupports
import L4Factoidal.Rendering.CssValues.Declaration
import L4Factoidal.Rendering.ComputedGeneric
import L4Factoidal.Rendering.CssSheet
import L4Factoidal.Rendering.CssTyped
import L4Factoidal.Rendering.CssRegister
import L4Factoidal.HTML.FormSubmission
import L4Factoidal.HTML.FormTarget
import L4Factoidal.HTML.WindowOpen
import L4Factoidal.DOM.Editing.Keys
import L4Factoidal.DOM.Editing.TextControl
import L4Factoidal.DOM.Editing.TextKeys
import L4Factoidal.Rendering.Style
import L4Factoidal.DOM.Named
import L4Factoidal.DOM.CustomElements
import L4Factoidal.HTML.ScriptType
import L4Factoidal.DOM.ElementRef
import L4Factoidal.DOM.FormControls
import L4Factoidal.HTML.Dimension
import L4Factoidal.HTML.TextSelection
import L4Factoidal.DOM.FormValidity
import L4Factoidal.DOM.Focus
import L4Factoidal.DOM.Dialog
import L4Factoidal.HTML.CloseWatchers
import L4Factoidal.HTML.InnerText
import L4Factoidal.HTML.Sanitizer
import L4Factoidal.HTML.TrustedTypes
import L4Factoidal.HTML.ImageSource
import L4Factoidal.HTML.FormEntries
import L4Factoidal.HTML.ReferrerSource
import L4Factoidal.HTML.ProtocolHandler
import L4Factoidal.HTML.SessionHistory
import L4Factoidal.HTML.TableDom
import L4Factoidal.Rendering.Geometry
-- the computed role (WebScripts' `computed` action; an accessibility tree later)
import L4Factoidal.HTML.AccessibleRole

namespace L4Factoidal.WasmVM.Hosts.Dom
open L4Factoidal.DOM L4Factoidal.DOM.Range

def rangeErr : Range.Err → Int
  | .invalidNodeType => -13 | .indexSize => -14 | .wrongDocument => -15 | .notSupported => -10
  | .hierarchyRequest => -4 | .invalidState => -16 | .dom e => domErr e

/-- The most live ranges and NodeIterators a page may make. -/
def maxLive : Nat := 1048576

/-- An operation on the page's DOM state that may throw a DOM error code. -/
abbrev Op := StateT State (Except Int)

/-- Run command `c` on the arena (`Command.apply`, the algorithm of the import that
records it), move the live ranges and record it (`addCommand`). -/
def exec (c : Command) : Op Unit := do
  let s ← get
  match c.apply s.dom with
  | .error _ => throw (-4)
  | .ok d => match addCommand s c d with
    | (s', .values #[.i32 0]) => set s'
    | _ => throw (-5)

/-- A command that makes the node numbered as the arena's next node. -/
def make (f : Nat → Command) : Op Nat := do
  let r := (← get).dom.size
  exec (f r)
  return r

def dom : Op Dom := return (← get).dom

def liftR {α : Type} (x : Except Range.Err α) : Op α :=
  match x with
  | .ok a => pure a
  | .error e => throw (rangeErr e)

def getRange (id : Nat) : Op Rng := do
  match (← get).live.ranges[id]? with
  | some (some r) => pure r
  | _ => throw (-2)

def setRange (id : Nat) (r : Rng) : Op Unit :=
  modify fun s => { s with live := { s.live with ranges := s.live.ranges.set! id (some r) } }

/-- A new live range; its number. -/
def newRange (r : Rng) : Op Nat := do
  let s ← get
  if s.live.ranges.size + s.live.iters.size ≥ maxLive && s.live.free.isEmpty then throw (-5)
  let (live, k) := s.live.add r
  set { s with live }
  return k

def nodeArg (d : Dom) (k : Int) : Op Nat := fun s =>
  -- origin isolation (issue 518, C1): a node of a frame document this realm may not reach
  -- is no node (`nodeReachable`; one test of an empty array without frames)
  if k < 0 || k.toNat ≥ d.size || !nodeReachable s k.toNat then .error (-2) else .ok (k.toNat, s)

/-- Kind: security theorem (origin isolation, C1). Says: a node number an op takes through
`nodeArg` is one this realm may reach. -/
theorem nodeArg_reachable (d : Dom) (k : Int) (s s' : State) (n : Nat)
    (h : (nodeArg d k).run s = .ok (n, s')) : nodeReachable s n = true := by
  by_cases hc : (k < 0 || k.toNat ≥ d.size || !nodeReachable s k.toNat) = true
  · simp only [StateT.run, nodeArg, hc, ↓reduceIte, reduceCtorEq] at h
  · simp only [StateT.run, nodeArg, hc, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    cases hr : nodeReachable s k.toNat with
    | true => rfl
    | false => simp [hr] at hc

/-- The numbers of an op's string argument, separated by spaces. -/
def nums (q : String) : Array Int := ((q.splitOn " ").filterMap String.toInt?).toArray

def num (xs : Array Int) (i : Nat) : Int := xs.getD i 0

/-! ## CharacterData (DOM §4.10, §4.11) -/

/-- "Replace data" with its check (DOM §4.10 step 2). -/
def replaceData (n o k : Nat) (v : String) : Op Unit := do
  let d ← dom
  if !Dom.isCharacterData (d.get n) then throw (-2)
  if o > nodeLength d n then throw (-14)
  exec (.replaceData n o k v)

/-- "Split a Text node" (DOM §4.11). -/
def splitText (n o : Nat) : Op Nat := do
  let d ← dom
  if !Dom.isTextNode (d.get n) then throw (-2)
  if o > nodeLength d n then throw (-14)
  make (.splitText n o)

/-! ## Range algorithms (DOM §5.5) -/

def cloneOf (n : Nat) (deep : Bool) : Op Nat := make (.cloneNode n deep)
def setData (n : Nat) (v : String) : Op Unit := exec (.setTextContent n v)
def append (p c : Nat) : Op Unit := exec (.appendChild p c)
def newFragment (doc : Nat) : Op Nat := make (.createNode (2 + 16 * doc) "")

def removeNode (n : Nat) : Op Unit := do
  match ((← dom).get n).parent with
  | some p => exec (.removeChild p n)
  | none => pure ()

/-- The node document of `n` (a document is its own). -/
def docOf (d : Dom) (n : Nat) : Nat := if (d.get n).type == .document then n else (d.get n).doc

/-- Steps 5 and 6 of delete, 10 and 11 of extract: the boundary point the range collapses
to. -/
def collapsePoint (d : Dom) (r : Rng) : BP := Id.run do
  let sn := r.start.node
  let en := r.stop.node
  if d.isInclusiveAncestor sn en then return r.start
  let mut ref := sn
  for _ in [0:d.size + 1] do
    match (d.get ref).parent with
    | some p => if d.isInclusiveAncestor p en then break else ref := p
    | none => break
  return ⟨((d.get ref).parent).getD ref, indexOf d ref + 1⟩

/-- `deleteContents()` (DOM §5.5). -/
def deleteContents (rid : Nat) : Op Unit := do
  let r ← getRange rid
  if r.collapsed then return
  let d ← dom
  let (sn, so, en, eo) := (r.start.node, r.start.offset, r.stop.node, r.stop.offset)
  if sn == en && Dom.isCharacterData (d.get sn) then
    replaceData sn so (eo - so) ""
    return
  let toRemove := (d.treeOrder (commonAncestor d r) true).filter fun k =>
    contained d r k && !(((d.get k).parent).any (contained d r ·))
  let bp := collapsePoint d r
  if Dom.isCharacterData (d.get sn) then replaceData sn so (nodeLength d sn - so) ""
  for k in toRemove do removeNode k
  if Dom.isCharacterData (d.get en) then replaceData en 0 eo ""
  setRange rid ⟨bp, bp⟩

/-- The partially contained children of the common ancestor and its contained children
(extract and clone, steps 5 to 9). -/
def split (d : Dom) (r : Rng) : Op (Option Nat × Option Nat × Array Nat) := do
  let (sn, en) := (r.start.node, r.stop.node)
  let kids := (d.get (commonAncestor d r)).kids
  let first := if d.isInclusiveAncestor sn en then none else kids.find? (partiallyContained d r ·)
  let last := if d.isInclusiveAncestor en sn then none else kids.reverse.find? (partiallyContained d r ·)
  let inside := kids.filter (contained d r ·)
  if inside.any (fun k => (d.get k).type == .doctype) then throw (-4)
  return (first, last, inside)

/-- "Extract" a live range (DOM §5.5): the fragment, and the point the range collapses to
(the caller sets the range; a subrange is not live). `fuel` bounds the recursion by the
tree's depth. -/
def extractR : Nat → Rng → Op (Nat × BP)
  | 0, _ => throw (-5)
  | fuel + 1, r => do
    let d ← dom
    let frag ← newFragment (docOf d r.start.node)
    if r.collapsed then return (frag, r.start)
    let (sn, so, en, eo) := (r.start.node, r.start.offset, r.stop.node, r.stop.offset)
    if sn == en && Dom.isCharacterData (d.get sn) then
      let c ← cloneOf sn false
      setData c (substringUnits (d.get sn).data so (eo - so))
      append frag c
      replaceData sn so (eo - so) ""
      return (frag, r.start)
    let (first, last, inside) ← split d r
    let bp := collapsePoint d r
    if let some f := first then
      if Dom.isCharacterData (d.get f) then
        let len := nodeLength d sn
        let c ← cloneOf sn false
        setData c (substringUnits (d.get sn).data so (len - so))
        append frag c
        replaceData sn so (len - so) ""
      else
        let c ← cloneOf f false
        append frag c
        let (sub, _) ← extractR fuel ⟨⟨sn, so⟩, ⟨f, nodeLength d f⟩⟩
        append c sub
    for k in inside do append frag k
    if let some l := last then
      let d ← dom
      if Dom.isCharacterData (d.get l) then
        let c ← cloneOf en false
        setData c (substringUnits (d.get en).data 0 eo)
        append frag c
        replaceData en 0 eo ""
      else
        let c ← cloneOf l false
        append frag c
        let (sub, _) ← extractR fuel ⟨⟨l, 0⟩, ⟨en, eo⟩⟩
        append c sub
    return (frag, bp)

/-- "Clone the contents" of a range (DOM §5.5). -/
def cloneR : Nat → Rng → Op Nat
  | 0, _ => throw (-5)
  | fuel + 1, r => do
    let d ← dom
    let frag ← newFragment (docOf d r.start.node)
    if r.collapsed then return frag
    let (sn, so, en, eo) := (r.start.node, r.start.offset, r.stop.node, r.stop.offset)
    if sn == en && Dom.isCharacterData (d.get sn) then
      let c ← cloneOf sn false
      setData c (substringUnits (d.get sn).data so (eo - so))
      append frag c
      return frag
    let (first, last, inside) ← split d r
    if let some f := first then
      if Dom.isCharacterData (d.get f) then
        let c ← cloneOf sn false
        setData c (substringUnits (d.get sn).data so (nodeLength d sn - so))
        append frag c
      else
        let c ← cloneOf f false
        append frag c
        let sub ← cloneR fuel ⟨⟨sn, so⟩, ⟨f, nodeLength d f⟩⟩
        append c sub
    for k in inside do
      let c ← cloneOf k true
      append frag c
    if let some l := last then
      if Dom.isCharacterData (d.get l) then
        let c ← cloneOf en false
        setData c (substringUnits (d.get en).data 0 eo)
        append frag c
      else
        let c ← cloneOf l false
        append frag c
        let sub ← cloneR fuel ⟨⟨l, 0⟩, ⟨en, eo⟩⟩
        append c sub
    return frag

/-- `extractContents()`: extract, then the range collapses. -/
def extractContents (rid : Nat) : Op Nat := do
  let r ← getRange rid
  let (frag, bp) ← extractR ((← dom).size + 1) r
  if !r.collapsed then setRange rid ⟨bp, bp⟩
  return frag

/-- "Insert" `node` into a live range (DOM §5.5, `insertNode`). -/
def insertNode (rid node : Nat) : Op Unit := do
  let r ← getRange rid
  let d ← dom
  let sn := r.start.node
  let x := d.get sn
  if x.type == .pi || x.type == .comment || (Dom.isTextNode x && x.parent.isNone) || sn == node then throw (-4)
  let refNode := if Dom.isTextNode x then some sn else x.kids[r.start.offset]?
  let parent := match refNode with
    | none => sn
    | some k => ((d.get k).parent).getD sn
  match d.ensurePreInsertValidity node parent refNode [] with
  | .error e => throw (domErr e)
  | .ok () => pure ()
  let mut ref := refNode
  if Dom.isTextNode x then ref := some (← splitText sn r.start.offset)
  if ref == some node then ref := (← dom).nextSibling node
  if ((← dom).get node).parent.isSome then removeNode node
  let d ← dom
  let newOffset := (match ref with | none => nodeLength d parent | some k => indexOf d k) +
    (if (d.get node).type == .fragment then nodeLength d node else 1)
  exec (match ref with | none => .appendChild parent node | some k => .insertBefore parent node (some k))
  let r ← getRange rid
  if r.collapsed then setRange rid { r with stop := ⟨parent, newOffset⟩ }

/-- `surroundContents(newParent)` (DOM §5.5). -/
def surroundContents (rid np : Nat) : Op Unit := do
  let r ← getRange rid
  let d ← dom
  -- a non-Text node that is partially contained: an inclusive ancestor of one end only
  let ends := (chain d r.start.node) ++ (chain d r.stop.node)
  if ends.any (fun k => partiallyContained d r k && !Dom.isTextNode (d.get k)) then throw (-16)
  let t := (d.get np).type
  if t == .document || t == .doctype || t == .fragment then throw (-13)
  let frag ← extractContents rid
  if ((← dom).get np).kids.size > 0 then exec (.setTextContent np "")
  insertNode rid np
  append np frag
  setRange rid (← liftR (selectNode (← dom) np))

/-- `createContextualFragment(fragment)` (DOM Parsing, HTML document case). -/
def contextualFragment (rid : Nat) (src : String) : Op Nat := do
  let r ← getRange rid
  let d ← dom
  let sn := r.start.node
  let x := d.get sn
  let element : Option Nat :=
    if x.type == .element then some sn
    else if Dom.isTextNode x || x.type == .comment then (d.parentElement sn)
    else none
  let doc := docOf d sn
  let (ns, name) := match element with
    | some e =>
      let ex := d.get e
      if (d.get ex.doc).htmlDoc && ex.lname == "html" && ex.ns == some htmlNS then (htmlNS, "body")
      else (ex.ns.getD "", ex.lname)
    | none => (htmlNS, "body")
  -- The fragment is not the arena's next node (the parse's own nodes come first), so the
  -- command records the number that the parse answers.
  let kind := 13 + 16 * doc
  let data := ns ++ "\x00" ++ name ++ "\x00" ++ src
  match createKind d kind data with
  | (_, .ok frag) => exec (.createNode kind data frag); return frag
  | (_, .error e) => throw (domErr e)

/-! ## The selection (Selection API, w3c/selection-api) -/

/-- The document the current selection belongs to (`HostEdits.selectionDoc`; the page's is
node 0, a frame's document has its own, `useDoc`). -/
def selectionDocOf (s : State) : Nat := s.hostEdits.selectionDoc

def setSelection (rid : Option Nat) (dir : Nat) : Op Unit :=
  modify fun s => { s with selection := rid, selDirection := dir }

/-- The document that holds node `n`: the root of its tree when that is a document, else
the page's document (0). A frame's document is a root of its own in the arena. -/
def ownerDoc (d : Dom) (n : Nat) : Nat := Id.run do
  let mut cur := n
  for _ in [0:d.size + 1] do
    if cur ≥ d.size then return 0
    match (d.get cur).parent with
    | some p => cur := p
    | none => return if (d.get cur).type == .document then cur else 0
  return 0

/-- Make `doc`'s selection and editing flags the current ones (`HostEdits.selectionDoc`):
the current ones are kept for their document, and a document with none has no selection
and the initial flags. -/
def useDoc (s : State) (doc : Nat) : State :=
  let cur := s.hostEdits.selectionDoc
  if cur == doc then s else
  let kept := (s.hostEdits.docStates.filter (·.1 != cur)).push (cur, s.selection, s.selDirection, s.edit)
  let (sel, dir, fl) := match kept.find? (·.1 == doc) with
    | some (_, sel, dir, fl) => (sel, dir, fl)
    | none => (none, 0, {})
  { s with selection := sel, selDirection := dir, edit := fl,
           hostEdits := { s.hostEdits with selectionDoc := doc, docStates := kept.filter (·.1 != doc) } }

/-- After `useDoc s d`, `d` is the current document. -/
theorem useDoc_current (s : State) (d : Nat) : (useDoc s d).hostEdits.selectionDoc = d := by
  unfold useDoc
  dsimp only
  split
  · rename_i h; exact beq_iff_eq.mp h
  · split <;> rfl

/-- Anchor and focus of the selection's range: the start and end, swapped when backwards. -/
def anchorFocus (s : State) : Option (BP × BP) := do
  let rid ← s.selection
  let r ← (s.live.ranges[rid]?).join
  return if s.selDirection == 2 then (r.stop, r.start) else (r.start, r.stop)

/-- `collapse(node, offset)`: a new range at the point. -/
def selCollapse (node offset : Nat) : Op Unit := do
  let d ← dom
  liftR (checkPoint d node offset)
  if d.root node != selectionDocOf (← get) then return
  let rid ← newRange ⟨⟨node, offset⟩, ⟨node, offset⟩⟩
  setSelection (some rid) 0

/-- `extend(node, offset)` (Selection API §2). -/
def selExtend (node offset : Nat) : Op Unit := do
  let s ← get
  let some (anchor, _) := anchorFocus s | throw (-16)
  let d ← dom
  if d.root node != selectionDocOf (← get) then return
  liftR (checkPoint d node offset)
  let focus : BP := ⟨node, offset⟩
  let rng : Rng :=
    if d.root anchor.node != d.root node then ⟨focus, focus⟩
    else if position d anchor focus != .after then ⟨anchor, focus⟩ else ⟨focus, anchor⟩
  let rid ← newRange rng
  setSelection (some rid) (if d.root anchor.node == d.root node && position d focus anchor == .before then 2 else 1)

/-- `setBaseAndExtent(anchorNode, anchorOffset, focusNode, focusOffset)`. -/
def selSetBaseAndExtent (an ao fn fo : Nat) : Op Unit := do
  let d ← dom
  if ao > nodeLength d an || fo > nodeLength d fn then throw (-14)
  if d.root an != selectionDocOf (← get) || d.root fn != selectionDocOf (← get) then return
  let a : BP := ⟨an, ao⟩
  let f : BP := ⟨fn, fo⟩
  let back := position d f a == .before
  let rid ← newRange (if back then ⟨f, a⟩ else ⟨a, f⟩)
  setSelection (some rid) (if back then 2 else 1)

/-- `containsNode(node, allowPartialContainment)`. -/
def selContainsNode (s : State) (node : Nat) (partial_ : Bool) : Bool :=
  match s.selection.bind (fun k => (s.live.ranges[k]?).join) with
  | none => false
  | some r =>
    let d := s.dom
    if d.root node != selectionDocOf s || d.root r.start.node != d.root node then false else
    let first : BP := ⟨node, 0⟩
    let lastBP : BP := ⟨node, nodeLength d node⟩
    if partial_ then position d r.start lastBP != .after && position d r.stop first != .before
    else position d r.start first != .after && position d r.stop lastBP != .before

/-! ## The ops -/

/-- The ops that change the tree (`Hosts.Page` counts them as writes for layout reads). -/
def treeOps : List Nat := [112, 113, 114, 116, 119, 120, 149, 167]

/-- The op of an input's value (`169`): it writes unless it reads ("v"). -/
def valueOp : Nat := 169

def bpText (b : BP) : String := s!"{b.node} {b.offset}"

/-- The TreeWalker machine's answer: "d NODE" (or "d -1") when the method is done, else
"f NODE" and the machine's state, which the page gives back with the filter result. -/
def askText : Traversal.Ask → String
  | .done (some n) => s!"d {n}"
  | .done none => "d -1"
  | .filter w n =>
    let m := match w.method with
      | .parentNode => 0 | .firstChild => 1 | .lastChild => 2 | .previousSibling => 3
      | .nextSibling => 4 | .previousNode => 5 | .nextNode => 6
    s!"f {n} {m} {w.root} {w.whatToShow} {w.current} {w.node} {w.at_}"

/-- Sanitize the children of `root` (HTML §8.6.4) with the prepared configuration `c`: the
steps that `HTML.Sanitizer.plan` decides on the parsed tree, each run as a typed command
(`exec`), so it is recorded and the layout replay sees the same tree. A step names its
node; the node's parent is read when the step runs, because an element that was replaced
with its children has moved them. Then the tree is checked against the configuration and
the root is emptied when it does not conform (`HTML.Sanitizer.sanitizeChecked` is the same
on the arena alone, with the theorem `safe_output`). -/
def sanitizeM (root : Nat) (safe : Bool) (c : L4Factoidal.HTML.Sanitizer.Config) : Op Unit := do
  let steps := L4Factoidal.HTML.Sanitizer.plan (← dom) root c safe
  for st in steps do
    let d ← dom
    match st with
    | .remove n =>
      match (d.get n).parent with
      | some p => exec (.removeChild p n)
      | none => pure ()
    | .unwrap n =>
      match (d.get n).parent with
      | some p =>
        for k in (d.get n).kids do
          exec (.insertBefore p k (some n))
        exec (.removeChild p n)
      | none => pure ()
    | .dropAttr n ns l => exec (.removeAttributeNS n (ns.getD "") l)
  -- the check after the walk (`HTML.Sanitizer.conforms`): a root whose content does not
  -- conform to the configuration is emptied, so nothing the walk missed reaches the page
  let d ← dom
  if !L4Factoidal.HTML.Sanitizer.conforms d root c safe then
    for k in (d.get root).kids do
      exec (.removeChild root k)

/-- A name of the form `on` and one or more lower-case ASCII letters (the prelude's
`/^on[a-z]+$/`): the names an event handler content attribute can have. -/
def eventHandlerLike (name : String) : Bool :=
  let cs := name.toList
  cs.length ≥ 3 && cs.take 2 == ['o', 'n'] && (cs.drop 2).all fun c => 'a' ≤ c && c ≤ 'z'

#guard eventHandlerLike "onclick" && eventHandlerLike "onx" && !eventHandlerLike "on" &&
  !eventHandlerLike "onClick" && !eventHandlerLike "xon" && !eventHandlerLike "on-x" && !eventHandlerLike "one1"

/-- The mutation records (DOM §4.3.2) of a primitive change of the editing algorithms, from
the arena before (`b`) and after (`a`) it, in the order the DOM's algorithms queue them:
"insert" moves the nodes out of their old parent or fragment first (DOM §4.2.3 "remove"),
then adds them; `splitText` adds the new node, then replaces the data (DOM §4.11 step 7). -/
def primRecords (b a : Dom) : L4Factoidal.DOM.Editing.Prim → Array MutationRec
  | .insertBefore parent node _ =>
    let frag := (b.get node).type == .fragment
    let moved := if frag then (b.get node).kids else #[node]
    let out : Array MutationRec :=
      if frag then (if moved.isEmpty then #[] else #[{ kind := 0, target := node, removed := moved }])
      else match (b.get node).parent with
        | some op => #[{ kind := 0, target := op, removed := #[node], prev := b.previousSibling node, next := b.nextSibling node }]
        | none => #[]
    match moved[0]?, moved.back? with
    | some f, some l => out.push { kind := 0, target := parent, added := moved, prev := a.previousSibling f, next := a.nextSibling l }
    | _, _ => out
  | .remove parent node =>
    #[{ kind := 0, target := parent, removed := #[node], prev := b.previousSibling node, next := b.nextSibling node }]
  | .setAttr node name _ =>
    #[{ kind := 2, target := node, name, old := ((b.get node).attrs.find? (·.qname == name)).map (·.value) }]
  | .removeAttr node name =>
    match (b.get node).attrs.find? (·.qname == name) with
    | some x => #[{ kind := 2, target := node, name, old := some x.value }]
    | none => #[]
  | .replaceData node _ _ _ => #[{ kind := 1, target := node, old := some (b.get node).data }]
  | .splitText node _ r =>
    let data : MutationRec := { kind := 1, target := node, old := some (b.get node).data }
    match (a.get r).parent with
    | some p => #[{ kind := 0, target := p, added := #[r], prev := a.previousSibling r, next := a.nextSibling r }, data]
    | none => #[data]
  | _ => #[]

/-- The text of mutation records for the glue (op 157): one record a line (U+0001 between
them), fields separated by U+0000: the kind, the target, the added and the removed nodes
(numbers separated by spaces), the previous and next sibling (empty when none), the
attribute name, and the old value with a leading `=` (empty when none). -/
def mutationsText (rs : Array MutationRec) : String :=
  let nums := fun (xs : Array Nat) => " ".intercalate (xs.toList.map toString)
  let opt := fun (x : Option Nat) => match x with | some k => toString k | none => ""
  "\x01".intercalate (rs.toList.map fun r =>
    "\x00".intercalate [toString r.kind, toString r.target, nums r.added, nums r.removed, opt r.prev,
      opt r.next, r.name, match r.old with | some v => "=" ++ v | none => ""])

#guard mutationsText #[{ kind := 0, target := 3, added := #[5, 6], prev := some 4 },
    { kind := 2, target := 5, name := "style", old := some "" }] ==
  "0\x003\x005 6\x00\x004\x00\x00\x00\x012\x005\x00\x00\x00\x00\x00style\x00="

/-- Op `op` of `node_query` from 100, on the node or range number `id`, with argument `q`.

Ranges: 100 a new range of document `id` (its number); 101 the range: "startNode
startOffset endNode endOffset"; 102 set the start (`q` "1 node offset") or the end ("0 node
offset"); 103 `setStartBefore`, `setStartAfter`, `setEndBefore`, `setEndAfter` ("which
node", which 0 to 3); 104 `collapse` ("1" to the start); 105 `selectNode` ("0 node") or
`selectNodeContents` ("1 node"); 106 `compareBoundaryPoints` ("how sourceRange"); 107
`comparePoint` ("node offset"); 108 `isPointInRange` ("node offset", "1" or "0"); 109
`intersectsNode` ("node"); 110 `commonAncestorContainer`; 111 the stringifier; 112
`deleteContents` ("0", answers ""), `extractContents` ("1") and `cloneContents` ("2")
(the fragment); 113 `insertNode` ("node"); 114 `surroundContents` ("node"); 115
`cloneRange` (the new range); 116 `createContextualFragment` (`q` the markup; the
fragment); 117 a new range with the boundary points of `q` ("sn so en eo", checked as
`setStart` then `setEnd`); 118 range `id` can no longer be reached by the page (its slot
is free; not the selection's range).

CharacterData: 119 `replaceData` of node `id` ("offset count" U+0000 data); 120
`splitText` ("offset"; the new node).

NodeIterator: 130 a new iterator of root `id` ("whatToShow"); 131 the next node to filter
("next node beforeNode", next 1 or 0; "node beforeNode", or -1 none); 132 set the
reference ("node beforeNode"); 133 the reference ("node beforeNode"); 136 the node being
filtered ("node beforeNode", or "" for none); 137 it was accepted: it becomes the reference.
TreeWalker: 134 start method ("method root whatToShow", from current node `id`); 135 go on
("method root whatToShow current node at result") (`askText`).

Reflection (`DOM.Reflect`): 160 the getter of a row on element `id` ("row", and for a URL
U+0000 the document's URL); 161 the setter's decision ("row" U+0000 the converted value); 162 the rows
of the interface named `q`; 165 `CSS.supports` ("1" U+0000 property U+0000 value, or "0" U+0000 condition
text; "1" or "0"); 166 `CSS.escape`; 167 a reflected setter applied ("row" U+0000 the
converted value): the content attribute is set or removed by a command.

Selection: 140 "range direction", or -1 when empty; 141 `addRange` (range `id`); 142
`removeRange` (range `id`; -9 when it is not the selection's); 143 `removeAllRanges`; 144
`collapse` ("node offset"); 145 `collapseToStart` ("1") and `collapseToEnd` ("0"); 146
`extend` ("node offset"); 147 `setBaseAndExtent` ("an ao fn fo"); 148 `selectAllChildren`
("node"); 149 `deleteFromDocument`; 150 `containsNode` ("node partial", "1" or "0").

DOM and HTML decisions (read-only): 180 the value of the Window's named property `q` for
document `id` (`DOM.Named.answer`: "", "w" container, "e" element, or "c" elements); 181
whether `q` is a valid custom element name ("1" or "0"); 182 the elements a tree change at
node `id` reaches, in shadow-including tree order (`DOM.CustomElements`); 183 the kind of
script element `id` (`HTML.ScriptType`: "classic", "module", "importmap" or "data"); 184 the
element and 185 the elements that a reflecting IDL attribute of element `id` answers
(`DOM.ElementRef`: `q` is the content attribute, U+0000, the explicitly set element or
elements); 186 form owner, form elements, options, selected options, labels, labeled control
and selectedness (`DOM.FormControls.answer`); 187 the range and selection of `setRangeText`
(`HTML.TextSelection.answer`); 188 an input's typed value and constraint validation
(`DOM.FormValidity.answer`); 189 the node that `focus()` focuses (`DOM.Focus.answer`); 191
the text of `innerText` for collected items (`HTML.InnerText.answer`); 192 the methods of a
Sanitizer (`HTML.Sanitizer.answer`); 194 the decisions of Trusted Types
(`HTML.TrustedTypes.answer`); 195 the image source an `img` selects
(`HTML.ImageSource.answer`); 196 the entry list of a form (`HTML.FormEntries.answer`); 197
the session history (`HTML.SessionHistory.answer`); 199 the tables (`HTML.TableDom.answer`); 198
whether a protocol handler call may go on (`HTML.ProtocolHandler.answer`). One op changes the tree: 193 sanitizes the children of
node `id` (`sanitizeM`). Import maps (ops 138 and 159) and module scripts that a page script
inserts (op 139): 138 registers the import map of inline `importmap` script `id`, whose text is
`q` ("" or "S"/"T", U+0000, the error to report); 139 gives module script `id` to the session's
loader; 159 is `HTMLScriptElement.supports(q)`. -/
def domOpM (id op : Nat) (q : String) : Op String := do
  let xs := nums q
  let d ← dom
  match op with
  | 100 =>
    if id ≥ d.size || (d.get id).type != .document || !nodeReachable (← get) id then throw (-2)
    return toString (← newRange ⟨⟨id, 0⟩, ⟨id, 0⟩⟩)
  | 101 => let r ← getRange id; return s!"{bpText r.start} {bpText r.stop}"
  | 102 =>
    let r ← getRange id
    let n ← nodeArg d (num xs 1)
    setRange id (← liftR (setBoundary d r n (num xs 2).toNat (num xs 0 == 1)))
    return ""
  | 103 =>
    let r ← getRange id
    let n ← nodeArg d (num xs 1)
    setRange id (← liftR (setRelative d r n (num xs 0).toNat))
    return ""
  | 104 =>
    let r ← getRange id
    setRange id (if q == "1" then ⟨r.start, r.start⟩ else ⟨r.stop, r.stop⟩)
    return ""
  | 105 =>
    let _ ← getRange id
    let n ← nodeArg d (num xs 1)
    setRange id (← liftR (if num xs 0 == 1 then selectNodeContents d n else selectNode d n))
    return ""
  | 106 =>
    let r ← getRange id
    let src ← getRange (num xs 1).toNat
    return toString (← liftR (compareBoundaryPoints d r (num xs 0).toNat src))
  | 107 =>
    let r ← getRange id
    let n ← nodeArg d (num xs 0)
    return toString (← liftR (comparePoint d r n (num xs 1).toNat))
  | 108 =>
    let r ← getRange id
    let n ← nodeArg d (num xs 0)
    return if (← liftR (isPointInRange d r n (num xs 1).toNat)) then "1" else "0"
  | 109 =>
    let r ← getRange id
    let n ← nodeArg d (num xs 0)
    return if intersectsNode d r n then "1" else "0"
  | 110 => let r ← getRange id; return toString (commonAncestor d r)
  | 111 => let r ← getRange id; return toText d r
  | 112 =>
    let r ← getRange id
    match q with
    | "0" => deleteContents id; return ""
    | "1" => return toString (← extractContents id)
    | _ => return toString (← cloneR (d.size + 1) r)
  | 113 => let n ← nodeArg d (num xs 0); insertNode id n; return ""
  | 114 => let n ← nodeArg d (num xs 0); surroundContents id n; return ""
  | 115 => let r ← getRange id; return toString (← newRange r)
  | 116 => return toString (← contextualFragment id q)
  | 118 =>
    -- the page can no longer reach range `id` (its object was collected); the selection's
    -- range stays
    if (← get).selection != some id then modify fun s => { s with live := s.live.release id }
    return ""
  | 117 =>
    let sn ← nodeArg d (num xs 0)
    let en ← nodeArg d (num xs 2)
    let r0 : Rng := ⟨⟨sn, 0⟩, ⟨sn, 0⟩⟩
    let r1 ← liftR (setBoundary d r0 sn (num xs 1).toNat true)
    let r2 ← liftR (setBoundary d r1 en (num xs 3).toNat false)
    return toString (← newRange r2)
  | 119 =>
    let n ← nodeArg d id
    match q.splitOn "\x00" with
    | [a, data] =>
      let ys := nums a
      replaceData n (num ys 0).toNat (num ys 1).toNat data
      return ""
    | _ => throw (-2)
  | 120 => let n ← nodeArg d id; return toString (← splitText n (num xs 0).toNat)
  -- ==== xmlweb (ops 121 to 129): DOM XPath (DOM §8; `DOM.XPathDom`), read-only ====
  -- 121: the namespace prefixes that expression `q` uses, in the order written and
  -- separated by U+0001, or "!SyntaxError" when `q` is not an XPath 1.0 expression
  | 121 => return L4Factoidal.DOM.XPathDom.prefixesAnswer q
  -- 122: `document.evaluate` with context node `id`: `q` is the expression, the result
  -- type, the context attribute (or nothing) and the resolver's bindings, separated by
  -- U+0001 (`DOM.XPathDom.answer`); the answer is the result type and the value or the
  -- nodes, or "!" and the name of the exception
  | 122 =>
    let n ← nodeArg d id
    return L4Factoidal.DOM.XPathDom.answer d n q
  -- 123: the number of changes of the arena so far (`State.changes`): an XPathResult
  -- iterator is invalid once it differs from the number at its evaluation
  | 123 => return toString (← get).changes
  -- 124: `XMLSerializer.serializeToString` of node `id` (DOM Parsing §3.2 "XML
  -- serialization", `DOM.XmlSerialize.serialize`)
  | 124 =>
    let n ← nodeArg d id
    return L4Factoidal.DOM.XmlSerialize.serialize d n
  -- 127: `XSLTProcessor` (`DOM.XsltDom.transformAnswer`): transform the tree under node `q`
  -- with the stylesheet under node `id` by the engine's XSLT 1.0 processor; "1", the output
  -- method, U+0001 and the serialised result, or "0" and the reason it refused
  | 127 =>
    let style ← nodeArg d id
    let source ← nodeArg d (num xs 0)
    return L4Factoidal.DOM.XsltDom.transformAnswer d style source
  -- ==== end of xmlweb ====
  | 130 =>
    let n ← nodeArg d id
    let s ← get
    if s.live.ranges.size + s.live.iters.size ≥ maxLive then throw (-5)
    let it : Traversal.Iter := { root := n, reference := n, whatToShow := (num xs 0).toNat }
    set { s with live := { s.live with iters := s.live.iters.push it } }
    return toString s.live.iters.size
  | 131 =>
    let some it := (← get).live.iters[id]? | throw (-2)
    let n ← nodeArg d (num xs 1)
    match Traversal.iterMove d it n (num xs 2 == 1) (num xs 0 == 1) with
    | some (k, b) => return s!"{k} {if b then 1 else 0}"
    | none => throw (-1)
  | 132 =>
    let s ← get
    let some it := s.live.iters[id]? | throw (-2)
    let n ← nodeArg d (num xs 0)
    let it' := { it with reference := n, beforeRef := num xs 1 == 1 }
    set { s with live := { s.live with iters := s.live.iters.set! id it' } }
    return ""
  | 133 =>
    let some it := (← get).live.iters[id]? | throw (-2)
    return s!"{it.reference} {if it.beforeRef then 1 else 0}"
  | 136 =>
    -- the node being filtered ("node beforeNode"), or none ("")
    let s ← get
    let some it := s.live.iters[id]? | throw (-2)
    let cand := match nums q with
      | #[k, b] => if k ≥ 0 then some (k.toNat, b == 1) else none
      | _ => none
    set { s with live := { s.live with iters := s.live.iters.set! id { it with cand } } }
    return ""
  | 137 =>
    -- the node being filtered was accepted: it becomes the reference, as the removals during
    -- its filtering left it
    let s ← get
    let some it := s.live.iters[id]? | throw (-2)
    let it' := match it.cand with
      | some (k, b) => { it with reference := k, beforeRef := b, cand := none }
      | none => it
    set { s with live := { s.live with iters := s.live.iters.set! id it' } }
    return ""
  | 134 =>
    let cur ← nodeArg d id
    let root ← nodeArg d (num xs 1)
    return askText (Traversal.start d (Traversal.Method.ofNat (num xs 0).toNat) root (num xs 2).toNat cur)
  | 135 =>
    let w : Traversal.Walk := {
      method := Traversal.Method.ofNat (num xs 0).toNat
      root := (num xs 1).toNat
      whatToShow := (num xs 2).toNat
      current := (num xs 3).toNat
      node := (num xs 4).toNat
      at_ := (num xs 5).toNat }
    if w.root ≥ d.size || w.current ≥ d.size || w.node ≥ d.size then throw (-2)
    return askText (Traversal.run d w (num xs 6).toNat)
  | 140 =>
    let s ← get
    match s.selection with
    | some r => return s!"{r} {s.selDirection}"
    | none => throw (-1)
  | 141 =>
    let r ← getRange id
    if (← get).selection.isNone && d.root r.start.node == selectionDocOf (← get) then setSelection (some id) 0
    return ""
  | 142 => if (← get).selection == some id then setSelection none 0; return "" else throw (-9)
  | 143 => setSelection none 0; return ""
  | 144 =>
    let n ← nodeArg d (num xs 0)
    selCollapse n (num xs 1).toNat
    return ""
  | 145 =>
    let s ← get
    let some rid := s.selection | throw (-16)
    let r ← getRange rid
    let p := if q == "1" then r.start else r.stop
    let nr ← newRange ⟨p, p⟩
    setSelection (some nr) 0
    return ""
  | 146 => let n ← nodeArg d (num xs 0); selExtend n (num xs 1).toNat; return ""
  | 147 =>
    let an ← nodeArg d (num xs 0)
    let fn ← nodeArg d (num xs 2)
    selSetBaseAndExtent an (num xs 1).toNat fn (num xs 3).toNat
    return ""
  | 148 =>
    let n ← nodeArg d (num xs 0)
    if (d.get n).type == .doctype then throw (-13)
    if d.root n != selectionDocOf (← get) then return ""
    let rid ← newRange ⟨⟨n, 0⟩, ⟨n, (d.get n).kids.size⟩⟩
    setSelection (some rid) 1
    return ""
  | 149 =>
    match (← get).selection with
    | some rid => deleteContents rid; return ""
    | none => return ""
  | 150 =>
    let n ← nodeArg d (num xs 0)
    return if selContainsNode (← get) n (num xs 1 == 1) then "1" else "0"
  | 160 =>
    -- A reflected IDL attribute's row. Legacy callers append a URL; URL reflection
    -- now uses the node document's state instead of that caller-supplied value.
    let n ← nodeArg d id
    let (row, base) := match q.splitOn "\x00" with
      | [row, base] => (row, base)
      | _ => (q, "")
    match row.toNat?.bind (L4Factoidal.DOM.Reflect.table[·]?) with
    | some r =>
      match r.kind with
      | .url docDefault =>
        let st := (← get).ensureBases.resolveBaseEncoding
        set st
        let doc := (d.get n).doc
        let c := st.baseContext doc
        let v := L4Factoidal.DOM.Reflect.attr d n r.content
        if r.iface == "HTMLBaseElement" && r.content == "href" then
          return BaseURL.baseHref c v
        if docDefault && (v.isNone || v == some "") then return c.url
        let base := st.documentBase doc
        match v with
        | none => return ""
        | some text => return ((BaseURL.parse text base c.encoding).map (·.href)).getD text
      | _ => return L4Factoidal.DOM.Reflect.get d n r base
    | none => throw (-2)
  | 164 =>
    -- Node.baseURI, including disconnected nodes, uses the node document.
    let n ← nodeArg d id
    let st := (← get).ensureBases
    set st
    return st.documentBase (if (d.get n).type == .document then n else (d.get n).doc)
  | 161 =>
    -- its setter (`DOM.Reflect.set`): "row" U+0000 the converted value
    match q.splitOn "\x00" with
    | row :: rest =>
      match row.toNat?.bind (L4Factoidal.DOM.Reflect.table[·]?) with
      | some r => match L4Factoidal.DOM.Reflect.set r ("\x00".intercalate rest) with
        | .ok a => return a
        | .error e => throw e
      | none => throw (-2)
    | [] => throw (-2)
  | 162 => return L4Factoidal.DOM.Reflect.rowsOf q
  | 165 =>
    -- `CSS.supports`: "1" U+0000 property U+0000 value, or "0" U+0000 condition text
    match q.splitOn "\x00" with
    | ["1", p, v] => return if L4Factoidal.Rendering.CSS.supportsDeclaration p v then "1" else "0"
    | "0" :: rest => return if L4Factoidal.Rendering.CssSupports.supportsText ("\x00".intercalate rest) then "1" else "0"
    | _ => throw (-2)
  | 166 => return L4Factoidal.Rendering.CssSupports.escape q
  | 151 =>
    -- the style declaration block of a page's CSSStyleDeclaration (CSSOM §6.6), as text
    -- operations on the `style` attribute's value (`CssValues.styleOp`)
    return L4Factoidal.Rendering.CssValues.styleOp q
  | 152 =>
    -- the property names of a computed style (`ComputedGeneric.namesText`): the page
    -- reads the value of the k-th name with measure op 200 + k
    return L4Factoidal.Rendering.ComputedGeneric.namesText
  | 158 =>
    -- make document `id`'s selection and editing flags the current ones (`useDoc`); the
    -- answer is the document that was current
    let s ← get
    if id != 0 && (id ≥ s.dom.size || (s.dom.get id).type != .document) then throw (-2)
    set (useDoc s id)
    return toString s.hostEdits.selectionDoc
  | 157 =>
    -- the mutation records of Lean's own changes (`MutationRec`), read once: the glue
    -- queues them for the page's observers; `o` says that an observer observes a node
    if q == "o" then
      modify fun s => { s with hostEdits := { s.hostEdits with observing := true } }
      return ""
    let rs := (← get).hostEdits.mutations
    modify fun s => { s with hostEdits := { s.hostEdits with mutations := #[] } }
    return mutationsText rs
  | 156 =>
    -- Geometry Interfaces 1: the matrices of DOMMatrix and the points they transform
    -- (`Rendering.Geometry.answer`)
    return L4Factoidal.Rendering.Geometry.answer q
  | 153 =>
    -- the rules of a style sheet text and its changes (CSSOM §6.4, `CssSheet.sheetOp`)
    return L4Factoidal.Rendering.CssSheet.sheetOp q
  | 154 =>
    -- CSS Typed OM: reification, serialisation, numeric types and arithmetic (`CssTyped.typedOp`)
    return L4Factoidal.Rendering.CssTyped.typedOp q
  | 155 =>
    -- U+0002 and a name: the syntax of that registered property ("" when none), for the
    -- typed values of `StylePropertyMap` (CSS Properties and Values API 1 §6.2)
    if q.startsWith "\x02" then
      let d ← dom
      let key := L4Factoidal.WasmVM.Hosts.Dom.registeredKey (q.drop 1).toString
      return (((d.get 0).attrs.find? (·.lname == key)).bind fun a =>
        (L4Factoidal.Rendering.CssRegister.entryRule a.value).map (·.syn)).getD ""
    -- `CSS.registerProperty`: the checks of the name, the syntax and the initial value;
    -- an accepted registration joins the document's registered property set
    let r := L4Factoidal.Rendering.CssRegister.registerOp q
    if r == "" then
      if let some (name, entry) := L4Factoidal.Rendering.CssRegister.registration q then
        exec (.registerProperty name entry)
    return r
  | 167 =>
    -- a reflected attribute's setter, applied: the decision of 161, then the content
    -- attribute set or removed as a command (the page has no MutationObserver and the row
    -- is not a URL)
    let n ← nodeArg d id
    match q.splitOn "\x00" with
    | row :: rest =>
      match row.toNat?.bind (L4Factoidal.DOM.Reflect.table[·]?) with
      | some r =>
        if (d.get n).type != .element then throw (-2)
        match L4Factoidal.DOM.Reflect.set r ("\x00".intercalate rest) with
        | .ok a =>
          if a == "r" then
            if (L4Factoidal.DOM.Reflect.attr d n r.content).isSome then exec (.removeAttribute n r.content)
          else if a != "" then
            let v := (a.drop 1).toString
            if L4Factoidal.DOM.Reflect.attr d n r.content != some v then exec (.setAttribute n r.content v)
          return ""
        | .error e => throw e
      | none => throw (-2)
    | [] => throw (-2)
  -- ==== encoding100: form submission and frame document URLs ====
  | 170 =>
    -- the form submission algorithm of form `id` (HTML.FormSubmission.plan): "submitter
    -- U+0000 document encoding label", and when the page script made the entry list (the
    -- `formdata` event ran) U+0000 and that list (`HTML.FormSubmission.decodeScriptEntries`);
    -- submitter "" for `form.submit()`. A navigation of a frame is queued for the embedder,
    -- with its POST request when the method is POST (`frameRequests`). "1" when a navigation
    -- was queued, "0" when the submission navigates nowhere here.
    let (sub, label, scriptEntries) := match q.splitOn "\x00" with
      | [a, b] => (a, b, none)
      | [a, b, e] => (a, b, some (L4Factoidal.HTML.FormSubmission.decodeScriptEntries e))
      | _ => (q, "", none)
    let form ← nodeArg d id
    if !L4Factoidal.DOM.Forms.isHtml d form ["form"] then throw (-2)
    let submitter := sub.toNat?.filter (· < d.size)
    let st ← get
    let doc := (d.get form).doc
    -- the form's document must be the page's or a frame's (it has a browsing context)
    let docEl := (st.frames.find? (·.2 == doc)).map (·.1)
    if doc != 0 && docEl.isNone then return "0"
    -- HTML §4.10.21.3 step 3: a sandboxed document's forms do not submit
    if let some el := docEl then
      if !(elementFrame st el).formsMaySubmit then return "0"
    let docURL := if doc == 0 then st.url else ((st.docURLs.find? (·.1 == doc)).map (·.2)).getD "about:blank"
    let frameLabel := match docEl with
      | some el => ((st.frameEncodings.find? (·.1 == el)).map (·.2)).getD label
      | none => label
    let enc := (L4Factoidal.WHATWG.Encoding.getEncoding frameLabel).getD .utf_8
    let baseTarget := (((d.treeOrder doc).find? fun k => L4Factoidal.DOM.Forms.isHtml d k ["base"] &&
      (L4Factoidal.DOM.Forms.attr? d k "target").isSome).bind (L4Factoidal.DOM.Forms.attr? d · "target")).getD ""
    -- `foafnaut://` pages take a GET as an http page would (the new tab page's search forms);
    -- the host routes the address as a link (WebRoute), so a form gets no more than a link.
    match L4Factoidal.HTML.FormSubmission.plan d form submitter docURL enc baseTarget ["foafnaut"] scriptEntries with
    | none => return "0"
    | some p =>
      -- the rules for choosing a navigable: "" and `_self` the form's own frame; a name, the
      -- first frame of that name. A form of the page itself whose target is "", `_self`,
      -- `_parent` or `_top` navigates the page, and `_blank` a new top-level page: the
      -- embedder is told (`pageNavigation`, said once as a turn's `navigate`). A form in a frame
      -- with `_parent`, `_top` or `_blank` is not done here.
      let tl := L4Factoidal.DOM.Dom.asciiLower p.target
      -- the form's link types (§4.6.6) decide the new navigable's opener and the request's
      -- referrer (`HTML.FormTarget`)
      let rel := (L4Factoidal.DOM.Forms.attr? d form "rel").getD ""
      let noopener := L4Factoidal.HTML.FormTarget.noopener rel p.target
      let referrer :=
        let src := (L4Factoidal.HTML.ReferrerSource.answer d st.url st.frames st.docURLs st.framePolicies doc).splitOn "\x00"
        L4Factoidal.HTML.FormTarget.referrer rel (src.headD docURL) (src.getD 1 "") p.url
      -- `_blank` where the embedder loads frames (`hostLoads`): the new navigable is made here,
      -- an `iframe` in no document whose document the embedder loads as a frame's
      -- (`Auxiliary`; HTML §7.3.1.7 "the rules for choosing a navigable", step 8)
      -- a new top-level traversable (§7.3.1.7 step 8): none without transient activation while
      -- the popup blocker is on; when one is made, the window's activation is consumed
      -- (`HTML.WindowOpen.newAllowed`; `Hosts.Page` reads `consumeActivation`; op 163 does the same)
      if doc == 0 && tl == "_blank" && !L4Factoidal.HTML.WindowOpen.newAllowed st.popupBlocker st.transientActive then
        return "1"
      if doc == 0 && tl == "_blank" && st.hostLoads then
        let el ← make (.createNode (3 + 16 * doc) "iframe")
        let st ← get
        let reqs := if p.method == "post" then st.frameRequests.push (el, p.url, p.body, p.contentType) else st.frameRequests
        set { st with navigations := st.navigations.push (el, p.url), frameRequests := reqs,
                      auxiliaries := st.auxiliaries.push { el, opener := !noopener, referrer },
                      consumeActivation := true }
        return "1"
      if doc == 0 && ["", "_self", "_parent", "_top", "_blank"].contains tl then
        let nav : PageNavigation :=
          { url := p.url, method := p.method, body := p.body, contentType := p.contentType,
            target := if tl == "_blank" then "_blank" else "",
            noopener := tl == "_blank" && noopener, referrer }
        set { st with pageNavigation := some nav, consumeActivation := st.consumeActivation || tl == "_blank" }
        return "1"
      let target := if tl == "" || tl == "_self" then docEl
        else if tl.startsWith "_" then none
        -- a frame removed from the document is no navigable to choose (its element keeps its entry)
        else (st.frames.find? fun (fr : Nat × Nat) => attrValue? d fr.1 "name" == some p.target &&
          d.connected fr.1).map (·.1)
      match target with
      | none => return "0"
      | some el =>
        let u := if st.hostLoads then p.url else ""
        -- a POST goes with its request; a GET (or a later navigation) drops an earlier one
        let reqs := st.frameRequests.filter (·.1 != el)
        let reqs := if p.method == "post" && !u.isEmpty then reqs.push (el, u, p.body, p.contentType) else reqs
        set { st with navigations := (st.navigations.filter fun (nv : Nat × String) => nv.1 != el).push (el, u),
                      frameRequests := reqs }
        return "1"
  | 190 =>
    -- HTML §4.6.4 "follow the hyperlink" of the `a` or `area` element `id` (or an SVG `a`
    -- that is a link: SVG 2 §16.2, or a MathML element with `href`), as far as frames
    -- go: `q` is its target ("" for none), U+0000, the URL (resolved by the caller). The
    -- navigable is chosen as for a form (op 170): "" and `_self` the element's own frame; a
    -- name, the first frame of that name. A navigation of that frame is queued for the
    -- embedder: "1". "0" when the link would replace or leave the page's own document, which
    -- is not done here. A document the page may not reach (another origin, a sandbox)
    -- navigates only its own frame.
    let (target, url) := match q.splitOn "\x00" with
      | [a, b] => (a, b)
      | _ => ("", q)
    let link ← nodeArg d id
    if !(L4Factoidal.DOM.Forms.isHtml d link ["a", "area"] || L4Factoidal.DOM.Forms.isForeignLink d link) then throw (-2)
    let st ← get
    let doc := (d.get link).doc
    let docEl := (st.frames.find? (·.2 == doc)).map (·.1)
    if doc != 0 && docEl.isNone then return "0"
    let tl := L4Factoidal.DOM.Dom.asciiLower target
    let own := tl == "" || tl == "_self"
    let foreign := match docEl with
      | some fe => !frameAccessible st fe
      | none => false
    if foreign && !own then return "0"
    let chosen := if own then docEl
      else if tl.startsWith "_" then none
      else (st.frames.find? fun (fr : Nat × Nat) => attrValue? d fr.1 "name" == some target &&
        d.connected fr.1).map (·.1)
    match chosen with
    | none => return "0"
    | some el =>
      let u := if st.hostLoads then url else ""
      set { st with navigations := (st.navigations.filter fun (nv : Nat × String) => nv.1 != el).push (el, u),
                    frameRequests := st.frameRequests.filter (·.1 != el) }
      return "1"
  | 158 =>
    -- A Location of another navigable is set (HTML §7.10.5 "Location-object navigate", then
    -- §7.4.2.2 "navigate" step 7): document `id` (0 the page) navigates the navigable `q`
    -- names (U+0000 then the URL, resolved by the caller): 0 for the page, else the element of a
    -- frame or of a `window.open` navigable. "0" when the source is not "allowed by sandboxing
    -- to navigate" it (`HTML.Frames.allowedToNavigate`; the caller throws a SecurityError);
    -- "1" when a navigation of the element is queued for the embedder; "p" when the target is
    -- the page, which is not navigated here.
    let (tgt, url) := match q.splitOn "\x00" with
      | [a, b] => (a.toNat?.getD 0, b)
      | _ => (0, q)
    let st ← get
    let src := (st.frames.find? (·.2 == id)).map (·.1)
    let isAux := fun (el : Nat) => st.auxiliaries.any (·.el == el)
    -- A is an ancestor of B: from B's element up through the documents that hold it
    let rec up : Nat → Nat → Bool
      | 0, _ => false
      | f + 1, el =>
        if isAux el then false else
        match st.frames.find? (·.2 == (d.get el).doc) with
        | some (pel, _) => src == some pel || up f pel
        | none => src.isNone
    let rel : L4Factoidal.HTML.Frames.NavTarget :=
      if tgt == 0 then (if src.isNone then .same else .topLevel)
      else if src == some tgt then .same
      else if isAux tgt then .topLevel
      else if up (st.frames.size + 1) tgt then .descendant
      else .other
    let flags := (docFrame st id).flags
    if !L4Factoidal.HTML.Frames.allowedToNavigate flags st.transientActive rel then return "0"
    if tgt == 0 then return "p"
    if !(st.frames.any (·.1 == tgt)) then throw (-2)
    let u := if st.hostLoads then url else ""
    set { st with navigations := (st.navigations.filter fun (nv : Nat × String) => nv.1 != tgt).push (tgt, u),
                  frameRequests := st.frameRequests.filter (·.1 != tgt) }
    return "1"
  | 173 =>
    -- the referrer source of document `id` (0: the page's) for a request one of its scripts
    -- makes (Referrer Policy §8.3 steps 1 to 3): the URL it names, U+0000, the token of its
    -- referrer policy (`HTML.ReferrerSource.answer`: the document's `meta name=referrer`,
    -- else its response's `Referrer-Policy`, else its container's for a `srcdoc` document)
    -- `q`: the page document's current URL when the page's history changed it (it is of the
    -- page's origin: `Net.Xhr.setClient` keeps a URL only when it is), else ""
    let st ← get
    return L4Factoidal.HTML.ReferrerSource.answer d (if id == 0 && !q.isEmpty then q else st.url) st.frames st.docURLs st.framePolicies id
  | 171 =>
    -- the URL of document `id`: the page's, or a frame document the page may reach.
    -- `q` "aux": "" when the document is not that of a navigable a form opened (`Auxiliary`),
    -- else "1" (its window's opener is the page's window) or "0", U+0000, its referrer.
    let st ← get
    if q == "aux" then
      let doc := (st.frames.find? (·.2 == id)).map (·.1)
      return match doc.bind fun el => st.auxiliaries.find? (·.el == el) with
        | some a => (if a.opener then "1" else "0") ++ "\x00" ++ a.referrer
        | none => ""
    if id == 0 then return st.url
    match st.frames.find? (·.2 == id) with
    | some (el, _) =>
      if !frameAccessible st el then throw (-2)
      return ((st.docURLs.find? (·.1 == id)).map (·.2)).getD "about:blank"
    | none =>
      -- (xmlweb) a document that `DOMParser` made: the URL recorded at its parse
      match st.docURLs.find? (·.1 == id) with
      | some (_, u) => return u
      | none => throw (-2)
  | 163 =>
    -- `window.open` (HTML §7.2.2.1 "window open steps"; `HTML.WindowOpen` decides). `q`:
    -- "o", U+0000, target, U+0000, features (both with `%` and U+0000 escaped as `%25` and `%00`),
    -- U+0000, the URL (resolved by the caller with Lean's
    -- parser; "" for none). `id` is the document of the calling script (0 the page). Answer:
    -- "" null (no navigable chosen: the popup blocker, or a target this host does not
    -- navigate); "w" the page's own window (`_self`, `_parent`, `_top` of the page, which the
    -- embedder navigates when there is a URL); "n" null after a navigable was made or navigated
    -- (noopener, step 14); "a" and an element number: the WindowProxy of that auxiliary
    -- navigable (`Auxiliary`). On an auxiliary's element `id`: "c" `close()` (it is script-closable:
    -- a script made it), "s" `closed` ("1" or "0"), "n" its target name, "N", U+0000, a new name.
    let st ← get
    match q.splitOn "\x00" with
    | ["c"] =>
      set { st with auxiliaries := st.auxiliaries.map fun (a : Auxiliary) => if a.el == id then { a with closed := true } else a }
      return ""
    | ["s"] => return (if st.auxiliaries.any fun (a : Auxiliary) => a.el == id && a.closed then "1" else "0")
    -- the target name of the auxiliary navigable (`window.name` of the WindowProxy), read or set
    | ["n"] => return (((st.auxiliaries.find? (·.el == id)).map (·.name)).getD "")
    | ["N", nm] =>
      set { st with auxiliaries := st.auxiliaries.map fun (a : Auxiliary) => if a.el == id then { a with name := L4Factoidal.HTML.WindowOpen.unescapeField nm } else a }
      return ""
    | ["o", target, feats, url] =>
      -- target and features may hold U+0000: the caller escapes them (`WindowOpen.unescapeField`)
      let target := L4Factoidal.HTML.WindowOpen.unescapeField target
      let f := L4Factoidal.HTML.WindowOpen.features (L4Factoidal.HTML.WindowOpen.unescapeField feats)
      let open_ := st.auxiliaries.filter (!·.closed)
      match L4Factoidal.HTML.WindowOpen.targetOf target (open_.toList.map (·.name)) with
      | .current | .parent | .top =>
        if id != 0 then return ""
        if !url.isEmpty then set { st with pageNavigation := some { url, method := "get" } }
        return (if f.noopener then "n" else "w")
      | .named i =>
        let a := open_[i]!
        if !url.isEmpty then set { st with navigations := st.navigations.push (a.el, url) }
        return (if f.noopener then "n" else s!"a{a.el}")
      | .new =>
        if !L4Factoidal.HTML.WindowOpen.newAllowed st.popupBlocker st.transientActive then return ""
        -- §7.3.1.7 step 8: a document whose sandbox sets the sandboxed auxiliary navigation
        -- browsing context flag (no `allow-popups`) makes no new navigable
        let fromFrame := docFrame st id
        if id != 0 && fromFrame.flags.auxiliaryNavigation then return ""
        let docURL := if id == 0 then st.url else ((st.docURLs.find? (·.1 == id)).map (·.2)).getD "about:blank"
        let referrer :=
          let src := (L4Factoidal.HTML.ReferrerSource.answer d st.url st.frames st.docURLs st.framePolicies id).splitOn "\x00"
          if url.isEmpty then "" else
          L4Factoidal.HTML.FormTarget.referrer (if f.noreferrer then "noreferrer" else "") (src.headD docURL) (src.getD 1 "") url
        if !st.hostLoads then
          -- the embedder opens the new top-level page (a turn's `navigate` with `_blank`)
          set { st with consumeActivation := true,
                        pageNavigation := if url.isEmpty then st.pageNavigation else
                          some { url, method := "get", target := "_blank", noopener := f.noopener, referrer } }
          return (if f.noopener then "n" else "")
        let el ← make (.createNode 3 "iframe")
        let st ← get
        let st := openAuxiliary st el url (if id != 0 && fromFrame.flags.propagatesToAuxiliary then fromFrame else docFrame st 0)
        set { st with consumeActivation := true,
                      auxiliaries := st.auxiliaries.push
                        { el := el, opener := !f.noopener, referrer := referrer,
                          name := L4Factoidal.HTML.WindowOpen.newName target f.noopener } }
        return (if f.noopener then "n" else s!"a{el}")
    | _ => throw (-2)
  | 172 =>
    -- the encoding name of frame document `id` the page may reach (`characterSet`), as the
    -- embedder's decode named it; UTF-8 when it did not say
    let st ← get
    match st.frames.find? (·.2 == id) with
    | some (el, _) =>
      if !frameAccessible st el then throw (-2)
      let e := ((st.frameEncodings.find? (·.1 == el)).map (·.2)).bind L4Factoidal.WHATWG.Encoding.getEncoding
      return (e.getD .utf_8).name
    | none => throw (-2)
  -- ==== end of encoding100 ====
  -- 168: the elements of the subtree of node `id` (with `id` itself when `q` is "1") that have
  -- an attribute named `on` and lower-case letters (`eventHandlerLike`: the event handler content
  -- attributes, HTML §8.1.8.1, are among them), in tree order. The prelude's scan for handlers
  -- at the start of a page reads these, not every element: on a documentation page of 10,000
  -- elements the scan made three calls for each element, about 1.6 s of its start.
  | 168 =>
    if id ≥ d.size then throw (-2)
    let xs := (d.treeOrder id (q == "1")).filter fun k =>
      let x := d.get k
      x.type == .element && x.attrs.any fun a => eventHandlerLike a.qname
    return " ".intercalate (xs.toList.map toString)
  -- ==== importmaps (ops 138, 139, 159): import maps and inserted module scripts (HTML §8.1.5) ====
  -- 138: register the import map of inline `importmap` script element `id`, whose text is `q`,
  -- for its node document (HTML "prepare the script element" step 24.2 and "register an
  -- import map", `HTML.ImportMap.Global.register`): "" when registered, or "S" (SyntaxError)
  -- or "T" (TypeError), U+0000, the message: the error to report at the window
  | 138 =>
    let n ← nodeArg d id
    let doc := docOf d n
    modify fun st => st.ensureBases
    let st ← get
    let base := st.documentBase doc
    let (g, _, err) := (st.modules.globalOf doc).register q base
    set { st with modules := st.modules.setGlobal doc g }
    return match err with
      | some e => (if e.isSyntax then "S" else "T") ++ "\u0000" ++ e.msg
      | none => ""
  -- 139: module script element `id`, inserted by a page script and prepared, goes to the
  -- session's module loader (`LeanJS.Session.modulesRound`)
  | 139 =>
    let n ← nodeArg d id
    modify fun st => { st with modules := { st.modules with inserted := st.modules.inserted.push n } }
    return ""
  -- 159: `HTMLScriptElement.supports(q)` (`HTML.ImportMap.supports`): "1" or "0"
  | 159 => return if L4Factoidal.HTML.ImportMap.supports q then "1" else "0"
  -- ==== domhtml (ops 180 to 199): decisions of DOM and HTML features, read-only ====
  -- 180: named access on the Window object (HTML §7.3.3, `DOM.Named.answer`): the value of
  -- the named property `q` of the Window of document `id`
  | 180 => if !nodeReachable (← get) id then throw (-2) else return L4Factoidal.DOM.Named.answer d id q
  -- 181: whether `q` is a valid custom element name (HTML §4.13.3, `DOM.CustomElements.validName`)
  | 181 => return if L4Factoidal.DOM.CustomElements.validName q then "1" else "0"
  -- 182: the elements a tree change at node `id` reaches, in shadow-including tree order
  -- (`DOM.CustomElements.reach`)
  | 182 =>
    let n ← nodeArg d id
    return L4Factoidal.DOM.CustomElements.reachWire d n
  -- 183: the kind of script element `id` (HTML §4.12.1 steps 8 to 12, `HTML.ScriptType.kind`):
  -- "classic", "module", "importmap" or "data"; the `language` of an SVG script has no say
  | 183 =>
    let n ← nodeArg d id
    let x := d.get n
    let av := fun (nm : String) => (x.attrs.find? fun a => a.ns.isNone && a.lname == nm).map (·.value)
    return (L4Factoidal.HTML.ScriptType.kind (av "type") (if x.ns == some htmlNS then av "language" else none)).name
  -- 184 and 185: an IDL attribute that reflects an element or a list of elements (HTML §2.6.1,
  -- `DOM.ElementRef`): `q` is the content attribute's name, U+0000, and the explicitly set
  -- element (184) or elements, "-" for none (185)
  | 184 =>
    let n ← nodeArg d id
    return L4Factoidal.DOM.ElementRef.answerOne d n q
  | 185 =>
    let n ← nodeArg d id
    return L4Factoidal.DOM.ElementRef.answerMany d n q
  -- 186: form controls (`DOM.FormControls.answer`): `q` "f" the form owner of `id`, "e" the
  -- elements of form `id`, "o" the options of select `id`, "s" its selected options, "l" the
  -- labels of `id`, "c" the labeled control of label `id`, "x" the selectedness of option `id`
  | 186 =>
    let n ← nodeArg d id
    return L4Factoidal.DOM.FormControls.answer d n q
  -- 187: `setRangeText` (`HTML.TextSelection.answer`): `q` "len start end selStart selEnd
  -- newLen mode"; the replaced range and the selection after
  | 187 => return L4Factoidal.HTML.TextSelection.answer q
  -- 188: the typed value of an input and constraint validation (`DOM.FormValidity.answer`):
  -- `q` is a letter and U+0000-separated arguments (sanitized value, value as number or date
  -- and back, stepUp and stepDown, validity bits, willValidate)
  | 188 =>
    let n ← nodeArg d id
    return L4Factoidal.DOM.FormValidity.answer d n q
  -- 169: the value of input `id` by its value mode (HTML §4.10.5.1, `DOM.Forms.inputValue`;
  -- the page sanitizes what it reads): `q` "v" reads it; "s" and a value sets it: in mode
  -- "value" the value and its dirty value flag (answer ""); in "default" and "default/on" the
  -- answer is "a": the page sets the `value` content attribute (so that it is one change, seen
  -- by mutation observers); in "filename" only "" (else InvalidStateError). "t", the old
  -- value mode's letter (v, d, o, f) and the old value: the steps for a change of the `type`
  -- attribute's state (HTML §4.10.5 "When an input element's type attribute changes state"),
  -- "a" and a value when the page is to set the `value` content attribute to it, else "".
  | 169 =>
    let n ← nodeArg d id
    -- A `textarea` (HTML §4.10.11): `v` its API value, `d` its child text content (the
    -- default value), `s` + text sets its raw value and its dirty value flag.
    if L4Factoidal.DOM.Forms.isHtml d n ["textarea"] then
      match q.toList with
      | ['v'] => return L4Factoidal.DOM.Forms.textareaApiValue d n
      | ['d'] => return L4Factoidal.DOM.Forms.childText d n
      | 's' :: rest =>
        exec (.setValue n (some (String.ofList rest)))
        return ""
      | _ => throw (-2)
    if !L4Factoidal.DOM.Forms.isHtml d n ["input"] then throw (-2)
    let mode := L4Factoidal.DOM.Forms.valueModeOf (L4Factoidal.DOM.Forms.inputType d n)
    match q.toList with
    | ['v'] => return L4Factoidal.DOM.Forms.inputValue d n
    | 's' :: rest =>
      match mode with
      | .value =>
        exec (.setValue n (some (String.ofList rest)))
        return ""
      | .dflt | .dfltOn => return "a"
      | .filename => if rest.isEmpty then return "" else throw (-16)
    | 't' :: old :: rest =>
      let oldValue := String.ofList rest
      if old == 'v' && (mode == .dflt || mode == .dfltOn) then
        -- step 1: a value that is not empty becomes the `value` content attribute
        return if oldValue.isEmpty then "" else "a" ++ oldValue
      else if old != 'v' && mode == .value then
        -- step 2: the value is the content attribute's again, the dirty value flag false
        if (d.get n).dirtyValue.isSome then exec (.setValue n none)
        return ""
      else if mode == .value then
        -- step 4: a value kept from mode "value" is sanitized for the new type (a clean
        -- value is the attribute's, which the page sanitizes when it reads it)
        if let some v := (d.get n).dirtyValue then
          let v' := L4Factoidal.DOM.FormValidity.answer d n ("S\x00" ++ v)
          if v' != v then exec (.setValue n (some v'))
        return ""
      else return ""
    | _ => throw (-2)
  -- 189: the node that `focus()` on element `id` focuses, or with `q` "d" its focus delegate
  -- (`DOM.Focus.answer`); "" for none
  | 189 =>
    let n ← nodeArg d id
    -- the body of a document in design mode is editable, and takes the focus as an editing
    -- host does (HTML §6.6.2 "focusable area": an editing host; design mode makes the
    -- document's content editable). The design flag is that of the element's own document.
    if q == "" then
      let doc := ownerDoc d n
      let design := (useDoc (← get) doc).edit.design
      if design && (d.get n).parent.bind (fun p => (d.get p).parent) == some doc &&
          (d.get n).lname == "body" && (d.get n).ns == some htmlNS then
        return toString n
    return L4Factoidal.DOM.Focus.answer d n q
  -- 174: dialogs and close watchers. `q` "w" then a command: the window's close watcher
  -- manager (`HTML.CloseWatchers.answer`); else the dialog decisions on node `id`
  -- (`DOM.Dialog.answer`: computed closed-by state, focusing steps, light dismiss)
  | 174 =>
    if q.startsWith "w" then return L4Factoidal.HTML.CloseWatchers.answer (q.drop 1).toString
    let n ← nodeArg d id
    return L4Factoidal.DOM.Dialog.answer d n q
  -- 191: the text of `innerText` for the collected items `q` (`HTML.InnerText.answer`)
  | 191 => return L4Factoidal.HTML.InnerText.answer q
  -- 192: the methods of a Sanitizer and the preparation of a configuration
  -- (`HTML.Sanitizer.answer`): `q` is the method, U+0000, the configuration, U+0000, an argument
  | 192 => return L4Factoidal.HTML.Sanitizer.answer q
  -- 193: sanitize the children of node `id` (the fragment or document that `setHTML`,
  -- `parseHTML` or a method with a `sanitizer` option parsed): `q` is "1" for the safe
  -- methods, U+0000, the prepared configuration
  | 193 =>
    let n ← nodeArg d id
    match q.splitOn "\x00" with
    | [safe, w] =>
      sanitizeM n (safe == "1") (L4Factoidal.HTML.Sanitizer.parseConfig w)
      return ""
    | _ => throw (-2)
  -- 194: the decisions of Trusted Types for document `id` (`HTML.TrustedTypes.answer`)
  | 194 => return L4Factoidal.HTML.TrustedTypes.answer d id q
  -- 195: the image an `img` element asks for (`HTML.ImageSource.answer`)
  | 195 =>
    let n ← nodeArg d id
    let a := L4Factoidal.HTML.ImageSource.answer d n q
    -- an `img` whose request completed (`natural`) or that has no image now (`clear`): its
    -- natural size, recorded for layout (`Node.imageSize`, a recorded command), only when it changes
    let size : Option (Option (Nat × Nat)) :=
      if q == "clear" then some none
      else if q.startsWith "natural\x00" then
        match a.splitOn " " with
        | [w, h] => (do return some (← w.toNat?, ← h.toNat?))
        | _ => some none
      else none
    match size with
    | some v =>
      if (d.get n).imageSize != v && L4Factoidal.DOM.Forms.isHtml d n ["img"] then exec (.setImageSize n v)
      return a
    | none => return a
  -- 196: the entry list of form `id` for `new FormData(form, submitter)` (`HTML.FormEntries.answer`)
  | 196 => let n ← nodeArg d id; return L4Factoidal.HTML.FormEntries.answer d n q
  -- 197: the session history of the page's document (`HTML.SessionHistory.answer`): `q` is an
  -- operation (init, push, replace, fragment, go), U+0000, the history and its arguments
  -- (the page's URL follows the current entry: a document made later, as by DOMParser, and
  -- the document's own URL answers read it)
  | 197 =>
    let r := L4Factoidal.HTML.SessionHistory.answer q
    if r.startsWith "K" then
      let u := ((r.drop 1).toString.splitOn "\x03").headD ""
      if !u.isEmpty then modify fun st => { st.ensureBases with url := u }
    return r
  -- 198: whether `navigator.registerProtocolHandler` or `unregisterProtocolHandler` may go on
  -- (`HTML.ProtocolHandler.answer`): `q` is the document's URL, U+0000, scheme, U+0000, URL
  | 198 => return L4Factoidal.HTML.ProtocolHandler.answer q
  -- 199: the script interface of tables on node `id` (`HTML.TableDom.answer`)
  | 199 => let n ← nodeArg d id; return L4Factoidal.HTML.TableDom.answer d n q
  -- ==== end of domhtml ====
  | _ => throw (-2)

/-! ## Editing (W3C Editing APIs draft; the algorithms are `DOM.Editing`)

`node_query` ops 175 to 178, served by `editOp` (`Hosts.Page` gives it the rules of the
page's style sheets, which the editing algorithms read styles from).

175 `execCommand`: `q` is the command, U+0000, the value; "1" or "0". The algorithm runs on
the arena as a pure function and logs its primitive changes (`Editing.Prim`); each one is
then run here as a typed command (`exec`), so it is recorded, the layout replay sees it and
the page's live ranges move. The selection's range becomes the active range the algorithm
left.

176 the queries: `q` is "e" (enabled), "i" (indeterminate), "s" (state), "u" (supported) or
"v" (value), U+0000, the command; "1" or "0", or the value.

177 on node `id`: `q` "c" the `contentEditable` state of the element; "i" `isContentEditable`
("1" or "0"); "d" the design mode ("on" or "off"); "d1" and "d0" set it; "f" `focus()` of
an editing host (the selection moves into it).

178 `Selection.modify`: `q` is "alter direction granularity" (`selModify`).

179 a command in text control `id` (`Editing.textEditWithLimit`): `q` is the command (with a
leading "?" to ask only whether it is enabled there: "1" or "0"), U+0000, "1" for a
`textarea`, U+0000, the selection start and end (UTF-16 offsets), U+0000, the command's
value, U+0000, the control's value. The answer is "" when the command is not enabled in a
text control, else "start end inputType" ("-" for no `input` event), U+0000, the new value.
A length-limited `insertText` event adds a fourth header field for the UTF-16 start of its
actual inserted data. The new value from that offset to the returned caret is the data.

The answer of 175 for a command that fires `input` is "1", U+0000, the editing host, U+0000,
the `inputType`, and U+0000 and the `data` when there is one. -/

/-- The ops of `editOp`. -/
def editOps : List Nat := [175, 176, 177, 178, 179]

/-- The rules of the page's style sheets, in buckets (`Rendering.CSS.RuleIndex`), from
the text of the sheets. `Hosts.Page` keeps the index of the last text, so a page's sheets
are parsed once for all its editing commands and queries. -/
def editIndex (sheet : String) : L4Factoidal.Rendering.CSS.RuleIndex :=
  L4Factoidal.Rendering.CSS.RuleIndex.build
    (if sheet.isEmpty then [] else ((L4Factoidal.Rendering.CSS.parseIn { medium := "screen" } sheet).toOption).getD [])

/-- The declarations the page's style sheets give element `n`, lowest priority first: the
author rules that match it (`RuleIndex.matched`: only the rules of the element's buckets
are tried), ordered by importance, specificity and source order (CSS Cascade 4 §6.1). The
user agent's rules are not here: `Editing.uaDecls` has the defaults that editing reads. -/
def editSheet (ix : L4Factoidal.Rendering.CSS.RuleIndex) (d : Dom) (n : Nat) : L4Factoidal.DOM.Editing.Decls := Id.run do
  let mut out : Array (List Nat × String × String) := #[]
  let mut order := 0
  for (origin, rule, matched) in ix.matched (L4Factoidal.Rendering.CSS.readKeys d) d n do
    if origin == 1 then
      let spec := matched.foldl (fun (m : Nat × Nat × Nat) sel =>
        if m.1 < sel.specificity.1 || (m.1 == sel.specificity.1 && (m.2.1 < sel.specificity.2.1 ||
            (m.2.1 == sel.specificity.2.1 && m.2.2 ≤ sel.specificity.2.2))) then sel.specificity else m) (0, 0, 0)
      for dcl in rule.declarations do
        out := out.push ([if dcl.important then 1 else 0, spec.1, spec.2.1, spec.2.2, order], dcl.property, dcl.value)
        order := order + 1
  if out.isEmpty then return []
  let le := fun (a b : List Nat × String × String) => !(decide (b.1 < a.1))
  return ((out.toList.mergeSort le).map fun (_, p, v) => (p, v))

/-- A primitive change of the editing algorithms as a typed command. -/
def primCommand (doc : Nat) : L4Factoidal.DOM.Editing.Prim → Command
  | .createElement name r => .createNode (3 + 16 * doc) name r
  | .createText data r => .createNode (16 * doc) data r
  | .insertBefore parent node child => .insertBefore parent node child
  | .remove parent node => .removeChild parent node
  | .setAttr node name value => .setAttribute node name value
  | .removeAttr node name => .removeAttribute node name
  | .replaceData node offset count data => .replaceData node offset count data
  | .splitText node offset r => .splitText node offset r
  | .cloneNode node deep r => .cloneNode node deep r
  | .createFragment r => .createNode (2 + 16 * doc) "" r
  | .parseFragment ns name src r => .createNode (13 + 16 * doc) (ns ++ "\x00" ++ name ++ "\x00" ++ src) r

/-- Run an editing program on the page: the arena, the selection's range and the
document's editing flags go in; the program's changes are run as typed commands, and its
active range and flags are kept. -/
def editRun {α : Type} (ix : L4Factoidal.Rendering.CSS.RuleIndex) (prog : L4Factoidal.DOM.Editing.M α) : Op α := do
  let s ← get
  let sel := s.selection.bind fun k => (s.live.ranges[k]?).join
  let ed := { L4Factoidal.DOM.Editing.Ed.start s.dom sel s.edit { sheet := editSheet ix } with
    doc := s.hostEdits.selectionDoc }
  let (a, ed) := prog.run ed
  let log := ed.log
  let size := ed.dom.size
  let active := (ed.live.ranges[0]?).join
  let flags := ed.flags
  for p in log do
    match p with
    | .createElement _ r | .createText _ r | .splitText _ _ r | .cloneNode _ _ r | .createFragment r =>
      if r != (← dom).size then throw (-5)
    | _ => pure ()
    if (← get).hostEdits.observing then
      -- the arena before the change is kept for its records only when an observer reads them
      let b ← dom
      exec (primCommand 0 p)
      let rs := primRecords b (← dom) p
      if !rs.isEmpty then
        modify fun s => if s.hostEdits.mutations.size + rs.size > mutationLimit then s
          else { s with hostEdits := { s.hostEdits with mutations := s.hostEdits.mutations ++ rs } }
    else exec (primCommand 0 p)
  if !log.isEmpty && (← dom).size != size then throw (-5)
  match active with
  | some r =>
    match (← get).selection with
    | some k => if (← getRange k) != r then setRange k r
    | none =>
      let rid ← newRange r
      setSelection (some rid) 1
  | none => if sel.isSome then setSelection none 0
  modify fun s => { s with edit := flags }
  return a

/-- The editing state of the page for a decision that reads no style. -/
def editView (s : State) : L4Factoidal.DOM.Editing.Ed :=
  { L4Factoidal.DOM.Editing.Ed.start s.dom (s.selection.bind fun k => (s.live.ranges[k]?).join) s.edit {} with
    doc := s.hostEdits.selectionDoc }

/-- The document a key edits: that of the focused element, else the current one. -/
def keyDoc (s : State) : Nat :=
  match (List.range s.dom.size).find? fun k => (s.dom.get k).states &&& 8 != 0 with
  | some f => ownerDoc s.dom f
  | none => s.hostEdits.selectionDoc

/-- The state with the key's document current (`keyDoc`). -/
def keyView (s : State) : State := useDoc s (keyDoc s)

/-- The editing host a key edits: the affected editing host of the selection. -/
def keyHost (s : State) : Option Nat := L4Factoidal.DOM.Editing.affectedHost (editView (keyView s))

/-- The editing command of a key where the selection is (`Editing.keyCommandIn`). -/
def keyCommandOf (s : State) (k : L4Factoidal.DOM.Editing.KeyInput) : Option (String × String) :=
  L4Factoidal.DOM.Editing.keyCommandIn (editView s) k

/-- The focused element (HTML §6.6; `Node.states` bit 8, which the page's focus update
steps keep), if it is still in the arena. -/
def focusedElement (d : L4Factoidal.DOM.Dom) : Option Nat :=
  (List.range d.size).find? fun k => (d.get k).states &&& 8 != 0

/-- The element key events are fired at: the focused element, else the editing host of
the selection, else the `body`, else the document element. -/
def keyTarget (s : State) : Nat :=
  match focusedElement s.dom with
  | some f => f
  | none =>
    match keyHost s with
    | some h => h
    | none => (L4Factoidal.DOM.Editing.bodyOf (editView s)).getD 0

/-- A key in the focused text control (`Editing.mutableTextControl`): the control and the
key's command there (`Editing.textKeyCommandIn`), which `textEdit` (op 179) then runs. -/
def textKeyOf (s : State) (k : L4Factoidal.DOM.Editing.KeyInput) : Option (Nat × String × String) :=
  match focusedElement s.dom with
  | some f =>
    if L4Factoidal.DOM.Editing.mutableTextControl s.dom f then
      let multiline := L4Factoidal.DOM.Editing.tagOf s.dom f == "textarea"
      (L4Factoidal.DOM.Editing.textKeyCommandIn multiline k).map fun (c, v) => (f, c, v)
    else none
  | none => none

/-- A caret key in the focused mutable text control: the control and its `@caret` or `@extend`
command (`Editing.caretKeyCommand`; issue 1578). -/
def caretKeyOf (s : State) (k : L4Factoidal.DOM.Editing.KeyInput) : Option (Nat × String) :=
  match focusedElement s.dom with
  | some f =>
    if L4Factoidal.DOM.Editing.mutableTextControl s.dom f then
      (L4Factoidal.DOM.Editing.caretKeyCommand k).map fun c => (f, c)
    else none
  | none => none

/-- Open (`v`) or close the picker of select `k`, as a recorded change (`tree_op` 12). -/
def setPicker (s : State) (k : Nat) (v : Bool) : State :=
  match pickerChange s.dom k v with
  | some st => (change s (.setStates k st) fun d => changed (.setStates k st) (d.setNode k fun x => { x with states := st })).1
  | none => s

/-- The select pickers that are open, except `keep`'s. -/
def openPickers (s : State) (keep : Nat) : List Nat :=
  (List.range s.dom.size).filter fun k => k != keep && Forms.isHtml s.dom k ["select"] &&
    L4Factoidal.DOM.FormControls.pickerOpen s.dom k

/-- The default action of a primary press at `k` for the select pickers (HTML §4.10.7: "the
user agent should allow the user to open the picker" on mousedown): every other open picker
closes (light dismiss); a press on a drop-down box toggles its picker. -/
def pickerPress (s : State) (k : Nat) : State :=
  let s := (openPickers s k).foldl (fun s j => setPicker s j false) s
  if L4Factoidal.DOM.FormControls.dropDown s.dom k then
    setPicker s k (!L4Factoidal.DOM.FormControls.pickerOpen s.dom k)
  else s

/-- A key with no modifier in a focused drop-down box: Space and Enter open a closed picker and
close an open one, Escape closes it. `none` for any other key or element. -/
def pickerKey (s : State) (k : L4Factoidal.DOM.Editing.KeyInput) : Option State :=
  if k.shift || k.ctrl || k.alt || k.cmd then none else
  match focusedElement s.dom with
  | some f =>
    if !L4Factoidal.DOM.FormControls.dropDown s.dom f then none
    else if k.key == " " || k.key == "Enter" then some (setPicker s f (!L4Factoidal.DOM.FormControls.pickerOpen s.dom f))
    else if k.key == "Escape" && L4Factoidal.DOM.FormControls.pickerOpen s.dom f then some (setPicker s f false)
    else none
  | none => none

/-- A key with no modifier in the focused `select`: the select and the option the key picks
(`DOM.FormControls.keyOption`). -/
def selectKeyOf (s : State) (k : L4Factoidal.DOM.Editing.KeyInput) : Option (Nat × Nat) :=
  if k.shift || k.ctrl || k.alt || k.cmd then none else
  match focusedElement s.dom with
  | some f =>
    if L4Factoidal.DOM.Forms.isHtml s.dom f ["select"] then
      (L4Factoidal.DOM.FormControls.keyOption s.dom f k.key).map (f, ·)
    else none
  | none => none

/-- Implicit submission (`DOM.FormControls.implicitSubmission`) of Enter in the focused
element, if it is a field that has it. -/
def implicitOf (s : State) : Option L4Factoidal.DOM.FormControls.Implicit :=
  (focusedElement s.dom).bind (L4Factoidal.DOM.FormControls.implicitSubmission s.dom)

/-- The focus is in a text control or the selection in an editing host: the keys that
scroll a page (space, the arrows, Page Up and Down, Home, End) edit or move the caret
there instead. -/
def keyEdits (s : State) : Bool :=
  (keyHost s).isSome ||
    match focusedElement s.dom with
    | some f => L4Factoidal.DOM.Editing.mutableTextControl s.dom f ||
      L4Factoidal.DOM.FormControls.dropDown s.dom f
    | none => false

/-- Op 177 in the current document: `contentEditable` (c), editability (i), design mode
(d, d1, d0) and the focus of an editing host (f). -/
def editingHostOp (id : Nat) (q : String) : Op String := do
  let s ← get
  let d := s.dom
  let ed := { L4Factoidal.DOM.Editing.Ed.start d none s.edit {} with doc := s.hostEdits.selectionDoc }
  match q with
  | "c" => if id < d.size && (d.get id).type == .element then return L4Factoidal.DOM.Editing.contentEditable d id else throw (-2)
  | "i" => return if id < d.size && (L4Factoidal.DOM.Editing.isEditable ed id || L4Factoidal.DOM.Editing.isEditingHost ed id) then "1" else "0"
  | "d" => return if s.edit.design then "on" else "off"
  | "d1" => set { s with edit := { s.edit with design := true } }; return ""
  | "d0" => set { s with edit := { s.edit with design := false } }; return ""
  | "f" =>
    -- `focus()` of an editing host: the selection moves into it (a caret at its first
    -- caret position, `Editing.firstCaret`) unless it is in it already
    if id ≥ d.size || !L4Factoidal.DOM.Editing.isEditingHost ed id then return ""
    let inside := match s.selection.bind fun k => (s.live.ranges[k]?).join with
      | some r => d.isInclusiveAncestor id r.start.node
      | none => false
    if inside then return ""
    let bp := L4Factoidal.DOM.Editing.firstCaret ed id
    let r : Rng := ⟨bp, bp⟩
    match s.selection with
    | some k => setRange k r
    | none =>
      let rid ← newRange r
      setSelection (some rid) 1
    return ""
  | _ => throw (-2)

/-- `Selection.modify(alter, direction, granularity)` (op 178, `q` the three words): the
focus moves (`Editing.modifyFocus`), inside the editing host of the selection when there
is one, else inside the `body`; with "move" the selection collapses there (a selection
that is not collapsed collapses to its end or start for one character), with "extend" the
anchor stays. -/
def selModify (q : String) : Op Unit := do
  let s ← get
  let d := s.dom
  let some rid := s.selection | return
  let r ← getRange rid
  let (alter, direction, granularity) := match (q.splitOn " ").map L4Factoidal.DOM.Editing.lower with
    | [a, b, c] => (a, b, c)
    | _ => ("", "", "")
  let forward := direction == "forward" || direction == "right"
  if !forward && direction != "backward" && direction != "left" then return
  let ed := editView s
  let host := keyHost s
  let limit := host.getD ((L4Factoidal.DOM.Editing.bodyOf ed).getD 0)
  let backwards := s.selDirection == 2
  let anchor := if backwards then r.stop else r.start
  let focus := if backwards then r.start else r.stop
  if alter == "move" then
    let target :=
      if !r.collapsed && granularity == "character" then some (if forward then r.stop else r.start)
      else L4Factoidal.DOM.Editing.modifyFocus ed limit host.isSome focus forward granularity
    match target with
    | some bp => setRange rid ⟨bp, bp⟩; setSelection (some rid) 0
    | none => pure ()
  else if alter == "extend" then
    match L4Factoidal.DOM.Editing.modifyFocus ed limit host.isSome focus forward granularity with
    | some bp =>
      if position d bp anchor == .before then
        setRange rid ⟨bp, anchor⟩; setSelection (some rid) 2
      else
        setRange rid ⟨anchor, bp⟩; setSelection (some rid) 1
    | none => pure ()

def editOpM (ix : L4Factoidal.Rendering.CSS.RuleIndex) (id op : Nat) (q : String) : Op String := do
  let b := fun (v : Bool) => if v then "1" else "0"
  match op with
  | 175 =>
    match q.splitOn "\x00" with
    | command :: rest =>
      let (ok, ev) ← editRun ix (L4Factoidal.DOM.Editing.execCommandWithEvent command ("\x00".intercalate rest))
      match ev with
      | some (host, inputType, data) =>
        return b ok ++ "\x00" ++ toString host ++ "\x00" ++ inputType ++ (match data with
          | some v => "\x00" ++ v
          | none => "")
      | none => return b ok
    | [] => return "0"
  | 176 =>
    match q.splitOn "\x00" with
    | [which, command] =>
      let command := L4Factoidal.DOM.Editing.lower command
      match which with
      | "e" => return b (← editRun ix (L4Factoidal.DOM.Editing.queryEnabled command))
      | "i" => return b (← editRun ix (L4Factoidal.DOM.Editing.queryIndeterm command))
      | "s" => return b (← editRun ix (L4Factoidal.DOM.Editing.queryState command))
      | "u" => return b (L4Factoidal.DOM.Editing.isSupported command)
      | "v" => editRun ix (L4Factoidal.DOM.Editing.queryValue command)
      | _ => throw (-2)
    | _ => throw (-2)
  | 178 => selModify q; return ""
  | 179 =>
    -- a command in a text control (`Editing.textEdit`): the page gives the control's value
    -- and selection (UTF-16 offsets) and applies the answer; nothing of the document changes
    match q.splitOn "\x00" with
    | command :: multi :: start :: stop :: arg :: rest =>
      let chars := ("\x00".intercalate rest).toList
      let t : L4Factoidal.DOM.Editing.TextSel :=
        { chars, start := L4Factoidal.DOM.Editing.indexOfUnits chars (start.toNat?.getD 0),
          stop := L4Factoidal.DOM.Editing.indexOfUnits chars (stop.toNat?.getD 0) }
      let t := if t.start ≤ t.stop then t else { t with stop := t.start }
      let query := command.startsWith "?"
      let name := L4Factoidal.DOM.Editing.lower (if query then (command.drop 1).toString else command)
      let limit ← if query then pure none else do
        let d := (← get).dom
        let max := d.getAttributeNS? id none "maxlength" >>= L4Factoidal.HTML.Dimension.parseNonNegative
        pure (max.filter (· ≤ 2147483647))
      let st ← get
      let hist := ((st.hostEdits.textHistories.find? (·.1 == id)).map (·.2)).getD {}
      match L4Factoidal.DOM.Editing.textCommand (multi == "1") name arg.toList t limit st.hostEdits.clipboard hist with
      | none => return if query then "0" else ""
      | some (r, inputType, clip, hist') =>
        if query then return "1"
        -- the clipboard and the control's history after the command (at most 64 controls
        -- keep one: the oldest is dropped first)
        let others := st.hostEdits.textHistories.filter (·.1 != id)
        let kept := if others.size ≥ 64 then others.extract 1 others.size else others
        set { st with hostEdits := { st.hostEdits with clipboard := clip, textHistories := kept.push (id, hist') } }
        let units := L4Factoidal.DOM.Editing.unitsOfIndex
        -- The limited insert's actual event data is the new value from here to the caret.
        let dataStart := if limit.isSome && inputType == some "insertText" then s!" {units t.chars t.start}" else ""
        return s!"{units r.chars r.start} {units r.chars r.stop} {inputType.getD "-"}{dataStart}" ++
          "\x00" ++ String.ofList r.chars
    | _ => throw (-2)
  | 177 =>
    if (q == "i" || q == "f") && id < (← get).dom.size then
      -- an element's editability and the focus of an editing host are of its own document
      -- (a frame's has its own design mode and selection)
      let cur := (← get).hostEdits.selectionDoc
      modify fun s => useDoc s (ownerDoc s.dom id)
      let r ← editingHostOp id q
      modify fun s => useDoc s cur
      return r
    editingHostOp id q
  | _ => throw (-2)

/-- Run editing op `op` with the rules of the page's style sheets. -/
def editOp (s : State) (ix : L4Factoidal.Rendering.CSS.RuleIndex) (id op : Nat) (q : String) : State × Except Int String :=
  match (editOpM ix id op q).run s with
  | .ok (a, s') => (s', .ok a)
  | .error e => (s, .error e)

/-! ## Keys in editable content (`Hosts.PageEvents.key`) -/

/-- Run the editing command of a key: the state after it, whether the action was taken
and changed the document, and the `input` event to fire (host, `inputType`, `data`). -/
def editKey (s : State) (ix : L4Factoidal.Rendering.CSS.RuleIndex) (command value : String) :
    State × Bool × Option (Nat × String × Option String) :=
  -- in the document of the focus (a frame's, `keyDoc`), then the current one again
  let cur := s.hostEdits.selectionDoc
  match (editRun ix (L4Factoidal.DOM.Editing.execCommandWithEvent command value)).run (keyView s) with
  -- a key whose command changed nothing fires no `input` event
  | .ok ((ok, ev), s') => (useDoc s' cur, ok && s'.changes != s.changes, ev)
  | .error _ => (s, false, none)

/-- The target range of the `beforeinput` event of a key's editing command
(`Editing.targetRange`): the page is not changed. -/
def editTarget (s : State) (ix : L4Factoidal.Rendering.CSS.RuleIndex) (command value : String) : Option Rng :=
  let s := keyView s
  let ed := { L4Factoidal.DOM.Editing.Ed.start s.dom (s.selection.bind fun k => (s.live.ranges[k]?).join) s.edit
    { sheet := editSheet ix } with doc := s.hostEdits.selectionDoc }
  ((L4Factoidal.DOM.Editing.targetRange command value).run ed).1

/-- ArrowLeft or ArrowRight in an editing host: the selection moves. -/
def caretMove (s : State) (k : L4Factoidal.DOM.Editing.KeyInput) : State :=
  let cur := s.hostEdits.selectionDoc
  let s := keyView s
  let s := match L4Factoidal.DOM.Editing.caretKey (editView s) k, s.selection with
    | some r, some rid => { s with live := { s.live with ranges := s.live.ranges.set! rid (some r) } }
    | _, _ => s
  useDoc s cur

/-- Run op `op`: the state after it (unchanged when it throws) and the answer. -/
def domOp (s : State) (id op : Nat) (q : String) : State × Except Int String :=
  match (domOpM id op q).run s with
  | .ok (a, s') => (s', .ok a)
  | .error e => (s, .error e)

end L4Factoidal.WasmVM.Hosts.Dom
