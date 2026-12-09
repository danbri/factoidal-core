/-
L4Factoidal.DOM.Focus — which element takes the focus (HTML §6.6 "Focus").

Specification: HTML Living Standard §6.6.2 (focusable areas), §6.6.3 (the `tabindex`
attribute), §6.6.4 (the focusing steps, "get the focusable area"), DOM §4.8
(`delegatesFocus`).

The focused element is the page's state (it is mirrored into `Node.states` bit 8 so that
`:focus`, `:focus-visible` and `:focus-within` match). What `element.focus()` focuses is
decided here from the tree: the element when it is a focusable area, else, for a shadow host
whose shadow root delegates focus, the first focusable area inside.

Sequential navigation within a document uses `sequentialCandidates`. The event host checks
current render visibility and runs the DOM focus update steps.
-/
import L4Factoidal.DOM.Forms
import L4Factoidal.DOM.Shadow

namespace L4Factoidal.DOM.Focus
open L4Factoidal.DOM L4Factoidal.DOM.Forms

def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\x0C' || c == '\r'

/-- A valid integer of a `tabindex` attribute (the rules for parsing integers, HTML §2.3.4.1). -/
def tabindex? (s : String) : Option Int :=
  let cs := s.toList.dropWhile isWs
  let (neg, cs) := match cs with
    | '-' :: r => (true, r)
    | '+' :: r => (false, r)
    | r => (false, r)
  let ds := cs.takeWhile fun c => '0' ≤ c && c ≤ '9'
  if ds.isEmpty then none
  else
    let v : Int := (ds.foldl (fun n c => n * 10 + (c.toNat - 48)) 0 : Nat)
    some (if neg then -v else v)

/-- An editing host: `contenteditable` in the true or plaintext-only state. -/
def editingHost (d : Dom) (k : NodeId) : Bool :=
  match attr? d k "contenteditable" with
  | some v => let l := Dom.asciiLower v; l == "" || l == "true" || l == "plaintext-only"
  | none => false

/-- A focusable area (HTML §6.6.2): an HTML element that is not a disabled form control and
that has a `tabindex` with a valid integer, or is one of the elements focusable by default:
`a` and `area` with `href`, `button`, `input` other than hidden, `select`, `textarea`, the
`summary` of a `details`, `iframe`, an editing host; an SVG `a` with `href`. -/
def focusable (d : Dom) (k : NodeId) : Bool :=
  let x := d.get k
  x.type == .element && !disabledControl d k &&
  (((attr? d k "tabindex").bind tabindex?).isSome ||
    (isHtml d k ["a", "area"] && (attr? d k "href").isSome) ||
    isHtml d k ["button", "select", "textarea", "iframe"] ||
    (isHtml d k ["input"] && inputType d k != "hidden") ||
    isDetailsSummary d k || (x.ns == some htmlNS && editingHost d k) ||
    (x.ns == some svgNS && x.lname == "a" && x.attrs.any fun a => a.lname == "href"))

/-- The first focusable area among the shadow-including descendants of `k`, in
shadow-including tree order (a shadow root's tree before the host's children). -/
def firstFocusableGo (d : Dom) : Nat → List NodeId → Option NodeId
  | 0, _ => none
  | _, [] => none
  | fuel + 1, x :: rest =>
    if focusable d x then some x
    else
      let nd := d.get x
      let shadow := match nd.shadow with | some s => [s] | none => []
      firstFocusableGo d fuel (shadow ++ nd.kids.toList ++ rest)

/-- The modal dialog that blocks its document (HTML §4.11.4 "Set subject's node document to
be blocked by the modal dialog subject"; HTML §6.6.1 "blocked by a modal dialog"): the element
whose `Node.states` bit 64 is set. The page objects set it on the topmost modal dialog only. -/
def blockingDialog (d : Dom) : Option NodeId :=
  (List.range d.size).find? fun k => (d.get k).type == .element && (d.get k).states / 64 % 2 == 1

/-- The root of `k` across shadow roots: the last node of the walk from `k` by parents, and
from a shadow root to its host. -/
def rootOf (d : Dom) (k : NodeId) : NodeId := Id.run do
  let mut n := k
  for _ in [0:d.size + 1] do
    if n ≥ d.size then return n
    let node := d.get n
    match node.parent.orElse (fun _ => if d.isShadowRoot n then node.host else none) with
    | some p => n := p
    | none => return n
  return n

/-- Node `k` is inert (HTML §6.3 "inert subtrees"): it or a shadow-including ancestor has the
`inert` attribute (HTML §6.3.1), or its document is blocked by the modal dialog `blk` (from
`blockingDialog`) and `k` is not a shadow-including inclusive descendant of it ("While document
is so blocked, every node that is connected to document, with the exception of the subject
element and its flat tree descendants, must become inert"). A node of another document (a
frame's) is not made inert by `blk`. -/
def inert (d : Dom) (blk : Option NodeId) (k : NodeId) : Bool := Id.run do
  let mut n := k
  let mut seenBlocker := false
  for _ in [0:d.size + 1] do
    if n ≥ d.size then break
    let node := d.get n
    if node.type == .element && (attr? d n "inert").isSome then return true
    if blk == some n then seenBlocker := true
    match node.parent.orElse (fun _ => if d.isShadowRoot n then node.host else none) with
    | some p => n := p
    | none => break
  match blk with
  | some b => return !seenBlocker && rootOf d b == n
  | none => return false

/-- "Get the focusable area" for `element.focus()` (HTML §6.6.4), before inertness: the element
when it is a focusable area; for a shadow host whose shadow root has `delegatesFocus`, the first
focusable area in its shadow tree; else none (the focus does not move). -/
def focusTargetTree (d : Dom) (k : NodeId) : Option NodeId :=
  if focusable d k then some k
  else match (d.get k).shadow with
    | some s =>
      if ((d.get s).shadowInit.map (·.delegatesFocus)).getD false then
        firstFocusableGo d (d.size + 1) [s]
      else none
    | none => none

/-- `focusTargetTree`, and none when that area is inert: "inert nodes cannot be focused"
(HTML §6.3; the focusing steps stop on an inert area). -/
def focusTarget (d : Dom) (k : NodeId) : Option NodeId :=
  match focusTargetTree d k with
  | some t => if inert d (blockingDialog d) t then none else some t
  | none => none

/-- The focus delegate of `k` (HTML §6.6.4, used by the dialog focusing steps): the first
focusable area among its shadow-including descendants, `k` itself excluded. -/
def focusDelegate (d : Dom) (k : NodeId) : Option NodeId :=
  let nd := d.get k
  firstFocusableGo d (d.size + 1) ((match nd.shadow with | some s => [s] | none => []) ++ nd.kids.toList)

/-- The walk of `pressTarget`: `k`, then its ancestors, a shadow root's host after the
root; the first that `focus()` would focus something for. -/
def pressTargetGo (d : Dom) : Nat → NodeId → Option NodeId
  | 0, _ => none
  | fuel + 1, k =>
    match focusTarget d k with
    | some t => some t
    | none =>
      let nd := d.get k
      match nd.parent with
      | some p => pressTargetGo d fuel p
      | none =>
        match (if d.isShadowRoot k then nd.host else none) with
        | some h => pressTargetGo d fuel h
        | none => none

/-- The focusable area a press of a pointer on `k` focuses (HTML §6.6.4 "focusing steps"
for a click: the nearest inclusive ancestor in the flat tree that is a focusable area, a
shadow host that delegates focus giving its first focusable area); none: the press
focuses nothing and the focused element loses the focus. -/
def pressTarget (d : Dom) (k : NodeId) : Option NodeId := pressTargetGo d (2 * d.size + 2) k

/-- Wire form for the page objects (`node_query` op 189): with `q` "" the node that `focus()`
on `k` focuses, with "d" the focus delegate of `k`, with "p" the node a press of a pointer
on `k` focuses; "" for none. -/
def answer (d : Dom) (k : NodeId) (q : String) : String :=
  match (if q == "d" then focusDelegate d k else if q == "p" then pressTarget d k else focusTarget d k) with
  | some t => toString t
  | none => ""

/-! ## What is proved -/

/-- Says: the walk answers only focusable areas. Does not say: that it is the first in tree
order on every arena (it is on a well-formed one, where the fuel suffices). -/
theorem firstFocusableGo_focusable (d : Dom) (fuel : Nat) (work : List NodeId) (t : NodeId)
    (h : firstFocusableGo d fuel work = some t) : focusable d t = true := by
  induction fuel generalizing work with
  | zero => simp [firstFocusableGo] at h
  | succ n ih =>
    cases work with
    | nil => simp [firstFocusableGo] at h
    | cons x rest =>
      simp only [firstFocusableGo] at h
      split at h
      · rename_i hx
        simp only [Option.some.injEq] at h
        subst h
        exact hx
      · exact ih _ h

/-- Says: `focus()` only ever focuses a focusable area: whatever element it is called on,
the node that takes the focus satisfies `focusable`. -/
theorem focusTargetTree_focusable (d : Dom) (k t : NodeId) (h : focusTargetTree d k = some t) :
    focusable d t = true := by
  unfold focusTargetTree at h
  split at h
  · rename_i hk
    simp only [Option.some.injEq] at h
    subst h
    exact hk
  · split at h
    · split at h
      · exact firstFocusableGo_focusable d _ _ t h
      · simp at h
    · simp at h

/-- Says: `focus()` only ever focuses a focusable area. -/
theorem focusTarget_focusable (d : Dom) (k t : NodeId) (h : focusTarget d k = some t) :
    focusable d t = true := by
  unfold focusTarget at h
  split at h
  · rename_i t' ht
    split at h
    · simp at h
    · simp only [Option.some.injEq] at h
      subst h
      exact focusTargetTree_focusable d k t' ht
  · simp at h

/-- Says: `focus()` never focuses an inert node (an `inert` subtree, or content outside the
modal dialog that blocks the document). Does not say: that the blocking dialog is the right one
(the page objects choose it). -/
theorem focusTarget_not_inert (d : Dom) (k t : NodeId) (h : focusTarget d k = some t) :
    inert d (blockingDialog d) t = false := by
  unfold focusTarget at h
  split at h
  · rename_i t' _
    split at h
    · simp at h
    · rename_i hi
      simp only [Option.some.injEq] at h
      subst h
      simpa using hi
  · simp at h

/-- Says: a press of a pointer only ever focuses a focusable area, wherever in the tree the
press is. Does not say: that the area is the nearest one on an arena whose parent links
make a cycle (the fuel then ends the walk with none). -/
theorem pressTarget_focusable (d : Dom) (k t : NodeId) (h : pressTarget d k = some t) :
    focusable d t = true := by
  unfold pressTarget at h
  generalize 2 * d.size + 2 = fuel at h
  induction fuel generalizing k with
  | zero => simp [pressTargetGo] at h
  | succ n ih =>
    simp only [pressTargetGo] at h
    split at h
    · rename_i t' ht
      simp only [Option.some.injEq] at h
      subst h
      exact focusTarget_focusable d k t' ht
    · split at h
      · exact ih _ h
      · split at h
        · exact ih _ h
        · simp at h

/-- Says: a focus delegate is a focusable area. -/
theorem focusDelegate_focusable (d : Dom) (k t : NodeId) (h : focusDelegate d k = some t) :
    focusable d t = true := firstFocusableGo_focusable d _ _ t h

/-- Refusal. Says: a disabled form control is not a focusable area, so (with the theorems
above) script can never focus one. -/
theorem disabled_not_focusable (d : Dom) (k : NodeId) (h : disabledControl d k = true) :
    focusable d k = false := by
  simp [focusable, h]

/-! ## Tests -/

private def el (lname : String) (attrs : List (String × String)) (parent : Option NodeId) (kids : List NodeId)
    (shadow : Option NodeId := none) : Node :=
  { type := .element, ns := some htmlNS, lname, parent, kids := kids.toArray, shadow,
    attrs := (attrs.map fun (k, v) => ({ lname := k, value := v } : Attr)).toArray }

/-- 0 document > div(1), button(2), button disabled(3), div tabindex=-1(4), a(5), a href(6),
div host(7) [shadow root 8 delegatesFocus > span(9), input(10)], div host(11) [shadow root 12 > input(13)],
input type=hidden(14), div contenteditable(15). -/
private def tree : Dom :=
  { nodes := #[
      { type := .document, kids := #[1, 2, 3, 4, 5, 6, 7, 11, 14, 15] },
      el "div" [] (some 0) [], el "button" [] (some 0) [], el "button" [("disabled", "")] (some 0) [],
      el "div" [("tabindex", "-1")] (some 0) [], el "a" [] (some 0) [], el "a" [("href", "x")] (some 0) [],
      el "div" [] (some 0) [] (some 8),
      { type := .fragment, host := some 7, kids := #[9, 10], shadowInit := some { delegatesFocus := true } },
      el "span" [] (some 8) [], el "input" [] (some 8) [],
      el "div" [] (some 0) [] (some 12),
      { type := .fragment, host := some 11, kids := #[13], shadowInit := some {} },
      el "input" [] (some 12) [],
      el "input" [("type", "hidden")] (some 0) [], el "div" [("contenteditable", "")] (some 0) []] }

#guard !focusable tree 1 && focusable tree 2 && !focusable tree 3 && focusable tree 4 && !focusable tree 5 && focusable tree 6
#guard !focusable tree 14 && focusable tree 15
#guard focusTarget tree 7 == some 10 && focusTarget tree 11 == none && focusTarget tree 2 == some 2 && focusTarget tree 1 == none
#guard answer tree 7 "" == "10" && answer tree 1 "" == "" && answer tree 0 "d" == "2" && answer tree 11 "d" == "13" && answer tree 1 "d" == ""
-- a press on the span inside the delegating shadow tree focuses the input there; a press on a
-- plain div focuses nothing; a press on a button focuses it
#guard pressTarget tree 9 == some 10 && pressTarget tree 1 == none && pressTarget tree 2 == some 2 && pressTarget tree 13 == some 13
#guard answer tree 9 "p" == "10" && answer tree 1 "p" == ""
#guard tabindex? " -1" == some (-1) && tabindex? "3px" == some 3 && tabindex? "x" == none && tabindex? "" == none

/-- An `inert` element and its descendants do not take sequential focus. -/
private def inertForTab (d : Dom) (k : NodeId) : Bool := Id.run do
  let mut n := k
  for _ in [0:d.size + 1] do
    if (attr? d n "inert").isSome then return true
    let node := d.get n
    match node.parent.orElse (fun _ => if d.isShadowRoot n then node.host else none) with
    | some p => n := p
    | none => return false
  return false

/-- A sequential focus stop's rank within its document scope. A negative explicit
`tabindex` still permits programmatic focus but excludes sequential traversal. -/
def sequentialIndex (d : Dom) (k : NodeId) (blk : Option NodeId := none) : Option Nat := do
  if !focusable d k || inertForTab d k || (blk.isSome && inert d blk k) then none else
  let i := ((attr? d k "tabindex").bind tabindex?).getD 0
  if i < 0 then none else some i.toNat

/-- Candidate stops in one document's sequential focus navigation scope. Positive
indices precede the ordinary order. Equal indices preserve tree order. Starting at an
excluded node, such as a programmatically focused negative `tabindex` element, follows
or reverses tree order from that node. The caller checks current render visibility. -/
def sequentialCandidates (d : Dom) (root : NodeId) (current : Option NodeId)
    (backward : Bool) : List NodeId :=
  let tree := (d.treeOrder root).toList
  let blk := blockingDialog d
  let stops := tree.filterMap fun k => (sequentialIndex d k blk).map fun i => (k,i)
  let ordered := (stops.mergeSort fun a b => b.2 == 0 || (a.2 != 0 && a.2 ≤ b.2)).map (·.1)
  let travel := fun (nodes : List NodeId) => if backward then nodes.reverse else nodes
  let next := match current with
    | none => travel ordered
    | some k =>
      let suffix := fun steps => ((travel steps).dropWhile (· != k)).drop 1
      if ordered.contains k then suffix ordered
      else if tree.contains k then suffix tree else travel ordered
  next.filter fun k => (sequentialIndex d k blk).isSome

/-- Every candidate permits sequential focus before checking renderer visibility. -/
theorem sequentialCandidates_isStop (d : Dom) (root : NodeId) (current : Option NodeId)
    (backward : Bool) (k : NodeId) (h : k ∈ sequentialCandidates d root current backward) :
    (sequentialIndex d k (blockingDialog d)).isSome = true := by
  unfold sequentialCandidates at h
  exact (List.mem_filter.mp h).2

private def tabFixture : Dom :=
  let element := fun (tag id : String) (rest : Array DOM.Attr) =>
    { type := .element, ns := some htmlNS, lname := tag, parent := some 0,
      attrs := #[{lname := "id", value := id}] ++ rest : DOM.Node }
  let button := fun (id index : String) =>
    element "button" id #[{lname := "tabindex", value := index}]
  { nodes := #[
    {type := .document, htmlDoc := true, kids := #[1,2,3,4,5,6,7,8,9]},
    element "a" "first" #[{lname := "href", value := "#"}],
    button "tie1" "2",
    element "input" "skip" #[{lname := "tabindex", value := "-1"}],
    button "tie2" "2",
    element "input" "never" #[{lname := "tabindex", value := "1"}, {lname := "disabled",value := ""}],
    button "zero" "0",
    button "head" "1",
    button "invalid" "nope",
    {element "div" "inert-box" #[{lname := "inert",value := ""}] with kids := #[10]},
    {button "inert-button" "1" with parent := some 9}] }

private def tabIds (current : Option String := none) (backward := false) : List String :=
  let matching := current.bind fun id => (tabFixture.treeOrder 0).find? (fun k => attr? tabFixture k "id" == some id)
  (sequentialCandidates tabFixture 0 matching backward).filterMap (attr? tabFixture · "id")

#guard tabIds == ["head", "tie1", "tie2", "first", "zero", "invalid"]
#guard tabIds none true == ["invalid", "zero", "first", "tie2", "tie1", "head"]
#guard tabIds (some "tie1") == ["tie2", "first", "zero", "invalid"]
#guard tabIds (some "first") true == ["tie2", "tie1", "head"]
#guard tabIds (some "skip") == ["tie2", "zero", "head", "invalid"]
#guard tabIds (some "skip") true == ["tie1", "first"]
#guard tabIds (some "invalid") == []
#guard sequentialIndex tabFixture 10 == none

/-- A document blocked by a modal dialog: 0 document > button(1), dialog open, modal and
blocking (states 2 + 64) (2) > button(3). -/
private def blocked : Dom :=
  { nodes := #[{ type := .document, kids := #[1, 2] }, el "button" [] (some 0) [],
      { el "dialog" [("open", "")] (some 0) [3] with states := 66 }, el "button" [] (some 2) []] }

-- outside the dialog nothing takes the focus; inside it does
#guard blockingDialog blocked == some 2 && focusTarget blocked 1 == none && focusTarget blocked 3 == some 3
#guard inert blocked (some 2) 1 && !inert blocked (some 2) 3 && !inert blocked none 1 && !inert blocked (some 2) 2
#guard sequentialCandidates blocked 0 none false == [3]

end L4Factoidal.DOM.Focus
