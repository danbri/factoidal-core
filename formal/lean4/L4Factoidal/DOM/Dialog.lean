/-
L4Factoidal.DOM.Dialog — the decisions of the `dialog` element (HTML §4.11.4 "The dialog
element") that depend only on the tree: the `closedby` attribute and the computed closed-by
state, and the control that the dialog focusing steps focus.

Specification: HTML Living Standard §4.11.4 (the `closedby` attribute, "computed closed-by
state", "dialog focusing steps"), §6.6.4 ("focus delegate", "autofocus delegate").

Which dialogs are open and which is modal is the page's state (the page objects of
`tools/wasmvm/quickjs/prelude.js`). A modal dialog is mirrored into `Node.states` bit 2 (as
for `:modal`), and this module reads it from there. The page objects ask through
`node_query` op 174 (`answer`).
-/
import L4Factoidal.DOM.Focus

namespace L4Factoidal.DOM.Dialog
open L4Factoidal.DOM L4Factoidal.DOM.Forms L4Factoidal.DOM.Focus

/-- The states of the `closedby` attribute (HTML §4.11.4): "The closedby attribute is an
enumerated attribute with the following keywords and states: any (Any), closerequest (Close
request), none (None). The attribute's missing value default and invalid value default are
both the Auto state." -/
inductive ClosedBy where
  | any | closeRequest | none | auto
  deriving DecidableEq, Repr, Inhabited

/-- The keyword of a state, as the `closedBy` IDL attribute gives it. -/
def ClosedBy.keyword : ClosedBy → String
  | .any => "any"
  | .closeRequest => "closerequest"
  | .none => "none"
  | .auto => "auto"

/-- The state of a `closedby` attribute value (`none`: the attribute is missing). The
keywords match ASCII case-insensitively (HTML §2.3.3 "enumerated attribute"). -/
def attrState : Option String → ClosedBy
  | some v =>
    let l := Dom.asciiLower v
    if l == "any" then .any
    else if l == "closerequest" then .closeRequest
    else if l == "none" then .none
    else .auto
  | Option.none => .auto

/-- "The computed closed-by state" (HTML §4.11.4): "1. If dialog's closedby attribute is not
in the Auto state, then return that state. 2. If dialog's is modal is true, then return Close
request. 3. Return None." -/
def computed (state : ClosedBy) (isModal : Bool) : ClosedBy :=
  match state with
  | .auto => if isModal then .closeRequest else .none
  | s => s

/-- The dialog is modal: its "is modal" flag, mirrored into `Node.states` bit 2. -/
def isModal (d : Dom) (k : NodeId) : Bool := (d.get k).states / 2 % 2 == 1

/-- The computed closed-by state of dialog `k`. -/
def computedOf (d : Dom) (k : NodeId) : ClosedBy :=
  computed (attrState (attr? d k "closedby")) (isModal d k)

/-- `k` or an ancestor (across shadow roots) has the `inert` attribute. -/
def inert (d : Dom) (k : NodeId) : Bool := Id.run do
  let mut n := k
  for _ in [0:d.size + 1] do
    if n ≥ d.size then return false
    if (d.get n).type == .element && (attr? d n "inert").isSome then return true
    let node := d.get n
    match node.parent.orElse (fun _ => if d.isShadowRoot n then node.host else Option.none) with
    | some p => n := p
    | Option.none => return false
  return false

/-- The descendants of `k` in tree order, `k` excluded. -/
def descendants (d : Dom) (k : NodeId) : List NodeId := ((d.treeOrder k).toList.filter (· != k))

/-- "Autofocus delegate" (HTML §6.6.4) of `k`: "For each descendant of target's
descendants, in tree order: 1. If descendant does not have an autofocus content attribute,
then continue. 2. Let focusable area be descendant, if descendant is a focusable area;
otherwise let focusable area be the result of getting the focusable area for descendant ...
4. If focusable area is null, then continue. ... 5. Return focusable area. Return null." -/
def autofocusDelegate (d : Dom) (k : NodeId) : Option NodeId :=
  (descendants d k).findSome? fun x =>
    if (d.get x).type == .element && (attr? d x "autofocus").isSome then focusTarget d x else Option.none

/-- "Focus delegate" (HTML §6.6.4) of a dialog `k`: its autofocus delegate; else, "for each
descendant of whereToLook's descendants, in tree order: ... If focusTarget is a dialog
element and descendant is sequentially focusable, then set focusableArea to descendant.
... Otherwise, set focusableArea to the result of getting the focusable area for
descendant"; the first that is not null. -/
def focusDelegate (d : Dom) (k : NodeId) : Option NodeId :=
  match autofocusDelegate d k with
  | some t => some t
  | Option.none =>
    (descendants d k).findSome? fun x =>
      if (sequentialIndex d x).isSome then some x
      else if focusable d x then Option.none
      else focusTarget d x

/-- The control of "the dialog focusing steps" (HTML §4.11.4): "1. If subject is inert,
return. 2. Let control be null. 3. If subject has the autofocus attribute, then set control to
subject. 4. If control is null, then set control to the focus delegate of subject. 5. If
control is null, then set control to subject. 6. Run the focusing steps for control."
Foafnaut focuses the dialog itself in step 5, as Chrome and Firefox do. `none`: the subject
is inert and nothing is focused. -/
def focusControl (d : Dom) (k : NodeId) : Option NodeId :=
  if inert d k then Option.none
  else if (attr? d k "autofocus").isSome then some k
  else (focusDelegate d k).getD k |> some

/-- An HTML `dialog` element with an `open` attribute. -/
def isOpenDialog (d : Dom) (k : NodeId) : Bool := isHtml d k ["dialog"] && (attr? d k "open").isSome

/-- "Find the nearest clicked dialog" (HTML §4.11.5) for a pointer event at `target`
(`outside`: the event's clientX and clientY are outside the bounds of `target`): "If target is
a dialog element, target has an open attribute, target's is modal is true, and event's clientX
and clientY are outside the bounds of target, then return null. ... While currentNode is not
null: If currentNode is a dialog element and currentNode has an open attribute, then return
currentNode. Set currentNode to currentNode's parent in the flat tree." Foafnaut walks
parents, and from a shadow root its host. -/
def nearestClicked (d : Dom) (target : NodeId) (outside : Bool) : Option NodeId := Id.run do
  if target < d.size && isOpenDialog d target && isModal d target && outside then return Option.none
  let mut k := target
  for _ in [0:d.size + 1] do
    if k ≥ d.size then return Option.none
    if isOpenDialog d k then return some k
    let node := d.get k
    match node.parent.orElse (fun _ => if d.isShadowRoot k then node.host else Option.none) with
    | some p => k := p
    | Option.none => return Option.none
  return Option.none

/-- The pointerup step of "light dismiss open dialogs" (HTML §4.11.5): "Let sameTarget be true
if ancestor is document's dialog pointerdown target. ... If sameTarget is false, then return.
Let topmostDialog be the last element of document's open dialogs list. If ancestor is
topmostDialog, then return. If topmostDialog's computed closed-by state is not Any, then
return. ... Request to close topmostDialog's close watcher with false." True: request the
close. -/
def dismisses (down up : Option NodeId) (top : NodeId) (topState : ClosedBy) : Bool :=
  down == up && up != some top && topState == .any

/-- Wire form for the page objects (`node_query` op 174) on dialog `k`: `q` "c" the
computed closed-by state ("any", "closerequest" or "none"); "f" the control of the dialog
focusing steps ("" for none); on a pointer event's target `k`, "n0" or "n1" the nearest
clicked dialog ("n1": the point is outside the target's bounds); on the topmost open dialog
`k`, "L" then the dialog of the pointerdown and of the pointerup ("-" for none) separated by a
comma: "1" when light dismiss requests its close. -/
def answer (d : Dom) (k : NodeId) (q : String) : String :=
  if q == "c" then (computedOf d k).keyword
  else if q == "f" then match focusControl d k with
    | some t => toString t
    | Option.none => ""
  else if q == "n0" || q == "n1" then match nearestClicked d k (q == "n1") with
    | some t => toString t
    | Option.none => ""
  else if q.startsWith "L" then
    match ((q.drop 1).toString.splitOn ",") with
    | [a, b] => if dismisses a.toNat? b.toNat? k (computedOf d k) then "1" else "0"
    | _ => "0"
  else ""

/-! ## What is proved -/

/-- Says: the computed closed-by state is never Auto, so `closedBy` always answers one of
"any", "closerequest" and "none". -/
theorem computed_ne_auto (s : ClosedBy) (m : Bool) : computed s m ≠ .auto := by
  cases s <;> cases m <;> simp [computed]

/-- Says: an attribute in a state other than Auto decides the computed state, modal or not.
Does not say: anything about which dialogs a close request reaches (the page's close watchers). -/
theorem computed_explicit (s : ClosedBy) (m : Bool) (h : s ≠ .auto) : computed s m = s := by
  cases s <;> simp_all [computed]

/-- Says: with no `closedby` attribute, a modal dialog answers close requests (Close request)
and a dialog that is not modal answers none (None). -/
theorem computed_missing (m : Bool) :
    computed (attrState Option.none) m = if m then .closeRequest else .none := by
  cases m <;> rfl

/-- Says: the dialog focusing steps focus nothing in an inert dialog. -/
theorem focusControl_inert (d : Dom) (k : NodeId) (h : inert d k = true) : focusControl d k = Option.none := by
  simp [focusControl, h]

/-! ## Tests -/

#guard attrState (some "AnY") == .any && attrState (some "ClOsErEqUeSt") == .closeRequest
#guard attrState (some "NoNe") == .none && attrState (some "invalid") == .auto && attrState (some "") == .auto
#guard attrState Option.none == .auto
#guard computed .auto true == .closeRequest && computed .auto false == .none && computed .any false == .any
#guard (computed (attrState (some "none")) true).keyword == "none"

private def el (lname : String) (attrs : List (String × String)) (parent : Option NodeId) (kids : List NodeId)
    (states : Nat := 0) : Node :=
  { type := .element, ns := some htmlNS, lname, parent, kids := kids.toArray, states,
    attrs := (attrs.map fun (k, v) => ({ lname := k, value := v } : Attr)).toArray }

/-- 0 document > dialog open(1, modal) > [div(2), button tabindex=-1(3), button(4)];
dialog(5) > [input(6), button autofocus(7)]; dialog autofocus(8) > button(9); dialog(10) > p(11);
div inert(12) > dialog(13) > button(14); dialog closedby=any(15). -/
private def tree : Dom :=
  { nodes := #[
      { type := .document, kids := #[1, 5, 8, 10, 12, 15] },
      el "dialog" [("open", "")] (some 0) [2, 3, 4] 2, el "div" [] (some 1) [], el "button" [("tabindex", "-1")] (some 1) [],
      el "button" [] (some 1) [],
      el "dialog" [] (some 0) [6, 7], el "input" [] (some 5) [], el "button" [("autofocus", "")] (some 5) [],
      el "dialog" [("autofocus", "")] (some 0) [9], el "button" [] (some 8) [],
      el "dialog" [] (some 0) [11], el "p" [] (some 10) [],
      el "div" [("inert", "")] (some 0) [13], el "dialog" [] (some 12) [14], el "button" [] (some 13) [],
      el "dialog" [("closedby", "any")] (some 0) []] }

-- the first sequentially focusable descendant (a tabindex=-1 button is skipped)
#guard focusControl tree 1 == some 4
-- a descendant with autofocus comes first
#guard focusControl tree 5 == some 7
-- the dialog's own autofocus
#guard focusControl tree 8 == some 8
-- no focusable descendant: the dialog itself
#guard focusControl tree 10 == some 10
-- inert: nothing
#guard focusControl tree 13 == Option.none
#guard answer tree 1 "c" == "closerequest" && answer tree 5 "c" == "none" && answer tree 15 "c" == "any"
#guard answer tree 1 "f" == "4" && answer tree 13 "f" == ""
-- light dismiss: a press inside dialog 1 finds it; outside a modal dialog's bounds, none
#guard nearestClicked tree 4 false == some 1 && nearestClicked tree 1 true == Option.none
#guard nearestClicked tree 12 false == Option.none
-- press and release outside every dialog: a topmost `closedby=any` dialog closes
#guard answer tree 15 "L-,-" == "1" && answer tree 15 "L15,15" == "0" && answer tree 15 "L1,-" == "0"
#guard answer tree 1 "L-,-" == "0"

/-- Says: light dismiss closes only a dialog whose computed closed-by state is Any. -/
theorem dismisses_any (down up : Option NodeId) (top : NodeId) (s : ClosedBy)
    (h : dismisses down up top s = true) : s = .any := by
  simp only [dismisses, Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

end L4Factoidal.DOM.Dialog
