/-
L4Factoidal.HTML.Details — the `details` element's name groups and exclusivity (HTML §4.11.1).
Issue: https://github.com/danbri/factoidal-core/issues/1543.

HTML §4.11.1: "Two details elements a and b are said to be in the same details name group if
they satisfy all of the following: Both a and b have name attributes. Their name attributes are
not the empty string. The value of a's name attribute equals the value of b's name attribute. a
and b both have the same root."

The page's objects (`tools/wasmvm/quickjs/prelude.js`) run the attribute change steps and the
insertion steps of `details`, and queue the toggle event task; the choice of which element
closes is made here (`node_query` op 50, `Hosts.Dom.nodeQueryOf`):

* `o`: "ensure details exclusivity by closing other elements if needed" for element `n`, which
  has just got an `open` attribute: the other member of its group that has `open` (at most one
  holds it; the first in tree order), or "" for none.
* `s`: "ensure details exclusivity by closing the given element if needed" (`n`'s `name`
  attribute changed): `1` when `n` must lose its `open` attribute.
* `i`: the insertion steps of every `details` in the subtree of `n` (its children for a
  DocumentFragment that was inserted; `q` after `i` is the space-separated list of inserted
  nodes): the elements that lose `open`, in the order the steps run, space-separated. Each step
  sees the closings of the steps before it.
-/
import L4Factoidal.DOM.Forms

namespace L4Factoidal.HTML.Details
open L4Factoidal.DOM L4Factoidal.DOM.Forms

/-- The name of `details` element `k` for its name group: its `name` attribute when not empty. -/
def groupName (d : Dom) (k : NodeId) : Option String :=
  if !isHtml d k ["details"] then none else
  match attr? d k "name" with
  | some v => if v.isEmpty then none else some v
  | none => none

/-- The other members of `k`'s details name group, in tree order of `k`'s root. -/
def group (d : Dom) (k : NodeId) : Array NodeId :=
  match groupName d k with
  | none => #[]
  | some nm => (d.treeOrder (d.root k)).filter fun j => j != k && groupName d j == some nm

def isOpen (d : Dom) (k : NodeId) (closed : List NodeId := []) : Bool :=
  (attr? d k "open").isSome && !closed.contains k

/-- HTML §4.11.1, "ensure details exclusivity by closing other elements if needed": "For each
other of groupMembers: If other has an open attribute, then: ... Remove other's open
attribute ... Break." -/
def closeOther (d : Dom) (k : NodeId) : Option NodeId :=
  if !isOpen d k then none else (group d k).find? (isOpen d ·)

/-- HTML §4.11.1, "ensure details exclusivity by closing the given element if needed": "If
element does not have an open attribute, then return. ... For each other of groupMembers: If
other has an open attribute, then: Remove element's open attribute. Return." `closed`: the
elements already closed by earlier steps of the same insertion. -/
def closeSelf (d : Dom) (k : NodeId) (closed : List NodeId := []) : Bool :=
  isOpen d k closed && (groupName d k).isSome && (group d k).any (isOpen d · closed)

/-- The `details` elements of the subtrees of `roots`, in tree order. -/
def detailsIn (d : Dom) (roots : List NodeId) : List NodeId :=
  roots.foldl (fun acc r => acc ++ ((d.treeOrder r).filter (isHtml d · ["details"])).toList) []

/-- The insertion steps of each `details` inserted (HTML §4.11.1: "The details element
insertion steps are: ... ensure details exclusivity by closing the given element if needed"),
in tree order: the elements that lose their `open` attribute. DOM §4.2.3 "insert" step 7 inserts
the nodes one at a time and runs the insertion steps of each node's subtree before it inserts the
next one, so the step of a `details` in root `i` does not see the `details` of roots after `i`
(they are `later`, treated as not open). -/
def insertionClosures (d : Dom) (roots : List NodeId) : List NodeId :=
  -- the details of each root, with the root's index, collected once (linear in the inserted
  -- nodes; the step below is quadratic only in the number of inserted details)
  let tagged : List (Nat × NodeId) := (roots.foldl (fun (acc : Nat × List (Nat × NodeId)) r =>
      (acc.1 + 1, ((d.treeOrder r).filter (isHtml d · ["details"])).toList.reverse.map (acc.1, ·) ++ acc.2))
      (0, [])).2.reverse
  let step := fun (closed : List NodeId) (e : Nat × NodeId) =>
    let later := (tagged.filter fun x => x.1 > e.1).map (·.2)
    if closeSelf d e.2 (closed ++ later) then e.2 :: closed else closed
  (tagged.foldl step []).reverse

/-- Op 50 (see the module doc). -/
def answer (d : Dom) (n : NodeId) (q : String) : Except Int String :=
  if n ≥ d.size then .error (-2) else
  match q.toList with
  | ['o'] => .ok ((closeOther d n).map toString |>.getD "")
  | ['s'] => .ok (if closeSelf d n then "1" else "0")
  | 'i' :: rest =>
    let roots := ((String.ofList rest).splitOn " ").filterMap String.toNat? |>.filter (· < d.size)
    .ok (" ".intercalate ((insertionClosures d (if roots.isEmpty then [n] else roots)).map toString))
  | _ => .error (-2)

/-- Kind: property. Says: the element that "closing other elements" closes is another member
of the same group, and has `open`. Does not say: that there is at most one (the page keeps
that by running these steps on each change). -/
theorem closeOther_member (d : Dom) (k j : NodeId) (h : closeOther d k = some j) :
    j ∈ group d k ∧ isOpen d j = true := by
  unfold closeOther at h
  split at h
  · cases h
  · have hm := Array.find?_some h
    exact ⟨Array.mem_of_find?_eq_some h, hm⟩

/-- Kind: property. Says: an element with no group (no `name`, an empty one, or not a
`details`) never closes itself. -/
theorem closeSelf_needs_name (d : Dom) (k : NodeId) (closed : List NodeId) (h : groupName d k = none) :
    closeSelf d k closed = false := by
  simp [closeSelf, h]

/-! ## Tests -/

private def el (lname : String) (attrs : List (String × String)) (parent : Option NodeId) (kids : List NodeId) : Node :=
  { type := .element, ns := some htmlNS, lname, parent, kids := kids.toArray,
    attrs := (attrs.map fun (k, v) => ({ lname := k, value := v } : Attr)).toArray }

/-- Document 0 > details name=a open (1), details name=a (2), details name=a open (3),
details name=b open (4), details open (5), details name="" open (6). -/
private def doc : Dom :=
  { nodes := #[
      { type := .document, kids := #[1, 2, 3, 4, 5, 6] },
      el "details" [("name", "a"), ("open", "")] (some 0) [],
      el "details" [("name", "a")] (some 0) [],
      el "details" [("name", "a"), ("open", "")] (some 0) [],
      el "details" [("name", "b"), ("open", "")] (some 0) [],
      el "details" [("open", "")] (some 0) [],
      el "details" [("name", ""), ("open", "")] (some 0) []] }

#guard group doc 1 == #[2, 3] && group doc 4 == #[] && group doc 5 == #[] && group doc 6 == #[]
#guard closeOther doc 3 == some 1 && closeOther doc 2 == none && closeOther doc 4 == none
#guard closeSelf doc 1 && !closeSelf doc 2 && !closeSelf doc 4 && !closeSelf doc 5 && !closeSelf doc 6
-- inserting the whole document as one node: 1 closes (3 is open), then 3 stays (1 is closed by then)
#guard insertionClosures doc [0] == [1]
-- inserting 1, 2, 3 as separate nodes (a fragment's children): 1 sees no other open member when
-- it is inserted and stays; 3 then closes
#guard insertionClosures doc [1, 2, 3] == [3]
#guard (answer doc 3 "o").toOption == some "1" && (answer doc 1 "s").toOption == some "1" && (answer doc 0 "i").toOption == some "1"
#guard (answer doc 0 "i1 2 3").toOption == some "3" && (answer doc 2 "x").toOption == none

end L4Factoidal.HTML.Details
