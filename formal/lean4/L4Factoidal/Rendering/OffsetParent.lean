import L4Factoidal.DOM.Arena

/-! `offsetParent`, `offsetLeft` and `offsetTop` (CSSOM View §7, "Extensions to the
HTMLElement interface").

`offsetParent` of an element is its nearest ancestor that is positioned, or is the
`body`, or (for an element that is not positioned itself) is a `td`, `th` or `table`;
it is null for the root, the `body`, an element with `position: fixed` and an element
with no box. `offsetLeft` and `offsetTop` are the element's border edge from the padding
edge of that ancestor; with no offset parent, and with a `body` that is not positioned
(as browsers do), from the origin of the page.

The decision is here, on the tree and the computed `position` of each element (a
function, so that the caller reads it from the property table when asked for and not
before); the lab's layout read (`WebDocument.measure`, op 37) supplies the boxes. -/
namespace L4Factoidal.Rendering.Offset
open L4Factoidal.DOM

/-- The element is what §7 step 2 looks for in an ancestor. -/
def stops (dom : Dom) (positioned : Nat → Bool) (staticChild : Bool) (a : Nat) : Bool :=
  positioned a || (dom.get a).lname == "body" ||
    (staticChild && ["td", "th", "table"].contains (dom.get a).lname)

/-- The nearest ancestor that `stops`, from `start` upwards; `none` when the walk leaves
the elements (the document or a shadow root) or `fuel` ancestors were tried. -/
def nearest (dom : Dom) (positioned : Nat → Bool) (staticChild : Bool) : Nat → Option Nat → Option Nat
  | 0, _ => none
  | _ + 1, none => none
  | fuel + 1, some a =>
    if (dom.get a).type != .element then none
    else if stops dom positioned staticChild a then some a
    else nearest dom positioned staticChild fuel (dom.get a).parent

/-- §7 `offsetParent`: `position` gives the computed `position` of an element. -/
def offsetParent (dom : Dom) (position : Nat → String) (id : Nat) : Option Nat :=
  let n := dom.get id
  let parentIsElement := match n.parent with
    | some p => (dom.get p).type == .element
    | none => false
  if n.type != .element || !parentIsElement || n.lname == "body" || position id == "fixed" then none
  else nearest dom (fun a => position a != "static") (position id == "static") dom.size n.parent

/-- Kind: conformance (CSSOM View §7, offsetParent step 2). Says: an offset parent is an
element, and it is positioned, or the `body`, or a table, `td` or `th` above an element
that is not positioned. Does not say: that it is the nearest such ancestor (the walk
goes up one parent at a time and stops at the first, by its definition), or anything
about boxes: an element with no box has no offset parent, which the caller decides. -/
theorem nearest_stops (dom : Dom) (positioned : Nat → Bool) (staticChild : Bool) (fuel : Nat)
    (start : Option Nat) (a : Nat) (h : nearest dom positioned staticChild fuel start = some a) :
    (dom.get a).type = .element ∧ stops dom positioned staticChild a = true := by
  induction fuel generalizing start with
  | zero => simp [nearest] at h
  | succ n ih =>
    cases start with
    | none => simp [nearest] at h
    | some s =>
      unfold nearest at h
      split at h
      · cases h
      · rename_i ht
        split at h
        · rename_i hs
          cases h
          exact ⟨by simpa using ht, hs⟩
        · exact ih _ h

/-- Kind: conformance. Says: the root element, the `body` and an element with
`position: fixed` have no offset parent. -/
theorem offsetParent_none_of_fixed (dom : Dom) (position : Nat → String) (id : Nat)
    (h : position id = "fixed") : offsetParent dom position id = none := by
  simp [offsetParent, h]

theorem offsetParent_none_of_body (dom : Dom) (position : Nat → String) (id : Nat)
    (h : (dom.get id).lname = "body") : offsetParent dom position id = none := by
  simp [offsetParent, h]

/-- The offsets of a border box at `(x, y)` from its offset parent: `parent` is the
border box origin of the offset parent with its left and top border widths, or `none`
when there is no offset parent or it is a `body` that is not positioned (the offsets are
then from the origin of the page). -/
def offsets (x y : Float) (parent : Option (Float × Float × Float × Float)) : Float × Float :=
  match parent with
  | none => (x, y)
  | some (px, py, borderLeft, borderTop) => (x - px - borderLeft, y - py - borderTop)

end L4Factoidal.Rendering.Offset
