/-
L4Factoidal.Rendering.Animation.Computed: the computed values the animation engine reads,
over the property table (`Rendering.CssValues`) and `getComputedStyle`'s answers
(`Rendering.ComputedGeneric`).

- `valueOf`: the computed value of a property of an element by name, as
  `getComputedStyle` gives it (`ComputedGeneric.valueAt`): the before-change and
  after-change values of a transition, and the underlying value of an effect.
- `computeIn`: the computed value of a specified value in an element's context: a
  keyframe's value (Web Animations 1 §5.3.2 "computed keyframes"), with the CSS-wide
  keywords resolved against the parent and the initial value.
- `declaredNames`: the longhands the rules that match an element and its `style`
  attribute declare: the properties whose value can differ between two style changes
  without an inherited value changing. `declarationText`: those declarations as one text,
  the cheap test that comes first.
-/
import L4Factoidal.Rendering.ComputedGeneric
import Std.Data.HashMap

namespace L4Factoidal.Rendering.Animation.Computed
open L4Factoidal.Rendering

/-- The position of each name of a computed style (`ComputedGeneric.valueAt`'s `k`). Made
when a page with animations asks, not at start. -/
def nameIndex (_ : Unit) : Std.HashMap String Nat :=
  let names := ComputedGeneric.longhandNames ++ ComputedGeneric.otherNames
  (names.zip (List.range names.length)).foldl (fun m (n, k) => if m.contains n then m else m.insert n k) {}

/-- The computed value of the property named on element `id`; none for a name the table
does not have. -/
def valueOf (index : Std.HashMap String Nat) (v : ComputedGeneric.View) (id : Nat) (name : String) : Option String :=
  if CssValues.isCustom name then some (ComputedGeneric.computedOf v id name)
  else (index[name]?).map fun k => ComputedGeneric.valueAt v id k

/-- The computed value of `property: value` in the context of element `id`; none when the
value is not one the property takes, or holds a `var()` (not resolved here). `inherit` is
the parent's computed value, `initial` the initial one, `unset` and `revert` one of the
two by the property's inheritance. -/
def computeIn (index : Std.HashMap String Nat) (v : ComputedGeneric.View) (id : Nat) (property value : String) :
    Option String :=
  let p := CssValues.propertyName property
  if CssValues.isCustom p then some (CssValues.trimText value)
  else
    match CssValues.specified p value, CssValues.lookup p with
    | some s, some row =>
      let ctx : CssValues.ComputeCtx := {
        num := ComputedGeneric.numCtx v id
        currentColor := if ComputedGeneric.mentionsCurrentColor s then some (ComputedGeneric.computedOf v id "color") else none }
      let initial := fun (_ : Unit) => some (CssValues.initialComputed ctx row)
      let inherit := fun (_ : Unit) =>
        match ComputedGeneric.parentElement v.dom id with
        | some pid => valueOf index v pid p
        | none => initial ()
      if s == "inherit" then inherit ()
      else if s == "initial" then initial ()
      else if s == "unset" || s == "revert" || s == "revert-layer" then (if row.inherited then inherit () else initial ())
      else if CssValues.hasSubstitution (CssValues.CV.parse s) then none
      else some (CssValues.computed ctx p s)
    | _, _ => none

/-- The longhands (and custom properties) that the rules matching element `id` and its
`style` attribute declare, each once. -/
def declaredNames (v : ComputedGeneric.View) (id : Nat) : List String := Id.run do
  let mut out : Array String := #[]
  let add := fun (out : Array String) (name : String) =>
    let p := CssValues.propertyName name
    match CssValues.lookup p with
    | some row =>
      if row.longhands.isEmpty then (if out.contains p then out else out.push p)
      else row.longhands.foldl (fun o l => if o.contains l then o else o.push l) out
    | none => if CssValues.isCustom p && !out.contains p then out.push p else out
  for (_, rule, _) in v.matchesOf id do
    for d in rule.declarations do out := add out d.property
  for d in CssValues.Block.parse (CSS.attrValue (v.dom.get id) "style") do out := add out d.name
  return out.toList

/-- The declarations that the cascade of element `id` reads, as one text: those of the
rules that match it, in order, and its `style` attribute. Two style changes with the same
text give the element the same declared values, so only a change of this text makes the
engine compare the element's values outside the layout profile (a page whose every
element has a transition pays this text, not a cascade, for each element). -/
def declarationText (v : ComputedGeneric.View) (id : Nat) : String := Id.run do
  let mut out := ""
  for (origin, rule, _) in v.matchesOf id do
    out := out ++ toString origin ++ "{"
    for d in rule.declarations do
      out := out ++ d.property ++ ":" ++ d.value ++ (if d.important then "!;" else ";")
    out := out ++ "}"
  return out ++ CSS.attrValue (v.dom.get id) "style"

end L4Factoidal.Rendering.Animation.Computed
