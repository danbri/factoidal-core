/-
Finite client of OWL 2 Mapping to RDF Graphs §3.2.4, Tables 11–15.
Only commit an assignment after finding the whole pattern. Each step
strictly decreases the remaining input, even with repeated triples.
-/
import L4Factoidal.OWL.MappingConsume
import L4Factoidal.OWL.MappingClassCheck
import L4Factoidal.OWL.MappingRestrictionCheck
import L4Factoidal.OWL.MappingDataCheck
import L4Factoidal.OWL.MappingPriorityCheck

namespace L4Factoidal.OWL.Mapping.Match
open L4Factoidal.RDF Struct

structure ExprStep (a : Assignments) (xs : List Triple) where
  next : Assignments
  ts : List Triple
  rule : Expressions.Rule a (.ofList xs) (.ofList ts) next
  remaining : Remainder xs (.ofList ts)
  valid : a.valid → next.valid ∧ next.extendsMap a

private def inverseAt (a : Assignments) (xs : List Triple) (b : BNodeId)
    (k : WfIri) : Option (ExprStep a xs) := do
  match h : a.OPE (.iri k) with
  | some (.prop p) =>
    if ho : (a.OPE (.bnode b)).isNone then
      if hd : (a.DPE (.bnode b)).isNone then
        if ha : (a.AP (.bnode b)).isNone then
          let ts : List Triple := [⟨.bnode b, owlInverseOf, .iri k⟩]
          let r ← take xs ts
          have fresh := Option.isNone_iff_eq_none.mp ho
          have rule : InverseRule a b (.inverse p) (.ofList ts) := by
            rw [ofList_one]
            exact .inverse fresh h
          return ⟨_,ts,.inverse rule,r,fun ok => Expressions.extendInverse _ ok fresh
            (Option.isNone_iff_eq_none.mp hd) (Option.isNone_iff_eq_none.mp ha)⟩
        else none
      else none
    else none
  | _ => none

def exprAt (a : Assignments) (xs : List Triple) : Triple → Option (ExprStep a xs)
  | ⟨.bnode b, p, .iri k⟩ => do
    if p == owlInverseOf then return ← inverseAt a xs b k
    guard (p == rdfType)
    if hc : (a.CE (.bnode b)).isNone then
      if hd : (a.DR (.bnode b)).isNone then
        have ce := Option.isNone_iff_eq_none.mp hc
        have dr := Option.isNone_iff_eq_none.mp hd
        if k == owlClass || k == owlRestriction then
          let ⟨c,ts⟩ ← if k == owlClass then classExpr a xs b else restriction a xs b
          let r ← take xs ts.val
          return ⟨_,_,.cls ts.property,r,fun ok => Expressions.extendClass c ok ce dr⟩
        else
          guard (k == rdfsDatatype || k == owlDataRange)
          let ⟨d,ts⟩ ← dataRange a xs b
          let r ← take xs ts.val
          return ⟨_,_,.data ts.property,r,fun ok => Expressions.extendData d ok dr ce⟩
      else none
    else none
  | _ => none

structure Solved (a : Assignments) (xs : List Triple) where
  maps : Assignments
  rest : List Triple
  run : a.valid → Expressions.Run a (.ofList xs) maps (.ofList rest)

/-- Reconsider unresolved expressions after each new binding. No
candidate or no proof of exhaustion yields no result. -/
def runExpressions (a : Assignments) (xs : List Triple) : Option (Solved a xs) := do
  if done : noExpressions a xs then
    return ⟨a, xs, fun ok => .done ok (noExpressions_sound done)⟩
  else
    let some step := xs.findSome? (exprAt a xs) | none
    let tail ← runExpressions step.next step.remaining.rest
    return ⟨tail.maps, tail.rest, fun ok =>
      .step ok step.rule step.remaining.present (step.valid ok).2 (by
        rw [step.remaining.residual]
        exact tail.run (step.valid ok).1)⟩
termination_by xs.length
decreasing_by exact step.remaining.smaller

#print axioms runExpressions

end L4Factoidal.OWL.Mapping.Match
