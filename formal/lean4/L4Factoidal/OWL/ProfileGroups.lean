/-
OWL 2 Profiles (Second Edition), §§2.2, 3.2, 4.2 and 6.
https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/

Local productions on written operands. ProfileConditions separately
accounts for OWL 2 DL, the rest of the ontology and its imports.
These results make no inference about truth or entailment.
-/
import L4Factoidal.OWL.ProfileEL
import L4Factoidal.OWL.ProfileQL

namespace L4Factoidal.OWL.Profiles.Groups
open Struct

variable {anns : List Annotation} {cs : List ClassExpr} {c : ClassExpr}

/-- The three disjoint-class productions use different operand grammars. -/
theorem classes (anns : List Annotation) (cs : List ClassExpr) :
    let g := Axiom.disjointClasses anns cs
    (EL.AxiomOk g ↔ 2 ≤ cs.length ∧ ∀ c ∈ cs, EL.CE c) ∧
    (QL.AxiomOk g ↔ 2 ≤ cs.length ∧ ∀ c ∈ cs, QL.Sub c) ∧
    (RL.AxiomOk g ↔ 2 ≤ cs.length ∧ ∀ c ∈ cs, RL.Sub c) := by
  dsimp only
  refine ⟨⟨?_,fun ⟨n,h⟩ => .disjointClasses n h⟩,
    ⟨?_,fun ⟨n,h⟩ => .disjointClasses n h⟩,⟨?_,fun ⟨n,h⟩ => .disjointClasses n h⟩⟩
  all_goals
    intro hyp
    cases hyp with
    | disjointClasses n ok => exact ⟨n,ok⟩

/-- A complement can occur as a QL superclass, but a QL class assertion
requires a named class. RL permits a complement of a subclass expression. -/
theorem complement (anns : List Annotation) (c : ClassExpr) (x : Individual) :
    let a := Axiom.classAssertion anns (.complement c) x
    ¬ EL.AxiomOk a ∧ ¬ QL.AxiomOk a ∧ (RL.AxiomOk a ↔ RL.Sub c) := by
  dsimp only
  refine ⟨?_,?_,⟨?_,fun ok => .classAssertion (.complement ok)⟩⟩
  · intro h
    cases h with
    | classAssertion ce _ => cases ce
  · intro h
    cases h with
    | classAssertion named _ =>
      obtain ⟨_,e⟩ := named
      cases e
  · intro h
    cases h with
    | classAssertion ce =>
      cases ce with
      | complement ok => exact ok

/-- Local grammar membership of the premise transfers to the form of
each complement assertion only in RL. This does not require the other
axioms of the premise or a syntactically distinct operand. -/
theorem complement_of_group (member : c ∈ cs) (x : Individual)
    (h : RL.AxiomOk (.disjointClasses anns cs)) :
    RL.AxiomOk (.classAssertion [] (.complement c) x) :=
  (complement [] c x).2.2.mpr (((classes anns cs).2.2.mp h).2 c member)

theorem ql_super_of_group (member : c ∈ cs)
    (h : QL.AxiomOk (.disjointClasses anns cs)) : QL.Super (.complement c) :=
  .complement (((classes anns cs).2.1.mp h).2 c member)

/-- EL has no disjoint object property production. RL also checks its
vocabulary restriction for each forward or inverse expression. -/
theorem properties (anns : List Annotation) (ps : List ObjPropExpr) :
    let g := Axiom.disjointObjectProperties anns ps
    ¬ EL.AxiomOk g ∧ (QL.AxiomOk g ↔ 2 ≤ ps.length) ∧
    (RL.AxiomOk g ↔ 2 ≤ ps.length ∧ ∀ p ∈ ps, RL.OPE p) := by
  dsimp only
  refine ⟨?_,⟨?_,fun n => .disjointObjectProperties n⟩,
    ⟨?_,fun ⟨n,h⟩ => .disjointObjectProperties n h⟩⟩
  · intro h
    cases h
  · intro hyp
    cases hyp with
    | disjointObjectProperties n => exact n
  · intro hyp
    cases hyp with
    | disjointObjectProperties n ok => exact ⟨n,ok⟩

/-- EL and QL restrict DifferentIndividuals to named individuals. -/
theorem different (anns : List Annotation) (xs : List Individual) :
    let g := Axiom.differentIndividuals anns xs
    (EL.AxiomOk g ↔ 2 ≤ xs.length ∧ ∀ x ∈ xs, Named x) ∧
    (QL.AxiomOk g ↔ 2 ≤ xs.length ∧ ∀ x ∈ xs, Named x) ∧
    (RL.AxiomOk g ↔ 2 ≤ xs.length) := by
  dsimp only
  refine ⟨⟨?_,fun ⟨n,h⟩ => .differentIndividuals n h⟩,
    ⟨?_,fun ⟨n,h⟩ => .differentIndividuals n h⟩,⟨?_,fun n => .differentIndividuals n⟩⟩
  · intro hyp
    cases hyp with
    | differentIndividuals n h => exact ⟨n,h⟩
  · intro hyp
    cases hyp with
    | differentIndividuals n h => exact ⟨n,h⟩
  · intro hyp
    cases hyp with
    | differentIndividuals n => exact n

#print axioms classes
#print axioms complement
#print axioms complement_of_group
#print axioms ql_super_of_group
#print axioms properties
#print axioms different
end L4Factoidal.OWL.Profiles.Groups
