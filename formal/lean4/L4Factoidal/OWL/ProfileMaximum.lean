/-
OWL 2 Profiles (2012), §§2.2.3, 3.2.3 and 4.2.3.
https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/

Positions of maximum-cardinality expressions in the three profile
grammars. These statements concern the structural term as written.
They make no claim about the satisfiability of the ontology, or the
existence of an equivalent expression in a different grammar.
-/
import L4Factoidal.OWL.ProfileSpec

namespace L4Factoidal.OWL.Profiles.Maximum
open L4Factoidal.RDF Struct

/-- EL, both QL positions and the RL subclass and equivalence
positions have no ObjectMaxCardinality production. -/
theorem object_excluded (n : Nat) (p : ObjPropExpr) (c : Option ClassExpr) :
    let e := ClassExpr.maxCard n p c
    ¬ EL.CE e ∧ ¬ QL.Sub e ∧ ¬ QL.Super e ∧ ¬ RL.Sub e ∧ ¬ RL.Equiv e := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩ <;> intro h <;> cases h

theorem data_excluded (n : Nat) (d : WfIri) (r : Option DataRange) :
    let e := ClassExpr.dataMaxCard n d r
    ¬ EL.CE e ∧ ¬ QL.Sub e ∧ ¬ QL.Super e ∧ ¬ RL.Sub e ∧ ¬ RL.Equiv e := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩ <;> intro h <;> cases h

/-- In the RL superclass position the bound, the property and any
qualifier must all satisfy the production. -/
theorem object_super_iff (n : Nat) (p : ObjPropExpr) (c : Option ClassExpr) :
    RL.Super (.maxCard n p c) ↔ n ≤ 1 ∧ RL.OPE p ∧ RL.MaxFiller c := by
  constructor
  · intro h
    cases h with
    | maxCard bound prop filler => exact ⟨bound,prop,filler⟩
  · exact fun ⟨bound,prop,filler⟩ => .maxCard bound prop filler

theorem data_super_iff (n : Nat) (d : WfIri) (r : Option DataRange) :
    RL.Super (.dataMaxCard n d r) ↔ n ≤ 1 ∧ RL.DP d ∧ RL.OptionalRange r := by
  constructor
  · intro h
    cases h with
    | dataMaxCard bound prop filler => exact ⟨bound,prop,filler⟩
  · exact fun ⟨bound,prop,filler⟩ => .dataMaxCard bound prop filler

/-- Even a bound of zero or one cannot be used on the left of
SubClassOf in OWL 2 RL. -/
theorem object_left (ann : List Annotation) (n : Nat) (p : ObjPropExpr)
    (c : Option ClassExpr) (sup : ClassExpr) :
    ¬ RL.AxiomOk (.subClassOf ann (.maxCard n p c) sup) := by
  intro h
  cases h with
  | subClassOf left _ => cases left

theorem data_left (ann : List Annotation) (n : Nat) (d : WfIri)
    (r : Option DataRange) (sup : ClassExpr) :
    ¬ RL.AxiomOk (.subClassOf ann (.dataMaxCard n d r) sup) := by
  intro h
  cases h with
  | subClassOf left _ => cases left

#print axioms object_excluded
#print axioms data_excluded
#print axioms object_super_iff
#print axioms data_super_iff
#print axioms object_left
#print axioms data_left
end L4Factoidal.OWL.Profiles.Maximum
