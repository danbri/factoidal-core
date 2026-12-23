/-
OWL 2 Profiles (2012), §§2.2.3, 3.2.3 and 4.2.3.
https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/

Even when a restriction has a semantically equivalent expression in
the profile, the grammar applies to the structural form supplied.
-/
import L4Factoidal.OWL.ProfileSpec

namespace L4Factoidal.OWL.Profiles
open L4Factoidal.RDF Struct

/-- No class expression position of EL, QL or RL admits this term. -/
def Excluded (e : ClassExpr) : Prop :=
  ¬ EL.CE e ∧ ¬ QL.Sub e ∧ ¬ QL.Super e ∧ ¬ RL.Sub e ∧ ¬ RL.Super e ∧ ¬ RL.Equiv e

theorem Minimum.object_excluded (n : Nat) (p : ObjPropExpr) (c : Option ClassExpr) :
    Excluded (.minCard n p c) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro h <;> cases h

theorem Minimum.data_excluded (n : Nat) (d : WfIri) (r : Option DataRange) :
    Excluded (.dataMinCard n d r) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro h <;> cases h

theorem Exact.object_excluded (n : Nat) (p : ObjPropExpr) (c : Option ClassExpr) :
    Excluded (.exactCard n p c) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro h <;> cases h

theorem Exact.data_excluded (n : Nat) (d : WfIri) (r : Option DataRange) :
    Excluded (.dataExactCard n d r) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro h <;> cases h

/-- A syntactic intersection still contains the excluded operand.
For example, pairing an RL-admissible maximum with a minimum
does not put an exact-count expansion in the profile. -/
theorem Excluded.intersection {e : ClassExpr} {xs : List ClassExpr}
    (out : Excluded e) (mem : e ∈ xs) : Excluded (.intersection xs) := by
  obtain ⟨el,qlL,qlR,rlL,rlR,rlE⟩ := out
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro h <;> cases h
  all_goals
    rename_i _ parts
    first | exact el (parts e mem) | exact qlR (parts e mem)
          | exact rlL (parts e mem) | exact rlR (parts e mem) | exact rlE (parts e mem)

/-- In particular, the RL superclass production allowing maximum
cardinality one does not extend to minimum cardinality one. -/
theorem Minimum.object_right (ann : List Annotation) (sub : ClassExpr)
    (n : Nat) (p : ObjPropExpr) (c : Option ClassExpr) :
    ¬ RL.AxiomOk (.subClassOf ann sub (.minCard n p c)) := by
  intro h
  cases h with
  | subClassOf _ right => exact (object_excluded n p c).2.2.2.2.1 right

#print axioms Excluded.intersection
#print axioms Minimum.object_excluded
#print axioms Minimum.data_excluded
#print axioms Exact.object_excluded
#print axioms Exact.data_excluded
#print axioms Minimum.object_right
end L4Factoidal.OWL.Profiles
