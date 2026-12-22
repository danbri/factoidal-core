/-
OWL 2 Direct Semantics (2012), Table 4.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

A family of *semantically* distinct qualifying successors witnesses a
lower bound in any interpretation. The family need not enumerate all
successors. The object domain may be infinite.
-/
import L4Factoidal.OWL.DirectCardinalBounds

namespace L4Factoidal.OWL.DS.Interpretation
open Struct

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}
  (I : Interpretation v Obj Data)

/-- The indexing individuals, named or anonymous, must denote different
objects under the same assignment. No unique name assumption is used. -/
theorem minCard_of_distinct_successors {n : Nat} {p : ObjPropExpr} {q : Option ClassExpr}
    {x : Obj} {is : List Individual} (length : n ≤ is.length) (unique : is.Nodup)
    (separated : ∀ a ∈ is, ∀ b ∈ is, a ≠ b → I.individual a ≠ I.individual b)
    (qualified : ∀ a ∈ is, I.op p x (I.individual a) ∧ ∀ c ∈ q, I.expr c (I.individual a)) :
    I.expr (.minCard n p q) x := by
  rw [expr]
  let pick (i : Fin n) := is[i.val]'(Nat.lt_of_lt_of_le i.isLt length)
  have mem (i : Fin n) : pick i ∈ is := List.getElem_mem (Nat.lt_of_lt_of_le i.isLt length)
  refine ⟨fun i => I.individual (pick i), ?_, fun i => qualified _ (mem i)⟩
  intro i j eq
  have same : pick i = pick j := by
    apply Classical.byContradiction
    intro h
    exact separated _ (mem i) _ (mem j) h eq
  exact Fin.ext ((List.getElem_inj unique).mp same)

#print axioms minCard_of_distinct_successors

end L4Factoidal.OWL.DS.Interpretation
