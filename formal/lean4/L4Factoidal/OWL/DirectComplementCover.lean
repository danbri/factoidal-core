/-
OWL 2 Direct Semantics, second edition, Table 4.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

At most n qualifying fillers is the complement of at least n+1.
These identities hold on arbitrary domains, even with infinite
extensions and unnamed individuals or data values.
-/
import L4Factoidal.OWL.DirectCardinalBounds
import L4Factoidal.OWL.DirectDataExistence

namespace L4Factoidal.OWL.DS.Interpretation
open L4Factoidal.RDF Struct

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}
    (I : Interpretation v Obj Data)

theorem objectExactlyZero (p : ObjPropExpr) (c : Option ClassExpr) (x : Obj) :
    I.expr (.exactCard 0 p c) x ↔ I.expr (.maxCard 0 p c) x := by
  rw [I.exact_iff_bounds]
  apply and_iff_right_of_imp
  intro _
  rw [expr]
  exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩

theorem objectUpper_iff (n : Nat) (p : ObjPropExpr) (c : Option ClassExpr) (x : Obj) :
    I.expr (.maxCard n p c) x ↔ ¬ I.expr (.minCard (n+1) p c) x := by
  rw [expr,expr]

theorem dataUpper_iff (n : Nat) (p : WfIri) (r : Option DataRange) (x : Obj) :
    I.expr (.dataMaxCard n p r) x ↔ ¬ I.expr (.dataMinCard (n+1) p r) x := by
  rw [expr,expr]

/-- An intersection covers the whole domain when every way of
omitting a conjunct would force membership in an empty class.
Each conjunct may use a different proof of emptiness. -/
theorem intersection_of_empty_alternatives {cs : List ClassExpr}
    (covers : ∀ c ∈ cs, ∃ d, (∀ x, ¬ I.expr c x → I.expr d x) ∧ (∀ x, ¬ I.expr d x))
    (x : Obj) : I.expr (.intersection cs) x := by
  rw [expr]
  intro c hc
  obtain ⟨_, toOther, empty⟩ := covers c hc
  exact Classical.byContradiction fun omitted => empty x (toOther x omitted)

#print axioms objectExactlyZero
#print axioms objectUpper_iff
#print axioms dataUpper_iff
#print axioms intersection_of_empty_alternatives
end L4Factoidal.OWL.DS.Interpretation
