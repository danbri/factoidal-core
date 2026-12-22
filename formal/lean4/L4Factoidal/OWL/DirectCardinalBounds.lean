/-
OWL 2 Direct Semantics (2012), §§2.2–2.3, Tables 4 and 5.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Object cardinalities count distinct qualifying successors. All
statements apply to arbitrary object domains and property expressions.
When there is a qualifier the same qualifier is kept on both bounds.
-/
import L4Factoidal.OWL.DirectImplications

namespace L4Factoidal.OWL.DS.Interpretation
open Struct

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}
  (I : Interpretation v Obj Data)
  {k n : Nat} {p : ObjPropExpr} {q : Option ClassExpr} {x : Obj}

theorem exact_iff_bounds (n : Nat) (p : ObjPropExpr) (q : Option ClassExpr) (x : Obj) :
    I.expr (.exactCard n p q) x ↔
      I.expr (.minCard n p q) x ∧ I.expr (.maxCard n p q) x := by
  rw [expr, expr, expr]

/-- Exact cardinality as the conjunction of two subclass obligations.
The same assignment must satisfy both, including any anonymous names. -/
theorem exact_subclass_iff (a : ClassExpr) (n : Nat) (p : ObjPropExpr) (q : Option ClassExpr)
    (α β γ : List Annotation) :
    I.holds (.subClassOf α a (.exactCard n p q)) ↔
      I.holds (.subClassOf β a (.minCard n p q)) ∧
      I.holds (.subClassOf γ a (.maxCard n p q)) := by
  constructor
  · intro h
    exact ⟨fun y hy => ((I.exact_iff_bounds ..).mp (h y hy)).1,
           fun y hy => ((I.exact_iff_bounds ..).mp (h y hy)).2⟩
  · rintro ⟨lo, hi⟩ y hy
    exact (I.exact_iff_bounds ..).mpr ⟨lo y hy,hi y hy⟩

theorem minCard_weaken (le : k ≤ n) (mem : I.expr (.minCard n p q) x) :
    I.expr (.minCard k p q) x := by
  rw [expr] at mem ⊢
  exact mem.weaken le fun _ h => h

theorem maxCard_weaken (le : k ≤ n) (mem : I.expr (.maxCard k p q) x) :
    I.expr (.maxCard n p q) x := by
  rw [expr] at mem ⊢
  exact fun h => mem (h.weaken (Nat.succ_le_succ le) fun _ hx => hx)

/-- Incompatible bounds exclude membership. They do not by themselves
imply inconsistency of an ontology that permits the class to be empty. -/
theorem incompatible_bounds (lt : k < n) (lo : I.expr (.minCard n p q) x)
    (hi : I.expr (.maxCard k p q) x) : False := by
  simp only [expr] at lo hi
  exact hi (lo.weaken (Nat.succ_le_of_lt lt) fun _ h => h)

#print axioms exact_iff_bounds
#print axioms exact_subclass_iff
#print axioms minCard_weaken
#print axioms maxCard_weaken
#print axioms incompatible_bounds

end L4Factoidal.OWL.DS.Interpretation
