/-
OWL 2 Direct Semantics, second edition, Tables 4–6.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

A cardinality bound can force a bound on the entire object domain.
The argument needs no assumption that the domain is finite or that
all of its objects have names. It does not bound the data domain.
-/
import L4Factoidal.OWL.DirectCardinalBounds

namespace L4Factoidal.OWL.DS.Interpretation
open Struct

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}
    (I : Interpretation v Obj Data) {p : ObjPropExpr} {z x : Obj} {n k : Nat}
    {c d : Option ClassExpr}

/-- A singleton enumeration denotes the object itself. -/
theorem singleton_filler (i : Individual) (x : Obj) :
    I.expr (.oneOf [i]) x ↔ I.individual i = x := by
  simp [expr]

/-- The upper bound is imposed at one object z. Every object is
one of its successors and satisfies the qualifier when present. -/
theorem domain_bound (reaches : ∀ y, I.op p z y)
    (covered : ∀ y, ∀ t ∈ c, I.expr t y) (cap : I.expr (.maxCard n p c) z) :
    ¬ Direct.AtLeast (n+1) (fun _ : Obj => True) := by
  rw [expr] at cap
  exact fun many => cap (many.weaken (Nat.le_refl _) fun y _ => ⟨reaches y,covered y⟩)

/-- A common target reached by every object has the entire domain
as successors along any property containing the converse. -/
theorem domain_bound_of_converse {q : ObjPropExpr}
    (common : ∀ y, I.op q y z) (back : ∀ y w, I.op q y w → I.op p w y)
    (covered : ∀ y, ∀ t ∈ c, I.expr t y) (cap : I.expr (.maxCard n p c) z) :
    ¬ Direct.AtLeast (n+1) (fun _ : Obj => True) :=
  I.domain_bound (fun y => back _ _ (common y)) covered cap

/-- Any object lower bound, on any property and with any qualifier,
also gives a lower bound on the domain size. -/
theorem minCard_domain (lo : I.expr (.minCard k p d) x) :
    Direct.AtLeast k (fun _ : Obj => True) := by
  rw [expr] at lo
  exact lo.weaken (Nat.le_refl _) fun _ _ => True.intro

#print axioms singleton_filler
#print axioms domain_bound
#print axioms domain_bound_of_converse
#print axioms minCard_domain

end L4Factoidal.OWL.DS.Interpretation
