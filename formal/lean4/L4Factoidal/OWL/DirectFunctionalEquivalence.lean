/-
OWL 2 Direct Semantics (2012), Tables 4, 5 and 6.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

A functional property whose domain class requires a fixed value
has precisely the extension of a constant function on that class.
This also holds for an empty class and for anonymous individuals
under the chosen assignment.
-/
import L4Factoidal.OWL.DirectModels

namespace L4Factoidal.OWL.DS.Interpretation
open Struct

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}
    (I : Interpretation v Obj Data) {p q : ObjPropExpr} {c : ClassExpr}
    {i j : Individual}

/-- The domain axiom gives one inclusion of the domain. The HasValue
obligation gives the converse, and functionality determines the target. -/
theorem functional_hasValue_iff (unique : I.characteristic .functional p)
    (inside : ∀ x y, I.op p x y → I.expr c x)
    (value : ∀ x, I.expr c x → I.expr (.hasValue p i) x) (x y : Obj) :
    I.op p x y ↔ I.expr c x ∧ y = I.individual i := by
  constructor
  · intro edge
    have mem := inside x y edge
    have forced := value x mem
    rw [expr] at forced
    exact ⟨mem, unique x y _ edge forced⟩
  · rintro ⟨mem, rfl⟩
    simpa only [expr] using value x mem

/-- For inclusion, only the smaller property needs functionality and
a domain constraint. The required values may have different names. -/
theorem sub_of_functional_hasValue (unique : I.characteristic .functional p)
    (inside : ∀ x y, I.op p x y → I.expr c x)
    (left : ∀ x, I.expr c x → I.expr (.hasValue p i) x)
    (right : ∀ x, I.expr c x → I.expr (.hasValue q j) x)
    (same : I.individual i = I.individual j) : ∀ x y, I.op p x y → I.op q x y := by
  intro x y edge
  obtain ⟨mem, eq⟩ := (I.functional_hasValue_iff unique inside left x y).mp edge
  rw [eq, same]
  simpa only [expr] using right x mem

/-- Two such properties have identical extensions. -/
theorem equal_of_functional_hasValue (up : I.characteristic .functional p)
    (uq : I.characteristic .functional q)
    (dp : ∀ x y, I.op p x y → I.expr c x)
    (dq : ∀ x y, I.op q x y → I.expr c x)
    (left : ∀ x, I.expr c x → I.expr (.hasValue p i) x)
    (right : ∀ x, I.expr c x → I.expr (.hasValue q j) x)
    (same : I.individual i = I.individual j) : I.op p = I.op q := by
  funext x y
  exact propext ⟨I.sub_of_functional_hasValue up dp left right same x y,
    I.sub_of_functional_hasValue uq dq right left same.symm x y⟩

#print axioms functional_hasValue_iff
#print axioms sub_of_functional_hasValue
#print axioms equal_of_functional_hasValue

end L4Factoidal.OWL.DS.Interpretation
