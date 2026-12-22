/-
OWL 2 Direct Semantics, Tables 4, 5 and 10 (2012).
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Two distinct members of a class force any two-element enumeration
covering it to denote two distinct objects. The names themselves
supply no inequality. The class and the domain may be arbitrary.
-/
import L4Factoidal.OWL.DirectModels

namespace L4Factoidal.OWL.DS.Interpretation
open Struct

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}
    (I : Interpretation v Obj Data) {c : ClassExpr} {is : List Individual}
    {a b : Individual}

theorem two_of_distinct_nominals (ha : a ∈ is) (hb : b ∈ is)
    (apart : I.individual a ≠ I.individual b)
    (sub : ∀ x, I.expr (.oneOf is) x → I.expr c x) :
    Direct.AtLeast 2 (I.expr c) := by
  refine ⟨fun i => if i.val = 0 then I.individual a else I.individual b, ?_, ?_⟩
  · intro i j eq
    dsimp only at eq
    split at eq <;> split at eq <;>
      first | exact (apart eq).elim | exact (apart eq.symm).elim | exact Fin.ext (by omega)
  · intro i
    apply sub
    dsimp only
    rw [expr]
    split
    · exact ⟨a, ha, rfl⟩
    · exact ⟨b, hb, rfl⟩

/-- Only one direction of each inclusion is needed, and a repeated
occurrence of an individual in the enumeration has no effect. -/
theorem distinct_of_nominal_cover (two : Direct.AtLeast 2 (I.expr c))
    (sub : ∀ x, I.expr c x → I.expr (.oneOf is) x)
    (cover : ∀ i ∈ is, i = a ∨ i = b) : I.individual a ≠ I.individual b := by
  intro eq
  obtain ⟨f, inj, mem⟩ := two
  have same (i : Fin 2) : I.individual a = f i := by
    have h := sub _ (mem i)
    rw [expr] at h
    obtain ⟨j, hj, here⟩ := h
    rcases cover j hj with rfl | rfl
    · exact here
    · exact eq.trans here
  exact absurd (inj 0 1 ((same 0).symm.trans (same 1))) (by decide)

#print axioms two_of_distinct_nominals
#print axioms distinct_of_nominal_cover

end L4Factoidal.OWL.DS.Interpretation
