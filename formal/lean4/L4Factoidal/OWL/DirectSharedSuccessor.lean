/-
OWL 2 Direct Semantics (2012), Tables 4–6.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

A functional superproperty or a bound of one at a particular subject
can force different existential restrictions to use the same object.
Only uniqueness at this subject is needed. The witness may be unnamed.
-/
import L4Factoidal.OWL.DirectImplications

namespace L4Factoidal.OWL.DS.Interpretation
open Struct

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}
    (I : Interpretation v Obj Data)
    {p q r : ObjPropExpr} {x y : Obj} {c : ClassExpr}

theorem objectMaxOne_iff (p : ObjPropExpr) (x : Obj) :
    I.expr (.maxCard 1 p none) x ↔
      ∀ u w, I.op p x u → I.op p x w → u = w := by
  rw [expr]
  constructor
  · intro bound u w hu hw
    exact Direct.AtLeast.unique bound ⟨hu,by simp⟩ ⟨hw,by simp⟩
  · rintro unique ⟨f,injective,qualifies⟩
    have eq := injective 0 1 (unique _ _ (qualifies 0).1 (qualifies 1).1)
    exact (by decide : (0 : Fin 2) ≠ 1) eq

/-- Given a p-edge and a required q-filler from the same source, both
are r-fillers. Uniqueness of the latter transfers the qualification. -/
theorem along_common_superproperty
    (left : ∀ u w, I.op p u w → I.op r u w)
    (right : ∀ u w, I.op q u w → I.op r u w)
    (one : ∀ u w, I.op r x u → I.op r x w → u = w)
    (edge : I.op p x y) (need : I.expr (.someValuesFrom q c) x) :
    I.expr c y := by
  rw [expr] at need
  obtain ⟨z,hz,mem⟩ := need
  rwa [one _ _ (left _ _ edge) (right _ _ hz)]

/-- Denying an existential excludes its qualifier at every successor. -/
theorem along_not_some (denied : I.expr (.complement (.someValuesFrom p c)) x)
    (edge : I.op p x y) : I.expr (.complement c) y := by
  simp only [expr] at denied ⊢
  exact fun mem => denied ⟨y,edge,mem⟩

#print axioms objectMaxOne_iff
#print axioms along_common_superproperty
#print axioms along_not_some
end L4Factoidal.OWL.DS.Interpretation
