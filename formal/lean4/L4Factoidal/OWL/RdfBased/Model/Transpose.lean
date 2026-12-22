/-
Checked transposes of the lower and upper property relations.
Only the four assertion links can differ between the two bounds.
-/
import L4Factoidal.OWL.RdfBased.Model.MatrixLaws
import L4Factoidal.OWL.RdfBased.Model.Diagram

namespace L4Factoidal.OWL.RdfBased.Model

private theorem lower_ok (p : Pred) : isTranspose (lo p) (reversed p.val) = true := by
  revert p
  decide +kernel

private theorem upper_ok (p : Pred) :
    (hi p = lo p ∧ reversedUpper p.val = reversed p.val) ∨
      isTranspose (hi p) (reversedUpper p.val) = true := by
  revert p
  decide +kernel

theorem reversed_iff (p : Pred) (x y : Point) :
    Rel (reversed p.val) x y ↔ Rel (lo p) y x :=
  (isTranspose_sound (lower_ok p) y x).symm

theorem reversedUpper_iff (p : Pred) (x y : Point) :
    Rel (reversedUpper p.val) x y ↔ Rel (hi p) y x := by
  rcases upper_ok p with ⟨e,r⟩ | ok
  · rw [r,e,reversed_iff]
  · exact (isTranspose_sound ok y x).symm

#print axioms reversed_iff
#print axioms reversedUpper_iff
end L4Factoidal.OWL.RdfBased.Model
