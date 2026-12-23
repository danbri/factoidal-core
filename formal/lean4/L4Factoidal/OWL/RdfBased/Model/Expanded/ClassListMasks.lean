/-
Finite relation checks for the nonempty list interpretation.
The proposed masks are inputs to these equalities. The proofs for
the expanded carrier lift them using the projection and its fibres.
-/
import L4Factoidal.OWL.RdfBased.Model.Diagram

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.ClassList

def position (i : Point) := 34 ≤ i.val ∧ i.val ≤ 39
instance (i : Point) : Decidable (position i) := by unfold position; infer_instance

theorem head_mask : ∀ i j, Rel (lo 25) i j ↔
    (position i ∧ j = cc 4) ∨ (i = cc 15 ∧ j = cc 5) := by
  unfold Rel
  decide +kernel

theorem rest_mask : ∀ i j, Rel (lo 26) i j ↔
    (34 ≤ i.val ∧ i.val < 39 ∧ j.val = i.val + 1) ∨ ((i = cc 14 ∨ i = cc 15) ∧ j = 45) := by
  unfold Rel
  decide +kernel

theorem inter_mask : ∀ i j, Rel (lo 27) i j ↔
    (i = cc 4 ∧ (j = 45 ∨ position j)) ∨ (i = cc 5 ∧ j = cc 15) := by
  unfold Rel
  decide +kernel

theorem union_mask : ∀ i j, Rel (lo 28) i j ↔
    (i = cc 5 ∧ (j = 45 ∨ j = cc 15)) ∨ (i = cc 4 ∧ position j) := by
  unfold Rel
  decide +kernel

theorem disjoint_mask : ∀ i j, Rel (lo 29) i j ↔
    (i = cc 5 ∧ (j = 45 ∨ j = cc 15)) ∨ (i = cc 4 ∧ j = cc 14) := by
  unfold Rel
  decide +kernel

theorem members_mask : ∀ i j, Rel (lo 30) i j ↔
    (i = pp 24 ∧ j = 45) ∨ (i = cc 4 ∧ (j = cc 14 ∨ j = cc 15)) := by
  unfold Rel
  decide +kernel

#print axioms head_mask
#print axioms rest_mask
#print axioms inter_mask
#print axioms union_mask
#print axioms disjoint_mask
#print axioms members_mask
end L4Factoidal.OWL.RdfBased.Model.Expanded.ClassList
