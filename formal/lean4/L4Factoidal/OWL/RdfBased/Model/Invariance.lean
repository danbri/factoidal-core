/-
Invariance of the finite diagram under the projection to blocks.

Class membership is constant within each block. For a binary relation
both its row and its column must be constant. Identity and difference
are the two exceptions and require an equality-preserving projection
on the resources being compared.
-/
import L4Factoidal.OWL.RdfBased.Model.Universe
import L4Factoidal.OWL.RdfBased.Model.Masks
import L4Factoidal.OWL.RdfBased.Model.Matrix

namespace L4Factoidal.OWL.RdfBased.Model

private def row (m : Nat) (x : Point) : Nat :=
  (m >>> (x.val * width)) &&& (2 ^ width - 1)

-- The geometric sum 1 + 2^width + ... + 2^((width-1)*width) selects the first
-- position of each row. Shifting by y selects column y instead.
private def firstColumn : Nat := (2 ^ area - 1) / (2 ^ width - 1)

private def column (m : Nat) (y : Point) : Nat :=
  (m >>> y.val) &&& firstColumn

private theorem firstColumn_bit (x : Point) :
    firstColumn.testBit (x.val * width) = true := by
  revert x
  decide +kernel

private theorem row_bit (m : Nat) (x y : Point) :
    (row m x).testBit y.val = true ↔ Rel m x y := by
  unfold row Rel
  rw [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
    decide_eq_true y.isLt,Bool.and_true]

private theorem column_bit (m : Nat) (x y : Point) :
    (column m y).testBit (x.val * width) = true ↔ Rel m x y := by
  unfold column Rel
  rw [Nat.testBit_and,Nat.testBit_shiftRight,firstColumn_bit,Bool.and_true,Nat.add_comm]

private def Stable (m : Nat) : Prop :=
  ∀ i : Point, row m (Block i) = row m i ∧ column m (Block i) = column m i

private theorem stable_rel {m : Nat} (h : Stable m) (x y : Point) :
    Rel m (Block x) (Block y) ↔ Rel m x y := by
  rw [← row_bit,(h x).1,row_bit,← column_bit,(h y).2,column_bit]

private theorem lower_stable (p : Pred) (hs : p.val ≠ 11) (hd : p.val ≠ 12) :
    Stable (lower p.val) := by
  unfold Stable
  revert p
  decide +kernel

private theorem upper_stable (p : Pred) (hs : p.val ≠ 11) (hd : p.val ≠ 12) :
    Stable (upper p.val) := by
  unfold Stable
  revert p
  decide +kernel

theorem lower_block (p : Pred) (hs : p.val ≠ 11) (hd : p.val ≠ 12) (x y : Point) :
    Rel (lower p.val) (Block x) (Block y) ↔ Rel (lower p.val) x y :=
  stable_rel (lower_stable p hs hd) x y

theorem upper_block (p : Pred) (hs : p.val ≠ 11) (hd : p.val ≠ 12) (x y : Point) :
    Rel (upper p.val) (Block x) (Block y) ↔ Rel (upper p.val) x y :=
  stable_rel (upper_stable p hs hd) x y

theorem ext_block (c : Kind) (x : Point) :
    Mem (extension (cc c).val) (Block x) ↔ Mem (extension (cc c).val) x := by
  unfold Mem
  revert c x
  decide +kernel

#print axioms lower_block
#print axioms upper_block
#print axioms ext_block

end L4Factoidal.OWL.RdfBased.Model
