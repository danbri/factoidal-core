/-
Projection lemmas for the finite masks in Model.Matrix. Each relation
uses one 67-bit block per source. The closed computations below inspect
the supplied data. No finite enumeration of the OWL universe is assumed.
-/
import L4Factoidal.OWL.RdfBased.Model.Matrix
import L4Factoidal.OWL.RdfBased.Model.Masks

namespace L4Factoidal.OWL.RdfBased.Model

private def block (m : Nat) (x : Point) : Nat :=
  (m >>> (x.val * width)) % 2 ^ width

private theorem block_iff (m : Nat) (x y : Point) : Rel m x y ↔ Mem (block m x) y := by
  unfold Rel Mem block
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,decide_eq_true y.isLt,Bool.true_and]

private theorem row_blocks : ∀ c : Kind, ∀ x : Point,
    block (rows (cc c).val) x =
      if (extension (cc c).val).testBit x.val then 2 ^ width - 1 else 0 := by
  decide +kernel

theorem rows_iff (c : Kind) (x y : Point) :
    Rel (rows (cc c).val) x y ↔ Mem (extension (cc c).val) x := by
  rw [block_iff,row_blocks]
  unfold Mem
  split
  · rw [Nat.testBit_two_pow_sub_one,decide_eq_true y.isLt]
    simp_all
  · simp_all

private theorem col_blocks : ∀ c : Kind, ∀ x : Point,
    block (cols (cc c).val) x = extension (cc c).val := by
  decide +kernel

theorem cols_iff (c : Kind) (x y : Point) :
    Rel (cols (cc c).val) x y ↔ Mem (extension (cc c).val) y := by
  rw [block_iff,col_blocks]

private theorem type_bits : ∀ c : Kind, ∀ x : Point,
    (lower 0).testBit (x.val * width + (cc c).val) = (extension (cc c).val).testBit x.val := by
  decide +kernel

theorem type_iff (x y : Point) :
    Rel (lower 0) x y ↔ ∃ c : Kind, y = cc c ∧ Mem (extension (cc c).val) x := by
  have proj (c : Kind) : Rel (lower 0) x (cc c) ↔ Mem (extension (cc c).val) x := by
    unfold Rel Mem
    rw [type_bits]
  constructor
  · intro h
    have in_class := below_at (m := lower 0) (n := cols 25) (by decide +kernel) _ h
    have mem := (cols_iff 0 x y).mp in_class
    have bounds : ∀ z : Point, (extension 25).testBit z.val = true →
        25 ≤ z.val ∧ z.val < 45 := by decide +kernel
    have hy := bounds y mem
    let c : Kind := ⟨y.val - 25,by omega⟩
    have eq : y = cc c := by apply Fin.ext; simp only [cc,c]; omega
    exact ⟨c,eq,(proj c).mp (eq ▸ h)⟩
  · rintro ⟨c,rfl,h⟩
    exact (proj c).mpr h

theorem diag_iff (x y : Point) : Rel (lower 11) x y ↔ x = y := by
  have bits : ∀ z : Point, block (lower 11) z = 2 ^ z.val := by decide +kernel
  rw [block_iff,bits]
  simp [Mem,Nat.testBit_two_pow,Fin.ext_iff]

theorem top_iff (x y : Point) : Rel (lower 13) x y := by
  have bits : ∀ z : Point, block (lower 13) z = 2 ^ width - 1 := by decide +kernel
  rw [block_iff,bits]
  unfold Mem
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true y.isLt

theorem diff_iff (x y : Point) : Rel (lower 12) x y ↔ x ≠ y := by
  have neg : lower 12 = lower 11 ^^^ lower 13 := by decide +kernel
  have top := top_iff x y
  rw [Ne,← diag_iff]
  unfold Rel at *
  rw [neg,Nat.testBit_xor,top]
  cases (lower 11).testBit (x.val * width + y.val) <;> decide

theorem data_iff (x y : Point) : Rel (lower 14) x y ↔ Mem (extension 27) y := by
  have data : lower 14 = cols (cc 2).val := by decide +kernel
  rw [data,cols_iff]
  rfl

theorem empty (x y : Point) : ¬ Rel (lower 24) x y := by
  simp [Rel,lower]

#print axioms rows_iff
#print axioms cols_iff
#print axioms type_iff
#print axioms diag_iff
#print axioms diff_iff

end L4Factoidal.OWL.RdfBased.Model
