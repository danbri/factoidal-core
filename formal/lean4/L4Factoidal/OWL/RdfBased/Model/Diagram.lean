/-
Internal checks on the candidate for OWL 2 RDF-Based Semantics §5.
The tests are proved by kernel reduction. Inclusion uses the larger
relation on the left and the smaller on the right for distinct names.
-/
import L4Factoidal.OWL.RdfBased.Model.Masks
import L4Factoidal.OWL.RdfBased.Model.Matrix

namespace L4Factoidal.OWL.RdfBased.Model

def bit (m : Nat) (x y : Point) := m.testBit (x.val * width + y.val)

abbrev lo (p : Pred) := lower p.val
abbrev hi (p : Pred) := upper p.val
abbrev ext (c : Kind) := extension (cc c).val

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem fits (p : Pred) : lo p >>> area = 0 := by revert p; decide +kernel
theorem fits_ext (c : Kind) : ext c >>> width = 0 := by revert c; decide +kernel
theorem includes (p : Pred) : below (lo p) (hi p) = true := by revert p; decide +kernel

theorem diag_fixed : hi 11 = lo 11 := by decide +kernel
theorem diff_fixed : hi 12 = lo 12 := by decide +kernel

/-! Tables 5.8 and 5.9. -/

theorem subp (p q : Pred) :
    bit (lower 3) (pp p) (pp q) = below (lo p) (lo q) ∧
    (p ≠ q → bit (lower 3) (pp p) (pp q) = true → below (hi p) (lo q) = true) := by
  revert p q
  decide +kernel

theorem eqp (p q : Pred) :
    bit (lower 5) (pp p) (pp q) =
      (bit (lower 3) (pp p) (pp q) && bit (lower 3) (pp q) (pp p)) := by
  revert p q
  decide +kernel

theorem disP (p q : Pred) :
    bit (lower 7) (pp p) (pp q) = apart (lo p) (lo q) ∧
    (bit (lower 7) (pp p) (pp q) = true → apart (hi p) (hi q) = true) := by
  revert p q
  decide +kernel

theorem domain (p : Pred) (c : Kind) :
    bit (lower 1) (pp p) (cc c) = below (lo p) (rows (cc c).val) ∧
    (bit (lower 1) (pp p) (cc c) = true → below (hi p) (rows (cc c).val) = true) := by
  revert p c
  decide +kernel

theorem rangeOf (p : Pred) (c : Kind) :
    bit (lower 2) (pp p) (cc c) = below (lo p) (cols (cc c).val) ∧
    (bit (lower 2) (pp p) (cc c) = true → below (hi p) (cols (cc c).val) = true) := by
  revert p c
  decide +kernel

theorem subc (c d : Kind) :
    bit (lower 4) (cc c) (cc d) = below (ext c) (ext d) := by
  revert c d
  decide +kernel

theorem eqc (c d : Kind) :
    bit (lower 6) (cc c) (cc d) =
      (bit (lower 4) (cc c) (cc d) && bit (lower 4) (cc d) (cc c)) := by
  revert c d
  decide +kernel

theorem disC (c d : Kind) :
    bit (lower 8) (cc c) (cc d) = apart (ext c) (ext d) := by
  revert c d
  decide +kernel

theorem complements (c d : Kind) :
    bit (lower 10) (cc c) (cc d) =
      (apart (ext c) (ext d) && below (2 ^ width - 1) (ext c ||| ext d)) := by
  revert c d
  decide +kernel

theorem inv (p q : Pred) :
    bit (lower 9) (pp p) (pp q) =
      (below (lo p) (reversed q.val) && below (lo q) (reversed p.val)) ∧
    (bit (lower 9) (pp p) (pp q) = true →
      below (hi p) (reversed q.val) = true ∧ below (hi q) (reversed p.val) = true) := by
  revert p q
  decide +kernel

#print axioms subp
#print axioms domain
#print axioms inv
end L4Factoidal.OWL.RdfBased.Model
