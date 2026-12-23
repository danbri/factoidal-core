/-
OWL 2 RDF-Based Semantics, Tables 5.8–5.9.
Bounds for the projection of an expanded carrier onto Model.Point.
Different resources may project to one point. A lower bound retains
only forced pairs, and an upper bound must allow every projected pair.
The masks here describe this model, independently of the definition
of satisfaction.
-/
import L4Factoidal.OWL.RdfBased.Model.Characteristics
import L4Factoidal.OWL.RdfBased.Model.TableEdges

namespace L4Factoidal.OWL.RdfBased.Model.Expanded

/-- The four points which can have more than one preimage. -/
def dup (i : Point) : Bool := decide (i = 14 ∨ i = 41 ∨ i = 46 ∨ i = 64)

/-- Entries of the sample which need not hold between arbitrary
preimages. These concern identity, typing, inclusion and equivalence. -/
def Removed (p : Pred) (x y : Point) : Prop :=
  (p = 11 ∧ x = y ∧ dup x = true) ∨
  (p = 0 ∧ (x = 46 ∨ x = 47 ∨ x = 48) ∧ y = 41) ∨
  ((p = 3 ∨ p = 5) ∧ x = 14 ∧ y = 14) ∨
  ((p = 4 ∨ p = 6) ∧ (x = 41 ∨ x = 44) ∧ y = 41) ∨
  (p = 6 ∧ x = 41 ∧ y = 44)

private def cell (x y : Point) : Nat := 2 ^ (x.val * width + y.val)

private def diag : Nat :=
  cell 14 14 ||| (cell 41 41 ||| (cell 46 46 ||| cell 64 64))

private def whenTrue (a : Prop) [Decidable a] (mask : Nat) := if a then mask else 0

private def removedMask (p : Pred) : Nat :=
  whenTrue (p = 11) diag |||
  (whenTrue (p = 0) (cell 46 41 ||| (cell 47 41 ||| cell 48 41)) |||
  (whenTrue (p = 3 ∨ p = 5) (cell 14 14) |||
  (whenTrue (p = 4 ∨ p = 6) (cell 41 41 ||| cell 44 41) |||
   whenTrue (p = 6) (cell 41 44))))

def lowerBound (p : Pred) : Nat := lo p &&& (lo p ^^^ removedMask p)

def upperBound (p : Pred) : Nat :=
  hi p ||| (whenTrue (p = 12) diag ||| whenTrue (p = 8) (cell 41 41))

private theorem cell_iff (a b x y : Point) : Rel (cell a b) x y ↔ x = a ∧ y = b := by
  simp only [Rel, cell, Nat.testBit_two_pow, decide_eq_true_eq, Fin.ext_iff]
  unfold width
  omega

private theorem union_iff (m n : Nat) (x y : Point) :
    Rel (m ||| n) x y ↔ Rel m x y ∨ Rel n x y := by
  simp only [Rel, Nat.testBit_or, Bool.or_eq_true]

private theorem when_iff (a : Prop) [Decidable a] (m : Nat) (x y : Point) :
    Rel (whenTrue a m) x y ↔ a ∧ Rel m x y := by
  by_cases h : a <;> simp [whenTrue, h, Rel]

private theorem diag_iff (x y : Point) : Rel diag x y ↔ x = y ∧ dup x = true := by
  simp only [diag, union_iff, cell_iff, dup, decide_eq_true_eq]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  · rintro ⟨rfl, h⟩
    simpa using h

private theorem removed_iff (p : Pred) (x y : Point) :
    Rel (removedMask p) x y ↔ Removed p x y := by
  simp only [removedMask, union_iff, when_iff, cell_iff, diag_iff, Removed, or_and_right]

theorem cut (p : Pred) (x y : Point) :
    Rel (lowerBound p) x y ↔ Rel (lo p) x y ∧ ¬ Removed p x y := by
  rw [← removed_iff]
  unfold lowerBound Rel
  rw [Nat.testBit_and, Nat.testBit_xor]
  cases (lo p).testBit (x.val * width + y.val) <;>
    cases (removedMask p).testBit (x.val * width + y.val) <;> decide

theorem added (p : Pred) (x y : Point) :
    Rel (upperBound p) x y ↔ Rel (hi p) x y ∨
      (p = 12 ∧ x = y ∧ dup x = true) ∨ (p = 8 ∧ x = 41 ∧ y = 41) := by
  simp only [upperBound, union_iff, when_iff, diag_iff, cell_iff]

theorem small (p : Pred) (x y : Point) : Rel (lowerBound p) x y → Rel (lo p) x y :=
  fun h => ((cut p x y).mp h).1

theorem large (p : Pred) (x y : Point) : Rel (hi p) x y → Rel (upperBound p) x y :=
  fun h => (added p x y).mpr (.inl h)

theorem extra_dis (x y : Point) :
    Rel (upperBound 8) x y ↔ Rel (hi 8) x y ∨ (x = 41 ∧ y = 41) := by
  simp [added, show (8 : Pred) ≠ 12 by decide]

theorem extra_diff (x y : Point) :
    Rel (upperBound 12) x y ↔ Rel (hi 12) x y ∨ (x = y ∧ dup x = true) := by
  simp [added, show (12 : Pred) ≠ 8 by decide]

/- Each finite certificate compares whole relations, avoiding a
separate enumeration over all pairs of projected endpoints. -/
private theorem sub_ok (p q : Pred) :
    p ≠ q → (p ≠ 5 ∧ p ≠ 6) → Rel (lo 3) (pp p) (pp q) →
      below (upperBound p) (lowerBound q) = true := by
  unfold Rel
  revert p q
  decide +kernel

private theorem apart_ok (p q : Pred) :
    (p ≠ 5 ∧ p ≠ 11 ∧ q ≠ 5 ∧ q ≠ 11) → Rel (lo 7) (pp p) (pp q) →
      apart (upperBound p) (upperBound q) = true := by
  unfold Rel
  revert p q
  decide +kernel

private theorem domain_ok (p : Pred) (c : Kind) :
    Rel (lo 1) (pp p) (cc c) → below (upperBound p) (rows (cc c).val) = true := by
  unfold Rel
  revert p c
  decide +kernel

private theorem range_ok (p : Pred) (c : Kind) :
    Rel (lo 2) (pp p) (cc c) → below (upperBound p) (cols (cc c).val) = true := by
  unfold Rel
  revert p c
  decide +kernel

theorem sub_bound {p q : Pred} (ne : p ≠ q) (except : p ≠ 5 ∧ p ≠ 6)
    (hit : Rel (lo 3) (pp p) (pp q)) (x y : Point) :
    Rel (upperBound p) x y → Rel (lowerBound q) x y :=
  below_at (sub_ok p q ne except hit) _

theorem apart_bound {p q : Pred} (except : p ≠ 5 ∧ p ≠ 11 ∧ q ≠ 5 ∧ q ≠ 11)
    (hit : Rel (lo 7) (pp p) (pp q)) (x y : Point) :
    Rel (upperBound p) x y → Rel (upperBound q) x y → False :=
  apart_at (apart_ok p q except hit) _

theorem domain_bound {p : Pred} {c : Kind} (hit : Rel (lo 1) (pp p) (cc c)) (x y : Point) :
    Rel (upperBound p) x y → Mem (ext c) x :=
  fun h => (rows_iff c x y).mp (below_at (domain_ok p c hit) _ h)

theorem range_bound {p : Pred} {c : Kind} (hit : Rel (lo 2) (pp p) (cc c)) (x y : Point) :
    Rel (upperBound p) x y → Mem (ext c) y :=
  fun h => (cols_iff c x y).mp (below_at (range_ok p c hit) _ h)

#print axioms cut
#print axioms added
#print axioms sub_bound
#print axioms apart_bound
#print axioms domain_bound
#print axioms range_bound

end L4Factoidal.OWL.RdfBased.Model.Expanded
