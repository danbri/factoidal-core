/-
Finite comparison facts for the expanded model of OWL 2 RDF-Based
Semantics, Tables 5.8–5.9 and 5.12. All equalities and classifications
below concern indices. Distinct properties in the expansion can have
the same index, and distinct resources can have the same projection.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.Masks

namespace L4Factoidal.OWL.RdfBased.Model.Expanded

/-- At the old indices, only identical properties have equal extensions. -/
theorem eq_index (p q : Pred) : Rel (lo 5) (pp p) (pp q) ↔ p = q := by
  unfold Rel
  revert p q
  decide +kernel

theorem sub_antisymm {p q : Pred} (h : Rel (lo 3) (pp p) (pp q))
    (k : Rel (lo 3) (pp q) (pp p)) : p = q :=
  (eq_index p q).mp ((eqp p q).trans (Bool.and_eq_true_iff.mpr ⟨h, k⟩))

theorem apart_symm {p q : Pred} (h : Rel (lo 7) (pp p) (pp q)) :
    Rel (lo 7) (pp q) (pp p) := by
  have sep := (disP p q).1.symm.trans h
  have flip : apart (lo q) (lo p) = true := by
    unfold apart at *
    rwa [Nat.and_comm]
  exact (disP q p).1.trans flip

/-- Every inverse pair in the sample is a symmetric property paired
with itself. -/
theorem inv_index (p q : Pred) :
    Rel (lo 9) (pp p) (pp q) ↔ p = q ∧ Mem (ext 11) (pp p) := by
  unfold Rel Mem
  revert p q
  decide +kernel

theorem sub_five (q : Pred) :
    Rel (lo 3) (pp 5) (pp q) ↔ q = 5 ∨ q = 3 ∨ q = 11 ∨ q = 13 := by
  unfold Rel
  revert q
  decide +kernel

theorem sub_six (q : Pred) :
    Rel (lo 3) (pp 6) (pp q) ↔ q = 6 ∨ q = 4 ∨ q = 13 := by
  unfold Rel
  revert q
  decide +kernel

theorem sub_data (p : Pred) :
    Rel (lo 3) (pp p) (pp 14) ↔ p = 22 ∨ p = 24 ∨ p = 17 ∨ p = 34 ∨ p = 35 ∨ p = 14 := by
  unfold Rel
  revert p
  decide +kernel

/-- All proper subproperties of the universal data property omit
the representative for a facet as a subject. -/
theorem data_sub_no_facet (p : Pred) (y : Point) :
    Rel (lo 3) (pp p) (pp 14) → Rel (upperBound p) 14 y → p = 14 := by
  unfold Rel
  revert p y
  decide +kernel

theorem no_source_14 (y : Point) : ¬ Rel (upperBound 22) 14 y := by
  unfold Rel
  revert y
  decide +kernel

theorem empty_upper (x y : Point) : ¬ Rel (upperBound 24) x y := by
  rw [show upperBound 24 = lower 24 by decide +kernel]
  exact Model.empty x y

theorem no_source_14_hi (y : Point) : ¬ Rel (hi 22) 14 y :=
  fun h => no_source_14 y (large 22 14 y h)

theorem empty_hi (x y : Point) : ¬ Rel (hi 24) x y :=
  fun h => empty_upper x y (large 24 x y h)

/-- The only old property with domain or range contained in class 41
is the empty property. -/
theorem domain_41 (p : Pred) : Rel (lo 1) (pp p) (cc 16) ↔ p = 24 := by
  unfold Rel
  revert p
  decide +kernel

theorem range_41 (p : Pred) : Rel (lo 2) (pp p) (cc 16) ↔ p = 24 := by
  unfold Rel
  revert p
  decide +kernel

/- The upper bound for differentFrom admits diagonal pairs of projected
resources. Its disjointness from actual equality must be handled before
projection. For every other applicable property the diagonal test is
valid directly on the upper bound. -/
theorem apart_five {q : Pred} (ne : q ≠ 12) (hit : Rel (lo 7) (pp 5) (pp q))
    (r : Pred) : ¬ Rel (upperBound q) (pp r) (pp r) := by
  have check : ∀ k : Pred, k ≠ 12 → Rel (lo 7) (pp 5) (pp k) →
      apart (lo 5) (upperBound k) = true := by
    unfold Rel
    decide +kernel
  exact apart_at (check q ne hit) _ ((eq_index r r).mpr rfl)

theorem apart_eleven {q : Pred} (ne : q ≠ 12) (hit : Rel (lo 7) (pp 11) (pp q))
    (x : Point) : ¬ Rel (upperBound q) x x := by
  have check : ∀ k : Pred, k ≠ 12 → Rel (lo 7) (pp 11) (pp k) →
      apart (lo 11) (upperBound k) = true := by
    unfold Rel
    decide +kernel
  exact apart_at (check q ne hit) _ ((Model.diag_iff x x).mpr rfl)

#print axioms eq_index
#print axioms sub_antisymm
#print axioms apart_symm
#print axioms inv_index
#print axioms sub_five
#print axioms sub_six
#print axioms sub_data
#print axioms data_sub_no_facet
#print axioms no_source_14
#print axioms empty_upper
#print axioms domain_41
#print axioms range_41
#print axioms apart_five
#print axioms apart_eleven

end L4Factoidal.OWL.RdfBased.Model.Expanded
