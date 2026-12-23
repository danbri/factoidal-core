/-
Table 5.13, finite implications for the expanded model. Functionality
also requires that an output point identify just one resource. For
inverse functionality the same requirement applies to input points.
The counterexamples from Model.Characteristics use only the sample.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.Masks

namespace L4Factoidal.OWL.RdfBased.Model.Expanded

variable {p : Pred} {x y z : Point}

private theorem upper {a b : Point} (h : p ≠ 8 ∧ p ≠ 12)
    (e : Rel (upperBound p) a b) : Rel (hi p) a b :=
  ((added _ _ _).mp e).resolve_right fun e =>
    e.elim (fun k => h.2 k.1) (fun k => h.1 k.1)

private theorem lower {a b : Point}
    (h : p ≠ 0 ∧ p ≠ 3 ∧ p ≠ 4 ∧ p ≠ 5 ∧ p ≠ 6 ∧ p ≠ 11)
    (e : Rel (lo p) a b) : Rel (lowerBound p) a b := by
  obtain ⟨h0,h3,h4,h5,h6,h11⟩ := h
  exact (cut _ _ _).mpr ⟨e,by simp [Removed,h0,h3,h4,h5,h6,h11]⟩

/-- Only these four colours can have multiple preimages. -/
private def Avoids (m : Nat) : Prop :=
  ∀ a : Point, ¬ Rel m a 14 ∧ ¬ Rel m a 41 ∧ ¬ Rel m a 46 ∧ ¬ Rel m a 66

private theorem Avoids.single {m : Nat} (h : Avoids m) (e : Rel m x y) : dup y = false := by
  obtain ⟨a,b,c,d⟩ := h x
  rw [dup,decide_eq_false_iff_not]
  rintro (rfl | rfl | rfl | rfl) <;> contradiction

private theorem targets (p : Pred) : Mem (ext 9) (pp p) → p ≠ 5 ∧ p ≠ 11 →
    (p ≠ 8 ∧ p ≠ 12) ∧ Avoids (hi p) := by
  unfold Mem Avoids Rel
  revert p
  decide +kernel

private theorem sources (p : Pred) : Mem (ext 10) (pp p) → p ≠ 5 ∧ p ≠ 11 →
    (p ≠ 8 ∧ p ≠ 12) ∧ Avoids (reversedUpper p.val) := by
  unfold Mem Avoids Rel
  revert p
  decide +kernel

theorem functional_bound (mark : Mem (ext 9) (pp p)) (except : p ≠ 5 ∧ p ≠ 11)
    (xy : Rel (upperBound p) x y) (xz : Rel (upperBound p) x z) :
    y = z ∧ dup y = false := by
  obtain ⟨ok,avoid⟩ := targets p mark except
  exact ⟨functional_sound (functional_ok p mark) _ _ _ (upper ok xy) (upper ok xz),
    avoid.single (upper ok xy)⟩

theorem inverseFunctional_bound (mark : Mem (ext 10) (pp p)) (except : p ≠ 5 ∧ p ≠ 11)
    (xz : Rel (upperBound p) x z) (yz : Rel (upperBound p) y z) :
    x = y ∧ dup x = false := by
  obtain ⟨ok,avoid⟩ := sources p mark except
  have zx := (reversedUpper_iff p _ _).mpr (upper ok xz)
  exact ⟨functional_sound (inverseFunctional_ok p mark) _ _ _ zx
    ((reversedUpper_iff p _ _).mpr (upper ok yz)),avoid.single zx⟩

theorem symmetric_bound (mark : Mem (ext 11) (pp p))
    (except : p ≠ 5 ∧ p ≠ 6 ∧ p ≠ 8 ∧ p ≠ 11 ∧ p ≠ 12)
    (xy : Rel (upperBound p) x y) : Rel (lowerBound p) y x := by
  have fixed : ∀ q : Pred, Mem (ext 11) (pp q) → q ≠ 0 ∧ q ≠ 3 ∧ q ≠ 4 := by
    unfold Mem; decide +kernel
  obtain ⟨a,b,c⟩ := fixed p mark
  obtain ⟨d,e,f,g,h⟩ := except
  exact lower ⟨a,b,c,d,e,g⟩ ((reversed_iff p _ _).mp
    (below_at (symmetric_ok p mark) _ (upper ⟨f,h⟩ xy)))

theorem asymmetric_bound (mark : Mem (ext 12) (pp p))
    (xy : Rel (upperBound p) x y) (yx : Rel (upperBound p) y x) : False := by
  have fixed : ∀ q : Pred, Mem (ext 12) (pp q) → q ≠ 8 ∧ q ≠ 12 := by
    unfold Mem; decide +kernel
  exact apart_at (asymmetric_ok p mark) _ (upper (fixed p mark) xy)
    ((reversedUpper_iff p _ _).mpr (upper (fixed p mark) yx))

theorem reflexive_bound (mark : Mem (ext 13) (pp p)) (except : p ≠ 11) (x : Point) :
    Rel (lowerBound p) x x := by
  have fixed : ∀ q : Pred, Mem (ext 13) (pp q) →
      q ≠ 0 ∧ q ≠ 3 ∧ q ≠ 4 ∧ q ≠ 5 ∧ q ≠ 6 := by unfold Mem; decide +kernel
  obtain ⟨a,b,c,d,e⟩ := fixed p mark
  exact lower ⟨a,b,c,d,e,except⟩ (below_at (reflexive_ok p mark) _ ((Model.diag_iff _ _).mpr rfl))

theorem irreflexive_bound (mark : Mem (ext 14) (pp p)) (except : p ≠ 12)
    (xx : Rel (upperBound p) x x) : False := by
  have fixed : ∀ q : Pred, Mem (ext 14) (pp q) → q ≠ 8 := by unfold Mem; decide +kernel
  exact apart_at (irreflexive_ok p mark) _ ((Model.diag_iff x x).mpr rfl)
    (upper ⟨fixed p mark,except⟩ xx)

theorem transitive_bound (mark : Mem (ext 15) (pp p))
    (except : p ≠ 3 ∧ p ≠ 4 ∧ p ≠ 5 ∧ p ≠ 6 ∧ p ≠ 11)
    (xy : Rel (upperBound p) x y) (yz : Rel (upperBound p) y z) :
    Rel (lowerBound p) x z := by
  have fixed : ∀ q : Pred, Mem (ext 15) (pp q) → q ≠ 0 ∧ q ≠ 8 ∧ q ≠ 12 := by
    unfold Mem; decide +kernel
  obtain ⟨a,b⟩ := fixed p mark
  exact lower ⟨a,except⟩
    (transitiveInto_sound (transitive_ok p mark) _ _ _ (upper b xy) (upper b yz))

#print axioms functional_bound
#print axioms inverseFunctional_bound
#print axioms symmetric_bound
#print axioms asymmetric_bound
#print axioms reflexive_bound
#print axioms irreflexive_bound
#print axioms transitive_bound
end L4Factoidal.OWL.RdfBased.Model.Expanded
