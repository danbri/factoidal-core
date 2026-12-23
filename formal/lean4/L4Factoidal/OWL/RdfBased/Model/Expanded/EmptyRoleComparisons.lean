/-
OWL 2 RDF-Based Semantics Tables 5.8, 5.9 and 5.12. Recheck every
comparison involving a modified property. A positive inclusion uses
the upper bound on the left and the lower bound on the right. Failure
is witnessed by two resources of the sample.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.EmptyRole
import L4Factoidal.OWL.RdfBased.Model.Expanded.Characteristics
import L4Factoidal.OWL.RdfBased.Model.Expanded.Domain

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.EmptyRole
variable {M : Family}

set_option maxHeartbeats 1200000

theorem fit (p : Pred) : fixedPart p >>> area = 0 := by revert p; decide +kernel

private theorem check (p q : Pred) (h : varied p ∨ varied q) :
    (Rel (lo 3) (pp p) (pp q) ↔ below (fixedPart p) (fixedPart q) = true) ∧
    (p ≠ q → Rel (lo 3) (pp p) (pp q) → q ≠ 14 ∧ below (high p) (low q) = true) ∧
    (Rel (lo 7) (pp p) (pp q) ↔ apart (fixedPart p) (fixedPart q) = true) ∧
    (Rel (lo 7) (pp p) (pp q) → apart (high p) (high q) = true) ∧
    ¬ Rel (lo 9) (pp p) (pp q) := by
  unfold Rel
  revert p q
  decide +kernel

private theorem notData {p : Pred} (h : varied p) : p ≠ 14 := by
  rintro rfl
  exact (by decide : ¬ varied 14) h

private theorem diagonal {p q : Property} (h : varied (index p) ∨ varied (index q))
    (e : index p = index q) : p = q := by
  rw [← e,or_self] at h
  have miss := notData h
  cases p <;> cases q <;> simp only [index,Sum.inl.injEq] at e miss ⊢ <;> first
    | exact e
    | exact (miss rfl).elim
    | exact (miss e).elim

theorem inclusion (p q : Property) : edge (M := M) 3 (property p) (property q) ↔
    ∀ x y : U M, extension (property p) x y → extension (property q) x y := by
  by_cases d : varied (index p) ∨ varied (index q)
  · have test := check _ _ d
    rw [subP_edge,subP,tag_property,tag_property]
    constructor
    · rintro ⟨hit,_⟩ x y h
      by_cases eq : index p = index q
      · rwa [← diagonal d eq]
      obtain ⟨miss,inc⟩ := test.2.1 eq hit
      exact lower miss (below_at inc _ (upper h))
    · intro inc
      refine ⟨test.1.mpr ((below_rel (fit _)).mpr ?_),?_⟩
      · intro x y h
        exact (on_sample (M := M) q x y).mp (inc _ _ ((on_sample p x y).mpr h))
      · intro a b
        exact (d.elim (fun h => notData h (pp_injective (q := 14) a))
          (fun h => notData h (pp_injective (q := 14) b))).elim
  · simp only [not_or] at d
    simp only [outside d.1,outside d.2,sub_prop]

theorem equality (p q : Property) : edge (M := M) 5 (property p) (property q) ↔
    ∀ x y : U M, extension (property p) x y ↔ extension (property q) x y := by
  rw [eq_prop]
  constructor
  · intro h x y
    exact ⟨(inclusion p q).mp ((sub_prop ..).mpr fun a b => (h a b).mp) x y,
      (inclusion q p).mp ((sub_prop ..).mpr fun a b => (h a b).mpr) x y⟩
  · intro h x y
    exact ⟨(sub_prop p q).mp ((inclusion ..).mpr fun a b => (h a b).mp) x y,
      (sub_prop q p).mp ((inclusion ..).mpr fun a b => (h a b).mpr) x y⟩

theorem disjoint (p q : Property) : edge (M := M) 7 (property p) (property q) ↔
    ∀ x y : U M, extension (property p) x y → extension (property q) x y → False := by
  by_cases d : varied (index p) ∨ varied (index q)
  · have test := (check _ _ d).2.2
    rw [ordinary (by decide),tag_property,tag_property]
    constructor
    · exact fun hit _ _ h k => apart_at (test.2.1 hit) _ (upper h) (upper k)
    · intro dis
      exact test.1.mpr ((apart_rel (fit _)).mpr fun x y h k =>
        dis (.base x) (.base y) ((on_sample ..).mpr h) ((on_sample ..).mpr k))
  · simp only [not_or] at d
    simp only [outside d.1,outside d.2,disjoint_prop]

/-- These few pairs distinguish the changed rows from the transpose
of every property, including every facet property. -/
private theorem no_inverse (p q : Property) (d : varied (index p))
    (inv : ∀ x y : U M, extension (property p) x y ↔ extension (property q) y x) : False := by
  have cert : ∀ i j : Pred, varied i →
      let eq := fun x y => Rel (fixedPart i) x y ↔ Rel (fixedPart j) y x
      eq 60 29 → eq 66 65 → eq 30 24 → eq 44 24 → eq 59 66 → False := by
    unfold Rel
    decide +kernel
  have atPair (x y : Point) := (on_sample (M := M) p x y).symm.trans
    ((inv _ _).trans (on_sample q y x))
  exact cert _ _ d (atPair ..) (atPair ..) (atPair ..) (atPair ..) (atPair ..)

theorem inverse (p q : Property) : edge (M := M) 9 (property p) (property q) ↔
    ∀ x y : U M, extension (property p) x y ↔ extension (property q) y x := by
  by_cases d : varied (index p) ∨ varied (index q)
  · rw [ordinary (by decide),tag_property,tag_property]
    refine iff_of_false (check _ _ d).2.2.2.2 ?_
    intro inv
    exact d.elim (fun h => no_inverse p q h inv)
      (fun h => no_inverse q p h (fun x y => (inv y x).symm))
  · simp only [not_or] at d
    simp only [outside d.1,outside d.2,inverse_prop]

#print axioms inclusion
#print axioms equality
#print axioms disjoint
#print axioms inverse
end L4Factoidal.OWL.RdfBased.Model.Expanded.EmptyRole
