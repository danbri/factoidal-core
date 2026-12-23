/-
OWL 2 RDF-Based Semantics Tables 5.8, 5.9 and 5.12. Recheck every
comparison involving a modified property in both modes. A positive inclusion uses
the upper bound on the left and the lower bound on the right. Failure
is witnessed by two resources of the sample.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.EmptyRole
import L4Factoidal.OWL.RdfBased.Model.Expanded.Characteristics
import L4Factoidal.OWL.RdfBased.Model.Expanded.Domain

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.EmptyRole
variable {M : Family} (k : Mode)

set_option maxHeartbeats 1200000

theorem fit (p : Pred) : fixedPart k p >>> area = 0 := by
  revert p
  cases k <;> decide +kernel

private theorem check (p q : Pred) (h : varied p ∨ varied q) :
    (Rel (lo 3) (pp p) (pp q) ↔ below (fixedPart k p) (fixedPart k q) = true) ∧
    (p ≠ q → Rel (lo 3) (pp p) (pp q) → q ≠ 14 ∧ below (high k p) (low k q) = true) ∧
    (Rel (lo 7) (pp p) (pp q) ↔ apart (fixedPart k p) (fixedPart k q) = true) ∧
    (Rel (lo 7) (pp p) (pp q) → apart (high k p) (high k q) = true) ∧
    ¬ Rel (lo 9) (pp p) (pp q) := by
  unfold Rel
  revert p q
  cases k <;> decide +kernel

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
    ∀ x y : U M, extension k (property p) x y → extension k (property q) x y := by
  by_cases d : varied (index p) ∨ varied (index q)
  · have test := check k _ _ d
    rw [subP_edge,subP,tag_property,tag_property]
    constructor
    · rintro ⟨hit,_⟩ x y h
      by_cases eq : index p = index q
      · rwa [← diagonal d eq]
      obtain ⟨miss,inc⟩ := test.2.1 eq hit
      exact lower k miss (below_at inc _ (upper k h))
    · intro inc
      refine ⟨test.1.mpr ((below_rel (fit k _)).mpr ?_),?_⟩
      · intro x y h
        exact (on_sample k (M := M) q x y).mp (inc _ _ ((on_sample k p x y).mpr h))
      · intro a b
        exact (d.elim (fun h => notData h (pp_injective (q := 14) a))
          (fun h => notData h (pp_injective (q := 14) b))).elim
  · simp only [not_or] at d
    simp only [outside k d.1,outside k d.2,sub_prop]

theorem equality (p q : Property) : edge (M := M) 5 (property p) (property q) ↔
    ∀ x y : U M, extension k (property p) x y ↔ extension k (property q) x y := by
  rw [eq_prop]
  constructor
  · intro h x y
    exact ⟨(inclusion k p q).mp ((sub_prop ..).mpr fun a b => (h a b).mp) x y,
      (inclusion k q p).mp ((sub_prop ..).mpr fun a b => (h a b).mpr) x y⟩
  · intro h x y
    exact ⟨(sub_prop p q).mp ((inclusion k ..).mpr fun a b => (h a b).mp) x y,
      (sub_prop q p).mp ((inclusion k ..).mpr fun a b => (h a b).mpr) x y⟩

theorem disjoint (p q : Property) : edge (M := M) 7 (property p) (property q) ↔
    ∀ x y : U M, extension k (property p) x y → extension k (property q) x y → False := by
  by_cases d : varied (index p) ∨ varied (index q)
  · have test := (check k _ _ d).2.2
    rw [ordinary (by decide),tag_property,tag_property]
    constructor
    · exact fun hit _ _ h g => apart_at (test.2.1 hit) _ (upper k h) (upper k g)
    · intro dis
      exact test.1.mpr ((apart_rel (fit k _)).mpr fun x y h g =>
        dis (.base x) (.base y) ((on_sample k ..).mpr h) ((on_sample k ..).mpr g))
  · simp only [not_or] at d
    simp only [outside k d.1,outside k d.2,disjoint_prop]

/-- These few pairs distinguish the changed rows from the transpose
of every property, including every facet property. Point 25 types
itself, separating the universal restriction link from the converse
of rdf:type even though the empty role belongs to owl:Thing. -/
private theorem no_inverse (p q : Property) (d : varied (index p))
    (inv : ∀ x y : U M, extension k (property p) x y ↔ extension k (property q) y x) : False := by
  have cert : ∀ i j : Pred, varied i →
      let eq := fun x y => Rel (fixedPart k i) x y ↔ Rel (fixedPart k j) y x
      eq 60 29 → eq 66 65 → eq (cc (source k)) 24 → eq 44 24 → eq 59 66 → eq 25 25 → False := by
    unfold Rel
    cases k <;> decide +kernel
  have atPair (x y : Point) := (on_sample k (M := M) p x y).symm.trans
    ((inv _ _).trans (on_sample k q y x))
  exact cert _ _ d (atPair ..) (atPair ..) (atPair ..) (atPair ..) (atPair ..) (atPair ..)

theorem inverse (p q : Property) : edge (M := M) 9 (property p) (property q) ↔
    ∀ x y : U M, extension k (property p) x y ↔ extension k (property q) y x := by
  by_cases d : varied (index p) ∨ varied (index q)
  · rw [ordinary (by decide),tag_property,tag_property]
    refine iff_of_false (check k _ _ d).2.2.2.2 ?_
    intro inv
    exact d.elim (fun h => no_inverse k p q h inv)
      (fun h => no_inverse k q p h (fun x y => (inv y x).symm))
  · simp only [not_or] at d
    simp only [outside k d.1,outside k d.2,inverse_prop]

#print axioms inclusion
#print axioms equality
#print axioms disjoint
#print axioms inverse
end L4Factoidal.OWL.RdfBased.Model.Expanded.EmptyRole
