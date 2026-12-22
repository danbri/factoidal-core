/-
OWL 2 RDF-Based Semantics, Tables 5.8 and 5.9.
Every old pair is still available to witness failure of a comparison.
New datatype classes have no old members. Equality of projected points
alone cannot establish equality of resources, so disjointness involving
the two diagonal relations is checked on the resources themselves.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.Bounds
import L4Factoidal.OWL.RdfBased.Model.Expanded.ComparisonMasks

namespace L4Factoidal.OWL.RdfBased.Model.Expanded

variable {M : Family}

/-- The sample can observe membership in an old class. No member of
the sample can satisfy the hypothesis for a fresh datatype. -/
private theorem sample_type {c : U M} {k : Kind} (e : tag c = cc k) {a : Point}
    (h : typ (.base a) c) : Mem (ext k) a := by
  apply (type_cls (M := M) k (.base a)).mp
  change Rel (lo 0) a (cc k)
  rw [← e]
  cases c with
  | dt t =>
    obtain ⟨_,eq,_⟩ := h
    contradiction
  | _ => exact h

private theorem empty_of_index {p : Property} (e : index p = 24) {x y : U M}
    (h : rel p x y) : False := by
  have u := rel_upper h
  rw [e] at u
  exact empty_upper _ _ u

theorem domain_iff (p : Property) (c : U M) (hc : member 0 c) :
    edge 1 (property p) c ↔ ∀ x y, rel p x y → typ x c := by
  rw [ordinary (by decide), tag_property]
  constructor
  · intro hit x y h
    rcases (member_ic c).mp hc with ⟨k,rfl⟩ | ⟨t,rfl⟩
    · exact (type_cls k x).mpr (domain_bound (c := k) hit _ _ (rel_upper h))
    · exact (empty_of_index ((domain_41 _).mp hit) h).elim
  · intro h
    obtain ⟨k,e⟩ := (old_ic (tag c)).mp hc
    rw [e]
    apply (Model.domain (index p) k).1.trans
    rw [below_rel (fits _)]
    intro a b ab
    exact (rows_iff k a b).mpr (sample_type e (h _ _ ((rel_sample p a b).mpr ab)))

theorem range_iff (p : Property) (c : U M) (hc : member 0 c) :
    edge 2 (property p) c ↔ ∀ x y, rel p x y → typ y c := by
  rw [ordinary (by decide), tag_property]
  constructor
  · intro hit x y h
    rcases (member_ic c).mp hc with ⟨k,rfl⟩ | ⟨t,rfl⟩
    · exact (type_cls k y).mpr (range_bound (c := k) hit _ _ (rel_upper h))
    · exact (empty_of_index ((range_41 _).mp hit) h).elim
  · intro h
    obtain ⟨k,e⟩ := (old_ic (tag c)).mp hc
    rw [e]
    apply (Model.rangeOf (index p) k).1.trans
    rw [below_rel (fits _)]
    intro a b ab
    exact (cols_iff k a b).mpr (sample_type e (h _ _ ((rel_sample p a b).mpr ab)))

private theorem fixed_edge {p : Property} {k : Pred} (notData : k ≠ 14)
    (eq : index p = k) {x y : U M} (h : rel p x y) : edge k x y := by
  cases p with
  | inl p => cases eq; exact h
  | inr _ => exact (notData eq.symm).elim

private theorem diagonal_apart {p q : Property} {x y : U M}
    (diag : index p = 5 ∨ index p = 11)
    (hit : Rel (lo 7) (pp (index p)) (pp (index q))) (h : rel p x y) (k : rel q x y) :
    False := by
  have other (e : x = y) : index q ≠ 12 :=
    fun diff => (different x y).mp (fixed_edge (by decide) diff k) e
  rcases diag with eq | eq
  · obtain ⟨mem,rfl⟩ := (eqP_edge x y).mp (fixed_edge (by decide) eq h)
    rw [eq] at hit
    obtain ⟨r,e⟩ := (old_ip (tag x)).mp mem
    have u := rel_upper k
    rw [e] at u
    exact apart_five (other rfl) hit r u
  · have e := (same x y).mp (fixed_edge (by decide) eq h)
    rw [eq] at hit
    subst y
    exact apart_eleven (other rfl) hit _ (rel_upper k)

theorem disjoint_prop (p q : Property) :
    edge (M := M) 7 (property p) (property q) ↔
      ∀ x y : U M, rel p x y → rel q x y → False := by
  rw [ordinary (by decide), tag_property, tag_property]
  constructor
  · intro hit x y h k
    by_cases left : index p = 5 ∨ index p = 11
    · exact diagonal_apart left hit h k
    by_cases right : index q = 5 ∨ index q = 11
    · exact diagonal_apart right (apart_symm hit) k h
    exact apart_bound ⟨fun e => left (.inl e),fun e => left (.inr e),
      fun e => right (.inl e),fun e => right (.inr e)⟩ hit _ _ (rel_upper h) (rel_upper k)
  · intro h
    apply (Model.disP (index p) (index q)).1.trans
    rw [apart_rel (fits _)]
    intro a b left right
    exact h _ _ ((rel_sample p a b).mpr left) ((rel_sample q a b).mpr right)

#print axioms domain_iff
#print axioms range_iff
#print axioms disjoint_prop

end L4Factoidal.OWL.RdfBased.Model.Expanded
