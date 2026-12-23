/-
OWL 2 RDF-Based Semantics, Tables 5.4, 5.6, 5.9, 5.11 and 5.14.
The empty list and selected additional cells have distinct denotations.
The projection has a unique preimage for each of these targets and
each distinguished source. Every new datatype has at least two
members and therefore cannot have an empty key.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.Bounds

namespace L4Factoidal.OWL.RdfBased.Model.Expanded
variable {M : Family}

private theorem pinned (x : U M) (i : Point) (ok : dup i = false) :
    tag x = i ↔ x = .base i :=
  ⟨fun h => pin h (h.symm ▸ ok),by rintro rfl; rfl⟩

private theorem fixedAt (x : U M) (i : Point) (h : dup i = false) :
    embed (tag x) = embed i ↔ x = .base i := by
  constructor
  · intro eq
    have e := embed_injective eq
    exact pin e (e.symm ▸ h)
  · rintro rfl
    rfl

theorem restriction_link (x y : U M) : edge 15 x y ↔ x = cls 4 ∧ y = prop 13 := by
  rw [ordinary (by decide), ← Model.sample, Model.restriction_link]
  exact and_congr (fixedAt x (cc 4) (by decide)) (fixedAt y (pp 13) (by decide))

theorem empty_link (x y : U M) :
    edge 16 x y ↔ (x = cls 5 ∧ y = nil) ∨
      (x = cls 8 ∧ (y = cls 0 ∨ y = cls 1 ∨ y = cls 2)) := by
  have mask : ∀ i j, Rel (lo 16) i j ↔ (i = cc 5 ∧ j = 45) ∨
      (i = cc 8 ∧ (j = cc 0 ∨ j = cc 1 ∨ j = cc 2)) := by
    unfold Rel
    decide +kernel
  rw [ordinary (by decide),mask,pinned x (cc 5) (by decide),pinned y 45 (by decide),
    pinned x (cc 8) (by decide),pinned y (cc 0) (by decide),pinned y (cc 1) (by decide),
    pinned y (cc 2) (by decide)]
  rfl

theorem empty_at_nil (x : U M) : edge 16 x nil ↔ x = cls 5 := by
  simp [empty_link,nil,cls,cc]

theorem full_link (x : U M) : edge 27 x nil ↔ x = cls 4 := by
  have mask : ∀ i, Rel (lo 27) i 45 ↔ i = cc 4 := by unfold Rel; decide +kernel
  rw [ordinary (by decide)]
  change Rel (lo 27) (tag x) 45 ↔ _
  exact (mask _).trans (pinned x _ (by decide))

/-- Every literal value has the same unique predecessor, even in
the expanded domain. No bound on the value space is used. -/
theorem data_link (x y : U M) : edge 17 x y ↔ x = nil ∧ member 2 y := by
  have mask : ∀ i j, Rel (lo 17) i j ↔ i = 45 ∧ Mem (ext 2) j := by
    unfold Rel Mem
    decide +kernel
  rw [ordinary (by decide),mask,pinned x 45 (by decide)]
  rfl

/-- Interpretation invariant.
Says: the first data property has exactly one source and reaches all of LV.
Does not say: the source denotes a literal value. -/
theorem data_left_link (x y : U M) : edge 34 x y ↔ x = cls 15 ∧ member 2 y := by
  have mask : ∀ i j, Rel (lo 34) i j ↔ i = cc 15 ∧ Mem (ext 2) j := by
    unfold Rel Mem
    decide +kernel
  rw [ordinary (by decide),mask,pinned x (cc 15) (by decide)]
  rfl

/-- Interpretation invariant.
Says: the second data property reaches LV from the singleton key cell.
Does not say: another interpretation must reuse this cell as an individual. -/
theorem data_right_link (x y : U M) : edge 35 x y ↔ x = cls 17 ∧ member 2 y := by
  have mask : ∀ i j, Rel (lo 35) i j ↔ i = cc 17 ∧ Mem (ext 2) j := by
    unfold Rel Mem
    decide +kernel
  rw [ordinary (by decide),mask,pinned x (cc 17) (by decide)]
  rfl

/-- This property relates rdf:nil only to itself. -/
theorem self_pair (x y : U M) : edge 31 x y ↔ x = nil ∧ y = nil := by
  have mask : ∀ i j, Rel (lo 31) i j ↔ i = 45 ∧ j = 45 := by
    unfold Rel
    decide +kernel
  rw [ordinary (by decide),mask,pinned x 45 (by decide),pinned y 45 (by decide)]
  rfl

/-- Single-property chains select superproperties, including facets
for the data chain. The longer paths through rdf:type or two successive
data properties have no instances, so every property covers them. -/
theorem chain_link (x y : U M) :
    edge 18 x y ↔ (((x = prop 11 ∨ x = prop 13) ∧ y = nil) ∨
      (x = prop 13 ∧ (y = cls 6 ∨ y = cls 7))) ∨
      (Rel (lo 3) (pp 17) (tag x) ∧ y = cls 17) ∨
      (member 1 x ∧ (y = .base 55 ∨ y = .base 56)) ∨
      (Rel (lo 3) (pp 31) (tag x) ∧ y = .base 57) ∨
      (member 1 x ∧ (y = .base 58 ∨ y = .base 59)) := by
  have mask : ∀ i j, Rel (lo 18) i j ↔ (((i = pp 11 ∨ i = pp 13) ∧ j = 45) ∨
      (i = pp 13 ∧ (j = cc 6 ∨ j = cc 7))) ∨ (Rel (lo 3) (pp 17) i ∧ j = cc 17) ∨
      (Mem (ext 1) i ∧ (j = 55 ∨ j = 56)) ∨ (Rel (lo 3) (pp 31) i ∧ j = 57) ∨
      (Mem (ext 1) i ∧ (j = 58 ∨ j = 59)) := by
    unfold Rel Mem
    decide +kernel
  rw [ordinary (by decide),mask,pinned x (pp 11) (by decide),pinned x (pp 13) (by decide),
    pinned y 45 (by decide),pinned y (cc 6) (by decide),pinned y (cc 7) (by decide),
    pinned y (cc 17) (by decide),pinned y 55 (by decide),pinned y 56 (by decide),
    pinned y 57 (by decide),pinned y 58 (by decide),pinned y 59 (by decide)]
  rfl

private theorem chain_basic (p s : U M) (h : s = nil ∨ s = cls 6 ∨ s = cls 7) :
    edge 18 p s ↔ ((p = prop 11 ∨ p = prop 13) ∧ s = nil) ∨
      (p = prop 13 ∧ (s = cls 6 ∨ s = cls 7)) := by
  rw [chain_link,or_iff_left]
  rcases h with rfl | rfl | rfl <;> simp +decide [nil,cls,cc]

theorem chain_chain (p s : U M) (h : s = cls 6 ∨ s = cls 7) :
    edge 18 p s ↔ p = prop 13 := by
  have ne : s ≠ nil := by rcases h with rfl | rfl <;> intro e <;> cases e
  rw [chain_basic p s (.inr h)]
  simp [ne,h]

theorem chain_at_nil (p : U M) : edge 18 p nil ↔ p = prop 11 ∨ p = prop 13 := by
  rw [chain_basic p nil (.inl rfl),and_iff_left rfl]
  exact or_iff_left_of_imp (fun h => .inr h.1)

/-- Each of the six additional keys contains an inverse-functional
property, so every class has these keys. Only small classes have the
empty key or a key consisting solely of the universal property. -/
theorem key_link (x y : U M) :
    edge 19 x y ↔ ((x = cls 5 ∨ x = cls 7 ∨ x = cls 8) ∧ (y = nil ∨ y = cls 6 ∨ y = cls 7)) ∨
      (member 0 x ∧ (y = cls 17 ∨ y = .base 55 ∨ y = .base 56 ∨ y = .base 57 ∨
        y = .base 58 ∨ y = .base 59)) := by
  have mask : ∀ i j, Rel (lo 19) i j ↔
      ((i = cc 5 ∨ i = cc 7 ∨ i = cc 8) ∧ (j = 45 ∨ j = cc 6 ∨ j = cc 7)) ∨
      (Mem (ext 0) i ∧ (j = cc 17 ∨ j = 55 ∨ j = 56 ∨ j = 57 ∨ j = 58 ∨ j = 59)) := by
    unfold Rel Mem
    decide +kernel
  rw [ordinary (by decide),mask,pinned x (cc 5) (by decide),pinned x (cc 7) (by decide),
    pinned x (cc 8) (by decide),pinned y 45 (by decide),pinned y (cc 6) (by decide),
    pinned y (cc 7) (by decide),pinned y (cc 17) (by decide),pinned y 55 (by decide),
    pinned y 56 (by decide),pinned y 57 (by decide),pinned y 58 (by decide),
    pinned y 59 (by decide)]
  rfl

theorem all_members (x : U M) : member 4 x :=
  (Model.member_embed 4 (tag x)).mp (Model.all_members _)

theorem no_members (x : U M) : ¬ member 5 x :=
  fun h => Model.no_members _ ((Model.member_embed 5 (tag x)).mpr h)

private theorem class_member (k : Kind) : member (M := M) 0 (cls k) :=
  (member_ic _).mpr (.inl ⟨k,rfl⟩)

theorem empty_class (z : U M) :
    z = cls 5 ↔ member 0 z ∧ ∀ x, ¬ typ x z := by
  constructor
  · rintro rfl
    exact ⟨class_member 5,fun x h => no_members x ((type_cls 5 x).mp h)⟩
  · rintro ⟨hz,h⟩
    rcases (member_ic z).mp hz with ⟨k,rfl⟩ | ⟨t,rfl⟩
    · have cert : ∀ c : Kind, (∀ i : Point, ¬ Mem (ext c) i) → c = 5 := by
        unfold Mem
        decide +kernel
      exact congrArg cls (cert k (fun i a => h (.base i) ((type_cls k _).mpr a)))
    · obtain ⟨a,_,ha,_⟩ := M.two t
      exact (h (.value a) ⟨a,rfl,ha⟩).elim

theorem full_class (z : U M) :
    z = cls 4 ↔ member 0 z ∧ ∀ x, typ x z := by
  constructor
  · rintro rfl
    exact ⟨class_member 4,fun x => (type_cls 4 x).mpr (all_members x)⟩
  · rintro ⟨hz,h⟩
    rcases (member_ic z).mp hz with ⟨k,rfl⟩ | ⟨t,rfl⟩
    · have cert : ∀ c : Kind, (∀ i : Point, Mem (ext c) i) → c = 4 := by
        unfold Mem
        decide +kernel
      exact congrArg cls (cert k (fun i => (type_cls k _).mp (h (.base i))))
    · obtain ⟨_,eq,_⟩ := h (.base 0)
      contradiction

/-- For the converse it suffices to check inclusion in a singleton
mask. Only the empty extension and the two singleton extensions fit. -/
private theorem unique_members (k : Kind) :
    (k = 5 ∨ k = 7 ∨ k = 8) ↔ ∀ x y : U M, member k x → member k y → x = y := by
  constructor
  · intro small x y hx hy
    let only (c : Kind) : Point := if c = 8 then 45 else 24
    have single : ∀ c : Kind, c = 5 ∨ c = 7 ∨ c = 8 →
        ∀ i : Point, Mem (ext c) i → i = only c := by
      unfold Mem only
      decide +kernel
    have nd : dup (only k) = false := by unfold only; split <;> decide
    have ex : tag x = only k := single k small _ hx
    have ey : tag y = only k := single k small _ hy
    exact pin (ex.trans ey.symm) (ex.symm ▸ nd)
  · intro unique
    have cover : ∃ i : Point, ∀ j : Point, Mem (ext k) j → j = i := by
      by_cases some : ∃ i, Mem (ext k) i
      · obtain ⟨i,hi⟩ := some
        exact ⟨i,fun j hj => U.base.inj (unique (.base j) (.base i) hj hi)⟩
      · exact ⟨0,fun j hj => (some ⟨j,hj⟩).elim⟩
    obtain ⟨i,cover⟩ := cover
    have cert : ∀ c : Kind, ∀ j : Point, below (ext c) (2 ^ j.val) = true →
        c = 5 ∨ c = 7 ∨ c = 8 := by decide +kernel
    apply cert k i
    rw [below_mem (fits_ext k)]
    intro j hj
    rw [cover j hj]
    simp [Mem]

theorem key_class (z : U M) :
    (z = cls 5 ∨ z = cls 7 ∨ z = cls 8) ↔
      member 0 z ∧ ∀ x y, typ x z → typ y z → x = y := by
  constructor
  · intro small
    have old : ∃ k, z = cls k ∧ (k = 5 ∨ k = 7 ∨ k = 8) := by
      rcases small with rfl | rfl | rfl
      · exact ⟨5,rfl,.inl rfl⟩
      · exact ⟨7,rfl,.inr (.inl rfl)⟩
      · exact ⟨8,rfl,.inr (.inr rfl)⟩
    obtain ⟨k,rfl,hk⟩ := old
    refine ⟨class_member k,?_⟩
    simp only [type_cls]
    exact (unique_members k).mp hk
  · rintro ⟨hz,unique⟩
    rcases (member_ic z).mp hz with ⟨k,rfl⟩ | ⟨t,rfl⟩
    · simp only [type_cls] at unique
      rcases (unique_members k).mpr unique with rfl | rfl | rfl <;> simp
    · obtain ⟨a,b,ha,hb,ne⟩ := M.two t
      exact (ne (U.value.inj (unique (.value a) (.value b) ⟨a,rfl,ha⟩ ⟨b,rfl,hb⟩))).elim

#print axioms restriction_link
#print axioms empty_link
#print axioms full_link
#print axioms data_link
#print axioms data_left_link
#print axioms data_right_link
#print axioms self_pair
#print axioms chain_link
#print axioms key_link
#print axioms empty_class
#print axioms full_class
#print axioms key_class

end L4Factoidal.OWL.RdfBased.Model.Expanded
