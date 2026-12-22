/-
OWL 2 RDF-Based Semantics, Tables 5.4, 5.8 and 5.9.
Class comparisons on the enlarged resource domain. Existing classes
are read by projection. Each new datatype has its own extension, which
contains fresh values but no representatives from the old domain.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.Resources

namespace L4Factoidal.OWL.RdfBased.Model.Expanded
open L4Factoidal.RDF

variable {M : Family} {x y : U M}

/-! ## The original points retain all four comparisons -/

private theorem base_pair (p : Pred) (hp : p.val = 4 ∨ p.val = 6 ∨ p.val = 8 ∨ p.val = 10)
    (test : U M → U M → Prop)
    (compare : ∀ c d, test (cls c) (cls d) ↔ edge p (Model.cls c) (Model.cls d))
    (i j : Point) :
    (member (M := M) 0 (.base i) ∧ member (M := M) 0 (.base j) ∧ test (.base i) (.base j)) ↔
      Rel (lo p) i j := by
  rw [← sample]
  constructor
  · rintro ⟨hi,hj,h⟩
    obtain ⟨c,rfl⟩ := (old_ic i).mp hi
    obtain ⟨d,rfl⟩ := (old_ic j).mp hj
    rw [embed_cls,embed_cls]
    exact (compare c d).mp h
  · intro h
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := Model.classes p hp h
    have ci : i = cc c := by simpa using congrArg point hc
    have dj : j = cc d := by simpa using congrArg point hd
    rw [hc,hd] at h
    subst i j
    exact ⟨(old_ic _).mpr ⟨c,rfl⟩,(old_ic _).mpr ⟨d,rfl⟩,(compare c d).mpr h⟩

theorem subC_base (i j : Point) :
    subC (M := M) (.base i) (.base j) ↔ Rel (lo 4) i j := by
  refine base_pair 4 (by decide) (fun x y : U M => ∀ a, typ a x → typ a y) ?_ i j
  intro c d
  simp only [type_cls,sub_class]
  exact ⟨fun h a => h (.base (point a)),
    fun h a => by simpa only [Model.member_embed,member] using h (embed (tag a))⟩

theorem eqC_base (i j : Point) :
    eqC (M := M) (.base i) (.base j) ↔ Rel (lo 6) i j := by
  refine base_pair 6 (by decide) (fun x y : U M => ∀ a, typ a x ↔ typ a y) ?_ i j
  intro c d
  simp only [type_cls,eq_class]
  exact ⟨fun h a => h (.base (point a)),
    fun h a => by simpa only [Model.member_embed,member] using h (embed (tag a))⟩

theorem disC_base (i j : Point) :
    disC (M := M) (.base i) (.base j) ↔ Rel (lo 8) i j := by
  refine base_pair 8 (by decide) (fun x y : U M => ∀ a, typ a x → typ a y → False) ?_ i j
  intro c d
  simp only [type_cls,disjoint_class]
  exact ⟨fun h a => h (.base (point a)),
    fun h a => by simpa only [Model.member_embed,member] using h (embed (tag a))⟩

theorem complC_base (i j : Point) :
    complC (M := M) (.base i) (.base j) ↔ Rel (lo 10) i j := by
  refine base_pair 10 (by decide) (fun x y : U M => ∀ a, typ a x ↔ ¬ typ a y) ?_ i j
  intro c d
  simp only [type_cls,complement]
  exact ⟨fun h a => h (.base (point a)),
    fun h a => by simpa only [Model.member_embed,member] using h (embed (tag a))⟩

/-! ## Inclusion and equality -/

theorem project_type (h : typ x y) : Rel (lo 0) (tag x) (tag y) := by
  cases y with
  | dt t =>
    obtain ⟨a,rfl,_⟩ := h
    change Rel (lo 0) 46 41
    unfold Rel
    decide +kernel
  | _ => exact h

/-- Every old class containing one value of colour 46 contains the
whole original extension at 41. -/
private theorem contains_values :
    ∀ j : Point, Rel (lo 0) 46 j → Rel (lo 4) 41 j := by
  unfold Rel
  decide +kernel

theorem subC_upper (h : subC x y) : Rel (lo 4) (tag x) (tag y) := by
  rcases (member_ic x).mp h.1 with ⟨c,rfl⟩ | ⟨t,rfl⟩
  · apply (subC_base (M := M) _ _).mp
    exact ⟨h.1,h.2.1,fun a ha => project_type (x := a) (y := y) (h.2.2 a ha)⟩
  · obtain ⟨a,_,ha,_⟩ := M.two t
    exact contains_values (tag y) (project_type (x := .value a) (y := y) (h.2.2 (.value a) ⟨a,rfl,ha⟩))

/-- Among the old subclasses of 41, only 41 and 44 have members. -/
private theorem empty_except :
    ∀ i : Point, Rel (lo 4) i 41 → ¬ (i = 41 ∨ i = 44) →
      ∀ j : Point, ¬ Rel (lo 0) j i := by
  unfold Rel
  decide +kernel

theorem subC_lower (h : Rel (lo 4) (tag x) (tag y))
    (ok : ¬ ((tag x = 41 ∨ tag x = 44) ∧ tag y = 41)) : subC x y := by
  have pair := (subC_base (M := M) _ _).mpr h
  refine ⟨pair.1,pair.2.1,?_⟩
  rcases (member_ic y).mp pair.2.1 with ⟨d,rfl⟩ | ⟨t,rfl⟩
  · exact fun a ha => pair.2.2 a (project_type (x := a) (y := x) ha)
  · intro a ha
    exact (empty_except _ h (fun bad => ok ⟨bad,rfl⟩) _ (project_type (x := a) (y := x) ha)).elim

private theorem mutual_inclusion : eqC x y ↔ subC x y ∧ subC y x := by
  constructor
  · rintro ⟨hx,hy,h⟩
    exact ⟨⟨hx,hy,fun a => (h a).mp⟩,⟨hy,hx,fun a => (h a).mpr⟩⟩
  · exact fun ⟨h,k⟩ => ⟨h.1,h.2.1,fun a => ⟨h.2.2 a,k.2.2 a⟩⟩

theorem eqC_upper (h : eqC x y) : Rel (lo 6) (tag x) (tag y) := by
  rw [← eqC_base (M := M),mutual_inclusion,subC_base,subC_base]
  exact ⟨subC_upper (mutual_inclusion.mp h).1,subC_upper (mutual_inclusion.mp h).2⟩

theorem eqC_lower (h : Rel (lo 6) (tag x) (tag y))
    (ok : ¬ ((tag x = 41 ∨ tag x = 44) ∧ tag y = 41) ∧
      ¬ ((tag y = 41 ∨ tag y = 44) ∧ tag x = 41)) : eqC x y := by
  rw [← eqC_base (M := M),mutual_inclusion,subC_base,subC_base] at h
  exact mutual_inclusion.mpr ⟨subC_lower h.1 ok.1,subC_lower h.2 ok.2⟩

/-! ## Disjointness and complements -/

private theorem excludes_values :
    ∀ i : Point, Mem (ext 0) i → ¬ Rel (lo 0) 46 i →
      Rel (lo 8) i 41 ∧ Rel (lo 8) 41 i := by
  unfold Rel Mem
  decide +kernel

theorem disC_upper (h : disC x y) :
    Rel (lo 8) (tag x) (tag y) ∨ tag x = 41 ∧ tag y = 41 := by
  rcases (member_ic x).mp h.1 with ⟨c,rfl⟩ | ⟨t,rfl⟩ <;>
    rcases (member_ic y).mp h.2.1 with ⟨d,rfl⟩ | ⟨u,rfl⟩
  · exact .inl ((disC_base (M := M) _ _).mp h)
  · obtain ⟨a,_,ha,_⟩ := M.two u
    exact .inl (excludes_values _ h.1 (fun hit => h.2.2 (.value a) hit ⟨a,rfl,ha⟩)).1
  · obtain ⟨a,_,ha,_⟩ := M.two t
    exact .inl (excludes_values _ h.2.1 (h.2.2 (.value a) ⟨a,rfl,ha⟩)).2
  · exact .inr ⟨rfl,rfl⟩

theorem disC_lower (h : Rel (lo 8) (tag x) (tag y)) : disC x y := by
  have pair := (disC_base (M := M) _ _).mpr h
  exact ⟨pair.1,pair.2.1,fun a ha hb => pair.2.2 a (project_type (x := a) (y := x) ha) (project_type (x := a) (y := y) hb)⟩

/-- Fresh values have every type of the old point 46. No old point
belongs to a fresh datatype. -/
private theorem value_of_base (a : M.A) (h : typ (.base 46) x) : typ (.value a) x := by
  cases x with
  | dt t =>
    obtain ⟨_,eq,_⟩ := h
    contradiction
  | _ => exact h

private theorem not_base_dt (t : WfIri) : ¬ typ (M := M) (.base 46) (.dt t) := by
  rintro ⟨_,eq,_⟩
  contradiction

private theorem no_complement :
    ∀ i : Point, ¬ Rel (lo 10) 41 i ∧ ¬ Rel (lo 10) i 41 := by
  unfold Rel
  decide +kernel

theorem complC_iff (x y : U M) : complC x y ↔ Rel (lo 10) (tag x) (tag y) := by
  constructor
  · intro h
    rcases (member_ic x).mp h.1 with ⟨c,rfl⟩ | ⟨t,rfl⟩
    · rcases (member_ic y).mp h.2.1 with ⟨d,rfl⟩ | ⟨u,rfl⟩
      · exact (complC_base (M := M) _ _).mp h
      · obtain ⟨a,_,ha,_⟩ := M.two u
        have old := (h.2.2 _).mpr (not_base_dt u)
        exact ((h.2.2 _).mp (value_of_base a old) ⟨a,rfl,ha⟩).elim
    · obtain ⟨a,_,ha,_⟩ := M.two t
      have old : typ (.base 46) y :=
        Classical.byContradiction fun no => not_base_dt t ((h.2.2 _).mpr no)
      exact ((h.2.2 _).mp ⟨a,rfl,ha⟩ (value_of_base a old)).elim
  · intro h
    have pair := (complC_base (M := M) _ _).mpr h
    rcases (member_ic x).mp pair.1 with ⟨c,rfl⟩ | ⟨t,rfl⟩
    · rcases (member_ic y).mp pair.2.1 with ⟨d,rfl⟩ | ⟨u,rfl⟩
      · exact pair
      · exact ((no_complement _).2 h).elim
    · exact ((no_complement _).1 h).elim

#print axioms subC_base
#print axioms eqC_base
#print axioms disC_base
#print axioms complC_base
#print axioms subC_upper
#print axioms subC_lower
#print axioms eqC_upper
#print axioms eqC_lower
#print axioms disC_upper
#print axioms disC_lower
#print axioms complC_iff
end L4Factoidal.OWL.RdfBased.Model.Expanded
