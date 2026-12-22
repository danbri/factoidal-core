/-
OWL 2 RDF-Based Semantics, Tables 5.4 and 5.8.
A facet has the same sample as topDataProperty. To test inclusion
into a facet it is necessary to test the omitted source as well.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.Bounds
import L4Factoidal.OWL.RdfBased.Model.Expanded.ComparisonMasks

namespace L4Factoidal.OWL.RdfBased.Model.Expanded
open L4Factoidal.RDF
variable {M : Family}

theorem prop_pair {p : Pred} (hp : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 9)
    {x y : U M} (h : edge p x y) : (∃ r, x = property r) ∧ ∃ s, y = property s := by
  have test : below (upperBound p) (rows (cc 1).val) = true ∧
      below (upperBound p) (cols (cc 1).val) = true := by
    clear h; revert p; decide +kernel
  have e := edge_upper h
  exact ⟨(member_ip _).mp ((rows_iff 1 _ _).mp (below_at test.1 _ e)),
    (member_ip _).mp ((cols_iff 1 _ _).mp (below_at test.2 _ e))⟩

theorem subP_refl {x : U M} (h : member 1 x) : subP x x := by
  obtain ⟨q,rfl⟩ := (member_ip _).mp h
  have check : ∀ p : Pred, Rel (lo 3) (pp p) (pp p) := by unfold Rel; decide +kernel
  exact ⟨by rw [tag_property]; exact check _,fun _ _ => .inr rfl⟩

private theorem to_old {p : Property} {q : Pred}
    (hit : Rel (lo 3) (pp (index p)) (pp q)) {x y : U M} (h : rel p x y) : edge q x y := by
  by_cases eq : index p = q
  · subst q
    cases p with
    | inl r => exact h
    | inr f =>
      exact (ordinary (p := 14) (by decide) _ _).mpr
        ((data_iff _ _).mpr (show facetEdge f x y from h).2)
  by_cases five : index p = 5
  · have ep : p = .inl 5 := by
      cases p <;> simp [index] at five ⊢
      exact five
    subst p
    obtain ⟨a,rfl⟩ := (eqP_edge _ _).mp h
    rcases (sub_five q).mp hit with rfl | rfl | rfl | rfl
    · exact h
    · exact (subP_edge _ _).mpr (subP_refl a)
    · exact (same _ _).mpr rfl
    · exact (ordinary (by decide) _ _).mpr (top_iff _ _)
  by_cases six : index p = 6
  · have ep : p = .inl 6 := by
      cases p <;> simp [index] at six ⊢
      exact six
    subst p
    rcases (sub_six q).mp hit with rfl | rfl | rfl
    · exact h
    · obtain ⟨a,b,e⟩ := (eqC_edge _ _).mp h
      exact (subC_edge _ _).mpr ⟨a,b,fun z => (e z).mp⟩
    · exact (ordinary (by decide) _ _).mpr (top_iff _ _)
  exact edge_lower (sub_bound eq ⟨five,six⟩ hit _ _ (rel_upper h))

private theorem into_facet {p : Property} {f : WfIri}
    (hit : Rel (lo 3) (pp (index p)) (pp 14))
    (extra : index p = 14 → property (M := M) p = .facet f)
    {x y : U M} (h : rel p x y) : facetEdge f x y := by
  refine ⟨?_,(data_iff _ _).mp ((ordinary (by decide) _ _).mp (to_old hit h))⟩
  rintro rfl
  have e := rel_upper h
  rcases (sub_data _).mp hit with a | a | a
  · rw [a] at e; exact no_source_14 _ e
  · rw [a] at e; exact empty_upper _ _ e
  · have ep : p = .inr f := property_injective (M := M) (extra a)
    subst p
    exact (show facetEdge f (.facet f) y from h).1 rfl

private theorem distinguish {p : Property} {f : WfIri} (e : pp (index p) = 14)
    (inc : ∀ x y : U M, rel p x y → rel (.inr f) x y) : p = .inr f := by
  have lit : member (M := M) 2 (.base 46) := by change Mem (ext 2) 46; unfold Mem; decide +kernel
  have denied : ¬ rel (M := M) (.inr f) (.facet f) (.base 46) :=
    fun h => (show facetEdge f _ _ from h).1 rfl
  cases p with
  | inl r =>
    have er : r = 14 := Fin.ext (congrArg (fun i : Point => i.val) e)
    subst r
    exact (denied (inc _ _ ((ordinary (p := 14) (by decide) _ _).mpr
      ((data_iff _ _).mpr lit)))).elim
  | inr g =>
    by_cases h : g = f
    · rw [h]
    · exact (denied (inc _ _ (show facetEdge g _ _ from
        ⟨fun a => h (U.facet.inj a.symm),lit⟩))).elim

theorem sub_prop (p q : Property) :
    edge (M := M) 3 (property p) (property q) ↔ ∀ x y : U M, rel p x y → rel q x y := by
  rw [subP_edge,subP,tag_property,tag_property]
  constructor
  · rintro ⟨hit,extra⟩ x y h
    cases q with
    | inl r => exact to_old (q := r) hit h
    | inr f =>
      refine into_facet hit (fun e => ?_) h
      exact (extra (congrArg pp e) rfl).resolve_left (by nofun)
  · intro inc
    constructor
    · change bit (lower 3) _ _ = true
      rw [(subp _ _).1,below_rel (fits _)]
      exact fun x y => by simpa only [rel_sample] using inc (.base x) (.base y)
    · intro a b
      cases q with
      | inl r =>
        have er : r = 14 := Fin.ext (congrArg (fun i : Point => i.val) b)
        exact .inl (congrArg prop er)
      | inr f => exact .inr (congrArg property (distinguish a inc))

theorem subP_trans {x y z : U M} (h : subP x y) (k : subP y z) : subP x z := by
  rw [← subP_edge] at h k ⊢
  obtain ⟨⟨p,rfl⟩,⟨q,rfl⟩⟩ := prop_pair (.inl rfl) h
  obtain ⟨r,rfl⟩ := (prop_pair (.inl rfl) k).2
  exact (sub_prop p r).mpr fun x y e => (sub_prop q r).mp k x y ((sub_prop p q).mp h x y e)

/-- Distinct facet names also denote extensionally distinct properties. -/
theorem eq_prop (p q : Property) :
    edge (M := M) 5 (property p) (property q) ↔ ∀ x y : U M, rel p x y ↔ rel q x y := by
  rw [eqP_edge]
  constructor
  · rintro ⟨_,h⟩
    rw [property_injective h]
    exact fun _ _ => Iff.rfl
  · intro h
    have a := (sub_prop p q).mpr (fun x y => (h x y).mp)
    have b := (sub_prop q p).mpr (fun x y => (h x y).mpr)
    rw [subP_edge,subP,tag_property,tag_property] at a b
    refine ⟨(member_ip _).mpr ⟨p,rfl⟩,?_⟩
    have e := sub_antisymm a.1 b.1
    cases p with
    | inl p =>
      cases q with
      | inl q => exact congrArg prop e
      | inr f => exact (a.2 (congrArg pp e) rfl).resolve_left (by nofun)
    | inr f =>
      exact ((b.2 (congrArg pp e.symm) rfl).resolve_left (by nofun)).symm

#print axioms eq_prop
#print axioms sub_prop
#print axioms subP_trans
end L4Factoidal.OWL.RdfBased.Model.Expanded
