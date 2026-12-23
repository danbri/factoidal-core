/-
The old 69 points are an induced sample for every property. On the
entire domain the projection provides two implications, with the
exceptions in Masks accounting for shared colours.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.Edges
import L4Factoidal.OWL.RdfBased.Model.Expanded.Masks
import L4Factoidal.OWL.RdfBased.Model.Expanded.Classes

namespace L4Factoidal.OWL.RdfBased.Model.Expanded
variable {M : Family}

theorem pin {x y : U M} (h : tag x = tag y) (nd : dup (tag x) = false) : x = y := by
  have unique (z : U M) (hz : dup (tag z) = false) : z = .base (tag z) := by
    cases z <;> first | rfl | exfalso; simp only [tag] at hz; revert hz; decide
  exact (unique x nd).trans ((congrArg U.base h).trans (unique y (h ▸ nd)).symm)

private theorem eqP_iff (i j : Point) : Rel (lo 5) i j ↔ Mem (ext 1) i ∧ i = j := by
  unfold Rel Mem
  revert i j
  decide +kernel

private theorem cases_p (p : Pred) : p = 0 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 8 ∨
    p = 11 ∨ p = 12 ∨ Regular p := by revert p; decide

theorem sample (p : Pred) (i j : Point) :
    edge (M := M) p (.base i) (.base j) ↔ Rel (lo p) i j := by
  rcases cases_p p with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  · exact type_edge _ _
  · rw [subP_edge]
    exact and_iff_left (fun _ e => .inl (congrArg U.base e))
  · rw [subC_edge,subC_base]
  · rw [eqP_edge,eqP_iff,eqP,U.base.injEq]; rfl
  · rw [eqC_edge,eqC_base]
  · rw [disC_edge,disC_base]
  · rw [same,U.base.injEq]; exact (Model.diag_iff _ _).symm
  · rw [different,Ne,U.base.injEq]; exact (Model.diff_iff _ _).symm
  · rw [regular h]; exact or_iff_left id

theorem rel_sample (q : Property) (i j : Point) :
    rel (M := M) q (.base i) (.base j) ↔ Rel (lo (index q)) i j := by
  cases q with
  | inl p => exact sample p i j
  | inr f =>
    exact (and_iff_right (by nofun : U.base (M := M) i ≠ .facet f)).trans
      (data_iff i j).symm

theorem edge_lower {p : Pred} {x y : U M}
    (h : Rel (lowerBound p) (tag x) (tag y)) : edge p x y := by
  obtain ⟨r,ok⟩ := (cut _ _ _).mp h
  rcases cases_p p with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | reg
  · rw [type_edge]
    cases y with
    | dt t =>
      have small : ∀ i : Point, Rel (lo 0) i 41 → i = 46 ∨ i = 47 ∨ i = 48 := by
        unfold Rel; decide +kernel
      exact (ok (.inr (.inl ⟨rfl,small _ r,rfl⟩))).elim
    | _ => exact r
  · rw [subP_edge]
    exact ⟨r,fun a b => (ok (.inr (.inr (.inl ⟨.inl rfl,a,b⟩)))).elim⟩
  · rw [subC_edge]
    exact subC_lower r (fun e => ok (.inr (.inr (.inr (.inl ⟨.inl rfl,e⟩)))))
  · obtain ⟨a,b⟩ := (eqP_iff _ _).mp r
    rw [eqP_edge]
    refine ⟨a,pin b ?_⟩
    have check : ∀ i : Point, Mem (ext 1) i → i ≠ 14 → dup i = false := by
      unfold Mem; decide +kernel
    exact check _ a (fun e => ok (.inr (.inr (.inl ⟨.inr rfl,e,b.symm.trans e⟩))))
  · rw [eqC_edge]
    refine eqC_lower r ⟨fun e => ok (.inr (.inr (.inr (.inl ⟨.inr rfl,e⟩)))),?_⟩
    rintro ⟨a | a,b⟩
    · exact ok (.inr (.inr (.inr (.inl ⟨.inr rfl,.inl b,a⟩))))
    · exact ok (.inr (.inr (.inr (.inr ⟨rfl,b,a⟩))))
  · exact (disC_edge _ _).mpr (disC_lower r)
  · have e := (Model.diag_iff _ _).mp r
    exact (same _ _).mpr (pin e (Bool.eq_false_iff.mpr (fun d => ok (.inl ⟨rfl,e,d⟩))))
  · exact (different _ _).mpr (fun e => (Model.diff_iff _ _).mp r (congrArg tag e))
  · exact (regular reg _ _).mpr (.inl r)


private theorem extra {p : Pred} {y a : U M} {q : Property} {b : U M} {v : Bool} {e : Prop}
    (h : links p y a q b v e) : Rel (hi p) 66 (tag y) := by
  rcases h with ⟨rfl,_⟩ | ⟨rfl,rfl⟩ | ⟨rfl,_⟩ | ⟨rfl,_,rfl,_,lit,_⟩
  · exact (by unfold Rel; decide +kernel : ∀ i : Point, Rel (hi 20) 66 i) (tag y)
  · rw [tag_property]
    exact (by unfold Rel; decide +kernel : ∀ k : Pred, Rel (hi 23) 66 (pp k)) (index q)
  · exact (by unfold Rel; decide +kernel : ∀ i : Point, Rel (hi 21) 66 i) (tag y)
  · exact (by unfold Mem Rel; decide +kernel :
      ∀ i : Point, Mem (ext 2) i → Rel (hi 22) 66 i) (tag y) lit

private theorem weaken {p : Pred} {x y : Point} (h : Rel (lo p) x y) :
    Rel (upperBound p) x y := large _ _ _ (below_at (includes p) _ h)

theorem edge_upper {p : Pred} {x y : U M} (h : edge p x y) :
    Rel (upperBound p) (tag x) (tag y) := by
  rcases cases_p p with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | reg
  · exact weaken (project_type ((type_edge _ _).mp h))
  · exact weaken ((subP_edge _ _).mp h).1
  · exact weaken (subC_upper ((subC_edge _ _).mp h))
  · obtain ⟨a,rfl⟩ := (eqP_edge _ _).mp h
    exact weaken ((eqP_iff _ _).mpr ⟨a,rfl⟩)
  · exact weaken (eqC_upper ((eqC_edge _ _).mp h))
  · rcases disC_upper ((disC_edge _ _).mp h) with r | r
    · exact weaken r
    · exact (extra_dis _ _).mpr (.inr r)
  · exact weaken ((Model.diag_iff _ _).mpr (congrArg tag ((same _ _).mp h)))
  · have ne := (different _ _).mp h
    by_cases e : tag x = tag y
    · exact (extra_diff _ _).mpr (.inr ⟨e,by cases d : dup (tag x) with
        | false => exact (ne (pin e d)).elim
        | true => rfl⟩)
    · exact weaken ((Model.diff_iff _ _).mpr e)
  · rcases (regular reg _ _).mp h with r | r
    · exact weaken r
    · cases x <;> first | contradiction | exact large _ _ _ (extra r)

theorem rel_upper {q : Property} {x y : U M} (h : rel q x y) :
    Rel (upperBound (index q)) (tag x) (tag y) := by
  cases q with
  | inl p => exact edge_upper (p := p) h
  | inr f => exact weaken (p := 14) ((data_iff _ _).mpr (show facetEdge f x y from h).2)

#print axioms pin
#print axioms rel_sample
#print axioms edge_lower
#print axioms rel_upper
end L4Factoidal.OWL.RdfBased.Model.Expanded
