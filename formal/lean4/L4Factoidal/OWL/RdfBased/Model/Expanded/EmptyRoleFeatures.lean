/-
OWL 2 RDF-Based Semantics Table 5.13. The modified range relation
still goes from properties to classes. The restriction link has one
pair. All seven failures for the negative individual target have
witnesses among the old points.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.EmptyRoleDomain

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.EmptyRole
variable {M : Family}

structure Features (x : U M) : Prop where
  functional : member 9 x ↔ ∀ a b c, extension x a b → extension x a c → b = c
  inverseFunctional : member 10 x ↔ ∀ a b c, extension x a c → extension x b c → a = b
  symmetric : member 11 x ↔ ∀ a b, extension x a b → extension x b a
  asymmetric : member 12 x ↔ ∀ a b, extension x a b → ¬ extension x b a
  reflexive : member 13 x ↔ ∀ a, extension x a a
  irreflexive : member 14 x ↔ ∀ a, ¬ extension x a a
  transitive : member 15 x ↔ ∀ a b c, extension x a b → extension x b c → extension x a c

private theorem sample (p : Pred) (x y : Point) :
    extension (M := M) (prop p) (.base x) (.base y) ↔ Rel (fixedPart p) x y :=
  on_sample (.inl p) x y

private theorem no_chain (a b c : U M) (h : extension (prop 2) a b)
    (k : extension (prop 2) b c) : False :=
  apart_at (by decide +kernel : apart (ext 0) (ext 1) = true) _
    (rangeTypes a b h).2 (rangeTypes b c k).1

private theorem range_features : Features (M := M) (prop 2) := by
  have a := (sample (M := M) 2 0 25).mpr (by unfold Rel; decide +kernel)
  have b := (sample (M := M) 2 0 29).mpr (by unfold Rel; decide +kernel)
  have c := (sample (M := M) 2 1 29).mpr (by unfold Rel; decide +kernel)
  refine ⟨iff_of_false ?_ (fun h => (by decide : (25 : Point) ≠ 29) (U.base.inj (h _ _ _ a b))),
    iff_of_false ?_ (fun h => (by decide : (0 : Point) ≠ 1) (U.base.inj (h _ _ _ b c))),
    iff_of_false ?_ (fun h => no_chain _ _ _ a (h _ _ a)),
    iff_of_true ?_ (fun _ _ e => no_chain _ _ _ e),
    iff_of_false ?_ (fun h => no_chain _ _ _ a (h _)),
    iff_of_true ?_ (fun _ h => no_chain _ _ _ h h),
    iff_of_true ?_ (fun _ _ _ h k => (no_chain _ _ _ h k).elim)⟩
  all_goals rw [member,tag_prop]; unfold Mem; decide +kernel

private theorem link_features : Features (M := M) (prop 15) := by
  have ne : cls (M := M) 5 ≠ prop 24 := by intro h; cases h
  have no (a b c : U M) (h : extension (prop 15) a b) (k : extension (prop 15) b c) :
      False := ne (((link _ _).mp k).1.symm.trans ((link _ _).mp h).2)
  have one := (link (M := M) (cls 5) (prop 24)).mpr ⟨rfl,rfl⟩
  refine ⟨iff_of_true ?_ (fun _ _ _ h k => ((link _ _).mp h).2.trans ((link _ _).mp k).2.symm),
    iff_of_true ?_ (fun _ _ _ h k => ((link _ _).mp h).1.trans ((link _ _).mp k).1.symm),
    iff_of_false ?_ (fun h => no _ _ _ one (h _ _ one)),
    iff_of_true ?_ (fun _ _ e => no _ _ _ e),iff_of_false ?_ (fun h => no _ _ _ one (h _)),
    iff_of_true ?_ (fun _ h => no _ _ _ h h),
    iff_of_true ?_ (fun _ _ _ h k => (no _ _ _ h k).elim)⟩
  all_goals rw [member,tag_prop]; unfold Mem; decide +kernel

private theorem target_features : Features (M := M) (prop 21) := by
  have a := (sample (M := M) 21 25 25).mpr (by unfold Rel; decide +kernel)
  have b := (sample (M := M) 21 25 0).mpr (by unfold Rel; decide +kernel)
  have c := (sample (M := M) 21 55 0).mpr (by unfold Rel; decide +kernel)
  have d := (sample (M := M) 21 60 55).mpr (by unfold Rel; decide +kernel)
  have absent (x y : Point) (miss : ¬ Rel (fixedPart 21) x y) :=
    fun h => miss ((sample (M := M) 21 x y).mp h)
  refine ⟨iff_of_false ?_ (fun h => (by decide : (25 : Point) ≠ 0) (U.base.inj (h _ _ _ a b))),
    iff_of_false ?_ (fun h => (by decide : (25 : Point) ≠ 55) (U.base.inj (h _ _ _ b c))),
    iff_of_false ?_ (fun h => absent 0 25 (by unfold Rel; decide +kernel) (h _ _ b)),
    iff_of_false ?_ (fun h => h _ _ a a),
    iff_of_false ?_ (fun h => absent 0 0 (by unfold Rel; decide +kernel) (h _)),
    iff_of_false ?_ (fun h => h _ a),
    iff_of_false ?_ (fun h => absent 60 0 (by unfold Rel; decide +kernel) (h _ _ _ d c))⟩
  all_goals rw [member,tag_prop]; unfold Mem; decide +kernel

theorem features (q : Property) : Features (M := M) (property q) := by
  by_cases h : varied (index q)
  · cases q with
    | inl r =>
      change varied r at h
      rcases h with rfl | rfl | rfl
      · exact range_features
      · exact link_features
      · exact target_features
    | inr => exact (by decide : ¬ varied 14) h |>.elim
  · have eq : extension (M := M) (property q) = rel q :=
      funext fun x => funext fun y => propext (outside h x y)
    constructor <;> rw [eq]
    · exact functional_iff q
    · exact inverseFunctional_iff q
    · exact symmetric_iff q
    · exact asymmetric_iff q
    · exact reflexive_iff q
    · exact irreflexive_iff q
    · exact transitive_iff q

#print axioms features
end L4Factoidal.OWL.RdfBased.Model.Expanded.EmptyRole
