/-
OWL 2 RDF-Based Semantics (2012), Table 5.13.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

All modified properties except the individual target have disjoint
sets of sources and targets. Two distinct objects of the cardinality
predicate project to one sample point. We use the actual values to
disprove functionality of that predicate.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumRole
import L4Factoidal.OWL.RdfBased.Model.Expanded.Characteristics

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumRole
variable {M : Family} (n : Numbers M)

structure Features (x : U M) : Prop where
  functional : member 9 x ↔ ∀ a b c, extension n x a b → extension n x a c → b = c
  inverseFunctional : member 10 x ↔ ∀ a b c, extension n x a c → extension n x b c → a = b
  symmetric : member 11 x ↔ ∀ a b, extension n x a b → extension n x b a
  asymmetric : member 12 x ↔ ∀ a b, extension n x a b → ¬ extension n x b a
  reflexive : member 13 x ↔ ∀ a, extension n x a a
  irreflexive : member 14 x ↔ ∀ a, ¬ extension n x a a
  transitive : member 15 x ↔ ∀ a b c, extension n x a b → extension n x b c → extension n x a c

private theorem sample (p : Pred) (x y : Point) (h : ∀ u, Rel (fixedPart u p) x y) :
    extension n (prop p) (left n x y) (left n y x) :=
  (on_sample n (.inl p) x y).mpr (h n.layout)

/-- The separating class is respectively the class of classes,
the class of properties or the class of literal values. -/
private def separator (p : Pred) : Kind :=
  if p = 1 ∨ p = 2 then 0 else if p = 15 then 1 else 2

private theorem separated {p : Pred} (hp : varied p ∧ p ≠ 21)
    {a b : U M} (hit : extension n (prop p) a b)
    (f : member 9 (prop p : U M) ↔
      ∀ x y z, extension n (prop p) x y → extension n (prop p) x z → y = z)
    (inv : member 10 (prop p : U M) ↔
      ∀ x y z, extension n (prop p) x z → extension n (prop p) y z → x = y) :
    Features n (prop p) := by
  have cert : ∀ u : Layout, ∀ q : Pred, varied q ∧ q ≠ 21 →
      (q ≠ 33 → below (high u q) (cols (cc (separator q)).val) = true) ∧
      (q ≠ 33 → apart (high u q) (rows (cc (separator q)).val) = true) ∧
      ¬ Mem (ext 11) (pp q) ∧ Mem (ext 12) (pp q) ∧ ¬ Mem (ext 13) (pp q) ∧
      Mem (ext 14) (pp q) ∧ Mem (ext 15) (pp q) := by
    intro u
    cases u <;> unfold Mem <;> decide +kernel
  obtain ⟨targets,sources,symm,asymm,refl,irrefl,trans⟩ := cert n.layout p hp
  have no (x y z : U M) (h : extension n (prop p) x y) (k : extension n (prop p) y z) :
      False := by
    -- The qualified link joins two classes. Distinguish these
    -- resources directly, since both have the same class memberships.
    by_cases eq : p = 33
    · subst p
      have distinct : ∀ u, qualPoint u ≠ cc (qualSource u) := by decide
      exact distinct n.layout
        (congrArg tag (((qualifier n x y).mp h).2.symm.trans ((qualifier n y z).mp k).1))
    have live := (cols_iff (separator p) _ _).mp
      (below_at (targets eq) _ (upper n (q := .inl p) h))
    exact apart_at (sources eq) _ (upper n (q := .inl p) k)
      ((rows_iff (separator p) _ _).mpr live)
  exact ⟨f,inv,
    iff_of_false symm (fun h => no _ _ _ hit (h _ _ hit)),
    iff_of_true asymm (fun _ _ e => no _ _ _ e),
    iff_of_false refl (fun h => no _ _ _ hit (h _)),
    iff_of_true irrefl (fun _ h => no _ _ _ h h),
    iff_of_true trans (fun _ _ _ h k => (no _ _ _ h k).elim)⟩

private theorem domain_features : Features n (prop 1) := by
  have a := sample n 1 1 26 (by unfold Rel; decide +kernel)
  have b := sample n 1 1 29 (by unfold Rel; decide +kernel)
  have c := sample n 1 2 29 (by unfold Rel; decide +kernel)
  refine separated n (p := 1) (by decide) a
    (iff_of_false ?_ (fun h => (by decide : (26 : Point) ≠ 29) (U.base.inj (h _ _ _ a b))))
    (iff_of_false ?_ (fun h => (by decide : (1 : Point) ≠ 2) (U.base.inj (h _ _ _ b c))))
  all_goals rw [member,tag_prop]; unfold Mem; decide +kernel

private theorem range_features : Features n (prop 2) := by
  have a := sample n 2 0 25 (by unfold Rel; decide +kernel)
  have b := sample n 2 0 29 (by unfold Rel; decide +kernel)
  have c := sample n 2 1 29 (by unfold Rel; decide +kernel)
  refine separated n (p := 2) (by decide) a
    (iff_of_false ?_ (fun h => (by decide : (25 : Point) ≠ 29) (U.base.inj (h _ _ _ a b))))
    (iff_of_false ?_ (fun h => (by decide : (0 : Point) ≠ 1) (U.base.inj (h _ _ _ b c))))
  all_goals rw [member,tag_prop]; unfold Mem; decide +kernel

private theorem link_features : Features n (prop 15) := by
  have one := (link n (cls (restrictionClass n.layout)) (prop (role n.layout))).mpr ⟨rfl,rfl⟩
  refine separated n (p := 15) (by decide) one
    (iff_of_true ?_ (fun _ _ _ h k => ((link n _ _).mp h).2.trans ((link n _ _).mp k).2.symm))
    (iff_of_true ?_ (fun _ _ _ h k => ((link n _ _).mp h).1.trans ((link n _ _).mp k).1.symm))
  all_goals rw [member,tag_prop]; unfold Mem; decide +kernel

/-- Invariant.
Says: the qualifier row realises all seven recorded property characteristics.
Does not say: those characteristics are required of owl:onClass in every model. -/
private theorem qualifier_features : Features n (prop 33) := by
  have one := (qualifier n (cls (qualSource n.layout)) (qualTarget n.layout)).mpr ⟨rfl,rfl⟩
  refine separated n (p := 33) (by decide) one
    (iff_of_true ?_ (fun _ _ _ h k => ((qualifier n _ _).mp h).2.trans ((qualifier n _ _).mp k).2.symm))
    (iff_of_true ?_ (fun _ _ _ h k => ((qualifier n _ _).mp h).1.trans ((qualifier n _ _).mp k).1.symm))
  all_goals rw [member,tag_prop]; unfold Mem; decide +kernel

private theorem bound_features : Features n (prop 17) := by
  refine separated n (p := 17) (by decide) (primary n)
    (iff_of_false ?_ ?_)
    (iff_of_true ?_ (fun _ _ _ h k => number_inverse n h k))
  · rw [member,tag_prop]; unfold Mem; decide +kernel
  · intro f
    have edge (a : M.A) (ha : allowed n a) :
        extension n (prop 17) (cls (owner n a)) (.value a) :=
      (selected n _ _).mpr ⟨a,rfl,rfl,ha⟩
    have two := edge _ (allowed_two n)
    by_cases mode : n.layout = .unit
    · obtain ⟨a,space,ne₁,ne₂⟩ := n.extra
      have more := edge a (by simp [allowed,mode,space])
      rw [owner,if_pos ⟨mode,ne₁⟩] at more
      rw [owner,if_pos ⟨mode,n.ne.symm⟩] at two
      exact ne₂ (U.value.inj (f _ _ _ more two))
    · rw [owner,if_neg (fun h => mode h.1)] at two
      exact n.ne (U.value.inj (f _ _ _ (primary n) two))
  · rw [member,tag_prop]; unfold Mem; decide +kernel

private theorem value_features : Features n (prop 22) := by
  have a := sample n 22 25 46 (by unfold Rel; decide +kernel)
  have notSource : ¬ sampled n.layout 25 :=
    (by decide : ∀ u, ¬ sampled u 25) n.layout
  rw [show left n 46 25 = .base 46 by simp [left,notSource]] at a
  have b := sample n 22 25 47 (by unfold Rel; decide +kernel)
  have c := sample n 22 58 47 (by unfold Rel; decide +kernel)
  refine separated n (p := 22) (by decide) a
    (iff_of_false ?_ (fun h => (by decide : (46 : Point) ≠ 47) (U.base.inj (h _ _ _ a b))))
    (iff_of_false ?_ (fun h => (by decide : (25 : Point) ≠ 58) (U.base.inj (h _ _ _ b c))))
  all_goals rw [member,tag_prop]; unfold Mem; decide +kernel

private theorem target_features : Features n (prop 21) := by
  have a := sample n 21 25 25 (by unfold Rel; decide +kernel)
  have b := sample n 21 25 0 (by unfold Rel; decide +kernel)
  have c := sample n 21 55 0 (by unfold Rel; decide +kernel)
  have d := sample n 21 60 55 (by unfold Rel; decide +kernel)
  have absent (x y : Point) (miss : ∀ u, ¬ Rel (fixedPart u 21) x y) :=
    fun h => miss n.layout ((on_sample n (.inl 21) x y).mp h)
  refine ⟨iff_of_false ?_ (fun h => (by decide : (25 : Point) ≠ 0) (U.base.inj (h _ _ _ a b))),
    iff_of_false ?_ (fun h => (by decide : (25 : Point) ≠ 55) (U.base.inj (h _ _ _ b c))),
    iff_of_false ?_ (fun h => absent 0 25 (by unfold Rel; decide +kernel) (h _ _ b)),
    iff_of_false ?_ (fun h => h _ _ a a),
    iff_of_false ?_ (fun h => absent 0 0 (by unfold Rel; decide +kernel) (h _)),
    iff_of_false ?_ (fun h => h _ a),
    iff_of_false ?_ (fun h => absent 60 0 (by unfold Rel; decide +kernel) (h _ _ _ d c))⟩
  all_goals rw [member,tag_prop]; unfold Mem; decide +kernel

theorem features (q : Property) : Features n (property q) := by
  by_cases h : varied (index q)
  · cases q with
    | inl r =>
      change varied r at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact domain_features n
      · exact range_features n
      · exact link_features n
      · exact bound_features n
      · exact target_features n
      · exact value_features n
      · exact qualifier_features n
    | inr => exact (by decide : ¬ varied 14) h |>.elim
  · have eq : extension n (property q) = rel q :=
      funext fun x => funext fun y => propext (outside n h x y)
    constructor <;> rw [eq]
    · exact functional_iff q
    · exact inverseFunctional_iff q
    · exact symmetric_iff q
    · exact asymmetric_iff q
    · exact reflexive_iff q
    · exact irreflexive_iff q
    · exact transitive_iff q

#print axioms features
end L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumRole
