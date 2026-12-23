/-
OWL 2 RDF-Based Semantics (2012), §5.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Table 5.13. The shared target of the two restriction links disproves
inverse functionality. Two positive integers with the same tag suffice
to disprove functionality of each cardinality predicate.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpposedComparisons
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpposedLinks

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.Opposed
variable {M : Family} (n : Numbers M)

structure Features (x : U M) : Prop where
  functional : member 9 x ↔ ∀ a b c, extension n x a b → extension n x a c → b = c
  inverseFunctional : contains 10 x ↔ ∀ a b c, extension n x a c → extension n x b c → a = b
  symmetric : member 11 x ↔ ∀ a b, extension n x a b → extension n x b a
  asymmetric : member 12 x ↔ ∀ a b, extension n x a b → ¬ extension n x b a
  reflexive : member 13 x ↔ ∀ a, extension n x a a
  irreflexive : member 14 x ↔ ∀ a, ¬ extension n x a a
  transitive : member 15 x ↔ ∀ a b c, extension n x a b → extension n x b c → extension n x a c

private theorem sample (p : Pred) (x y : Point) (h : Rel (fixedPart p) x y) :
    extension n (prop p) (left n x y) (left n y x) :=
  (on_sample n (.inl p) x y).mpr h

/-- The separating class is respectively the class of classes,
the class of properties or the class of literal values. -/
private def separator (p : Pred) : Kind :=
  if p = 1 ∨ p = 2 then 0 else if p = 15 then 1 else 2

private theorem separated {p : Pred} (hp : p = 1 ∨ p = 2 ∨ p = 15 ∨ p = 17 ∨ p = 22 ∨ p = 33 ∨ p = 34)
    {a b : U M} (hit : extension n (prop p) a b)
    (f : member 9 (prop p : U M) ↔
      ∀ x y z, extension n (prop p) x y → extension n (prop p) x z → y = z)
    (inv : contains 10 (prop p : U M) ↔
      ∀ x y z, extension n (prop p) x z → extension n (prop p) y z → x = y) :
    Features n (prop p) := by
  have cert : ∀ q : Pred, (q = 1 ∨ q = 2 ∨ q = 15 ∨ q = 17 ∨ q = 22 ∨ q = 33 ∨ q = 34) →
      (q ≠ 33 → below (high q) (cols (cc (separator q)).val) = true) ∧
      (q ≠ 33 → apart (high q) (rows (cc (separator q)).val) = true) ∧
      ¬ Mem (ext 11) (pp q) ∧ Mem (ext 12) (pp q) ∧ ¬ Mem (ext 13) (pp q) ∧
      Mem (ext 14) (pp q) ∧ Mem (ext 15) (pp q) := by
    unfold Mem
    decide +kernel
  obtain ⟨targets,sources,symm,asymm,refl,irrefl,trans⟩ := cert p hp
  have no (x y z : U M) (h : extension n (prop p) x y) (k : extension n (prop p) y z) :
      False := by
    by_cases eq : p = 33
    · subst p
      have outside : ∀ i j, Rel someMask i j → ∀ k, ¬ Rel someMask j k := by
        unfold Rel
        decide +kernel
      exact outside _ _ h _ k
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
  all_goals simp only [contains,member,tag_prop,Mem]; decide +kernel

private theorem range_features : Features n (prop 2) := by
  have a := sample n 2 0 25 (by unfold Rel; decide +kernel)
  have b := sample n 2 0 29 (by unfold Rel; decide +kernel)
  have c := sample n 2 1 29 (by unfold Rel; decide +kernel)
  refine separated n (p := 2) (by decide) a
    (iff_of_false ?_ (fun h => (by decide : (25 : Point) ≠ 29) (U.base.inj (h _ _ _ a b))))
    (iff_of_false ?_ (fun h => (by decide : (0 : Point) ≠ 1) (U.base.inj (h _ _ _ b c))))
  all_goals simp only [contains,member,tag_prop,Mem]; decide +kernel

private theorem link_features : Features n (prop 15) := by
  have one := (link n (cls 4) (prop 24)).mpr ⟨.inl rfl,rfl⟩
  have two := (link n (cls 5) (prop 24)).mpr ⟨.inr rfl,rfl⟩
  refine separated n (p := 15) (by decide) one
    (iff_of_true ?_ (fun _ _ _ h k => ((link n _ _).mp h).2.trans ((link n _ _).mp k).2.symm))
    (iff_of_false ?_ (fun f => (by decide : cc 4 ≠ cc 5) (U.base.inj (f _ _ _ one two))))
  all_goals simp only [contains,member,tag_prop,Mem]; decide +kernel

private theorem some_features : Features n (prop 33) := by
  have one := (someLink n (cls 5) (cls 4)).mpr (.inl ⟨rfl,rfl⟩)
  refine separated n (p := 33) (by decide) one (iff_of_true ?_ ?_) (iff_of_true ?_ ?_)
  · simp only [member,tag_prop,Mem]; decide +kernel
  · intro x y z h k
    rcases (someLink n x y).mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases (someLink n _ z).mp k with ⟨e,rfl⟩|⟨e,rfl⟩ <;>
      first | rfl | exact ((by decide : cc 5 ≠ cc 1) (U.base.inj e)).elim |
        exact ((by decide : cc 1 ≠ cc 5) (U.base.inj e)).elim
  · simp only [contains,member,tag_prop,Mem]; decide +kernel
  · intro x y z h k
    rcases (someLink n x z).mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases (someLink n y _).mp k with ⟨rfl,e⟩|⟨rfl,e⟩ <;>
      first | rfl | exact ((by decide : cc 4 ≠ cc 6) (U.base.inj e)).elim |
        exact ((by decide : cc 6 ≠ cc 4) (U.base.inj e)).elim

private theorem bound_features (b : Bool) : Features n (prop (if b then 17 else 34)) := by
  let p : Pred := if b then 17 else 34
  have selected (x y : U M) : extension n (prop p) x y ↔ boundEdge n b x y := by
    unfold p
    cases b <;> rfl
  obtain ⟨a,c,ha,hc,za,zc,ne⟩ := n.pos
  have first := (selected (cls (source b)) (.value a)).mpr ⟨rfl,a,rfl,ha,fun _ => za⟩
  have second := (selected (cls (source b)) (.value c)).mpr ⟨rfl,c,rfl,hc,fun _ => zc⟩
  refine separated n (p := p) ?_ first
    (iff_of_false ?_ (fun f => ne (U.value.inj (f _ _ _ first second))))
    (iff_of_true ?_ (fun _ _ _ h k => ((selected _ _).mp h).1.trans ((selected _ _).mp k).1.symm))
  · unfold p; cases b <;> decide
  all_goals simp only [contains,member,tag_prop,Mem,p]; cases b <;> decide +kernel

private theorem value_features : Features n (prop 22) := by
  have a := sample n 22 25 46 (by unfold Rel; decide +kernel)
  have b := sample n 22 25 47 (by unfold Rel; decide +kernel)
  have c := sample n 22 58 47 (by unfold Rel; decide +kernel)
  refine separated n (p := 22) (by decide) a
    (iff_of_false ?_ (fun h => (by decide : (46 : Point) ≠ 47) (U.base.inj (h _ _ _ a b))))
    (iff_of_false ?_ (fun h => (by decide : (25 : Point) ≠ 58) (U.base.inj (h _ _ _ b c))))
  all_goals simp only [contains,member,tag_prop,Mem]; decide +kernel

private theorem target_features : Features n (prop 21) := by
  have a := sample n 21 25 25 (by unfold Rel; decide +kernel)
  have b := sample n 21 25 0 (by unfold Rel; decide +kernel)
  have c := sample n 21 55 0 (by unfold Rel; decide +kernel)
  have d := sample n 21 60 55 (by unfold Rel; decide +kernel)
  have absent (x y : Point) (miss : ¬ Rel (fixedPart 21) x y) :=
    fun h => miss ((on_sample n (.inl 21) x y).mp h)
  refine ⟨iff_of_false ?_ (fun h => (by decide : (25 : Point) ≠ 0) (U.base.inj (h _ _ _ a b))),
    iff_of_false ?_ (fun h => (by decide : (25 : Point) ≠ 55) (U.base.inj (h _ _ _ b c))),
    iff_of_false ?_ (fun h => absent 0 25 (by unfold Rel; decide +kernel) (h _ _ b)),
    iff_of_false ?_ (fun h => h _ _ a a),
    iff_of_false ?_ (fun h => absent 0 0 (by unfold Rel; decide +kernel) (h _)),
    iff_of_false ?_ (fun h => h _ a),
    iff_of_false ?_ (fun h => absent 60 0 (by unfold Rel; decide +kernel) (h _ _ _ d c))⟩
  all_goals simp only [contains,member,tag_prop,Mem]; decide +kernel

private theorem miss (p : Pred) (x y : Point) (h : ¬ Rel (fixedPart p) x y) :
    ¬ extension n (prop p) (left n x y) (left n y x) :=
  fun e => h ((on_sample n (.inl p) x y).mp e)

private theorem typing_features : Features n (prop 0) := by
  have a := sample n 0 0 26 (by unfold Rel; decide +kernel)
  have b := sample n 0 0 29 (by unfold Rel; decide +kernel)
  have c := sample n 0 1 26 (by unfold Rel; decide +kernel)
  have d := sample n 0 25 25 (by unfold Rel; decide +kernel)
  have e := sample n 0 26 25 (by unfold Rel; decide +kernel)
  refine ⟨iff_of_false ?_ (fun h => (by decide : (26 : Point) ≠ 29) (U.base.inj (h _ _ _ a b))),
    iff_of_false ?_ (fun h => (by decide : (0 : Point) ≠ 1) (U.base.inj (h _ _ _ a c))),
    iff_of_false ?_ (fun h => miss n 0 26 0 (by unfold Rel; decide +kernel) (h _ _ a)),
    iff_of_false ?_ (fun h => h _ _ d d),
    iff_of_false ?_ (fun h => miss n 0 0 0 (by unfold Rel; decide +kernel) (h _)),
    iff_of_false ?_ (fun h => h _ d),
    iff_of_false ?_ (fun h => miss n 0 0 25 (by unfold Rel; decide +kernel) (h _ _ _ a e))⟩
  all_goals simp only [contains,member,tag_prop,Mem]; decide +kernel

private theorem disjoint_features : Features n (prop 7) := by
  have a := sample n 7 0 3 (by unfold Rel; decide +kernel)
  have b := sample n 7 0 5 (by unfold Rel; decide +kernel)
  have c := sample n 7 1 3 (by unfold Rel; decide +kernel)
  have d := sample n 7 24 24 (by unfold Rel; decide +kernel)
  have e := sample n 7 3 0 (by unfold Rel; decide +kernel)
  refine ⟨iff_of_false ?_ (fun h => (by decide : (3 : Point) ≠ 5) (U.base.inj (h _ _ _ a b))),
    iff_of_false ?_ (fun h => (by decide : (0 : Point) ≠ 1) (U.base.inj (h _ _ _ a c))),
    iff_of_true ?_ (fun x y h => (symmetric (tag x) (tag y)).mp h),
    iff_of_false ?_ (fun h => h _ _ d d),
    iff_of_false ?_ (fun h => miss n 7 0 0 (by unfold Rel; decide +kernel) (h _)),
    iff_of_false ?_ (fun h => h _ d),
    iff_of_false ?_ (fun h => miss n 7 0 0 (by unfold Rel; decide +kernel) (h _ _ _ a e))⟩
  all_goals simp only [contains,member,tag_prop,Mem]; decide +kernel

private theorem all_features : Features n (prop 32) := by
  have a := sample n 32 25 25 (by unfold Rel; decide +kernel)
  have b := sample n 32 25 26 (by unfold Rel; decide +kernel)
  have c := sample n 32 26 27 (by unfold Rel; decide +kernel)
  have unique (x y z : U M) (h : extension n (prop 32) x z) (k : extension n (prop 32) y z) :
      x = y := by
    have cert : ∀ i j, Rel allMask i j → dup i = false ∧ ∀ a, Rel allMask a j → i = a := by
      unfold Rel
      decide +kernel
    obtain ⟨one,eq⟩ := cert _ _ h
    exact pin (eq _ k) one
  refine ⟨iff_of_false ?_ (fun h => (by decide : (25 : Point) ≠ 26) (U.base.inj (h _ _ _ a b))),
    iff_of_true ?_ unique,
    iff_of_false ?_ (fun h => miss n 32 26 25 (by unfold Rel; decide +kernel) (h _ _ b)),
    iff_of_false ?_ (fun h => h _ _ a a),
    iff_of_false ?_ (fun h => miss n 32 0 0 (by unfold Rel; decide +kernel) (h _)),
    iff_of_false ?_ (fun h => h _ a),
    iff_of_false ?_ (fun h => miss n 32 25 27 (by unfold Rel; decide +kernel) (h _ _ _ b c))⟩
  all_goals simp only [contains,member,tag_prop,Mem]; decide +kernel

/-- Table 5.13.
Says: all seven characteristic classes agree with their defining
conditions across the expanded domain.
Does not say: all classes and properties are disjoint in every model. -/
theorem features (q : Property) : Features n (property q) := by
  by_cases h : varied (index q)
  · cases q with
    | inl r =>
      change varied r at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact typing_features n
      · exact domain_features n
      · exact range_features n
      · exact disjoint_features n
      · exact link_features n
      · exact bound_features n true
      · exact target_features n
      · exact value_features n
      · exact all_features n
      · exact some_features n
      · exact bound_features n false
    | inr => exact (by decide : ¬ varied 14) h |>.elim
  · have eq : extension n (property q) = rel q :=
      funext fun x => funext fun y => propext (outside n h x y)
    constructor <;> rw [eq]
    · exact functional_iff q
    · have ne : pp (index q) ≠ 15 := by
        intro e
        have ep : index q = 15 := pp_injective e
        rw [ep] at h
        exact h (by decide)
      rw [contains,tag_property,and_iff_left (fun e => ne e.1)]
      exact inverseFunctional_iff q
    · exact symmetric_iff q
    · exact asymmetric_iff q
    · exact reflexive_iff q
    · exact irreflexive_iff q
    · exact transitive_iff q

#print axioms features

end L4Factoidal.OWL.RdfBased.Model.Expanded.Opposed
