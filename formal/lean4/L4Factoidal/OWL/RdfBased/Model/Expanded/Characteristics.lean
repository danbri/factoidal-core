/-
OWL 2 RDF-Based Semantics, property characteristics on the expanded domain.
The sample still witnesses every failure. For the converse we use the
relation bounds where they suffice, then handle equality, class and
property comparisons, and the new facet relations on resources directly.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.CharacteristicMasks
import L4Factoidal.OWL.RdfBased.Model.Expanded.Bounds
import L4Factoidal.OWL.RdfBased.Model.Expanded.Subproperty

namespace L4Factoidal.OWL.RdfBased.Model.Expanded

variable {M : Family}

private theorem old {c : Kind} {p : Property} (mark : Mem (ext c) (pp (index p)))
    (miss : ¬ Mem (ext c) (pp 14)) : ∃ q, p = .inl q := by
  cases p with
  | inl q => exact ⟨q,rfl⟩
  | inr _ => exact (miss mark).elim

private theorem equal_on {p : Pred} (h : p = 5 ∨ p = 11) {x y : U M}
    (xy : edge p x y) : x = y := by
  rcases h with rfl | rfl
  · exact ((eqP_edge _ _).mp xy).2
  · exact (same _ _).mp xy

theorem functional_iff (p : Property) :
    member 9 (property (M := M) p) ↔ ∀ x y z, rel (M := M) p x y → rel p x z → y = z := by
  rw [member,tag_property]
  constructor
  · intro mark x y z xy xz
    obtain ⟨q,rfl⟩ := old mark (by unfold Mem; decide +kernel)
    by_cases h : q = 5 ∨ q = 11
    · exact (equal_on h xy).symm.trans (equal_on h xz)
    obtain ⟨eq,nd⟩ := functional_bound mark (not_or.mp h) (rel_upper xy) (rel_upper xz)
    exact pin eq nd
  · intro fn
    apply Classical.byContradiction
    intro miss
    obtain ⟨x,y,z,xy,xz,ne⟩ := Model.functional_counterexample miss
    exact ne (U.base.inj (fn _ _ _ ((rel_sample p x y).mpr xy) ((rel_sample p x z).mpr xz)))

theorem inverseFunctional_iff (p : Property) :
    member 10 (property (M := M) p) ↔ ∀ x y z, rel (M := M) p x z → rel p y z → x = y := by
  rw [member,tag_property]
  constructor
  · intro mark x y z xz yz
    obtain ⟨q,rfl⟩ := old mark (by unfold Mem; decide +kernel)
    by_cases h : q = 5 ∨ q = 11
    · exact (equal_on h xz).trans (equal_on h yz).symm
    obtain ⟨eq,nd⟩ := inverseFunctional_bound mark (not_or.mp h) (rel_upper xz) (rel_upper yz)
    exact pin eq nd
  · intro fn
    apply Classical.byContradiction
    intro miss
    obtain ⟨x,y,z,xz,yz,ne⟩ := Model.inverseFunctional_counterexample miss
    exact ne (U.base.inj (fn _ _ _ ((rel_sample p x z).mpr xz) ((rel_sample p y z).mpr yz)))

theorem symmetric_iff (p : Property) :
    member 11 (property (M := M) p) ↔ ∀ x y, rel (M := M) p x y → rel p y x := by
  rw [member,tag_property]
  constructor
  · intro mark x y xy
    obtain ⟨q,rfl⟩ := old mark (by unfold Mem; decide +kernel)
    change edge q x y at xy
    change edge q y x
    by_cases h : q = 5 ∨ q = 11
    · obtain rfl := equal_on h xy
      exact xy
    by_cases h6 : q = 6
    · subst q
      rw [eqC_edge] at xy ⊢
      exact ⟨xy.2.1,xy.1,fun a => (xy.2.2 a).symm⟩
    by_cases h8 : q = 8
    · subst q
      rw [disC_edge] at xy ⊢
      exact ⟨xy.2.1,xy.1,fun a b c => xy.2.2 a c b⟩
    by_cases h12 : q = 12
    · subst q
      rw [different] at xy ⊢
      exact Ne.symm xy
    obtain ⟨h5,h11⟩ := not_or.mp h
    exact edge_lower (symmetric_bound mark ⟨h5,h6,h8,h11,h12⟩ (edge_upper xy))
  · intro sym
    apply Classical.byContradiction
    intro miss
    obtain ⟨x,y,xy,notYX⟩ := Model.symmetric_counterexample miss
    exact notYX ((rel_sample p y x).mp (sym _ _ ((rel_sample p x y).mpr xy)))

theorem asymmetric_iff (p : Property) :
    member 12 (property (M := M) p) ↔ ∀ x y, rel (M := M) p x y → ¬ rel p y x := by
  rw [member,tag_property]
  constructor
  · intro mark x y xy yx
    exact asymmetric_bound mark (rel_upper xy) (rel_upper yx)
  · intro asym
    apply Classical.byContradiction
    intro miss
    obtain ⟨x,y,xy,yx⟩ := Model.asymmetric_counterexample miss
    exact asym _ _ ((rel_sample p x y).mpr xy) ((rel_sample p y x).mpr yx)

theorem reflexive_iff (p : Property) :
    member 13 (property (M := M) p) ↔ ∀ x, rel (M := M) p x x := by
  rw [member,tag_property]
  constructor
  · intro mark x
    obtain ⟨q,rfl⟩ := old mark (by unfold Mem; decide +kernel)
    change edge q x x
    by_cases h : q = 11
    · subst q
      exact (same _ _).mpr rfl
    exact edge_lower (reflexive_bound mark h (tag x))
  · intro refl
    apply Classical.byContradiction
    intro miss
    obtain ⟨x,notXX⟩ := Model.reflexive_counterexample miss
    exact notXX ((rel_sample p x x).mp (refl _))

theorem irreflexive_iff (p : Property) :
    member 14 (property (M := M) p) ↔ ∀ x, ¬ rel (M := M) p x x := by
  rw [member,tag_property]
  constructor
  · intro mark x xx
    obtain ⟨q,rfl⟩ := old mark (by unfold Mem; decide +kernel)
    by_cases h : q = 12
    · subst q
      exact (different _ _).mp xx rfl
    exact irreflexive_bound mark h (rel_upper xx)
  · intro irrefl
    apply Classical.byContradiction
    intro miss
    obtain ⟨x,xx⟩ := Model.irreflexive_counterexample miss
    exact irrefl _ ((rel_sample p x x).mpr xx)

theorem transitive_iff (p : Property) :
    member 15 (property (M := M) p) ↔
      ∀ x y z, rel (M := M) p x y → rel p y z → rel p x z := by
  rw [member,tag_property]
  constructor
  · intro mark x y z xy yz
    cases p with
    | inr f =>
      change facetEdge f x y at xy
      change facetEdge f y z at yz
      exact ⟨xy.1,yz.2⟩
    | inl q =>
      change edge q x y at xy
      change edge q y z at yz
      change edge q x z
      by_cases h : q = 5 ∨ q = 11
      · rw [equal_on h xy]
        exact yz
      by_cases h3 : q = 3
      · subst q
        rw [subP_edge] at xy yz ⊢
        exact subP_trans xy yz
      by_cases h4 : q = 4
      · subst q
        rw [subC_edge] at xy yz ⊢
        exact ⟨xy.1,yz.2.1,fun a b => yz.2.2 a (xy.2.2 a b)⟩
      by_cases h6 : q = 6
      · subst q
        rw [eqC_edge] at xy yz ⊢
        exact ⟨xy.1,yz.2.1,fun a => (xy.2.2 a).trans (yz.2.2 a)⟩
      obtain ⟨h5,h11⟩ := not_or.mp h
      exact edge_lower (transitive_bound mark ⟨h3,h4,h5,h6,h11⟩ (edge_upper xy) (edge_upper yz))
  · intro trans
    apply Classical.byContradiction
    intro miss
    obtain ⟨x,y,z,xy,yz,notXZ⟩ := Model.transitive_counterexample miss
    exact notXZ ((rel_sample p x z).mp
      (trans _ _ _ ((rel_sample p x y).mpr xy) ((rel_sample p y z).mpr yz)))

/-- The inverse relation on the sample consists of self-pairs of symmetric
properties. The shared index of the new facets is not one of them. -/
theorem inverse_prop (p q : Property) :
    edge (M := M) 9 (property p) (property q) ↔ ∀ x y : U M, rel p x y ↔ rel q y x := by
  rw [ordinary (by decide),tag_property,tag_property]
  constructor
  · intro hit x y
    obtain ⟨eq,mark⟩ := (inv_index _ _).mp hit
    have miss : ¬ Mem (ext 11) (pp 14) := by unfold Mem; decide +kernel
    obtain ⟨r,rfl⟩ := old mark miss
    obtain ⟨s,rfl⟩ := old (p := q) (eq ▸ mark) miss
    change r = s at eq
    subst s
    have sym := (symmetric_iff (M := M) (.inl r)).mp (by rw [member,tag_property]; exact mark)
    exact ⟨sym x y,sym y x⟩
  · intro eq
    change bit (lower 9) _ _ = true
    rw [(inv _ _).1,Bool.and_eq_true,below_rel (fits _),below_rel (fits _)]
    constructor
    · intro x y h
      exact (reversed_iff _ x y).mpr ((rel_sample q y x).mp
        ((eq _ _).mp ((rel_sample p x y).mpr h)))
    · intro x y h
      exact (reversed_iff _ x y).mpr ((rel_sample p y x).mp
        ((eq _ _).mpr ((rel_sample q x y).mpr h)))

#print axioms functional_iff
#print axioms inverseFunctional_iff
#print axioms symmetric_iff
#print axioms asymmetric_iff
#print axioms reflexive_iff
#print axioms irreflexive_iff
#print axioms transitive_iff
#print axioms inverse_prop
end L4Factoidal.OWL.RdfBased.Model.Expanded
