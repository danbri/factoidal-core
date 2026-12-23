/-
OWL 2 RDF-Based Semantics, Table 5.8.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The domain and range tests quantify over the whole interpretation.
For old classes, membership depends only on a resource's tag. For a
new datatype, the range of the cardinality predicate depends on
membership of every selected number in its value space. This applies
to the selected maximum bounds and to all minimum and exact bounds.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumComparisons

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumRole
variable {M : Family} (n : Numbers M)

/-- Finite certificate.
Says: every old class that bounds sources or targets in a modified
row of the sample also bounds the corresponding upper mask.
Does not say: projected membership decides a new datatype's extension. -/
private theorem bounds (u : Layout) (p : Pred) (h : varied p) (k : Kind) :
    (Rel domainMask (pp p) (cc k) ↔ below (fixedPart u p) (rows (cc k).val) = true) ∧
    (Rel domainMask (pp p) (cc k) → below (high u p) (rows (cc k).val) = true) ∧
    (Rel (rangeMask u) (pp p) (cc k) ↔ below (fixedPart u p) (cols (cc k).val) = true) ∧
    (Rel (rangeMask u) (pp p) (cc k) → below (high u p) (cols (cc k).val) = true) := by
  unfold Rel
  revert p k
  cases u <;> decide +kernel

/-- Interpretation invariant.
Says: each modified property except the cardinality predicate has a
pair with neither endpoint in any additional datatype.
Does not say: these properties have no literal targets. -/
private theorem fresh (p : Property) (d : varied (index p)) (other : index p ≠ 17)
    (t : RDF.WfIri) :
    ¬ Rel domainMask (pp (index p)) 41 ∧ ¬ Rel (rangeMask n.layout) (pp (index p)) 41 ∧
    ∃ x y : U M, extension n (property p) x y ∧ ¬ typ x (.dt t) ∧ ¬ typ y (.dt t) := by
  let sample (u : Layout) (q : Pred) : Point × Point :=
    if q = 15 then (cc (restrictionClass u),pp (role u)) else if q = 22 then (25,47) else (55,29)
  have cert : ∀ (u : Layout) (q : Pred), varied q → q ≠ 17 →
      ¬ Rel domainMask (pp q) 41 ∧ ¬ Rel (rangeMask u) (pp q) 41 ∧
      let pair := sample u q
      pair.1 ≠ 46 ∧ pair.2 ≠ 46 ∧ Rel (fixedPart u q) pair.1 pair.2 := by
    unfold sample Rel
    intro u
    cases u <;> decide +kernel
  obtain ⟨l,r,hi,hj,e⟩ := cert n.layout _ d other
  let pair := sample n.layout (index p)
  have off {x : U M} (h : tag x ≠ 46) : ¬ typ x (.dt t) := by
    rintro ⟨_,rfl,_⟩
    exact h rfl
  exact ⟨l,r,_,_,(on_sample n p pair.1 pair.2).mpr e,off (by rwa [tag_left]),off (by rwa [tag_left])⟩

/-- Index invariant.
Says: the index of the cardinality predicate identifies its property.
Does not say: the projection distinguishes all facet properties. -/
private theorem cardinalityIndex {p : Property} (h : index p = 17) : p = .inl 17 := by
  cases p <;> simp [index] at h ⊢
  exact h

/-- Table 5.8, interpretation witness.
Says: every domain assertion corresponds exactly to containment
of all sources, including sources of the two target predicates.
Does not say: every member of a domain has a property value. -/
theorem domain (p : Property) (c : U M) (hc : member 0 c) :
    extension n (prop 1) (property p) c ↔ ∀ x y, extension n (property p) x y → typ x c := by
  change Rel domainMask (tag (property p)) (tag c) ↔ _
  rw [tag_property]
  by_cases d : varied (index p)
  · rcases (member_ic c).mp hc with ⟨k,rfl⟩ | ⟨t,rfl⟩
    · have test := bounds n.layout _ d k
      constructor
      · exact fun hit x y h => (type_cls k x).mpr
          ((rows_iff k _ _).mp (below_at (test.2.1 hit) _ (upper n h)))
      · intro h
        refine test.1.mpr ((below_rel (fit _ _)).mpr ?_)
        intro i j e
        have mem := (type_cls k _).mp (h _ _ ((on_sample n p i j).mpr e))
        rw [member,tag_left] at mem
        exact (rows_iff k i j).mpr mem
    · by_cases eq : index p = 17
      · obtain rfl := cardinalityIndex eq
        refine iff_of_false (by change ¬ Rel domainMask (pp 17) 41; unfold Rel; decide +kernel) ?_
        intro all
        obtain ⟨_,bad,_⟩ := all _ _ ((selected n (cls (restrictionClass n.layout)) _).mpr ⟨rfl,_,rfl,allowed_one n⟩)
        contradiction
      obtain ⟨l,_,x,y,h,no,_⟩ := fresh n p d eq t
      exact iff_of_false l (fun all => no (all x y h))
  · have old : ∀ q : Pred, ¬ varied q → ∀ j : Point,
        Rel domainMask (pp q) j ↔ Rel (lo 1) (pp q) j := by unfold Rel; decide +kernel
    rw [old _ d]
    have h := domain_iff p c hc
    rw [ordinary (by decide),tag_property] at h
    simpa only [outside n d] using h

/-- Table 5.8, datatype range.
Says: the cardinality predicate has a datatype as a range if and only
if every selected number belongs to that datatype.
Does not say: a value in a datatype has a unique datatype. -/
private theorem numberRange (t : RDF.WfIri) :
    rangeEdge n (prop 17) (.dt t) ↔
      ∀ x y, extension n (prop 17) x y → typ y (.dt t) := by
  have val (a : M.A) : typ (.value a) (.dt t) ↔ M.space t a := by simp [typ]
  constructor
  · intro h x y edge
    obtain ⟨_,a,rfl,ha⟩ := (selected n x y).mp edge
    exact (val a).mpr (h.2 rfl t rfl a ha)
  · intro all
    have cert : ∀ u : Layout, Rel (rangeMask u) (pp 17) 41 := by
      unfold Rel
      intro u
      cases u <;> decide +kernel
    refine ⟨cert n.layout,?_⟩
    intro _ _ e a ha
    cases e
    exact (val a).mp (all (cls (restrictionClass n.layout)) _ ((selected n _ _).mpr ⟨rfl,a,rfl,ha⟩))

/-- Table 5.8, interpretation witness.
Says: every range assertion corresponds exactly to containment of all
targets, with separate treatment of each additional datatype.
Does not say: a range declaration guarantees a nonempty extension. -/
theorem rangeOf (p : Property) (c : U M) (hc : member 0 c) :
    extension n (prop 2) (property p) c ↔ ∀ x y, extension n (property p) x y → typ y c := by
  change rangeEdge n (property p) c ↔ _
  by_cases d : varied (index p)
  · rcases (member_ic c).mp hc with ⟨k,rfl⟩ | ⟨t,rfl⟩
    · have test := (bounds n.layout _ d k).2.2
      rw [rangeEdge,tag_property,tag_cls,and_iff_left (by intro _ _ h; cases h)]
      constructor
      · exact fun hit x y h => (type_cls k y).mpr
          ((cols_iff k _ _).mp (below_at (test.2 hit) _ (upper n h)))
      · intro h
        refine test.1.mpr ((below_rel (fit _ _)).mpr ?_)
        intro i j e
        have mem := (type_cls k _).mp (h _ _ ((on_sample n p i j).mpr e))
        rw [member,tag_left] at mem
        exact (cols_iff k i j).mpr mem
    · by_cases eq : index p = 17
      · obtain rfl := cardinalityIndex eq
        exact numberRange n t
      obtain ⟨_,r,x,y,h,_,no⟩ := fresh n p d eq t
      rw [rangeEdge,tag_property]
      exact iff_of_false (fun hit => r hit.1) (fun all => no (all x y h))
  · have old : ∀ (u : Layout) (q : Pred), ¬ varied q → ∀ j : Point,
        Rel (rangeMask u) (pp q) j ↔ Rel (lo 2) (pp q) j := by
      unfold Rel
      intro u
      cases u <;> decide +kernel
    have other : property (M := M) p ≠ prop 17 := by
      intro eq
      have e : p = .inl 17 := property_injective eq
      subst p
      exact d (by decide)
    rw [rangeEdge,tag_property,and_iff_left (fun eq => (other eq).elim),old n.layout _ d]
    have h := range_iff p c hc
    rw [ordinary (by decide),tag_property] at h
    simpa only [outside n d] using h

/-- Table 5.8, interpretation witness.
Says: each domain edge links a property to a class.
Does not say: the property is functional. -/
theorem domainTypes (x y : U M) (e : extension n (prop 1) x y) : member 1 x ∧ member 0 y := by
  have cert : below domainMask (rows (cc 1).val) = true ∧
      below domainMask (cols (cc 0).val) = true := by decide +kernel
  exact ⟨(rows_iff 1 _ _).mp (below_at cert.1 _ e),(cols_iff 0 _ _).mp (below_at cert.2 _ e)⟩

/-- Table 5.8, interpretation witness.
Says: each range edge links a property to a class.
Does not say: that class is a datatype. -/
theorem rangeTypes (x y : U M) (e : extension n (prop 2) x y) : member 1 x ∧ member 0 y := by
  have cert : ∀ u : Layout, below (rangeMask u) (rows (cc 1).val) = true ∧
      below (rangeMask u) (cols (cc 0).val) = true := by
    intro u
    cases u <;> decide +kernel
  change rangeEdge n x y at e
  obtain ⟨source,target⟩ := cert n.layout
  exact ⟨(rows_iff 1 _ _).mp (below_at source _ e.1),(cols_iff 0 _ _).mp (below_at target _ e.1)⟩

#print axioms domain
#print axioms rangeOf
#print axioms domainTypes
#print axioms rangeTypes
end L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumRole
