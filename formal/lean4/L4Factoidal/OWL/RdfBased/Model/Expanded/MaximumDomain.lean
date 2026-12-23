/-
OWL 2 RDF-Based Semantics, Table 5.8.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The domain and range tests quantify over the whole interpretation.
For old classes, membership depends only on a resource's tag. For a
new datatype, the range of the maximum predicate depends instead on
the membership of both selected values in its value space.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumComparisons

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumRole
variable {M : Family} (n : Numbers M)

/-- Finite certificate.
Says: every old class that bounds sources or targets in a modified
row of the sample also bounds the corresponding upper mask.
Does not say: projected membership decides a new datatype's extension. -/
private theorem bounds (p : Pred) (h : varied p) (k : Kind) :
    (Rel domainMask (pp p) (cc k) ↔ below (fixedPart p) (rows (cc k).val) = true) ∧
    (Rel domainMask (pp p) (cc k) → below (high p) (rows (cc k).val) = true) ∧
    (Rel rangeMask (pp p) (cc k) ↔ below (fixedPart p) (cols (cc k).val) = true) ∧
    (Rel rangeMask (pp p) (cc k) → below (high p) (cols (cc k).val) = true) := by
  unfold Rel
  revert p k
  decide +kernel

/-- Interpretation invariant.
Says: each modified property except the maximum predicate has a
pair with neither endpoint in any additional datatype.
Does not say: these properties have no literal targets. -/
private theorem fresh (p : Property) (d : varied (index p)) (other : index p ≠ 17)
    (t : RDF.WfIri) :
    ¬ Rel domainMask (pp (index p)) 41 ∧ ¬ Rel rangeMask (pp (index p)) 41 ∧
    ∃ x y : U M, extension n (property p) x y ∧ ¬ typ x (.dt t) ∧ ¬ typ y (.dt t) := by
  have cert : ∀ q : Pred, varied q → q ≠ 17 →
      ¬ Rel domainMask (pp q) 41 ∧ ¬ Rel rangeMask (pp q) 41 ∧
      ∃ i j : Point, i ≠ 46 ∧ j ≠ 46 ∧ Rel (fixedPart q) i j := by
    unfold Rel
    decide +kernel
  obtain ⟨l,r,i,j,hi,hj,e⟩ := cert _ d other
  have off {x : U M} (h : tag x ≠ 46) : ¬ typ x (.dt t) := by
    rintro ⟨_,rfl,_⟩
    exact h rfl
  exact ⟨l,r,_,_,(on_sample n p i j).mpr e,off (by rwa [tag_left]),off (by rwa [tag_left])⟩

/-- Index invariant.
Says: the index of the maximum predicate identifies its property.
Does not say: the projection distinguishes all facet properties. -/
private theorem maximumIndex {p : Property} (h : index p = 17) : p = .inl 17 := by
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
    · have test := bounds _ d k
      constructor
      · exact fun hit x y h => (type_cls k x).mpr
          ((rows_iff k _ _).mp (below_at (test.2.1 hit) _ (upper n h)))
      · intro h
        refine test.1.mpr ((below_rel (fit _)).mpr ?_)
        intro i j e
        have mem := (type_cls k _).mp (h _ _ ((on_sample n p i j).mpr e))
        rw [member,tag_left] at mem
        exact (rows_iff k i j).mpr mem
    · by_cases eq : index p = 17
      · obtain rfl := maximumIndex eq
        refine iff_of_false (by change ¬ Rel domainMask (pp 17) 41; unfold Rel; decide +kernel) ?_
        intro all
        obtain ⟨_,bad,_⟩ := all _ _ ((maximum n (cls 4) _).mpr ⟨rfl,.inl rfl⟩)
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
Says: the maximum predicate has a datatype as a range if and only if
both values are members of that datatype.
Does not say: a value in a datatype has a unique datatype. -/
private theorem numberRange (t : RDF.WfIri) :
    rangeEdge n (prop 17) (.dt t) ↔
      ∀ x y, extension n (prop 17) x y → typ y (.dt t) := by
  have val (a : M.A) : typ (.value a) (.dt t) ↔ M.space t a := by simp [typ]
  constructor
  · intro h x y edge
    obtain ⟨one,two⟩ := h.2 rfl t rfl
    rcases (maximum n x y).mp edge with ⟨_,rfl | rfl⟩
    · exact (val _).mpr one
    · exact (val _).mpr two
  · intro all
    refine ⟨(by change Rel rangeMask (pp 17) 41; unfold Rel; decide +kernel),?_⟩
    rintro _ _ e
    cases e
    exact ⟨(val _).mp (all (cls 4) _ ((maximum n _ _).mpr ⟨rfl,.inl rfl⟩)),
      (val _).mp (all (cls 4) _ ((maximum n _ _).mpr ⟨rfl,.inr rfl⟩))⟩

/-- Table 5.8, interpretation witness.
Says: every range assertion corresponds exactly to containment of all
targets, with separate treatment of each additional datatype.
Does not say: a range declaration guarantees a nonempty extension. -/
theorem rangeOf (p : Property) (c : U M) (hc : member 0 c) :
    extension n (prop 2) (property p) c ↔ ∀ x y, extension n (property p) x y → typ y c := by
  change rangeEdge n (property p) c ↔ _
  by_cases d : varied (index p)
  · rcases (member_ic c).mp hc with ⟨k,rfl⟩ | ⟨t,rfl⟩
    · have test := (bounds _ d k).2.2
      rw [rangeEdge,tag_property,tag_cls,and_iff_left (by intro _ _ h; cases h)]
      constructor
      · exact fun hit x y h => (type_cls k y).mpr
          ((cols_iff k _ _).mp (below_at (test.2 hit) _ (upper n h)))
      · intro h
        refine test.1.mpr ((below_rel (fit _)).mpr ?_)
        intro i j e
        have mem := (type_cls k _).mp (h _ _ ((on_sample n p i j).mpr e))
        rw [member,tag_left] at mem
        exact (cols_iff k i j).mpr mem
    · by_cases eq : index p = 17
      · obtain rfl := maximumIndex eq
        exact numberRange n t
      obtain ⟨_,r,x,y,h,_,no⟩ := fresh n p d eq t
      rw [rangeEdge,tag_property]
      exact iff_of_false (fun hit => r hit.1) (fun all => no (all x y h))
  · have old : ∀ q : Pred, ¬ varied q → ∀ j : Point,
        Rel rangeMask (pp q) j ↔ Rel (lo 2) (pp q) j := by unfold Rel; decide +kernel
    have other : property (M := M) p ≠ prop 17 := by
      intro eq
      have e : p = .inl 17 := property_injective eq
      subst p
      exact d (by decide)
    rw [rangeEdge,tag_property,and_iff_left (fun eq => (other eq).elim),old _ d]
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
  have cert : below rangeMask (rows (cc 1).val) = true ∧
      below rangeMask (cols (cc 0).val) = true := by decide +kernel
  change rangeEdge n x y at e
  exact ⟨(rows_iff 1 _ _).mp (below_at cert.1 _ e.1),(cols_iff 0 _ _).mp (below_at cert.2 _ e.1)⟩

#print axioms domain
#print axioms rangeOf
#print axioms domainTypes
#print axioms rangeTypes
end L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumRole
