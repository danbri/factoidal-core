/-
OWL 2 RDF-Based Semantics (2012), §5.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Table 5.8. The projected upper bounds certify the source and object
types for all predicates. At a fresh datatype the range condition
uses the actual value spaces of the two cardinality predicates.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpposedComparisons

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.Opposed
variable {M : Family} (n : Numbers M)

set_option maxHeartbeats 1000000

private theorem bounds (p : Pred) (k : Kind) :
    (Rel domainMask (pp p) (cc k) ↔ below (fixedPart p) (rows (cc k).val) = true) ∧
    (Rel domainMask (pp p) (cc k) → below (high p) (rows (cc k).val) = true) ∧
    (Rel rangeMask (pp p) (cc k) ↔ below (fixedPart p) (cols (cc k).val) = true) ∧
    (Rel rangeMask (pp p) (cc k) → below (high p) (cols (cc k).val) = true) := by
  unfold Rel
  revert p k
  decide +kernel

private theorem inverseFunctional (p : Pred) :
    (Rel domainMask (pp p) 35 → ∀ j, ¬ Rel (high p) 15 j) ∧
    (Rel rangeMask (pp p) 35 → ∀ i, ¬ Rel (high p) i 15) := by
  unfold Rel
  revert p
  decide +kernel

private theorem sample_type {c : U M} {k : Kind} (e : tag c = cc k) {x : U M}
    (h : classify x c) : Mem (ext k) (tag x) := by
  apply (type_cls (M := M) k (.base (tag x))).mp
  change Rel (lo 0) (tag x) (cc k)
  rw [← e]
  exact project_type h.1

private theorem empty {p : Property} (e : index p = 24) {x y : U M}
    (h : extension n (property p) x y) : False := by
  have u := upper n h
  rw [e] at u
  exact empty_upper _ _ u

/-- Table 5.8.
Says: the domain assertions capture containment of all sources.
Does not say: all members of a domain must occur as sources. -/
theorem domain (p : Property) (c : U M) (hc : member 0 c) :
    extension n (prop 1) (property p) c ↔ ∀ x y, extension n (property p) x y → classify x c := by
  change Rel domainMask (tag (property p)) (tag c) ↔ _
  rw [tag_property]
  constructor
  · intro hit x y h
    have up := upper n h
    refine ⟨?_,?_⟩
    · rcases (member_ic c).mp hc with ⟨k,rfl⟩ | ⟨t,rfl⟩
      · exact (type_cls k x).mpr ((rows_iff k _ _).mp (below_at ((bounds _ k).2.1 hit) _ up))
      · have cert : ∀ q : Pred, Rel domainMask (pp q) 41 → q = 24 := by unfold Rel; decide +kernel
        exact (empty n (cert _ hit) h).elim
    · rintro ⟨a,b⟩
      rw [a] at up
      rw [b] at hit
      exact (inverseFunctional _).1 hit _ up
  · intro h
    obtain ⟨k,e⟩ := (old_ic (tag c)).mp hc
    rw [e,(bounds _ k).1,below_rel (fit _)]
    intro a b hit
    have mem := sample_type e (h _ _ ((on_sample n p a b).mpr hit))
    rw [tag_left] at mem
    exact (rows_iff k a b).mpr mem

private theorem numbersOf (b : Bool) (x y : U M) :
    extension n (prop (if b then 17 else 34)) x y ↔ boundEdge n b x y := by
  cases b <;> rfl

private theorem fresh_range (p : Property) (t : RDF.WfIri)
    (hit : rangeEdge n (property p) (.dt t)) {x y : U M}
    (h : extension n (property p) x y) : typ y (.dt t) := by
  have cert : ∀ q : Pred, Rel rangeMask (pp q) 41 → q = 24 ∨ q = 17 ∨ q = 34 := by
    unfold Rel
    decide +kernel
  have mask := hit.1
  rw [tag_property] at mask
  have number (b : Bool) (e : index p = if b then 17 else 34) : typ y (.dt t) := by
    have eq : p = .inl (if b then 17 else 34) := by
      cases p with
      | inl => exact congrArg Sum.inl e
      | inr => exact (by decide : ∀ b : Bool, (14 : Pred) ≠ if b then 17 else 34) b e |>.elim
    subst p
    obtain ⟨_,a,rfl,ha⟩ := (numbersOf n b x y).mp h
    exact ⟨a,rfl,hit.2 b rfl t rfl a ha⟩
  rcases cert _ mask with e | e | e
  · exact (empty n e h).elim
  · exact number true e
  · exact number false e

/-- Table 5.8.
Says: every range assertion holds exactly when all targets have the
given type, including each fresh datatype.
Does not say: the set of ranges determines all targets. -/
theorem rangeOf (p : Property) (c : U M) (hc : member 0 c) :
    extension n (prop 2) (property p) c ↔ ∀ x y, extension n (property p) x y → classify y c := by
  change rangeEdge n (property p) c ↔ _
  constructor
  · intro hit x y h
    have up := upper n h
    have mask := hit.1
    rw [tag_property] at mask
    refine ⟨?_,?_⟩
    · rcases (member_ic c).mp hc with ⟨k,rfl⟩ | ⟨t,rfl⟩
      · exact (type_cls k y).mpr ((cols_iff k _ _).mp (below_at ((bounds _ k).2.2.2 mask) _ up))
      · exact fresh_range n p t hit h
    · rintro ⟨a,b⟩
      rw [a] at up
      rw [b] at mask
      exact (inverseFunctional _).2 mask _ up
  · intro h
    constructor
    · obtain ⟨k,e⟩ := (old_ic (tag c)).mp hc
      rw [tag_property,e,(bounds _ k).2.2.1,below_rel (fit _)]
      intro a b hit
      have mem := sample_type e (h _ _ ((on_sample n p a b).mpr hit))
      rw [tag_left] at mem
      exact (cols_iff k a b).mpr mem
    · rintro b eq t rfl a ok
      rw [eq] at h
      have typHit := (h _ _ ((numbersOf n b _ _).mpr ⟨rfl,a,rfl,ok⟩)).1
      simpa [typ] using typHit

/-- Table 5.8.
Says: each domain statement links a property to a class.
Does not say: each property has a unique domain. -/
theorem domainTypes (x y : U M) (e : extension n (prop 1) x y) : member 1 x ∧ member 0 y := by
  have cert : below domainMask (rows (cc 1).val) = true ∧
      below domainMask (cols (cc 0).val) = true := by decide +kernel
  exact ⟨(rows_iff 1 _ _).mp (below_at cert.1 _ e),(cols_iff 0 _ _).mp (below_at cert.2 _ e)⟩

/-- Table 5.8.
Says: each range statement links a property to a class.
Does not say: each property has a unique range. -/
theorem rangeTypes (x y : U M) (e : extension n (prop 2) x y) : member 1 x ∧ member 0 y := by
  have cert : below rangeMask (rows (cc 1).val) = true ∧
      below rangeMask (cols (cc 0).val) = true := by decide +kernel
  change rangeEdge n x y at e
  exact ⟨(rows_iff 1 _ _).mp (below_at cert.1 _ e.1),(cols_iff 0 _ _).mp (below_at cert.2 _ e.1)⟩

#print axioms domain
#print axioms rangeOf
#print axioms domainTypes
#print axioms rangeTypes

end L4Factoidal.OWL.RdfBased.Model.Expanded.Opposed
