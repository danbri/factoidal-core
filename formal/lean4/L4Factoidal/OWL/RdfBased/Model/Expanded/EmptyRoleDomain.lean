/-
OWL 2 RDF-Based Semantics, Table 5.8.
Class membership is unchanged. For the altered properties, a bound
on a class extension must already hold on the base resources.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.EmptyRoleComparisons

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.EmptyRole
variable {M : Family}

private theorem bounds (p : Pred) (h : varied p) (k : Kind) :
    (Rel (lo 1) (pp p) (cc k) ↔ below (fixedPart p) (rows (cc k).val) = true) ∧
    (Rel (lo 1) (pp p) (cc k) → below (high p) (rows (cc k).val) = true) ∧
    (Rel rangeMask (pp p) (cc k) ↔ below (fixedPart p) (cols (cc k).val) = true) ∧
    (Rel rangeMask (pp p) (cc k) → below (high p) (cols (cc k).val) = true) := by
  unfold Rel
  revert p k
  decide +kernel

private theorem fresh (p : Property) (d : varied (index p)) (t : RDF.WfIri) :
    ¬ Rel (lo 1) (pp (index p)) 41 ∧ ¬ Rel rangeMask (pp (index p)) 41 ∧
    ∃ x y : U M, extension (property p) x y ∧ ¬ typ x (.dt t) ∧ ¬ typ y (.dt t) := by
  have cert : ∀ q : Pred, varied q → ¬ Rel (lo 1) (pp q) 41 ∧ ¬ Rel rangeMask (pp q) 41 ∧
      ∃ i j : Point, Rel (fixedPart q) i j := by unfold Rel; decide +kernel
  obtain ⟨l,r,i,j,e⟩ := cert _ d
  exact ⟨l,r,.base i,.base j,(on_sample p ..).mpr e,by rintro ⟨_,eq,_⟩; contradiction,
    by rintro ⟨_,eq,_⟩; contradiction⟩

theorem domain (p : Property) (c : U M) (hc : member 0 c) :
    edge 1 (property p) c ↔ ∀ x y, extension (property p) x y → typ x c := by
  by_cases d : varied (index p)
  · rw [ordinary (by decide),tag_property]
    rcases (member_ic c).mp hc with ⟨k,rfl⟩ | ⟨t,rfl⟩
    · have test := bounds _ d k
      constructor
      · exact fun hit x y h => (type_cls k x).mpr
          ((rows_iff k _ _).mp (below_at (test.2.1 hit) _ (upper h)))
      · intro h
        exact test.1.mpr ((below_rel (fit _)).mpr fun i j e => (rows_iff k i j).mpr
          ((type_cls k _).mp (h _ _ ((on_sample p i j).mpr e))))
    · obtain ⟨l,_,x,y,h,no,_⟩ := fresh (M := M) p d t
      exact iff_of_false l (fun all => no (all x y h))
  · simpa only [outside d] using domain_iff p c hc

theorem rangeOf (p : Property) (c : U M) (hc : member 0 c) :
    Rel rangeMask (pp (index p)) (tag c) ↔ ∀ x y, extension (property p) x y → typ y c := by
  by_cases d : varied (index p)
  · rcases (member_ic c).mp hc with ⟨k,rfl⟩ | ⟨t,rfl⟩
    · have test := (bounds _ d k).2.2
      constructor
      · exact fun hit x y h => (type_cls k y).mpr
          ((cols_iff k _ _).mp (below_at (test.2 hit) _ (upper h)))
      · intro h
        exact test.1.mpr ((below_rel (fit _)).mpr fun i j e => (cols_iff k i j).mpr
          ((type_cls k _).mp (h _ _ ((on_sample p i j).mpr e))))
    · obtain ⟨_,r,x,y,h,_,no⟩ := fresh (M := M) p d t
      exact iff_of_false r (fun all => no (all x y h))
  · have old : ∀ q : Pred, ¬ varied q → ∀ j : Point,
        Rel rangeMask (pp q) j ↔ Rel (lo 2) (pp q) j := by unfold Rel; decide +kernel
    rw [old _ d]
    have h := range_iff p c hc
    rw [ordinary (by decide),tag_property] at h
    simpa only [outside d] using h

theorem rangeTypes (x y : U M) (e : extension (prop 2) x y) : member 1 x ∧ member 0 y := by
  have cert : below rangeMask (rows (cc 1).val) = true ∧
      below rangeMask (cols (cc 0).val) = true := by decide +kernel
  exact ⟨(rows_iff 1 _ _).mp (below_at cert.1 _ e),(cols_iff 0 _ _).mp (below_at cert.2 _ e)⟩

#print axioms domain
#print axioms rangeOf
#print axioms rangeTypes
end L4Factoidal.OWL.RdfBased.Model.Expanded.EmptyRole
