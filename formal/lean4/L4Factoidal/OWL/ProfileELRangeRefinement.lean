/-
Equivalence of the executable OWL 2 EL range test and the set-level
restriction in Profiles §2.2.6, including inherited ranges, zero-length
paths and structurally equivalent class expressions.
-/
import L4Factoidal.OWL.ProfileELRange
import L4Factoidal.OWL.ProfileELReach
import L4Factoidal.OWL.ProfileELRefinement

namespace L4Factoidal.OWL.Profiles
open L4Factoidal.RDF Struct Struct.Structural

variable (xs : List Axiom)

private theorem sub_iff (u v : String) :
    (u,v) ∈ simpleSubProps xs ↔
      ∃ p q : WfIri, p.val = u ∧ q.val = v ∧ EL.Edge (members xs) p q := by
  constructor
  · intro h
    obtain ⟨a, ha, h⟩ := List.mem_filterMap.mp h
    split at h
    · cases h
      exact ⟨_, _, rfl, rfl, _, ha⟩
    · contradiction
  · rintro ⟨p, q, rfl, rfl, ann, ha⟩
    exact List.mem_filterMap.mpr ⟨_, ha, rfl⟩

theorem el_reaches_iff (p q : WfIri) :
    q.val ∈ supersOf (simpleSubProps xs) p.val xs.length ↔ EL.Reaches (members xs) p q := by
  rw [supersOf_iff]
  constructor
  · intro h
    have path := h (fun u => ∃ r : WfIri, r.val = u ∧ EL.Reaches (members xs) p r)
      ⟨p, rfl, .self⟩ (by
        rintro a b ab ⟨r, rfl, prev⟩
        obtain ⟨s, t, eq, rfl, edge⟩ := (sub_iff xs _ _).mp ab
        cases (Subtype.ext eq : s = r)
        exact ⟨t, rfl, .step prev edge⟩)
    obtain ⟨r, eq, pr⟩ := path
    exact (Subtype.ext eq : r = q) ▸ pr
  · intro path P hp step
    induction path with
    | self => exact hp
    | step _ edge ih => exact step _ _ ((sub_iff xs _ _).mpr ⟨_, _, rfl, rfl, edge⟩) ih

theorem el_imposes_iff (p : WfIri) (c : ClassId) :
    (∃ d ∈ rangesImposed xs p.val, classId d = c) ↔ EL.Imposes (members xs) p c := by
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨a, ha, h⟩ := List.mem_filterMap.mp hd
    split at h
    · split at h
      · rename_i mem
        cases h
        exact ⟨_, (el_reaches_iff xs _ _).mp (List.contains_iff_mem.mp mem), _, _, ha, rfl⟩
      · contradiction
    · contradiction
  · rintro ⟨q, path, anns, d, ha, rfl⟩
    refine ⟨d, List.mem_filterMap.mpr ⟨_, ha, ?_⟩, rfl⟩
    exact if_pos (List.contains_iff_mem.mpr ((el_reaches_iff xs _ _).mpr path))

private theorem transfer_iff (p q : WfIri) :
    (rangesImposed xs p.val).all (fun c =>
      (rangesImposed xs q.val).any (sameClass c)) = true ↔
      ∀ c, EL.Imposes (members xs) p c → EL.Imposes (members xs) q c := by
  simp only [List.all_eq_true, List.any_eq_true, sameClass_iff, ← el_imposes_iff]
  constructor
  · rintro h _ ⟨d, hd, rfl⟩
    obtain ⟨c, hc, e⟩ := h d hd
    exact ⟨c, hc, e.symm⟩
  · intro h d hd
    obtain ⟨c, hc, e⟩ := h _ ⟨d, hd, rfl⟩
    exact ⟨c, hc, e.symm⟩

theorem elRangeRestrictionOk_iff :
    elRangeRestrictionOk xs = true ↔ EL.RangeRestriction (members xs) := by
  rw [elRangeRestrictionOk, List.all_eq_true]
  constructor
  · intro check anns ps last target ha
    have h := check _ ha
    have lastEq : (ps ++ [ObjPropExpr.prop last]).getLast? = some (.prop last) :=
      List.getLast?_eq_some_iff.mpr ⟨ps, rfl⟩
    simp only [lastEq] at h
    exact (transfer_iff xs _ _).mp h
  · intro h a ha
    split
    · rename_i anns ps target
      split
      · rename_i last eq
        obtain ⟨front, rfl⟩ := List.getLast?_eq_some_iff.mp eq
        exact (transfer_iff xs _ _).mpr (h anns front last target ha)
      · rfl
    · rfl

theorem inEL_iff (o : Ontology) : inEL o = true ↔ EL.Axioms o.written.axioms := by
  rw [inEL, Bool.and_eq_true, elAxioms_iff, elRangeRestrictionOk_iff]
  rfl

theorem inEL_congr {o p : Ontology} (same : o.written.axioms = p.written.axioms) :
    inEL o = inEL p := by
  apply Bool.eq_iff_iff.mpr
  rw [inEL_iff, inEL_iff, same]

#print axioms el_reaches_iff
#print axioms el_imposes_iff
#print axioms elRangeRestrictionOk_iff
#print axioms inEL_iff
#print axioms inEL_congr

end L4Factoidal.OWL.Profiles
