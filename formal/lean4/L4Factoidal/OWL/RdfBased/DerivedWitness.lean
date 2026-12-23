/-
Implementation client of OWL 2 RDF-Based Semantics (2012) §4.5
and RDF Semantics (2004) §1.5. Derive resource facts under one
premise assignment. Then select one substitution for the entire
conclusion, including its existentially quantified blank nodes.
The finite rule depth and witness choice give a sufficient test.
-/
import L4Factoidal.OWL.RdfBased.LegacyTransfer
import L4Factoidal.OWL.RdfBased.WitnessCheck

namespace L4Factoidal.OWL.RdfBased.DerivedWitness
open L4Factoidal.RDF SharedRestrictionCheck

private def hasBlank (t : Triple) : Bool :=
  match t.s, t.o with
  | .bnode _, _ | _, .bnode _ => true
  | _, _ => false

/-- A fallback for conclusions containing a blank node. Check coverage
against the original premise as the inferred facts may use extra names. -/
def check (xs ys : List Triple) : Bool :=
  ys.any hasBlank && resourceOnly xs && resourceOnly ys && ys.all (Legacy.inScope xs) &&
    WitnessCheck.check [] (Legacy.rounds (Legacy.ordered ys) (Legacy.ordered xs) 2) ys

variable {xs ys xs' ys' : List Triple}

theorem check_congr (source : ∀ t, t ∈ xs ↔ t ∈ xs') (target : ∀ t, t ∈ ys ↔ t ∈ ys') :
    check xs ys = check xs' ys' := by
  unfold check
  rw [← Legacy.resource_congr source,← Legacy.resource_congr target]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,List.any_eq_true,List.all_eq_true,target,Legacy.scope_congr source]
  by_cases hx : resourceOnly xs = true
  · by_cases hy : resourceOnly ys = true
    · rw [Legacy.ordered_congr source hx,Legacy.ordered_congr target hy,
        WitnessCheck.check_congr [] (fun _ => Iff.rfl) target]
    · simp [hy]
  · simp [hx]

/-- Skip another rule search when the earlier exact-match route has
already failed and every blank-bearing conclusion triple is present.
Substitution cannot repair a missing ground conclusion. -/
def fallback (xs ys : List Triple) : Bool :=
  (ys.any fun t => hasBlank t && decide (t ∉ xs)) && check xs ys

theorem fallback_congr (source : ∀ t, t ∈ xs ↔ t ∈ xs') (target : ∀ t, t ∈ ys ↔ t ∈ ys') :
    fallback xs ys = fallback xs' ys' := by
  rw [fallback,fallback,check_congr source target]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq,target,source]

/-- Submitted labels may coincide across documents. The conclusion
has an independent assignment, even for such labels. -/
theorem positive {A : Type} (D : Rdf2004.Specification A) (multiple : Bool)
    (ok : check xs ys = true) (hx : resourceOnly xs = true) (hy : resourceOnly ys = true) :
    Rdf2004.Entails D multiple (· = graph2004 xs hx) (· = graph2004 ys hy) := by
  rintro v i l p e sem sat _ rfl
  have rdf := sem.rdf.toRdfs
  obtain ⟨cover,model⟩ := (rdf.toRdf.satisfies_project (compatible_resource hx l)).mp (sat _ rfl)
  apply (rdf.toRdf.satisfies_project (compatible_resource hy l)).mpr
  obtain ⟨front,hit⟩ := Bool.and_eq_true_iff.mp ok
  have scope := List.all_eq_true.mp (Bool.and_eq_true_iff.mp front).2
  refine ⟨Legacy.covered cover rdf sem.names scope,?_⟩
  rw [project_resource] at model ⊢
  obtain ⟨a,holds⟩ := model
  have ho : resourceOnly (Legacy.ordered xs) = true :=
    (Legacy.resource_congr (fun t => Legacy.mem_ordered t xs)).trans hx
  have ordered : HoldsAll i a (Legacy.ordered xs) :=
    fun t ht => holds t ((Legacy.mem_ordered _ _).mp ht)
  have hc := Legacy.resources_of_tables sem.tables (Legacy.vocabClasses_of_tables rdf sem.tables)
    (Legacy.extSub_of_tables sem.tables) (Legacy.vocabProps_for sem.tables false (by simp))
  have all := (Legacy.preserve hc ho ordered (Legacy.ordered ys) 2).2
  exact WitnessCheck.check_holds sem.tables (fun t ht => all t ht) hit

#print axioms check_congr
#print axioms fallback_congr
#print axioms positive
end L4Factoidal.OWL.RdfBased.DerivedWitness
