/-
OWL 2 Direct Semantics §§2.3.7–2.5, Profiles §§2–4 and Conformance §2.
Combine an already resolved mapping with supplied DL conditions.
The head ontology and every imported source retain their own headers
and annotation trees in the profile judgement. A merged list of
logical axioms alone would lose those annotation occurrences.
-/
import L4Factoidal.OWL.VerifiedJoint
import L4Factoidal.OWL.MappingResolveConformance
import L4Factoidal.OWL.ProfileRefinement

namespace L4Factoidal.OWL.Mapping.Resolve
open L4Factoidal.RDF Struct Struct.Structural

variable {r s : Retrieval} {start other : WfIri}

namespace Result
variable {A : Type} {standard : DS.DatatypeMap A} (p : Result r start)

/-- A resolved closure gives exactly the sources for checking the
profile restrictions. Repeated document identities are harmless. -/
theorem source_coverage (d : DL.Source) :
    (∃ o ∈ p.keys.map p.docs, o.written = d) ↔
      ∃ j, Imports.Closure p.family.edge p.root j ∧ p.family.doc j = d := by
  constructor
  · rintro ⟨o,m,eq⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp m
    exact ⟨j,p.linked.closure.mpr ((p.reachable j).mp hj),eq⟩
  · rintro ⟨j,hj,eq⟩
    exact ⟨p.docs j,List.mem_map.mpr ⟨j,(p.reachable j).mpr (p.linked.closure.mp hj),rfl⟩,eq⟩

theorem profile_restrictions (pr : Profiles.Profile) :
    pr.check p.logical (p.keys.map p.docs) = true ↔ pr.Restrictions p.family p.root :=
  pr.check_iff p.logical_eq p.source_coverage

theorem profile_conditions (pr : Profiles.Profile)
    (dl : p.family.Conditions standard p.root) :
    pr.check p.logical (p.keys.map p.docs) = true ↔ pr.Conditions p.family standard p.root :=
  pr.check_iff_conditions p.logical_eq p.source_coverage dl

/-- Positive membership from one successful mapping. Rejecting this
particular reading does not exclude other mapping derivations. -/
theorem profile_admitted (pr : Profiles.Profile) {xml : Prop} (syntaxOk : xml)
    (dl : p.family.Conditions standard p.root)
    (ok : pr.check p.logical (p.keys.map p.docs) = true) :
    ((r.source start xml).document standard).inLanguage pr.language :=
  p.profile pr syntaxOk ((p.profile_conditions pr dl).mp ok)

theorem logical_scope (dl : p.family.Conditions standard p.root) :
    StructuralCheck.InScope (DL.allNames standard) p.logical := by
  rw [StructuralCheck.InScope,p.logical_eq]
  exact dl.scope

end Result

namespace Verified
open RdfBased.JointDatatypes

variable (o : Options) (limits : Finite.Limits)

/-- Both documents of a question share the reference map itself and
the vocabulary used for the logical scope clause of DL source validity. -/
noncomputable def jointContext : DS.Context (direct o) where
  map := direct o
  agrees _ _ _ := ⟨rfl,rfl,rfl,fun _ _ _ => rfl⟩
  vocab := DL.allNames (direct o)

/-- No additional lexical or map assumptions are required once DL
conditions hold, except agreement for a selected pattern certificate. -/
theorem consistency_of_conditions (p : Result r start)
    (dl : p.family.Conditions (direct o) p.root)
    (patterns : Direct.consistency p.logical = .existing (.conditional .patternClash) →
      Supports o.patterns)
    (failure : Option Conformance.Failure) :
    ((check limits p.logical none).response failure).permitted
      (DS.Satisfiable (DL.allNames (direct o)) (p.family.axiomSet p.root)) failure :=
  consistency (jointContext o) limits p (p.logical_scope dl)
    (((Direct.consistency p.logical).joint_iff o).mpr patterns)
    (fun e _ => e.joint o) failure

/-- Pattern conflicts are a consistency check. None of the present
entailment clients selects that kind of evidence. -/
theorem entailment_no_pattern (p q : Ontology) :
    Direct.entailment p q ≠ .existing (.conditional .patternClash) := by
  have no : DatatypeCheck.entailment p q ≠ .patternClash := by
    unfold DatatypeCheck.entailment
    repeat' split
    all_goals decide
  unfold Direct.entailment
  dsimp only
  split
  · exact fun h => nomatch h
  intro he
  have cond := Direct.Evidence.existing.inj he
  unfold DirectCheck.entailment at cond
  generalize StructuralCheck.entailment p q = a at cond
  generalize DatatypeCheck.entailment p q = b at no cond
  cases a <;> first | contradiction | cases b <;> contradiction

theorem entailment_of_conditions (p : Result r start) (q : Result s other)
    (dp : p.family.Conditions (direct o) p.root) (dq : q.family.Conditions (direct o) q.root)
    (failure : Option Conformance.Failure) :
    ((check limits p.logical (some q.logical)).response failure).permitted
      (DS.Entails (DL.allNames (direct o)) (p.family.axiomSet p.root)
        (q.family.axiomSet q.root)) failure :=
  entailment (jointContext o) limits p q (p.logical_scope dp) (q.logical_scope dq)
    (((Direct.entailment p.logical q.logical).joint_iff o).mpr
      (fun h => (entailment_no_pattern _ _ h).elim)) failure

end Verified

#print axioms Result.source_coverage
#print axioms Result.profile_restrictions
#print axioms Result.profile_conditions
#print axioms Result.profile_admitted
#print axioms Result.logical_scope
#print axioms Verified.consistency_of_conditions
#print axioms Verified.entailment_no_pattern
#print axioms Verified.entailment_of_conditions
end L4Factoidal.OWL.Mapping.Resolve
