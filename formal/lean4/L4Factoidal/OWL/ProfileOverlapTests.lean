/-
OWL 2 Profiles §1 and OWL 2 Conformance §§2.1–2.2.1, 2012.
https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/#Introduction
https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/

Exhibit all eight combinations at the level of DL families. The
specification is in ProfileOverlap. These proofs use the verified
structural checks and a concrete interpretation to supply witnesses.
-/
import L4Factoidal.OWL.ProfileOverlap
import L4Factoidal.OWL.ProfileWitness
import L4Factoidal.OWL.StandaloneIdentity
import L4Factoidal.OWL.EmptyWitness
import L4Factoidal.OWL.ProfileRefinement
import L4Factoidal.OWL.JointGrammarMap

namespace L4Factoidal.OWL.Profiles.Witness
open Struct FamilySyntaxCheck

noncomputable def source (S : Profile → Prop) : Ontology := by
  classical
  exact sample (decide (S .el)) (decide (S .ql)) (decide (S .rl))

noncomputable def family (S : Profile → Prop) : DL.Family Unit := single (source S)

theorem cover (S : Profile → Prop) : (family S).axiomSet () = Overlap.axioms role S := by
  classical
  have empty : ∀ i, ¬ ((family S).doc ()).imports i := fun _ => List.not_mem_nil
  rw [DL.Family.axiomSet_of_standalone empty]
  funext a
  apply propext
  change (source S).written.axioms a ↔ _
  simp only [source,mem_sample,decide_eq_false_iff_not,Overlap.axioms]

section
variable {V : Type} (D : DS.DatatypeMap V) (names : D.names = DL.StandardDatatype)
include names

theorem valid (S : Profile → Prop) : (family S).Conditions D () := by
  classical
  exact dl D names _ _ _

/-- Membership in the full profile definitions.
Says: each requested subset occurs on a single import-free DL family.
Does not say: the family was recovered from a specific serialisation. -/
theorem membership (S : Profile → Prop) (r : Profile) :
    r.Conditions (family S) D () ↔ S r := by
  have ordinary : role.val ∉ rlUnsupportedProperties := by decide
  rw [Overlap.conditions (cover S) (fun _ _ _ => List.not_mem_nil) D r]
  simp [valid D names,ordinary]

/-- Simultaneous witnesses.
Says: the same Direct interpretation is a model for a DL family of
each possible profile signature, including the empty signature.
Does not say: satisfaction alone entails structural validity. -/
theorem all_combinations :
    ∃ I : DS.Interpretation (DL.allNames D) Individual (Option V),
      ∀ S : Profile → Prop, ∃ F : DL.Family Unit, F.Conditions D () ∧
        I.Model (F.axiomSet ()) ∧ ∀ r : Profile, r.Conditions F D () ↔ S r := by
  have hb : role ≠ DS.bottomObject := by decide
  let I := EmptyWitness.interpretation (DL.allNames D)
  refine ⟨I.withUniversalProperty role hb, fun S =>
    ⟨family S, valid D names S,?_,membership D names S⟩⟩
  rw [cover]
  exact Overlap.common_model I hb S

/-- OWL 2 Profiles §1.
Says: implication of profile membership for all families is possible
only between identical profiles. Single-source DL families suffice.
Does not say: a checker implements only one of these profiles. -/
theorem inclusion_iff (r s : Profile) :
    (∀ (Id : Type) (F : DL.Family Id) (root : Id),
      r.Conditions F D root → s.Conditions F D root) ↔ r = s := by
  constructor
  · intro sub
    have one := membership D names (r = ·)
    exact (one s).mp (sub _ _ _ ((one r).mpr rfl))
  · rintro rfl _ _ _ h
    exact h

/-- The interface in Conformance §2.2.1 takes Full inputs for RL.
Actual XML validity and mapping to this family are hypotheses. -/
theorem rl_domain (S : Profile → Prop) (sem : Conformance.Semantics)
    {xml mapped : Prop} (readable : xml) (mapping : mapped) :
    Conformance.Checker.rl.accepts sem (document (family S) D () xml mapped) ∧
    ((document (family S) D () xml mapped).inLanguage .rl ↔ S .rl) := by
  refine ⟨⟨readable, fun _ => ⟨readable,mapping,valid D names S⟩⟩,?_⟩
  change (document (family S) D () xml mapped).inLanguage Profile.rl.language ↔ _
  rw [inLanguage_iff, membership D names]
  simp [readable,mapping]

end

/-- Non-vacuity. These witnesses have no literals. The joint map with
fragment grammars suffices to exhibit a map with the required names. -/
theorem realised :
    ∃ (V : Type) (D : DS.DatatypeMap V), D.names = DL.StandardDatatype := by
  obtain ⟨o,_⟩ := JointFragments.realised
  refine ⟨_,RdfBased.JointDatatypes.direct o,?_⟩
  funext t
  exact propext ((RdfBased.JointDatatypes.standard o t).trans
    (RdfBased.DirectMap.standard_iff t).symm)

/-- Client agreement.
Says: on these examples the verified profile checker returns precisely
the selected profiles. DL validity is established independently.
Does not say: this profile check discharges DL validity in general. -/
theorem checked (S : Profile → Prop) (r : Profile) :
    r.check (source S) [source S] = true ↔ S r := by
  obtain ⟨_,D,names⟩ := realised
  exact (r.check_singleton_iff_conditions (o := source S) rfl rfl (valid D names S)).trans
    (membership D names S r)

private def row (el ql rl : Bool) : Bool :=
  let doc := sample el ql rl
  Profile.el.check doc [doc] == el && Profile.ql.check doc [doc] == ql &&
    Profile.rl.check doc [doc] == rl

#guard row false false false
#guard row true false false
#guard row false true false
#guard row false false true
#guard row true true false
#guard row true false true
#guard row false true true
#guard row true true true

#print axioms cover
#print axioms valid
#print axioms membership
#print axioms all_combinations
#print axioms inclusion_iff
#print axioms rl_domain
#print axioms realised
#print axioms checked
end L4Factoidal.OWL.Profiles.Witness
