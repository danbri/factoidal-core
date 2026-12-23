/-
Refinement of OWL 2 Conformance §§2.2.1 and 3.1.2 (2012).
The client checks the same selection for mapping, DL admissibility,
Boolean truth and label validity. The caller links the catalogue and
RDF/XML reader to those inputs and supplies the chosen datatype laws.
-/
import L4Factoidal.OWL.CheckedMappingResponse
import L4Factoidal.OWL.MappingTaskAnswers

namespace L4Factoidal.OWL.CheckedStructure
open L4Factoidal.RDF Mapping RdfBased.JointDatatypes Conformance Profiles.Identification

/-- Projection for a proposed selection. The soundness proof must
supply a source for each used role independently of this projection. -/
def Observation.theory (x : Observation) : DS.Ontology :=
  fun ax => ∃ s, x.source? = some s ∧ s.theory ax

/-- Representation.
Says: When present the source determines the whole projected theory.
Does not say: An absent source is admissible. -/
theorem Observation.theory_eq {x : Observation} {s : Source} (h : x.source? = some s) :
    s.theory = x.theory := by
  funext a
  simp [theory,h]

namespace Config
variable {cfg : Config} {o : Options} {r : FirstReading} {limits : Resolve.Limits}
    {m : Purpose → Material} {docs : Purpose → RdfInput WfIri}
    {t : Conformance.Task} {b : Bool} {other : Option Failure}

/-- Soundness.
Says: For a required role an accepted source denotes an admissible
input for the selected Table 5 interpretation.
Does not say: Every mapped source is accepted. -/
private theorem input {x : Material} {d : RdfInput WfIri} {s : Source}
    (law : cfg.policy.Allows o) (same : x.Matches d)
    (read : (Material.observe r limits x).source? = some s)
    (ok : s.accepts cfg.policy = true) :
    r.DLInput d (JointScope.vocab o) (Material.observe r limits x).theory := by
  rw [← Observation.theory_eq read]
  cases h : Material.observe r limits x <;> simp [h,Observation.source?] at read
  subst s
  exact Material.mapped same h law ok

/-- Soundness.
Says: A definite review supplies a DL reading of the original
documents and gives the exact truth value on that same selection.
Does not say: The answer agrees with the catalogue. -/
theorem selection (law : cfg.policy.Allows o)
    (same : ∀ role, t.uses role → (m role).Matches (docs role))
    (hit : (cfg.inspect t (fun role => Material.observe r limits (m role))).review.answer = some b) :
    let chosen := fun role => (Material.observe r limits (m role)).theory
    r.Question (I := fun _ => WfIri) (JointScope.vocab o) t docs chosen ∧
      (b = true ↔ FirstReading.Truth (JointScope.vocab o) t chosen) := by
  rw [review_eq] at hit
  unfold reading at hit
  cases hp : (Material.observe r limits (m .premise)).source? with
  | none => simp [hp,ask] at hit
  | some p =>
    have prem := input law (same .premise (.inl rfl)) hp
    cases hg : t.goal with
    | none =>
      simp only [hp,hg,Option.map_none,ask,review] at hit
      obtain ⟨ok,truth⟩ := consistency_sound law hit
      rw [Observation.theory_eq hp] at truth
      refine ⟨?_,?_⟩
      · rintro role (rfl | used)
        · exact prem ok
        · rw [hg] at used
          contradiction
      · simpa only [FirstReading.Truth,← t.goal_iff,hg,Option.isSome_none,
          Bool.false_eq_true,if_false] using truth
    | some role =>
      cases hq : (Material.observe r limits (m role)).source? with
      | none => simp [hp,hg,hq,ask] at hit
      | some q =>
        cases he : cfg.entailment p q with
        | none => simp [hp,hg,hq,ask,review,he] at hit
        | some ans =>
          simp [hp,hg,hq,ask,review,he] at hit
          subst ans
          obtain ⟨ok,ok',truth⟩ := entailment_sound law he
          rw [Observation.theory_eq hp,Observation.theory_eq hq] at truth
          refine ⟨?_,?_⟩
          · rintro x (rfl | used)
            · exact prem ok
            · have eq := Option.some.inj (used.symm.trans hg)
              subst x
              exact input law (same role (.inr hg)) hq ok'
          · simpa only [FirstReading.Truth,← t.goal_iff,hg,Option.isSome_some,if_true,
              Option.getD_some] using truth

/-- Soundness.
Says: A Boolean reply witnesses a semantic answer on the supplied
RDF/XML inputs for either reading, even with failure reporting enabled.
Does not say: All admissible readings give the same answer. -/
theorem answered (law : cfg.policy.Allows o)
    (same : ∀ role, t.uses role → (m role).Matches (docs role))
    (hit : (cfg.inspect t (fun role => Material.observe r limits (m role))).answer other =
      .definite b) :
    r.Answers (I := fun _ => WfIri) (JointScope.vocab o) t docs b := by
  have result : (cfg.inspect t (fun role => Material.observe r limits (m role))).review.answer =
      some b := by
    generalize cfg.inspect t _ = report at hit ⊢
    cases h : report.parsing <;> cases other <;> cases e : report.review.answer <;>
      simp [MappingReport.answer,h,e,response] at hit ⊢
    exact hit
  exact ⟨_,selection law same result⟩

/-- Soundness.
Says: A matching judgement certifies the selected test with both
model obligations for entailments.
Does not say: A Boolean answer suffices to validate the label. -/
theorem validated (law : cfg.policy.Allows o)
    (same : ∀ role, t.uses role → (m role).Matches (docs role))
    (hit : (cfg.inspect t (fun role => Material.observe r limits (m role))).review.judge t =
      some true) :
    r.DLTask (I := fun _ => WfIri) (JointScope.vocab o) t docs
      (fun role => (Material.observe r limits (m role)).theory) := by
  have available (x : Review) (yes : x.judge t = some true) : ∃ b, x.answer = some b := by
    cases h : x.answer with
    | none => simp [Review.judge,h] at yes
    | some b => exact ⟨b,rfl⟩
  obtain ⟨_,ok⟩ := available _ hit
  refine ⟨(selection law same ok).1,?_⟩
  rw [review_eq] at hit
  exact (reading_sound law (fun _ _ _ h => Observation.theory_eq h) hit).mpr rfl

/-- Exclusion.
Says: Without an external failure Error rules out both Boolean answers
on this interpretation of the required documents, for any vocabulary.
Does not say: An externally reported failure excludes a reading. -/
theorem rejected {V : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D)
    (same : ∀ role, t.uses role → (m role).Matches (docs role))
    (bad : (cfg.inspect t (fun role => Material.observe r limits (m role))).answer none = .error)
    (b : Bool) : ¬ r.Answers (I := fun _ => WfIri) v t docs b :=
  (parsing_sound same ((error_iff ..).mp bad)).no_answer v b

variable {O : Purpose → DS.Ontology}

/-- Refinement.
Says: On an admissible selection, if all admissible readings agree
on the required theories, the response respects the failure and
truth conditions for that selection, including Unknown and Error.
Does not say: The mapping is functional or the checker complete. -/
theorem mapping_permitted (law : cfg.policy.Allows o)
    (same : ∀ role, t.uses role → (m role).Matches (docs role))
    (admitted : r.Question (I := fun _ => WfIri) (JointScope.vocab o) t docs O)
    (agree : ∀ A, r.Question (I := fun _ => WfIri) (JointScope.vocab o) t docs A →
      ∀ role, t.uses role → DS.Equivalent (JointScope.vocab o) (A role) (O role))
    (limits : Resolve.Limits) (failure : Option Failure) :
    ((cfg.inspect t (fun role => Material.observe r limits (m role))).answer failure).permitted
      (FirstReading.Truth (JointScope.vocab o) t O) failure := by
  cases failure with
  | some f =>
    apply (error_required _ _ _).mpr
    unfold MappingReport.answer
    split <;> rfl
  | none =>
    cases hit : (cfg.inspect t (fun role => Material.observe r limits (m role))).answer none with
    | error =>
      exact ((parsing_sound same ((error_iff ..).mp hit)).no_inputs
        (JointScope.vocab o) ⟨O,admitted⟩).elim
    | unknown => exact ⟨(unknown_iff _ _).mpr rfl,by simp⟩
    | definite b =>
      obtain ⟨A,read,truth⟩ := answered law same hit
      exact (sound_definite _ _).mpr
        (truth.trans (FirstReading.truth_equivalent (agree A read)))

/-- Conformance §3.1.2.
Says: A valid test and equivalent required readings exclude the
opposite Boolean response, including when the caller reports a failure.
Does not say: The recommended definite response is always returned. -/
theorem mapping_must (law : cfg.policy.Allows o)
    (same : ∀ role, t.uses role → (m role).Matches (docs role))
    (valid : r.DLTask (I := fun _ => WfIri) (JointScope.vocab o) t docs O)
    (agree : ∀ A, r.Question (I := fun _ => WfIri) (JointScope.vocab o) t docs A →
      ∀ role, t.uses role → DS.Equivalent (JointScope.vocab o) (A role) (O role))
    (limits : Resolve.Limits) (failure : Option Failure) :
    t.meetsMust ((cfg.inspect t (fun role => Material.observe r limits (m role))).answer failure) :=
  Conformance.Task.must_of_sound valid.2
    (mapping_permitted law same valid.1 agree limits failure).1

end Config
#print axioms Observation.theory_eq
#print axioms Config.selection
#print axioms Config.answered
#print axioms Config.validated
#print axioms Config.rejected
#print axioms Config.mapping_permitted
#print axioms Config.mapping_must
end L4Factoidal.OWL.CheckedStructure
