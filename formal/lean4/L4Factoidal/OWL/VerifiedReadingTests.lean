import L4Factoidal.OWL.VerifiedReading

/-! Controls for the two directions of Conformance §3.1.2. A response
can have the requested polarity even on a semantically invalid test. -/
namespace L4Factoidal.OWL.Mapping.Resolve.Verified.ReadingTests
open L4Factoidal.RDF Struct Conformance Profiles.Identification

private def a : WfIri := ⟨"urn:reading:a",rfl⟩
private def impossible : Axiom := .classAssertion [] (.cls DS.nothing) (.named a)
private def empty : DS.Ontology := fun _ => False
private def clash : DS.Ontology := fun ax => ax = impossible

variable {V : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D)

private theorem no_model : ¬ DS.Satisfiable v clash := by
  rw [DS.satisfiable_iff_satisfied]
  rintro ⟨_,_,I,h⟩
  apply I.nothing (I.named a)
  simpa only [impossible, DS.Interpretation.holds, DS.Interpretation.expr,
    DS.Interpretation.individual] using h impossible rfl

private theorem model : DS.Satisfiable v empty := by
  rw [DS.satisfiable_iff_satisfied]
  exact ⟨_,_,SingletonWitness.witness v,fun _ h => h.elim⟩

private def vacuous : Purpose → DS.Ontology
  | .premise => clash
  | _ => empty

private def refutable : Purpose → DS.Ontology
  | .nonConclusion => clash
  | _ => empty

theorem vacuous_entailment :
    DS.Entails v (vacuous .premise) (vacuous .conclusion) ∧
    ¬ Task.ValidReading v .positive vacuous :=
  ⟨fun o d I h => (no_model v ⟨o,d,I,h⟩).elim, fun h => no_model v h.1⟩

theorem inconsistent_nonconclusion :
    ¬ DS.Entails v (refutable .premise) (refutable .nonConclusion) ∧
    ¬ Task.ValidReading v .negative refutable :=
  ⟨fun ent => no_model v (Task.satisfiable_of_entails v (model v) ent),
    fun h => no_model v h.2.1⟩

theorem empty_positive : Task.ValidReading v .positive (fun _ => empty) :=
  (Task.positive_iff v _).mpr ⟨model v, DS.entails_refl v empty⟩

-- An unresolved import cannot be used as the side certificate.
#guard (check {} { imports := [a] } none).answer.isNone
#guard (check {} {} (some { imports := [a] })).answer.isNone

-- One family of roles supports both tasks. The positive goal is empty,
-- while the non-conclusion has a model but fails in another interpretation.
private def premise : Ontology := {}
private def goal : Ontology := { axioms :=
  [.sameIndividual [] [.named a,.named ⟨"urn:reading:b",rfl⟩]] }
private def inputs : Purpose → DS.Ontology
  | .nonConclusion => goal.written.axioms
  | _ => premise.written.axioms

open RdfBased.JointDatatypes in
theorem both (o : Options) :
    Task.ValidReading (DL.allNames (direct o)) .positive inputs ∧
    Task.ValidReading (DL.allNames (direct o)) .negative inputs := by
  constructor
  · exact joint_positive (p := premise) (q := premise) (limits := {}) o
      rfl rfl rfl rfl (retains_entailment _ (by decide +kernel))
      (retains_consistency _ (by decide +kernel))
  · exact joint_negative (p := premise) (q := goal) (limits := {}) o
      rfl rfl rfl rfl (retains_entailment _ (by decide +kernel))
      (retains_consistency _ (by decide +kernel))

open RdfBased.JointDatatypes in
theorem consistency_labels (o : Options) :
    Task.ValidReading (DL.allNames (direct o)) .consistency inputs ∧
    ¬ Task.ValidReading (DL.allNames (direct o)) .inconsistency inputs := by
  have cert := joint_consistency_iff (p := premise) (limits := {}) (input := inputs)
    (b := true) o (JointScope.of_check o rfl) rfl (by
      intro clash
      have ok : (Direct.consistency premise).answer = some true := by decide +kernel
      rw [clash] at ok
      contradiction)
    (retains_consistency _ (by decide +kernel))
  exact ⟨cert.1.mpr rfl,fun h => Bool.false_ne_true (cert.2.mp h).symm⟩

#print axioms consistency_labels
#print axioms both
#print axioms vacuous_entailment
#print axioms inconsistent_nonconclusion
#print axioms empty_positive
end L4Factoidal.OWL.Mapping.Resolve.Verified.ReadingTests
