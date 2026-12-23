/-
OWL 2 Conformance §§3.1.2.1–4 and 4. Exercise the reduction on
an empty premise and on an anonymous individual in owl:Nothing.
-/
import L4Factoidal.OWL.DirectConsistencyReduction
import L4Factoidal.OWL.EmptyWitness

namespace L4Factoidal.OWL.DS.ReductionTests
open Conformance Profiles.Identification

variable {V : Type} {D : DatatypeMap V} (v : Vocabulary D)

private def empty : Ontology := fun _ => False
private def inputs (P : Ontology) : Purpose → Ontology
  | .premise | .input => P
  | .conclusion | .nonConclusion => inconsistentTarget

private theorem consistent : Task.ValidReading v .consistency (inputs empty) :=
  ⟨_, _, EmptyWitness.interpretation v, fun _ => .anon "", fun _ h => False.elim h⟩

/-- An empty premise has a model. The reduced answer is False in both
editions. The target cannot itself serve as a catalogue non-conclusion. -/
theorem empty_premise :
    ¬ Entails v empty inconsistentTarget ∧
    ¬ FirstEdition.Entails v empty inconsistentTarget ∧
    ¬ Task.ValidReading v .negative (inputs empty) := by
  have no := (Task.consistency_iff v (inputs empty) (target_unsatisfiable v)).mp (consistent v)
  refine ⟨no, ?_, fun bad => target_unsatisfiable v bad.2.1⟩
  have names : FirstEdition.NamesIn v empty := by
    rintro _ ⟨_, bad, _⟩
    exact False.elim bad
  exact fun h => no ((FirstEdition.reduction_agreement v names).mp h)

private def clash : Ontology :=
  fun a => a = .classAssertion [] (.cls nothing) (.anon "x")

/-- No assignment of the anonymous individual can satisfy this
premise. The reduced answer is True, while an ordinary positive
entailment test would require consistency. -/
theorem impossible_premise (bound : v.individuals (.anon "x")) :
    (∀ a, clash a → Scope.axiom v a) ∧
    Answer.meetsMust (Entails v clash inconsistentTarget) none (.definite true) ∧
    ¬ Task.ValidReading v .positive (inputs clash) := by
  constructor
  · rintro a (rfl : a = .classAssertion [] (.cls nothing) (.anon "x"))
    simp only [Scope.axiom, Scope.expr]
    exact ⟨v.hasNothing, bound⟩
  have bad : ¬ Satisfiable v clash := by
    rintro ⟨o, d, I, σ, h⟩
    have atX := h (.classAssertion [] (.cls nothing) (.anon "x")) rfl
    simp only [Interpretation.holds, Interpretation.expr] at atX
    exact I.nothing (σ "x") atX
  exact ⟨(Task.reduced_expected_iff v (inputs clash) (t := .inconsistency) rfl
    (target_unsatisfiable v)).mp bad, fun valid => bad valid.1⟩

/-- With no failure, an inconclusive answer meets the mandatory
clauses only. A recorded failure rules it out and requires Error,
even if a definite answer would have had the expected polarity. -/
theorem failures (f : Failure) (a : Answer) :
    Answer.unknown.meetsMust (Entails v empty inconsistentTarget) none ∧
    ¬ Task.consistency.asEntailment.meetsShould .unknown ∧
    (a.meetsMust (Entails v empty inconsistentTarget) (some f) ↔ a = .error) := by
  have answer := Task.reduced_response_iff v (inputs empty) (t := .consistency) rfl
    (consistent v) (target_unsatisfiable v)
  refine ⟨(answer none .unknown).mpr ⟨by simp, by simp [Task.meetsMust]⟩,
    by simp [Task.meetsShould], ?_⟩
  apply (answer (some f) a).trans
  exact ⟨fun h => h.1 (by simp), fun h => ⟨fun _ => h, by
    subst a
    simp [Task.meetsMust]⟩⟩

#print axioms empty_premise
#print axioms impossible_premise
#print axioms failures

end L4Factoidal.OWL.DS.ReductionTests
