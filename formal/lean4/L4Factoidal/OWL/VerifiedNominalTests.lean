/-
OWL 2 Direct Semantics and Conformance §3.1.2.4 (2012).
Connect the independent structural reading of WebOnt-description-logic-909
to the general checker. No case identifier is an input to that checker.
The RDF/XML replay remains an executable test of the structural reading.
-/
import L4Factoidal.OWL.NominalWitnessTests
import L4Factoidal.OWL.FiniteVerification
import L4Factoidal.OWL.ConformanceSpec

namespace L4Factoidal.OWL.NominalWitness.Tests
open Struct Conformance

variable {V : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D)
    {xs : List Axiom}

include v in
/-- Either sound certificate of consistency or inconsistency would
determine the answer. The independent model rules out inconsistency.
The model size in the report is also forced. -/
theorem certificate (same : ∀ a, a ∈ xs ↔ a ∈ premise)
    (e : Verification.Evidence xs none) :
    e.answer = true ∧ e.objects = some 1 := by
  have sat : DS.Satisfiable v (fun a => a ∈ xs) := by
    rw [show (fun a => a ∈ xs) = (fun a => a ∈ premise) from
      funext fun a => propext (same a)]
    exact consistent v
  have ans := (Verification.consistency_sound v e).mpr sat
  refine ⟨ans, ?_⟩
  cases e with
  | clash _ | selfClash _ | edgeClash _ | boundClash _ | sharedClash _
  | unionClash _ | nominalClash _ | inverseClash _ | transferClash _ | fillersClash _
  | coverClash _ | domainClash _ | finiteClash _ | productClash _ => contradiction
  | productModel h =>
    obtain ⟨Obj,Data,I,model,x,y,diff⟩ := ProductCardinalityCheck.consistent_nontrivial v h
    rw [show (fun a => a ∈ xs) = (fun a => a ∈ premise) from
      funext fun a => propext (same a)] at model
    exact (diff ((singleton v I model).elim x y)).elim
  | model hit | edgeModel hit | fillerModel hit =>
    have ok := hit.accepts
    rw [hit.model.accepts_congr same] at ok
    have one := singleton v (hit.model.interpret v)
      ((hit.model.interpret v).satisfies_model (hit.model.satisfies v ok))
    have z : hit.n = 0 := by
      apply Classical.byContradiction
      intro hn
      have eq := one.elim ⟨0, by omega⟩ ⟨1, by omega⟩
      have : 0 = 1 := congrArg Fin.val eq
      contradiction
    change some (hit.n + 1) = some 1
    rw [z]

/-- A sound Boolean answer and the catalogue polarity cannot both
hold for this structural premise. Unknown is not a Boolean answer. -/
theorem incompatible {b : Bool} {failure : Option Failure}
    (sound : (Answer.definite b).meetsMust
      (DS.Satisfiable v (fun a => a ∈ premise)) failure) :
    ¬ Task.inconsistency.meetsMust (.definite b) := by
  cases b with
  | false => exact (sound.2.2 rfl (consistent v)).elim
  | true => exact fun h => h rfl

private def observed (ys : List Axiom) :=
  (Verification.solve {} ys none).map fun e => (e.answer, e.objects)

#guard observed premise == some (true, some 1)
#guard observed (premise.reverse ++ premise) == some (true, some 1)
#guard observed (.classAssertion [] (.cls finite) sole :: premise) != some (true, some 1)

#print axioms certificate
#print axioms incompatible

end L4Factoidal.OWL.NominalWitness.Tests
