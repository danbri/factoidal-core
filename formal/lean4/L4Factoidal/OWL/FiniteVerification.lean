/-
Additional evidence on a written axiom closure for OWL 2 Direct
Semantics. Each constructor records exactly what was checked. Nothing
in this file observes a catalogue, expected polarity or test identifier.
-/
import L4Factoidal.OWL.FiniteProposal
import L4Factoidal.OWL.FiniteEdgeProposal
import L4Factoidal.OWL.SharedSuccessorClash
import L4Factoidal.OWL.UnionClash
import L4Factoidal.OWL.NominalClauseClash
import L4Factoidal.OWL.ImpliedClash
import L4Factoidal.OWL.DifferentCheck
import L4Factoidal.OWL.RangeCheck
import L4Factoidal.OWL.SuccessorCheck
import L4Factoidal.OWL.SuccessorPathCheck
import L4Factoidal.OWL.CardinalBoundsCheck
import L4Factoidal.OWL.DisjointBoundsCheck
import L4Factoidal.OWL.DisjointBoundsWitness
import L4Factoidal.OWL.NominalRelationCheck
import L4Factoidal.OWL.FunctionalEquivalenceCheck
import L4Factoidal.OWL.BooleanClassCheck
import L4Factoidal.OWL.SelfClash
import L4Factoidal.OWL.EdgeClash
import L4Factoidal.OWL.ObjectBoundClash
import L4Factoidal.OWL.MembershipCheck
import L4Factoidal.OWL.ChainAssertionCheck

namespace L4Factoidal.OWL.Verification
open Struct

inductive Evidence (xs : List Axiom) : Option (List Axiom) → Type where
  | model (hit : Finite.Witness xs none) : Evidence xs none
  | edgeModel (hit : Finite.Witness xs none) : Evidence xs none
  | sharedClash (h : SharedSuccessorClash.check xs = true) : Evidence xs none
  | unionClash (h : UnionClash.check xs = true) : Evidence xs none
  | nominalClash (h : NominalClauseClash.check xs = true) : Evidence xs none
  | clash (h : ImpliedClash.check xs = true) : Evidence xs none
  | selfClash (h : SelfClash.check xs = true) : Evidence xs none
  | edgeClash (h : EdgeClash.check xs = true) : Evidence xs none
  | boundClash (h : ObjectBoundClash.check xs = true) : Evidence xs none
  | successor {ys} (h : SuccessorCheck.check xs ys = true) : Evidence xs (some ys)
  | path {ys} (h : SuccessorPathCheck.check xs ys = true) : Evidence xs (some ys)
  | different {ys} (h : DifferentCheck.check xs ys = true) : Evidence xs (some ys)
  | range {ys} (h : RangeCheck.check xs ys = true) : Evidence xs (some ys)
  | bounds {ys} (h : CardinalBoundsCheck.check xs ys = true) : Evidence xs (some ys)
  | sumBounds {ys} (h : DisjointBoundsCheck.check xs ys = true) : Evidence xs (some ys)
  | separate {ys} (h : DisjointBoundsWitness.check xs ys = true) : Evidence xs (some ys)
  | nominalRelation {ys} (h : NominalRelationCheck.check xs ys = true) : Evidence xs (some ys)
  | functionalEquivalence {ys} (h : FunctionalEquivalenceCheck.check xs ys = true) : Evidence xs (some ys)
  | propositional {ys} (h : BooleanClassCheck.check xs ys = true) : Evidence xs (some ys)
  | membership {ys} (h : MembershipCheck.check xs ys = true) : Evidence xs (some ys)
  | chain {ys} (h : ChainAssertionCheck.check xs ys = true) : Evidence xs (some ys)
  | edgeCountermodel {ys} (hit : Finite.Witness xs (some ys)) : Evidence xs (some ys)
  | countermodel {ys} (hit : Finite.Witness xs (some ys)) : Evidence xs (some ys)

variable {xs ys : List Axiom} {goal : Option (List Axiom)}

def Evidence.answer : Evidence xs goal → Bool
  | .model .. | .edgeModel .. | .successor .. | .path .. | .different .. | .range .. | .bounds ..
  | .membership .. | .chain ..
  | .propositional .. | .sumBounds .. | .nominalRelation .. | .functionalEquivalence .. => true
  | .edgeCountermodel .. | .clash .. | .selfClash .. | .edgeClash .. | .boundClash .. | .countermodel ..
  | .sharedClash .. | .unionClash .. | .nominalClash .. | .separate .. => false

def Evidence.objects : Evidence xs goal → Option Nat
  | .model hit | .edgeModel hit => some (hit.n + 1)
  | .countermodel hit | .edgeCountermodel hit => some (hit.n + 1)
  | _ => none

def Evidence.description : Evidence xs goal → String
  | .edgeModel .. => "L4Factoidal.OWL.Finite.EdgeProposal.model"
  | .edgeCountermodel .. => "L4Factoidal.OWL.Finite.EdgeProposal.countermodel"
  | .model .. => "L4Factoidal.OWL.Finite.model"
  | .sharedClash .. => "L4Factoidal.OWL.SharedSuccessorClash.check"
  | .unionClash .. => "L4Factoidal.OWL.UnionClash.check"
  | .nominalClash .. => "L4Factoidal.OWL.NominalClauseClash.check"
  | .clash .. => "L4Factoidal.OWL.ImpliedClash.check"
  | .selfClash .. => "L4Factoidal.OWL.SelfClash.check"
  | .edgeClash .. => "L4Factoidal.OWL.EdgeClash.check"
  | .boundClash .. => "L4Factoidal.OWL.ObjectBoundClash.check"
  | .successor .. => "L4Factoidal.OWL.SuccessorCheck.check"
  | .path .. => "L4Factoidal.OWL.SuccessorPathCheck.check"
  | .different .. => "L4Factoidal.OWL.DifferentCheck.check"
  | .range .. => "L4Factoidal.OWL.RangeCheck.check"
  | .bounds .. => "L4Factoidal.OWL.CardinalBoundsCheck.check"
  | .sumBounds .. => "L4Factoidal.OWL.DisjointBoundsCheck.check"
  | .separate .. => "L4Factoidal.OWL.DisjointBoundsWitness.check"
  | .nominalRelation .. => "L4Factoidal.OWL.NominalRelationCheck.check"
  | .functionalEquivalence .. => "L4Factoidal.OWL.FunctionalEquivalenceCheck.check"
  | .propositional .. => "L4Factoidal.OWL.BooleanClassCheck.check"
  | .membership .. => "L4Factoidal.OWL.MembershipCheck.check"
  | .chain .. => "L4Factoidal.OWL.ChainAssertionCheck.check"
  | .countermodel .. => "L4Factoidal.OWL.Finite.countermodel"

variable {V : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D)

theorem consistency_sound (e : Evidence xs none) :
    e.answer = true ↔ DS.Satisfiable v (fun a => a ∈ xs) := by
  cases e with
  | model hit | edgeModel hit => exact iff_of_true rfl (hit.consistent v)
  | selfClash h => exact iff_of_false Bool.false_ne_true (SelfClash.sound v h)
  | edgeClash h => exact iff_of_false Bool.false_ne_true (EdgeClash.sound v h)
  | boundClash h => exact iff_of_false Bool.false_ne_true (ObjectBoundClash.sound v h)
  | sharedClash h => exact iff_of_false Bool.false_ne_true (SharedSuccessorClash.sound v h)
  | unionClash h => exact iff_of_false Bool.false_ne_true (UnionClash.sound v h)
  | nominalClash h => exact iff_of_false Bool.false_ne_true (NominalClauseClash.sound v h)
  | clash h => exact iff_of_false Bool.false_ne_true (ImpliedClash.sound v h)

theorem entailment_sound (e : Evidence xs (some ys)) (scope : ∀ a ∈ ys, DS.Scope.axiom v a) :
    e.answer = true ↔ DS.Entails v (fun a => a ∈ xs) (fun a => a ∈ ys) := by
  cases e with
  | successor h => exact iff_of_true rfl (SuccessorCheck.sound v h)
  | path h => exact iff_of_true rfl (SuccessorPathCheck.sound v h)
  | different h => exact iff_of_true rfl (DifferentCheck.sound v h)
  | range h => exact iff_of_true rfl (RangeCheck.sound v h)
  | bounds h => exact iff_of_true rfl (CardinalBoundsCheck.sound v h)
  | sumBounds h => exact iff_of_true rfl (DisjointBoundsCheck.sound v h)
  | separate h => exact iff_of_false Bool.false_ne_true (DisjointBoundsWitness.sound v h)
  | nominalRelation h => exact iff_of_true rfl (NominalRelationCheck.sound v h)
  | functionalEquivalence h => exact iff_of_true rfl (FunctionalEquivalenceCheck.sound v h)
  | propositional h => exact iff_of_true rfl (BooleanClassCheck.sound v h)
  | membership h => exact iff_of_true rfl (MembershipCheck.sound v h)
  | chain h => exact iff_of_true rfl (ChainAssertionCheck.sound v h)
  | countermodel hit | edgeCountermodel hit => exact iff_of_false Bool.false_ne_true (hit.negative v scope)

/-- Search order does not change the proposition established by a
given certificate. Nothing follows from exhausting the search. -/
def solve (limits : Finite.Limits) (xs : List Axiom) :
    (goal : Option (List Axiom)) → Option (Evidence xs goal)
  | none =>
    if h : ImpliedClash.check xs then some (.clash h)
    else if h : SelfClash.check xs then some (.selfClash h)
    else if h : EdgeClash.check xs then some (.edgeClash h)
    else if h : ObjectBoundClash.check xs then some (.boundClash h)
    else if h : SharedSuccessorClash.check xs then some (.sharedClash h)
    else if h : UnionClash.check xs then some (.unionClash h)
    else if h : NominalClauseClash.check xs then some (.nominalClash h)
    else (Finite.search limits xs none <|> Finite.propose limits xs none).map .model <|>
      (Finite.proposeEdges limits xs none).map .edgeModel
  | some ys =>
    if h : DifferentCheck.check xs ys then some (.different h)
    else if h : RangeCheck.check xs ys then some (.range h)
    else if h : SuccessorCheck.check xs ys then some (.successor h)
    else if h : SuccessorPathCheck.check xs ys then some (.path h)
    else if h : CardinalBoundsCheck.check xs ys then some (.bounds h)
    else if h : BooleanClassCheck.check xs ys then some (.propositional h)
    else if h : DisjointBoundsCheck.check xs ys then some (.sumBounds h)
    else if h : DisjointBoundsWitness.check xs ys then some (.separate h)
    else if h : NominalRelationCheck.check xs ys then some (.nominalRelation h)
    else if h : FunctionalEquivalenceCheck.check xs ys then some (.functionalEquivalence h)
    else if h : MembershipCheck.check xs ys then some (.membership h)
    else if h : ChainAssertionCheck.check xs ys then some (.chain h)
    else (Finite.search limits xs (some ys) <|> Finite.propose limits xs (some ys)).map .countermodel <|>
      (Finite.proposeEdges limits xs (some ys)).map .edgeCountermodel

#print axioms consistency_sound
#print axioms entailment_sound
#print axioms solve
end L4Factoidal.OWL.Verification
