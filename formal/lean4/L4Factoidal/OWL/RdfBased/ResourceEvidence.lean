/-
One-sided clients for OWL 2 RDF-Based Semantics, Definitions 4.4 and 4.5.
They receive only the premise and optional conclusion. A missing proof
supplies no evidence of consistency or non-entailment. All accepted
answers work for every supplied datatype map and both tuple options.
-/
import L4Factoidal.OWL.RdfBased.LegacyTransfer
import L4Factoidal.OWL.RdfBased.EnumerationCheck
import L4Factoidal.OWL.RdfBased.ResourceClash
import L4Factoidal.OWL.RdfBased.PointCheck
import L4Factoidal.OWL.RdfBased.ImpossibleBodies
import L4Factoidal.OWL.RdfBased.RelationLaws
import L4Factoidal.OWL.RdfBased.PropertyLaws
import L4Factoidal.OWL.RdfBased.VocabularyCheck
import L4Factoidal.OWL.RdfBased.IdentityLaws
import L4Factoidal.OWL.RdfBased.WitnessCheck
import L4Factoidal.OWL.RdfBased.BooleanCheck
import L4Factoidal.OWL.RdfBased.OneOfCheck
import L4Factoidal.OWL.RdfBased.ChainCheck
import L4Factoidal.OWL.RdfBased.ExistentialCheck
import L4Factoidal.OWL.RdfBased.NominalCheck
import L4Factoidal.OWL.RdfBased.DerivedWitness

namespace L4Factoidal.OWL.RdfBased.ResourceEvidence
open L4Factoidal.RDF

inductive Evidence
  | rules | shared | enumeration | clash | point | implication | conflict | vocabulary
  | substitution | booleanClass | chain | oneOf | existential | nominal | derivedWitness
  deriving Repr, DecidableEq

def laws := ResourceLaw.relationLaws ++ ResourceLaw.propertyLaws ++
  ResourceLaw.differenceLaws ++ ResourceLaw.extensionLaws

def consequence (xs ys : List Triple) : Option Evidence :=
  if !SharedRestrictionCheck.resourceOnly xs || !SharedRestrictionCheck.resourceOnly ys then none
  else if SharedRestrictionCheck.check xs ys then some .shared
  else if Legacy.check 2 xs ys then some .rules
  else if ResourceLaw.check laws xs ys then some .implication
  else if VocabularyCheck.fromPremise xs ys then some .vocabulary
  else if ChainCheck.check xs ys then some .chain
  else if BooleanCheck.check xs ys then some .booleanClass
  else if OneOfCheck.check xs ys then some .oneOf
  else if WitnessCheck.check laws xs ys then some .substitution
  else if ExistentialCheck.check xs ys then some .existential
  else if NominalCheck.check xs ys then some .nominal
  else if DerivedWitness.fallback xs ys then some .derivedWitness
  else none

def contradiction (xs : List Triple) : Option Evidence :=
  if !SharedRestrictionCheck.resourceOnly xs then none
  else if EnumerationCheck.check xs then some .enumeration
  else if ResourceClash.check xs then some .clash
  else if ResourceLaw.refuted ResourceLaw.conflicts xs then some .conflict
  else if PointCheck.check xs then some .point
  else none

open SharedRestrictionCheck (resourceOnly graph2004)

private theorem route {p : Prop} {hit : Bool} {chosen proof : Evidence} {rest : Option Evidence}
    (ok : (if hit then some chosen else rest) = some proof)
    (accept : hit = true → p) (next : rest = some proof → p) : p := by
  split at ok
  · exact accept (by assumption)
  · exact next ok

/-- The proof routes use the same interpretation predicate for every
supplied datatype map and either choice of tuple support. -/
theorem positive {A : Type} (D : Rdf2004.Specification A) (multiple : Bool)
    {xs ys : List Triple}
    {proof : Evidence} (ok : consequence xs ys = some proof)
    (hx : resourceOnly xs = true) (hy : resourceOnly ys = true) :
    Rdf2004.Entails D multiple (· = graph2004 xs hx) (· = graph2004 ys hy) := by
  unfold consequence at ok
  split at ok
  · cases ok
  refine route ok (fun h => SharedRestrictionCheck.entails_resources D multiple h hx hy) ?_
  intro ok
  refine route ok (fun h => Legacy.entails D multiple (fuel := 2) h hx hy) ?_
  intro ok
  refine route ok (fun h => ResourceLaw.entails D multiple (laws := laws) h hx hy) ?_
  intro ok
  refine route ok (fun h => VocabularyCheck.fromPremise_sound D multiple h hx hy) ?_
  intro ok
  refine route ok (fun h => ChainCheck.entails D multiple h hx hy) ?_
  intro ok
  refine route ok (fun h => BooleanCheck.entails D multiple h hx hy) ?_
  intro ok
  refine route ok (fun h => OneOfCheck.entails D multiple h hx hy) ?_
  intro ok
  refine route ok (fun h => WitnessCheck.entails D multiple (laws := laws) h hx hy) ?_
  intro ok
  refine route ok (fun h => ExistentialCheck.entails D multiple h hx hy) ?_
  intro ok
  refine route ok (fun h => NominalCheck.entails D multiple h hx hy) ?_
  intro ok
  refine route ok (fun h => DerivedWitness.positive D multiple (Bool.and_eq_true_iff.mp h).2 hx hy) ?_
  intro ok
  cases ok

theorem inconsistent {A : Type} (D : Rdf2004.Specification A) (multiple : Bool)
    {xs : List Triple} {proof : Evidence} (ok : contradiction xs = some proof)
    (hx : resourceOnly xs = true) :
    ¬ Rdf2004.Consistent D multiple (· = graph2004 xs hx) := by
  unfold contradiction at ok
  split at ok
  · contradiction
  split at ok
  · exact EnumerationCheck.inconsistent D multiple (by assumption) hx
  split at ok
  · exact ResourceClash.inconsistent D multiple (by assumption) hx
  split at ok
  · exact ResourceLaw.inconsistent D multiple (patterns := ResourceLaw.conflicts) (by assumption) hx
  split at ok
  · exact PointCheck.inconsistent D multiple (by assumption) hx
  · contradiction

/-- The route and the answer depend only on the set of premise
and conclusion triples. No enumeration order is part of the input. -/
theorem consequence_congr {xs xs' ys ys' : List Triple}
    (source : ∀ t, t ∈ xs ↔ t ∈ xs') (target : ∀ t, t ∈ ys ↔ t ∈ ys') :
    consequence xs ys = consequence xs' ys' := by
  unfold consequence
  rw [Legacy.resource_congr source, Legacy.resource_congr target,
    SharedRestrictionCheck.check_congr source target, Legacy.check_congr 2 source target,
    ResourceLaw.check_congr laws source target, VocabularyCheck.fromPremise_congr source target,
    ChainCheck.check_congr source target, BooleanCheck.check_congr source target,
    OneOfCheck.check_congr source target, WitnessCheck.check_congr laws source target,
    ExistentialCheck.check_congr source target, NominalCheck.check_congr source target,
    DerivedWitness.fallback_congr source target]

theorem contradiction_congr {xs xs' : List Triple} (same : ∀ t, t ∈ xs ↔ t ∈ xs') :
    contradiction xs = contradiction xs' := by
  unfold contradiction
  rw [Legacy.resource_congr same, EnumerationCheck.check_congr same,
    ResourceClash.check_congr same, ResourceLaw.refuted_congr _ same, PointCheck.check_congr same]

#print axioms consequence_congr
#print axioms contradiction_congr
#print axioms positive
#print axioms inconsistent

def check (xs : List Triple) (goal : Option (List Triple)) : Option Evidence :=
  match goal with
  | none => contradiction xs
  | some ys => consequence xs ys

end L4Factoidal.OWL.RdfBased.ResourceEvidence
