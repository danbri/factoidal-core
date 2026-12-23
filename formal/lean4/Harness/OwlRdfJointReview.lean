/-
OWL 2 RDF-Based catalogue replay at the joint 33-name datatype map.
All methods receive parsed graphs only. Witnesses use XmlPair. The
clash and consequence theorems do not require witness construction.
The parser and the execution of the replays remain implementation steps.
-/
import Harness.OwlRdfReplay
import L4Factoidal.OWL.RdfBased.ResourceModels
import L4Factoidal.OWL.RdfBased.KeyListModel
import L4Factoidal.OWL.RdfBased.DataKeyModel
import L4Factoidal.OWL.RdfBased.DataGroupModel
import L4Factoidal.OWL.RdfBased.ScopedKeyModel
import L4Factoidal.OWL.RdfBased.LiteralAliasCheck
import L4Factoidal.OWL.RdfBased.EnumerationListCounter
import L4Factoidal.OWL.RdfBased.DistinctClasses
import L4Factoidal.OWL.RdfBased.DisjointComplement
import L4Factoidal.OWL.RdfBased.JointRestrictionCheck
import L4Factoidal.OWL.RdfBased.MaximumCheck
import L4Factoidal.OWL.RdfBased.MaximumModelCheck
import L4Factoidal.OWL.RdfBased.MinimumModelCheck
import L4Factoidal.OWL.RdfBased.OpenEnumerationCheck
import L4Factoidal.OWL.RdfBased.OpposedConclusion
import L4Factoidal.OWL.RdfBased.OpposedTailCheck
import L4Factoidal.OWL.RdfBased.ExactModelCheck
import L4Factoidal.OWL.RdfBased.UnitModelCheck
import L4Factoidal.OWL.RdfBased.BlankKeyModel
import L4Factoidal.OWL.RdfBased.InverseMaximumCheck
import L4Factoidal.OWL.RdfBased.SharedValueCheck
import L4Factoidal.OWL.RdfBased.DistinctMaximum
import L4Factoidal.OWL.RdfBased.DataClashCheck
import L4Factoidal.OWL.RdfBased.ByteRangeCheck
import L4Factoidal.OWL.RdfBased.InverseSingletonCheck
import L4Factoidal.OWL.RdfBased.CardinalityAugment
import L4Factoidal.OWL.RdfBased.DistinctRequirementsCheck
import L4Factoidal.OWL.RdfBased.LocalMaximumCheck
import L4Factoidal.OWL.RdfBased.AssertedMembershipCheck
import L4Factoidal.OWL.RdfBased.XmlFunctionCheck
import L4Factoidal.OWL.RdfBased.FiniteGrowthCheck
import L4Factoidal.OWL.RdfBased.ProductCardinalityCheck
import L4Factoidal.OWL.RdfBased.JointRangeCheck
import L4Factoidal.OWL.RdfBased.IntegerRangeCounter
import L4Factoidal.OWL.RdfBased.SomeValuesCounter
import L4Factoidal.OWL.RdfBased.AllValuesCounter
import L4Factoidal.OWL.RdfBased.NoOntologyCounter
import L4Factoidal.OWL.RdfBased.QualifiedModel
import L4Factoidal.OWL.RdfBased.SingletonCounter

namespace OwlRdfJointReview
open L4Factoidal.OWL.RdfBased L4Factoidal.RDF OwlRdfReplay

private def label : ResourceModels.Method → String
  | .alias => "joint model"
  | .expanded => "joint expanded model"
  | .disjoint => "joint disjoint model"
  | .emptyRange => "joint empty property model"
  | .emptyRole => "joint empty restriction model"
  | .additional => "joint additional model"
  | .restriction => "joint restriction model"
  | .classList => "joint class list model"
  | .openList => "joint open list model"
  | .propertyList => "joint property list model"
  | .mixedList => "joint mixed list model"
  | .enumerationList => "joint enumeration list model"
  | .distinctList => "joint distinct list model"
  | .singleton => "joint singleton model"
  | .ternaryList => "joint ternary class model"
  | .roleList => "joint disjoint property model"
  | .linkedList => "joint collection restriction model"
  | .ontology => "joint ontology links model"

/- Every projected inconsistency method must supply the same two
proofs before the harness can use its answer. Keep the implementation
order and the names used by the audit outside the specification. -/
open Spec2004

private def Refuted (xs : List Triple) : Prop :=
  ∀ (o : JointDatatypes.Options) (iri : WfIri → Prop) (tag : String → Prop)
    (r : Reading) (multiple : Bool),
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
      ¬ Rdf2004.Consistent (JointDatatypes.rdf o iri tag r) multiple (· = g)

private structure Refutation where
  name : String
  check : List Triple → Bool
  congr : ∀ {xs ys}, (∀ t, t ∈ xs ↔ t ∈ ys) → check xs = check ys
  sound : ∀ {xs}, check xs = true → Refuted xs

private def refutations : List Refutation := [
  ⟨"joint datatype clash", JointRestrictionCheck.check,
    JointRestrictionCheck.check_congr, fun ok o iri tag r b => JointRestrictionCheck.sound o iri tag r b ok⟩,
  ⟨"joint zero maximum", MaximumCheck.clash,
    MaximumCheck.clash_congr, fun ok o iri tag r b => MaximumCheck.clash_sound o iri tag r b ok⟩,
  ⟨"joint shared value clash", SharedValueCheck.clash,
    SharedValueCheck.clash_congr, fun ok o iri tag r b => SharedValueCheck.clash_sound o iri tag r b ok⟩,
  ⟨"joint distinct fillers", DistinctMaximum.clash,
    DistinctMaximum.clash_congr, fun ok o iri tag r b => DistinctMaximum.clash_sound o iri tag r b ok⟩,
  ⟨"joint inverse maximum", InverseMaximumCheck.clash,
    InverseMaximumCheck.clash_congr, fun ok o iri tag r b => InverseMaximumCheck.clash_sound o iri tag r b ok⟩,
  ⟨"joint data clash", DataClashCheck.check,
    DataClashCheck.check_congr, fun ok o iri tag r b => DataClashCheck.sound o iri tag r b ok⟩,
  ⟨"joint functional strings", DataClashCheck.functional,
    DataClashCheck.functional_congr, fun ok o iri tag r b => DataClashCheck.functional_sound o iri tag r b ok⟩,
  ⟨"joint integer capacity", ByteRangeCheck.clash,
    ByteRangeCheck.clash_congr, fun ok o iri tag r b => ByteRangeCheck.clash_sound o iri tag r b ok⟩,
  ⟨"joint inverse singleton", InverseSingletonCheck.clash,
    InverseSingletonCheck.clash_congr, fun ok o iri tag r b => InverseSingletonCheck.clash_sound o iri tag r b ok⟩,
  ⟨"joint cardinality comparison", CardinalityAugment.clash,
    CardinalityAugment.clash_congr, fun ok o iri tag r b => CardinalityAugment.clash_sound o iri tag r b ok⟩,
  ⟨"joint disjoint requirements", DistinctRequirementsCheck.clash,
    DistinctRequirementsCheck.clash_congr, fun ok o iri tag r b => DistinctRequirementsCheck.clash_sound o iri tag r b ok⟩,
  ⟨"joint local maximum", LocalMaximumCheck.clash,
    LocalMaximumCheck.clash_congr, fun ok o iri tag r b => LocalMaximumCheck.clash_sound o iri tag r b ok⟩,
  ⟨"joint asserted membership", AssertedMembershipCheck.clash,
    AssertedMembershipCheck.clash_congr, fun ok o iri tag r b => AssertedMembershipCheck.clash_sound o iri tag r b ok⟩,
  ⟨"joint functional XML", XmlFunctionCheck.clash,
    XmlFunctionCheck.clash_congr, fun ok o iri tag r b => XmlFunctionCheck.clash_sound o iri tag r b ok⟩,
  ⟨"joint finite growth", FiniteGrowthCheck.clash,
    FiniteGrowthCheck.clash_congr, fun ok o iri tag r b => FiniteGrowthCheck.clash_sound o iri tag r b ok⟩,
  ⟨"joint inverse product", ProductCardinalityCheck.clash,
    ProductCardinalityCheck.clash_congr, fun ok o iri tag r b => ProductCardinalityCheck.clash_sound o iri tag r b ok⟩]

private def firstProof (xs : List Triple) : List Refutation → Option String
  | [] => none
  | method :: rest => if method.check xs then some method.name else firstProof xs rest

private theorem firstProof_congr {xs ys : List Triple} (same : ∀ t, t ∈ xs ↔ t ∈ ys)
    (methods : List Refutation) : firstProof xs methods = firstProof ys methods := by
  induction methods with
  | nil => rfl
  | cons m ms ih => rw [firstProof,firstProof,m.congr same,ih]

private theorem firstProof_sound {xs : List Triple} {name : String} {methods : List Refutation}
    (hit : firstProof xs methods = some name) : Refuted xs := by
  induction methods with
  | nil => contradiction
  | cons m ms ih =>
    rw [firstProof] at hit
    split at hit
    · exact m.sound (by assumption)
    · exact ih hit

#print axioms firstProof_congr
#print axioms firstProof_sound

/-- Each method has separate soundness and set invariance theorems.
For mixed inputs, require existence of a preimage and a result for all
RDF 2004 readings. The order selects one explanation per task. -/
def jointCheck (xs : List Triple) (goal : Option (List Triple)) : Option Evidence := do
  let resource := SharedRestrictionCheck.resourceOnly xs
  let absent := xs.all FirstOmission.absent
  let first := xs.any fun t => t.p == L4Factoidal.RDFS.rdfFirst
  match goal with
  | none =>
    if resource then
      if let some method := ResourceModels.collection xs then
        if xs.any (fun t => t.p == L4Factoidal.RDFS.rdfFirst || t.p == L4Factoidal.RDFS.rdfRest) then
          return .collection (label method)
        return .witness (label method)
      if absent then
        if let some method := ResourceModels.find xs then return .witness (label method)
    else
      if let some proof := firstProof xs refutations then return .derivation proof true
      if absent && MaximumModelCheck.check xs then return .witness "joint maximum model" true
      if absent && QualifiedModelCheck.check xs then return .witness "joint qualified model" true
      if absent && ExactModelCheck.check xs then return .witness "joint exact model" true
      if KeyListCheck.check xs then return .collection "joint key model" false true
      if absent && AliasJointData.check xs then return .witness "joint literal model" true
      if absent && LiteralAliasCheck.check xs then return .witness "joint literal alias model" true
      if DataKeyCheck.check xs then
        if xs.any (fun t => t.p == L4Factoidal.RDFS.rdfFirst || t.p == L4Factoidal.RDFS.rdfRest) then
          return .collection "joint data key model" false true
        return .witness "joint data key model" true
      if MinimumModelCheck.check xs then
        if xs.any (fun t => t.p == L4Factoidal.RDFS.rdfFirst || t.p == L4Factoidal.RDFS.rdfRest) then
          return .collection "joint minimum model" false true
        if absent then return .witness "joint minimum model" true
      if UnitModelCheck.check xs then
        if xs.any (fun t => t.p == L4Factoidal.RDFS.rdfFirst || t.p == L4Factoidal.RDFS.rdfRest) then
          return .collection "joint unit model" false true
        if absent then return .witness "joint unit model" true
      if absent && BlankKeyModel.check xs then return .witness "joint blank key model" true
      if first && OpenEnumeration.checkGraph (.ofList xs) then
        return .collection "joint open enumeration model" false true
      if first && DataGroupModelCheck.check xs then
        return .collection "joint disjoint data model" false true
      if OpposedCheck.checkGraph (.ofList xs) then
        if first then return .collection "joint opposed model" false true
        if absent then return .witness "joint opposed model" true
  | some ys =>
    let resources := resource && SharedRestrictionCheck.resourceOnly ys
    if resources && JointRangeCheck.check xs ys then return .derivation "joint range"
    if resources && absent && IntegerRangeCounter.check xs ys then
      return .witness "joint integer range countermodel"
    if resources && absent && SomeValuesCounter.check xs ys then
      return .witness "joint existential countermodel"
    if resources && absent && NoOntologyCounter.check xs ys then
      return .witness "joint absent ontology countermodel"
    if !resources && absent && QualifiedModelCheck.counter xs ys then
      return .witness "joint qualified countermodel" true
    if !resources then
      if OpposedConclusion.checkGraphs (.ofList xs) (.ofList ys) then
        return .derivation "joint opposed bounds" true
      if first && OpposedTailCheck.checkGraphs (.ofList xs) (.ofList ys) then
        return .collection "joint opposed list countermodel" true true
      if MaximumCheck.consequence xs ys then return .derivation "joint maximum equality" true
      if SharedValueCheck.consequence xs ys then return .derivation "joint shared value equality" true
      if first && DataGroupModelCheck.counter xs ys then
        return .collection "joint disjoint data countermodel" true true
      if ScopedKeyCheck.counter xs ys then
        return .collection "joint scoped key countermodel" true true
    if resources && EnumerationListCounter.check xs ys then
      return .collection "joint missing union countermodel" true
    if resources && TernaryListCheck.counter xs ys then
      return .collection "joint missing complement countermodel" true
    if resources && RoleListCheck.counter xs ys && (ResourceModels.find ys).isSome then
      return .collection "joint missing target list countermodel" true
    if resources && RoleListCheck.chainCounter xs ys && (ResourceModels.find ys).isSome then
      return .collection "joint nontransitive chain countermodel" true
    if resources && SingletonCounter.check xs ys then
      return .collection "joint singleton countermodel" true
    if resources && OpenListCounter.check ys && OpenListCheck.check xs then
      return .witness "joint functionality countermodel"
    if resources && MixedListCheck.check ys && AliasJoint.counter xs ys then
      return .witness "joint mixed list countermodel"
    if resource && FirstOmission.check xs ys then
      if resources then
        if AliasJoint.counter xs ys then
          if ClassListCheck.check ys || OpenListCheck.collection ys then
            return .witness "joint collection countermodel"
          return .witness "joint countermodel"
      else if AliasJoint.projectedCounter xs ys then
        if AliasProjection.supported xs && MinimumModelCheck.check ys then
          return .witness "joint minimum countermodel" true
        return .witness "joint projected countermodel" true
    if absent && AliasJointData.counter xs ys then
      if resources then return .witness "joint restriction countermodel"
      else return .witness "joint projected restriction countermodel" true
    if absent && ExactModelCheck.counter xs ys then
      return .witness "joint missing bounds countermodel" true
    if !resources && absent && LiteralAliasCheck.counter xs ys then
      return .witness "joint literal alias countermodel" true
    if resources && DistinctClasses.counter xs ys && (ResourceModels.find ys).isSome then
      return .witness "joint distinct classes"
    if resources && DisjointComplementCheck.check xs ys then
      return .witness "joint complement countermodel"
    if !resources && UnitModelCheck.counter xs ys then
      if xs.any (fun t => t.p == L4Factoidal.RDFS.rdfFirst || t.p == L4Factoidal.RDFS.rdfRest) then
        return .collection "joint missing exact countermodel" true true
      if absent then return .witness "joint missing exact countermodel" true
    if absent && UnitModelCheck.nonconclusion xs ys then
      return .witness "joint unit countermodel" true
    if resources && absent && AllValuesCounter.check xs ys then
      return .witness "joint universal restriction countermodel"
  none

#eval OwlRdfReplay.replay .jointMap jointCheck
end OwlRdfJointReview
