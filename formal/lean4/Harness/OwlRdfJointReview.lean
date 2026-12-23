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
import L4Factoidal.OWL.RdfBased.ScopedKeyModel
import L4Factoidal.OWL.RdfBased.LiteralAliasCheck
import L4Factoidal.OWL.RdfBased.EnumerationListCounter
import L4Factoidal.OWL.RdfBased.DistinctClasses
import L4Factoidal.OWL.RdfBased.DisjointComplement
import L4Factoidal.OWL.RdfBased.JointRestrictionCheck
import L4Factoidal.OWL.RdfBased.MaximumModel
import L4Factoidal.OWL.RdfBased.MinimumModel
import L4Factoidal.OWL.RdfBased.InverseMaximumCheck
import L4Factoidal.OWL.RdfBased.SharedValueCheck
import L4Factoidal.OWL.RdfBased.DistinctMaximum
import L4Factoidal.OWL.RdfBased.DataClashCheck
import L4Factoidal.OWL.RdfBased.JointRangeCheck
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
  | .ontology => "joint ontology links model"

/-- Each method has separate soundness and set invariance theorems.
For mixed inputs, require existence of a preimage and a result for all
RDF 2004 readings. The order selects one explanation per task. -/
def jointCheck (xs : List Triple) (goal : Option (List Triple)) : Option Evidence := do
  let resource := SharedRestrictionCheck.resourceOnly xs
  let absent := xs.all FirstOmission.absent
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
      if JointRestrictionCheck.check xs then return .derivation "joint datatype clash" true
      if MaximumCheck.clash xs then return .derivation "joint zero maximum" true
      if SharedValueCheck.clash xs then return .derivation "joint shared value clash" true
      if DistinctMaximum.clash xs then return .derivation "joint distinct fillers" true
      if InverseMaximumCheck.clash xs then return .derivation "joint inverse maximum" true
      if DataClashCheck.check xs then return .derivation "joint data clash" true
      if DataClashCheck.functional xs then return .derivation "joint functional strings" true
      if absent && MaximumModelCheck.check xs then return .witness "joint maximum model" true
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
  | some ys =>
    let resources := resource && SharedRestrictionCheck.resourceOnly ys
    if resources && JointRangeCheck.check xs ys then return .derivation "joint range"
    if !resources then
      if MaximumCheck.consequence xs ys then return .derivation "joint maximum equality" true
      if SharedValueCheck.consequence xs ys then return .derivation "joint shared value equality" true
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
    if !resources && absent && LiteralAliasCheck.counter xs ys then
      return .witness "joint literal alias countermodel" true
    if resources && DistinctClasses.counter xs ys && (ResourceModels.find ys).isSome then
      return .witness "joint distinct classes"
    if resources && DisjointComplementCheck.check xs ys then
      return .witness "joint complement countermodel"
  none

#eval OwlRdfReplay.replay .jointMap jointCheck
end OwlRdfJointReview
