/-
Implementation layer for checking resource-only OWL 2 RDF-Based
premises. The same model search can be used for a standalone
consistency question or the consistency side of a validity test.
The choice of search strategy is independent of the expected answer.
-/
import L4Factoidal.OWL.RdfBased.AliasJointData
import L4Factoidal.OWL.RdfBased.DisjointModelCheck
import L4Factoidal.OWL.RdfBased.EmptyRangeCheck
import L4Factoidal.OWL.RdfBased.EmptyRoleModel
import L4Factoidal.OWL.RdfBased.AdditionalModelCheck
import L4Factoidal.OWL.RdfBased.RestrictionModel
import L4Factoidal.OWL.RdfBased.OntologyModel
import L4Factoidal.OWL.RdfBased.ClassListConsistency
import L4Factoidal.OWL.RdfBased.LinkedListModel
import L4Factoidal.OWL.RdfBased.OpenListModel
import L4Factoidal.OWL.RdfBased.PropertyListModel
import L4Factoidal.OWL.RdfBased.MixedListModel
import L4Factoidal.OWL.RdfBased.EnumerationListModel
import L4Factoidal.OWL.RdfBased.DistinctListModel
import L4Factoidal.OWL.RdfBased.SingletonModel
import L4Factoidal.OWL.RdfBased.TernaryListModel
import L4Factoidal.OWL.RdfBased.RoleListModel

namespace L4Factoidal.OWL.RdfBased.ResourceModels
open L4Factoidal.RDF Spec2004 JointDatatypes SharedRestrictionCheck
open Model.Expanded (XmlPair)

inductive Method
  | alias | expanded | disjoint | emptyRange | additional | restriction | classList | openList | ontology
  | propertyList | mixedList | enumerationList | distinctList | emptyRole | singleton | ternaryList
  | roleList | linkedList
  deriving DecidableEq

def collection (xs : List Triple) : Option Method :=
  if ClassListCheck.check xs then some .classList else
  if OpenListCheck.collection xs then some .openList else
  if PropertyListCheck.check xs then some .propertyList else
  if MixedListCheck.check xs then some .mixedList else
  if EnumerationListCheck.check xs then some .enumerationList else
  if DistinctListCheck.check xs then some .distinctList else
  if SingletonCheck.check xs then some .singleton else
  if TernaryListCheck.check xs then some .ternaryList else
  if RoleListCheck.check xs then some .roleList else
  if LinkedListCheck.check xs then some .linkedList else none

def find (xs : List Triple) : Option Method :=
  match collection xs with
  | some m => some m
  | none =>
    if AliasJoint.check xs then some .alias else
    if AliasJointData.check xs then some .expanded else
    if DisjointModelCheck.check xs then some .disjoint else
    if EmptyRangeCheck.check xs then some .emptyRange else
    if AdditionalModelCheck.check xs then some .additional else
    if RestrictionModelCheck.check xs then some .restriction else
    if OntologyModelCheck.check xs then some .ontology else
    if EmptyRoleModelCheck.check xs then some .emptyRole else none

theorem find_congr {xs ys : List Triple} (same : ∀ t, t ∈ xs ↔ t ∈ ys) :
    find xs = find ys := by
  rw [find,find,collection,collection,ClassListCheck.check_congr same,OpenListCheck.collection_congr same,
    PropertyListCheck.check_congr same,MixedListCheck.check_congr same,
    EnumerationListCheck.check_congr same,DistinctListCheck.check_congr same,
    SingletonCheck.check_congr same,TernaryListCheck.check_congr same,RoleListCheck.check_congr same,
    LinkedListCheck.check_congr same,AliasJoint.check_congr same,AliasJointData.check_congr same,
    DisjointModelCheck.check_congr same,EmptyRangeCheck.check_congr same,
    AdditionalModelCheck.check_congr same,RestrictionModelCheck.check_congr same,
    OntologyModelCheck.check_congr same,EmptyRoleModelCheck.check_congr same]

theorem consistent {o : Options} (pair : XmlPair o) (r : Reading) (multiple : Bool)
    {xs : List Triple} (hx : resourceOnly xs = true) (ok : (find xs).isSome = true) :
    Rdf2004.Consistent (rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r)
      multiple (· = graph2004 xs hx) := by
  unfold find at ok
  cases e : collection xs with
  | some m =>
    unfold collection at e
    split at e
    · exact ClassListCheck.consistent pair _ r multiple hx (by assumption)
    split at e
    · rename_i hit
      exact OpenListCheck.consistent pair _ r multiple hx (Bool.and_eq_true_iff.mp hit).2
    split at e
    · exact PropertyListCheck.consistent pair _ r multiple hx (by assumption)
    split at e
    · exact MixedListCheck.consistent pair _ r multiple hx (by assumption)
    split at e
    · exact EnumerationListCheck.consistent pair _ r multiple hx (by assumption)
    split at e
    · exact DistinctListCheck.consistent pair _ r multiple hx (by assumption)
    split at e
    · exact SingletonCheck.consistent pair _ r multiple hx (by assumption)
    split at e
    · exact TernaryListCheck.consistent pair _ r multiple hx (by assumption)
    split at e
    · exact RoleListCheck.consistent pair _ r multiple hx (by assumption)
    split at e
    · exact LinkedListCheck.consistent pair _ r multiple hx (by assumption)
    contradiction
  | none =>
    rw [e] at ok
    simp only at ok
    split at ok
    · exact AliasJoint.consistent pair _ r multiple hx (by assumption)
    split at ok
    · rename_i hit
      exact ((AliasJointData.sound pair r multiple hit).2 _ _ (project_resource hx)).2
    split at ok
    · exact DisjointModelCheck.consistent pair _ r multiple hx (by assumption)
    split at ok
    · exact EmptyRangeCheck.consistent pair _ r multiple hx (by assumption)
    split at ok
    · exact AdditionalModelCheck.consistent pair _ r multiple hx (by assumption)
    split at ok
    · exact RestrictionModelCheck.consistent pair _ r multiple hx (by assumption)
    split at ok
    · exact OntologyModelCheck.consistent pair _ r multiple hx (by assumption)
    split at ok
    · exact EmptyRoleModelCheck.consistent pair _ r multiple hx (by assumption)
    contradiction

#print axioms find_congr
#print axioms consistent
end L4Factoidal.OWL.RdfBased.ResourceModels
