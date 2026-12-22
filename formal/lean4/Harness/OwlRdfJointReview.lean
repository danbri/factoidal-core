/-
RDF-Based catalogue replay under the joint 33-name datatype map.
AliasJoint.consistent, nonentailment and projected justify the three
branches at all supported parameters satisfying XmlPair. Projection
from the normative RDF/XML documents is an implementation step.
-/
import Harness.OwlRdfReplay
import L4Factoidal.OWL.RdfBased.AliasJoint

namespace OwlRdfJointReview
open L4Factoidal.OWL.RdfBased L4Factoidal.RDF

def jointCheck (xs : List Triple) (goal : Option (List Triple)) : Option String :=
  match goal with
  | none => if AliasJoint.check xs then some "joint model" else none
  | some ys =>
    if SharedRestrictionCheck.resourceOnly ys then
      if AliasJoint.counter xs ys then some "joint countermodel" else none
    else if AliasJoint.projectedCounter xs ys then some "joint projected countermodel"
    else none

#eval OwlRdfReplay.replay .jointMap jointCheck
end OwlRdfJointReview
