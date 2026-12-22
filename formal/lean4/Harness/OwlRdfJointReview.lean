/-
RDF-Based catalogue replay under the joint 33-name datatype map.
AliasJoint.consistent and AliasJoint.nonentailment justify the two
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
  | some ys => if AliasJoint.counter xs ys then some "joint countermodel" else none

#eval OwlRdfReplay.replay .jointMap jointCheck
end OwlRdfJointReview
