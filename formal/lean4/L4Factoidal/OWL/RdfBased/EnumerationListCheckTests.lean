import L4Factoidal.OWL.RdfBased.EnumerationListModel
import L4Factoidal.OWL.RdfBased.OneOfCheck
import L4Factoidal.OWL.RdfBased.TestInputs

/-! Resource graphs with the shapes of rdfbased-sem-enum-inst-included
and WebOnt-oneOf-002, -003. The examples use short local names.
Enumerated members may co-denote, with no assumption that arbitrary
names in other interpretations co-denote. -/
namespace L4Factoidal.OWL.RdfBased.EnumerationListCheck.Tests
open L4Factoidal.RDF RL
open SharedRestrictionCheck (graph2004)

private def c : WfIri := ⟨"urn:c",rfl⟩
private def d : WfIri := ⟨"urn:d",rfl⟩
private def x : WfIri := ⟨"urn:x",rfl⟩
private def y : WfIri := ⟨"urn:y",rfl⟩
private def z : WfIri := ⟨"urn:z",rfl⟩
private def w : WfIri := ⟨"urn:w",rfl⟩

private def pair : List Triple :=
  [⟨.iri c,owlOneOf,.bnode "a"⟩,
   ⟨.bnode "a",rdfFirst,.iri x⟩,
   ⟨.bnode "a",rdfRest,.bnode "b"⟩,
   ⟨.bnode "b",rdfFirst,.iri y⟩,
   ⟨.bnode "b",rdfRest,.iri rdfNil⟩]

private def members : List Triple :=
  [⟨.iri x,rdfType,.iri c⟩,⟨.iri y,rdfType,.iri c⟩]

private def three : List Triple :=
  [⟨.iri c,owlOneOf,.bnode "h"⟩,
   ⟨.bnode "h",rdfFirst,.iri z⟩,
   ⟨.bnode "h",rdfRest,.bnode "a"⟩] ++ pair.tail

private def twoOrders : List Triple := three ++
  [⟨.iri d,owlOneOf,.bnode "p"⟩,
   ⟨.bnode "p",rdfFirst,.iri y⟩,
   ⟨.bnode "p",rdfRest,.bnode "q"⟩,
   ⟨.bnode "q",rdfFirst,.iri x⟩,
   ⟨.bnode "q",rdfRest,.bnode "r"⟩,
   ⟨.bnode "r",rdfFirst,.iri z⟩,
   ⟨.bnode "r",rdfRest,.iri rdfNil⟩,
   ⟨.iri w,rdfType,.iri c⟩]

#guard check pair
#guard check (pair ++ members)
#guard check (⟨.iri d,rdfType,.iri owlClass⟩ :: ⟨.iri c,rdfsSubClassOf,.iri d⟩ :: pair)
-- One empty property can have the singleton as both domain and range.
#guard check ([⟨.iri d,rdfType,.iri owlObjectProperty⟩,
               ⟨.iri d,rdfsDomain,.iri c⟩,⟨.iri d,rdfsRange,.iri c⟩] ++ pair)
#guard !check (⟨.iri x,rdfsRange,.iri c⟩ :: pair)
#guard check three
#guard OneOfCheck.check three [⟨.iri z,rdfType,.iri c⟩]
#guard check twoOrders
#guard OneOfCheck.check twoOrders [⟨.iri w,rdfType,.iri d⟩]
#guard check (⟨.iri w,rdfType,.iri d⟩ :: twoOrders)
#guard check (⟨.bnode "a",rdfType,.iri RDFS.rdfList⟩ :: pair)
#guard check (⟨.iri c,owlOneOf,.bnode "b"⟩ :: pair)
#guard !check members
-- These changes defeat the candidate assignment. They need not
-- make the modified ontology inconsistent.
#guard !check (⟨.iri x,owlDifferentFrom,.iri y⟩ :: pair)
#guard !check (⟨.bnode "b",rdfRest,.bnode "a"⟩ :: pair)
#guard !check (⟨.bnode "a",rdfFirst,.literal (Literal.string "bad")⟩ :: pair)
#guard !check ([⟨.iri d,owlOneOf,.bnode "fourth"⟩,
                ⟨.bnode "fourth",rdfFirst,.iri w⟩,
                ⟨.bnode "fourth",rdfRest,.bnode "h"⟩] ++ three)

theorem same_graph (xs : List Triple) :
    plan (xs.reverse ++ xs) = plan xs ∧ check (xs.reverse ++ xs) = check xs :=
  ⟨plan_congr (fun _ => by simp),check_congr (fun _ => by simp)⟩

private theorem accepted : check pair = true := by decide +kernel

theorem positive {o : JointDatatypes.Options} (xml : Model.Expanded.XmlPair o)
    (tag : String → Prop) (r : Spec2004.Reading) (multiple : Bool) :
    Rdf2004.ValidReading (JointDatatypes.rdf o AliasJoint.admitted tag r) multiple .positive
      (· = graph2004 pair (resource accepted)) (· = graph2004 members (by decide +kernel)) := by
  have ok : OneOfCheck.check pair members = true := by decide +kernel
  exact Rdf2004.valid_positive_iff.mpr ⟨OneOfCheck.entails _ _ ok _ _,
    consistent xml tag r multiple _ accepted⟩

#print axioms same_graph
#print axioms accepted
#print axioms positive
end L4Factoidal.OWL.RdfBased.EnumerationListCheck.Tests
