/-
Regression controls for OWL 2 RDF-Based Table 5.9. Distinct spellings
alone never prove inequality. The countermodel needs a single
consistent interpretation of the entire premise.
-/
import L4Factoidal.OWL.RdfBased.DistinctClasses

namespace L4Factoidal.OWL.RdfBased.DistinctClasses.Tests
open L4Factoidal.RDF Spec2004 RL SharedRestrictionCheck

private def a : WfIri := ⟨"urn:example:alpha",rfl⟩
private def b : WfIri := ⟨"urn:example:beta",rfl⟩
private def decl (x : WfIri) : Triple := ⟨.iri x,rdfType,.iri owlClass⟩
private def eqv : Triple := ⟨.iri a,owlEquivalentClass,.iri b⟩
private def sub : Triple := ⟨.iri a,rdfsSubClassOf,.iri b⟩
private def rev : Triple := ⟨.iri b,rdfsSubClassOf,.iri a⟩
private def same : Triple := ⟨.iri a,owlSameAs,.iri b⟩
private def diff : Triple := ⟨.iri b,owlDifferentFrom,.iri a⟩
private def header : Triple := ⟨.bnode "o",rdfType,.iri VocabularyTables.owlOntology⟩
private def premise := [header,decl a,eqv,decl b]
private def goal := [header,decl b,same,decl a]

#guard counter premise goal
#guard counter [rev,sub,rev] [same]
#guard counter [eqv,diff] [same,same]
#guard counter [diff] [⟨.iri b,owlSameAs,.iri a⟩]
#guard !counter [eqv,same] [same]
#guard !counter [eqv] [eqv]
#guard !counter [eqv] [⟨.iri a,owlSameAs,.iri a⟩]
#guard !counter [eqv] [⟨.iri a,owlSameAs,.bnode "b"⟩]
#guard !counter [eqv] [⟨.iri owlThing,owlSameAs,.iri b⟩]
#guard !counter [eqv] [⟨.iri a,owlSameAs,.iri RDFS.rdfsClass⟩]
#guard !counter [eqv,⟨.iri a,rdfFirst,.iri b⟩] goal
#guard !counter [eqv,⟨.iri a,owlDifferentFrom,.iri a⟩] goal

theorem distinct {o : JointDatatypes.Options} (pair : Model.Expanded.XmlPair o)
    (tag : String → Prop) (r : Reading) (multiple : Bool) :
    ¬ Rdf2004.Entails (JointDatatypes.rdf o AliasJoint.admitted tag r) multiple
      (· = graph2004 premise (by decide +kernel)) (· = graph2004 goal (by decide +kernel)) :=
  nonentailment pair tag r multiple _ _ (by decide +kernel)

#print axioms distinct
end L4Factoidal.OWL.RdfBased.DistinctClasses.Tests
