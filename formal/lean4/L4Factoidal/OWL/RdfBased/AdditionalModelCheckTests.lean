/-
Controls for the additional consistency witnesses. Negative checks
exercise limitations of the search and do not assert inconsistency.
-/
import L4Factoidal.OWL.RdfBased.AdditionalModelCheck

namespace L4Factoidal.OWL.RdfBased.AdditionalModelCheck.Tests
open L4Factoidal.RDF Spec2004 RL SharedRestrictionCheck
open VocabularyTables (owlOntology owlNamedIndividual owlTopObjectProperty)

private def p : WfIri := ⟨"urn:p",rfl⟩
private def x : WfIri := ⟨"urn:x",rfl⟩
private def y : WfIri := ⟨"urn:y",rfl⟩
private def u : WfIri := ⟨"urn:u",rfl⟩
private def v : WfIri := ⟨"urn:v",rfl⟩
private def edge (a q b : WfIri) : Triple := ⟨.iri a,q,.iri b⟩
private def header : Triple := ⟨.bnode "header",rdfType,.iri owlOntology⟩
private def annotation := edge p rdfType owlAnnotationProperty
private def classes := [edge x rdfType owlClass,edge y rdfType owlClass]
private def annotationGraph := [header,annotation,edge x p y] ++ classes
private def classAnnotation := [edge x rdfType owlClass,edge RDFS.rdfsClass rdfType owlClass,
  edge RDFS.rdfsClass p y,edge y rdfType x]

#guard AdditionalFacts.facts.eraseDups.length == AdditionalFacts.facts.length
#guard check [header,annotation]
#guard check annotationGraph
#guard check [header,annotation,edge x rdfType owlClass,edge x p y]
#guard check [header,annotation,edge p rdfsRange xsdString]
#guard check [header,annotation,⟨.bnode "subject",rdfType,.iri owlThing⟩,
  ⟨.bnode "subject",p,.iri y⟩,edge y rdfType owlClass]
#guard check classAnnotation
#guard check [edge x rdfType RDFS.rdfsClass,edge rdfType rdfsDomain y]
#guard check [edge x owlComplementOf y]
#guard check [edge owlNothing owlComplementOf owlThing,edge owlThing owlDifferentFrom owlNothing]
#guard check [edge owlThing owlComplementOf owlNothing,edge owlNothing owlDifferentFrom owlThing]
#guard check [edge RDFS.rdfsClass owlTopObjectProperty owlThing]

-- Distinctness can coexist with functionality and inverse functionality.
-- Each use of p, including the two edges, must share one denotation.
private def role (kind : WfIri) :=
  [header,edge p rdfType kind,edge p rdfType owlObjectProperty,edge x rdfType owlNamedIndividual,
   edge y rdfType owlNamedIndividual,edge x p u,edge y p v]

#guard check (edge u owlDifferentFrom v :: role owlFunctionalProperty)
#guard check (edge x owlDifferentFrom y :: role owlInverseFunctionalProperty)
#guard !check (edge x p v :: edge u owlDifferentFrom v :: role owlFunctionalProperty)
#guard !check (edge y p u :: edge x owlDifferentFrom y :: role owlInverseFunctionalProperty)
#guard !check [edge x owlComplementOf x]
#guard !check [edge owlNothing owlDifferentFrom owlNothing]
#guard !check [annotation,edge x p y,edge p rdfsRange xsdString]
#guard !check [annotation,edge rdfFirst owlSameAs rdfFirst]
#guard !check [edge x owlOnProperty p]
#guard !check [edge x rdfFirst y]
#guard !check [edge x owlSameAs ⟨"urn:bad space",rfl⟩]
#guard !check [annotation,⟨.iri x,p,.literal (Literal.string "v")⟩]

theorem same_graph (xs : List Triple) :
    check (xs.reverse ++ xs) = check xs :=
  check_congr (fun _ => by simp)

theorem annotation_property {o : JointDatatypes.Options} (pair : Model.Expanded.XmlPair o)
    (tag : String → Prop) (r : Reading) (multiple : Bool) :
    Rdf2004.Consistent (JointDatatypes.rdf o AliasJoint.admitted tag r) multiple
      (· = graph2004 [annotation] (by decide)) :=
  consistent pair tag r multiple (xs := [annotation]) (by decide) (by decide +kernel)

#print axioms same_graph
#print axioms annotation_property
end L4Factoidal.OWL.RdfBased.AdditionalModelCheck.Tests
