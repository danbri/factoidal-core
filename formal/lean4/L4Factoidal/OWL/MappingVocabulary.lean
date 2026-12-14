/-
OWL 2 Mapping to RDF Graphs, second edition, §3, Tables 3–18.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/
IRI constants for the triple patterns. The prefix abbreviations in
the Recommendation are independent of prefixes in input documents.
-/
import L4Factoidal.RDF.GraphDenotation

namespace L4Factoidal.OWL.Mapping
open L4Factoidal.RDF

def rdfType : WfIri := ⟨"http://www.w3.org/1999/02/22-rdf-syntax-ns#type", rfl⟩
def rdfProperty : WfIri := ⟨"http://www.w3.org/1999/02/22-rdf-syntax-ns#Property", rfl⟩
def rdfList : WfIri := ⟨"http://www.w3.org/1999/02/22-rdf-syntax-ns#List", rfl⟩
def rdfFirst : WfIri := ⟨"http://www.w3.org/1999/02/22-rdf-syntax-ns#first", rfl⟩
def rdfRest : WfIri := ⟨"http://www.w3.org/1999/02/22-rdf-syntax-ns#rest", rfl⟩
def rdfNil : WfIri := ⟨"http://www.w3.org/1999/02/22-rdf-syntax-ns#nil", rfl⟩

def rdfsClass : WfIri := ⟨"http://www.w3.org/2000/01/rdf-schema#Class", rfl⟩
def rdfsDatatype : WfIri := ⟨"http://www.w3.org/2000/01/rdf-schema#Datatype", rfl⟩
def rdfsLabel : WfIri := ⟨"http://www.w3.org/2000/01/rdf-schema#label", rfl⟩
def rdfsComment : WfIri := ⟨"http://www.w3.org/2000/01/rdf-schema#comment", rfl⟩
def rdfsSeeAlso : WfIri := ⟨"http://www.w3.org/2000/01/rdf-schema#seeAlso", rfl⟩
def rdfsIsDefinedBy : WfIri := ⟨"http://www.w3.org/2000/01/rdf-schema#isDefinedBy", rfl⟩
def rdfsDomain : WfIri := ⟨"http://www.w3.org/2000/01/rdf-schema#domain", rfl⟩
def rdfsRange : WfIri := ⟨"http://www.w3.org/2000/01/rdf-schema#range", rfl⟩
def rdfsSubPropertyOf : WfIri := ⟨"http://www.w3.org/2000/01/rdf-schema#subPropertyOf", rfl⟩
def rdfsSubClassOf : WfIri := ⟨"http://www.w3.org/2000/01/rdf-schema#subClassOf", rfl⟩

def owlOntology : WfIri := ⟨"http://www.w3.org/2002/07/owl#Ontology", rfl⟩
def owlOntologyProperty : WfIri := ⟨"http://www.w3.org/2002/07/owl#OntologyProperty", rfl⟩
def owlImports : WfIri := ⟨"http://www.w3.org/2002/07/owl#imports", rfl⟩
def owlVersionIRI : WfIri := ⟨"http://www.w3.org/2002/07/owl#versionIRI", rfl⟩
def owlClass : WfIri := ⟨"http://www.w3.org/2002/07/owl#Class", rfl⟩
def owlRestriction : WfIri := ⟨"http://www.w3.org/2002/07/owl#Restriction", rfl⟩
def owlDataRange : WfIri := ⟨"http://www.w3.org/2002/07/owl#DataRange", rfl⟩
def owlObjectProperty : WfIri := ⟨"http://www.w3.org/2002/07/owl#ObjectProperty", rfl⟩
def owlDatatypeProperty : WfIri := ⟨"http://www.w3.org/2002/07/owl#DatatypeProperty", rfl⟩
def owlAnnotationProperty : WfIri := ⟨"http://www.w3.org/2002/07/owl#AnnotationProperty", rfl⟩
def owlFunctionalProperty : WfIri := ⟨"http://www.w3.org/2002/07/owl#FunctionalProperty", rfl⟩
def owlInverseFunctionalProperty : WfIri := ⟨"http://www.w3.org/2002/07/owl#InverseFunctionalProperty", rfl⟩
def owlTransitiveProperty : WfIri := ⟨"http://www.w3.org/2002/07/owl#TransitiveProperty", rfl⟩
def owlSymmetricProperty : WfIri := ⟨"http://www.w3.org/2002/07/owl#SymmetricProperty", rfl⟩
def owlNamedIndividual : WfIri := ⟨"http://www.w3.org/2002/07/owl#NamedIndividual", rfl⟩
def owlAxiom : WfIri := ⟨"http://www.w3.org/2002/07/owl#Axiom", rfl⟩
def owlAnnotation : WfIri := ⟨"http://www.w3.org/2002/07/owl#Annotation", rfl⟩
def owlAnnotatedSource : WfIri := ⟨"http://www.w3.org/2002/07/owl#annotatedSource", rfl⟩
def owlAnnotatedProperty : WfIri := ⟨"http://www.w3.org/2002/07/owl#annotatedProperty", rfl⟩
def owlAnnotatedTarget : WfIri := ⟨"http://www.w3.org/2002/07/owl#annotatedTarget", rfl⟩
def owlAllDisjointClasses : WfIri := ⟨"http://www.w3.org/2002/07/owl#AllDisjointClasses", rfl⟩
def owlAllDisjointProperties : WfIri := ⟨"http://www.w3.org/2002/07/owl#AllDisjointProperties", rfl⟩
def owlAllDifferent : WfIri := ⟨"http://www.w3.org/2002/07/owl#AllDifferent", rfl⟩
def owlNegativePropertyAssertion : WfIri := ⟨"http://www.w3.org/2002/07/owl#NegativePropertyAssertion", rfl⟩
def owlVersionInfo : WfIri := ⟨"http://www.w3.org/2002/07/owl#versionInfo", rfl⟩
def owlDeprecated : WfIri := ⟨"http://www.w3.org/2002/07/owl#deprecated", rfl⟩
def owlPriorVersion : WfIri := ⟨"http://www.w3.org/2002/07/owl#priorVersion", rfl⟩
def owlBackwardCompatibleWith : WfIri := ⟨"http://www.w3.org/2002/07/owl#backwardCompatibleWith", rfl⟩
def owlIncompatibleWith : WfIri := ⟨"http://www.w3.org/2002/07/owl#incompatibleWith", rfl⟩
def owlEquivalentClass : WfIri := ⟨"http://www.w3.org/2002/07/owl#equivalentClass", rfl⟩
def owlSameAs : WfIri := ⟨"http://www.w3.org/2002/07/owl#sameAs", rfl⟩
def owlDifferentFrom : WfIri := ⟨"http://www.w3.org/2002/07/owl#differentFrom", rfl⟩
def owlInverseOf : WfIri := ⟨"http://www.w3.org/2002/07/owl#inverseOf", rfl⟩

end L4Factoidal.OWL.Mapping
