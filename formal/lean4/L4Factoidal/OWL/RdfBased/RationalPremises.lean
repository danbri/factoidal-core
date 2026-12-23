/-
RDF/XML premises of New-Feature-Rational-002 and -003 from
third_party/testing/owl/all.rdf. The lists below present finite
sets of triples, with blank names as assigned by the RDF/XML reader.
The final rdf:rest object in both sources is the bare namespace.
-/
import L4Factoidal.OWL.RdfBased.VocabularyTables
import L4Factoidal.OWL.NumericSpaces

namespace L4Factoidal.OWL.RdfBased.RationalPremises
open L4Factoidal.RDF RL

inductive Example where
  | half | third
  deriving DecidableEq, Repr

def left : Example → WfLiteral
  | .half => ⟨⟨"0.5",xsdDecimal,none,none⟩,rfl⟩
  | .third => ⟨⟨"0.3333333333333333",xsdDecimal,none,none⟩,rfl⟩

def right : Example → WfLiteral
  | .half => ⟨⟨"1/2",DS.Numeric.rationalIRI,none,none⟩,rfl⟩
  | .third => ⟨⟨"1/3",DS.Numeric.rationalIRI,none,none⟩,rfl⟩

def terminator : WfIri := ⟨"http://www.w3.org/1999/02/22-rdf-syntax-ns#",rfl⟩
def dp : WfIri := ⟨"http://example.org/dp",rfl⟩
def individual : WfIri := ⟨"http://example.org/a",rfl⟩
def owner : Subject := .iri individual
def two : Term := .literal ⟨⟨"2",xsdNonNegativeInteger,none,none⟩,rfl⟩

def premise (e : Example) (last : WfIri := terminator) : List Triple :=
  [⟨.bnode "b3",rdfFirst,.literal (left e)⟩,
   ⟨.bnode "b3",rdfRest,.bnode "b4"⟩,
   ⟨.bnode "b4",rdfFirst,.literal (right e)⟩,
   ⟨.bnode "b4",rdfRest,.iri last⟩,
   ⟨.bnode "b2",owlOneOf,.bnode "b3"⟩,
   ⟨.bnode "b1",owlAllValuesFrom,.bnode "b2"⟩,
   ⟨.bnode "b1",owlOnProperty,.iri dp⟩,
   ⟨owner,rdfType,.bnode "b1"⟩,
   ⟨.bnode "b5",owlMinCardinality,two⟩,
   ⟨.bnode "b5",owlOnProperty,.iri dp⟩,
   ⟨owner,rdfType,.bnode "b5"⟩,
   ⟨.bnode "b1",rdfType,.iri owlRestriction⟩,
   ⟨.bnode "b5",rdfType,.iri owlRestriction⟩,
   ⟨.bnode "b2",rdfType,.iri RDFS.rdfsDatatype⟩,
   ⟨.iri dp,rdfType,.iri owlDatatypeProperty⟩,
   ⟨.bnode "b0",rdfType,.iri VocabularyTables.owlOntology⟩]

end L4Factoidal.OWL.RdfBased.RationalPremises
