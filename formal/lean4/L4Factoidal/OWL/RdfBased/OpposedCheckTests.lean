/-
Regression checks for the empty-property consistency search. The
graphs use fresh names, shared subjects and two list positions.
Rejection here only rules out the proposed alias assignment.
-/
import L4Factoidal.OWL.RdfBased.OpposedCheck

namespace L4Factoidal.OWL.RdfBased.OpposedCheck.Tests
open L4Factoidal.RDF RL
open VocabularyTables (owlOntology)

private def c : WfIri := ⟨"urn:example:C",rfl⟩
private def p : WfIri := ⟨"urn:example:p",rfl⟩
private def q : WfIri := ⟨"urn:example:q",rfl⟩
private def pos : WfIri := ⟨"urn:example:A",rfl⟩
private def neg : WfIri := ⟨"urn:example:B",rfl⟩
private def num (s : String) : Term := .literal ⟨⟨s,xsdNonNegativeInteger,none,none⟩,rfl⟩

private def pair (lo hi : Term) : List Triple :=
  [⟨.bnode "ontology",rdfType,.iri owlOntology⟩,
   ⟨.iri c,rdfType,.iri owlClass⟩,
   ⟨.iri c,rdfsSubClassOf,.bnode "lo"⟩,
   ⟨.iri c,rdfsSubClassOf,.bnode "hi"⟩,
   ⟨.bnode "lo",rdfType,.iri owlRestriction⟩,
   ⟨.bnode "hi",rdfType,.iri owlRestriction⟩,
   ⟨.bnode "lo",owlOnProperty,.iri p⟩,
   ⟨.bnode "hi",owlOnProperty,.iri p⟩,
   ⟨.iri p,rdfType,.iri owlObjectProperty⟩,
   ⟨.bnode "lo",owlMinCardinality,lo⟩,
   ⟨.bnode "hi",owlMaxCardinality,hi⟩]

private def quantifiers : List Triple :=
  [⟨.iri pos,owlEquivalentClass,.bnode "ex"⟩,
   ⟨.bnode "ex",owlSomeValuesFrom,.iri owlThing⟩,
   ⟨.bnode "ex",owlOnProperty,.iri q⟩,
   ⟨.iri neg,owlEquivalentClass,.bnode "all"⟩,
   ⟨.bnode "all",owlAllValuesFrom,.iri c⟩,
   ⟨.bnode "all",owlOnProperty,.iri q⟩]

private def list (second : WfIri) : List Triple :=
  [⟨.iri neg,owlIntersectionOf,.bnode "head"⟩,
   ⟨.bnode "head",rdfFirst,.iri neg⟩,
   ⟨.bnode "head",rdfRest,.bnode "tail"⟩,
   ⟨.bnode "tail",rdfFirst,.iri second⟩,
   ⟨.bnode "tail",rdfRest,.iri rdfNil⟩]

private def core := pair (num "1") (num "0")
private def extended := quantifiers ++ core
private def accepts (xs : List Triple) := checkGraph (.ofList xs)

#guard accepts core
#guard accepts extended
#guard accepts (list neg ++ extended)
#guard accepts (extended.reverse ++ list neg ++ extended)
#guard !accepts (list pos ++ extended)
#guard !accepts (⟨.bnode "head",rdfRest,.bnode "head"⟩ :: list neg ++ extended)
#guard !accepts (⟨.iri pos,owlEquivalentClass,.iri neg⟩ :: extended)
#guard !accepts (⟨.bnode "lo",owlMaxCardinality,num "1"⟩ :: core)
#guard !accepts (⟨.bnode "hi",owlMinCardinality,num "1"⟩ :: core)
#guard !accepts (pair (num "0") (num "2"))
#guard !accepts (pair (num "1") (num "-1"))
#guard !accepts (pair (.literal (Literal.string "1")) (num "0"))
#guard accepts (pair (num "+0001") (num "-0"))
#guard accepts (pair (.literal ⟨⟨"2.00",xsdDecimal,none,none⟩,rfl⟩) (num "20"))
#guard !accepts (pair (.literal ⟨⟨"1.25",xsdDecimal,none,none⟩,rfl⟩) (num "20"))

end L4Factoidal.OWL.RdfBased.OpposedCheck.Tests
