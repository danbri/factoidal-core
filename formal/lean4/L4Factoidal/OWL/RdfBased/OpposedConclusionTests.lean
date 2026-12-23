/-
Regression checks for the finite graph client. The fresh names here
keep the structure of the tests independent of catalogue identifiers.
-/
import L4Factoidal.OWL.RdfBased.OpposedConclusion

namespace L4Factoidal.OWL.RdfBased.OpposedConclusion.Tests
open L4Factoidal.RDF RL
open VocabularyTables (owlOntology)

private def emptyName : WfIri := ⟨"urn:example:C",rfl⟩
private def present : WfIri := ⟨"urn:example:A",rfl⟩
private def absent : WfIri := ⟨"urn:example:B",rfl⟩
private def role : WfIri := ⟨"urn:example:p",rfl⟩
private def other : WfIri := ⟨"urn:example:q",rfl⟩

private def header (n : String) : Triple := ⟨.bnode n,rdfType,.iri owlOntology⟩
private def numeral (s : String) : Term := .literal ⟨⟨s,xsdNonNegativeInteger,none,none⟩,rfl⟩

private def pair (left right : WfIri) (a b : Term) (high : WfIri) : List Triple :=
  [⟨.iri emptyName,rdfsSubClassOf,.bnode "u"⟩,
   ⟨.bnode "u",owlOnProperty,.iri role⟩,
   ⟨.bnode "u",left,a⟩,
   ⟨.iri emptyName,rdfsSubClassOf,.bnode "v"⟩,
   ⟨.bnode "v",owlOnProperty,.iri high⟩,
   ⟨.bnode "v",right,b⟩]

private def bottom := pair owlMinCardinality owlMaxCardinality (numeral "1") (numeral "0") role
private def classOf (x : WfIri) : Triple := ⟨.iri x,rdfType,.iri owlClass⟩
private def equivalent : Triple := ⟨.iri emptyName,owlEquivalentClass,.iri owlNothing⟩

private def more (p : WfIri) : List Triple :=
  [classOf absent,classOf present,
   ⟨.iri present,owlEquivalentClass,.bnode "a"⟩,
   ⟨.bnode "a",owlOnProperty,.iri other⟩,
   ⟨.bnode "a",owlSomeValuesFrom,.iri owlThing⟩,
   ⟨.iri absent,owlEquivalentClass,.bnode "b"⟩,
   ⟨.bnode "b",owlOnProperty,.iri p⟩,
   ⟨.bnode "b",owlAllValuesFrom,.iri emptyName⟩]

private def complement : Triple := ⟨.iri absent,owlComplementOf,.iri present⟩
private def accepts (xs ys : List Triple) : Bool := checkGraphs (.ofList xs) (.ofList ys)

#guard accepts bottom [equivalent]
#guard accepts (header "o" :: classOf emptyName :: bottom)
  [header "u",equivalent,classOf emptyName,classOf owlNothing]
#guard !accepts bottom [header "o",equivalent]
#guard !accepts (header "o" :: bottom) [header "o",equivalent,classOf present]
#guard !accepts bottom [⟨.iri emptyName,owlSameAs,.iri owlNothing⟩]
#guard !accepts bottom [⟨.iri present,owlEquivalentClass,.iri owlNothing⟩]
#guard !accepts bottom [equivalent,⟨.bnode "x",owlComplementOf,.iri absent⟩]
#guard accepts (more other ++ bottom) [complement,classOf absent,classOf present]
#guard accepts (more other ++ bottom ++ more other ++ bottom.reverse)
  [equivalent,complement,complement]
#guard !accepts (more role ++ bottom) [complement]
#guard !accepts (more other ++ bottom.tail) [complement]
#guard !accepts (more other ++ bottom) [⟨.iri present,owlComplementOf,.iri present⟩]

private def alternate := pair owlCardinality owlMaxCardinality
  (.literal ⟨⟨"2.00",xsdDecimal,none,none⟩,rfl⟩) (numeral "+001") other
#guard accepts (⟨.iri role,rdfsSubPropertyOf,.iri other⟩ :: alternate) [equivalent]
#guard !accepts (⟨.iri other,rdfsSubPropertyOf,.iri role⟩ :: alternate) [equivalent]
#guard !accepts alternate [equivalent]
#guard !accepts (pair owlMinCardinality owlMaxCardinality (numeral "2") (numeral "2") role)
  [equivalent]
#guard !accepts (pair owlMinCardinality owlMaxCardinality
  (.literal (Literal.string "1")) (numeral "0") role) [equivalent]
#guard !accepts (pair owlMinCardinality owlMinCardinality (numeral "1") (numeral "0") role)
  [equivalent]
#guard accepts (pair owlMinCardinality owlCardinality (numeral "1") (numeral "-0") role)
  [equivalent]

end L4Factoidal.OWL.RdfBased.OpposedConclusion.Tests
