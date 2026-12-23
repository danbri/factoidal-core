/-
Reader controls for a strict Functional Syntax document and changes to
its header, data or declarations. These exercise the implementation.
The semantic proofs are in ForwardCheckTests and RLForwardDataTests.
-/
import L4Factoidal.OWL.RdfBased.ForwardDocument
import L4Factoidal.OWL.MappingForwardInputs

namespace L4Factoidal.OWL.RdfBased.ForwardCheck.DocumentTests
open L4Factoidal.RDF Struct Mapping.ForwardData Mapping.ForwardData.Examples

private def header := "Prefix(:=<http://example.org/>)\n"
private def redundant := "Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n"
private def body := "Ontology(
  Declaration(NamedIndividual(:a))
  Declaration(DataProperty(:hasAge))
  FunctionalDataProperty(:hasAge)
  ClassAssertion(DataHasValue(:hasAge \"18\"^^xsd:integer) :a)
  ClassAssertion(DataHasValue(:hasAge \"19\"^^xsd:integer) :a)
)"

#guard document (header ++ body) .strict .functional
#guard document (header ++ redundant ++ body) .tolerant .functional
#guard !document (header ++ redundant ++ body) .strict .functional
#guard !document (header ++ redundant ++ body) .tolerant .range
#guard !document (header ++ body.replace "19" "+018") .strict .functional
#guard !document (header ++ body.replace "19" "not_an_integer") .strict .functional
#guard !document (header ++ body ++ " trailing") .strict .functional
#guard !document (header ++ "Prefix(xsd:=<urn:other:>)" ++ body) .tolerant .functional

#guard Check.sameRows ages {ages with axioms := ages.axioms.reverse ++ ages.axioms}
#guard !Check.sameRows ages {ages with imports := [p]}
#guard !Check.sameRows ages wrongRange
#guard Check.iris ages
#guard Check.iris (zeros single "+0.0" "-0.0")
#guard Check.iris wrongRange
#guard Check.iris (exclusion ageClass)
#guard Check.iris (restrictions dp)
#guard !Check.iris (input (ex "a b") p [])
#guard !Check.iris (input a p [age ⟨⟨"18",ex "d t",none,none⟩,rfl⟩])

-- A valid explicit xsd:string keeps its RDF 2004 typed spelling.
example : row (age (Literal.string "aString")) =
    some (.value p a ⟨"aString",xsdString⟩) := by decide +kernel

end L4Factoidal.OWL.RdfBased.ForwardCheck.DocumentTests
