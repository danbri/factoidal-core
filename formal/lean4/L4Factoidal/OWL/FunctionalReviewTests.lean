/-
Control cases for the Functional Syntax reader, the external XML law,
and the selection of required OWL 2 Direct test roles.
-/
import L4Factoidal.OWL.FunctionalReview

namespace L4Factoidal.OWL.FunctionalCheck.ReviewTests
open Profiles.Identification

private def doc (constructorName : String) (body : String) : String :=
  "Prefix(:=<urn:test:>) Ontology(Declaration(DataProperty(:p)) " ++
  constructorName ++ "(:p :x \"" ++ body ++ "\"^^rdf:XMLLiteral))"

private def bad := doc "DataPropertyAssertion" "<a\nx=\\\"y\\\"></a>"
private def good := doc "DataPropertyAssertion" "<a x=\\\"y\\\"></a>"
private def negative := doc "NegativeDataPropertyAssertion" "<a\nx=\\\"y\\\"></a>"

-- Lexical evidence survives a change of assertion polarity. It may
-- only be used under the fragment assumptions, for either name policy.
#guard review .strict bad == some .xml
#guard review .strict negative == some .xml
#guard !refuses .universal .strict bad
#guard refuses .fragments .strict bad
#guard refuses .fragments .tolerant negative
#guard review .strict good == none
#guard (FS.parseOntology good).isSome
#guard review .strict "Ontology(Declaration(" == none

private def empty := "Ontology()"
private def repeated := "Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>) Ontology()"
private def missing := "Ontology(ClassAssertion(<urn:test:Man> <urn:test:Peter>))"

private def roles (p q n : Option String) : Purpose → Option String
  | .premise => p
  | .conclusion => q
  | .nonConclusion => n
  | .input => some missing

-- The unqualified input is irrelevant to all four reasoning tasks.
#guard !rejects .fragments .strict .consistency (roles empty missing bad)
#guard !rejects .fragments .strict .inconsistency (roles empty missing bad)
#guard !rejects .universal .strict .positive (roles empty bad missing)
#guard rejects .fragments .strict .positive (roles empty bad missing)
#guard rejects .universal .strict .negative (roles empty bad missing)
#guard !rejects .fragments .strict .negative (roles empty bad none)
#guard rejects .universal .strict .positive (roles none repeated empty)
#guard !rejects .universal .tolerant .positive (roles none repeated empty)
#guard rejects .fragments .tolerant .negative (roles missing none none)
#guard !rejects .fragments .tolerant .positive (roles none none none)

end L4Factoidal.OWL.FunctionalCheck.ReviewTests
