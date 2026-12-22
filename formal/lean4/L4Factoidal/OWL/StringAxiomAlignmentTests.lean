/-
Controls for conditional agreement of OWL 2 string assertions.
-/
import L4Factoidal.OWL.StringAxiomAlignment

namespace L4Factoidal.OWL.StringAxiomAlignment.Tests
open L4Factoidal.RDF Struct DS.Strings

private def p : WfIri := ⟨"urn:p", rfl⟩
private def q : WfIri := ⟨"urn:q", rfl⟩
private def a : Individual := .named p
private def b : Individual := .anon "urn:p"
private def assertion (l : WfLiteral) := Axiom.dataPropertyAssertion [] p a l
private def negative (l : WfLiteral) := Axiom.negativeDataPropertyAssertion [] p b l
private def doc (l : WfLiteral) : Ontology := { axioms := [assertion l] }
private def string := Literal.string "a@b"
private def untagged := plain "a@b"
private def note : Annotation := .mk [] p (.iri q)
private def more := Axiom.classAssertion [] (.cls q) b

-- The string datatype laws supply an extra equality of values. The
-- structural and annotation-free axiom identities still differ.
#guard AxiomAlignment.check (doc string) (doc untagged) == .unproved
#guard check (doc string) (doc untagged)
#guard check (doc untagged) (doc string)
#guard check (doc (Literal.string "")) (doc (plain ""))
#guard check (doc (Literal.string "a@")) (doc (typed "a@@"))
#guard check {axioms := [negative untagged]} {axioms := [negative string]}
#guard check {axioms := [more, negative string, assertion string, negative untagged]}
  {axioms := [.declaration [] .cls q, .dataPropertyAssertion [note] p a untagged,
    .negativeDataPropertyAssertion [note] p b untagged, more]}

-- Exact content and the XML character repertoire are required.
#guard !check (doc string) (doc (typed "a@b"))
#guard !check (doc string) (doc (tagged "a@b" "en"))
#guard !check (doc string) (doc (plain "A@b"))
#guard !check (doc string) (doc (plain "a@b "))
#guard !check (doc (Literal.string "\x00")) (doc (plain "\x00"))
#guard !check (doc (Literal.string "1")) (doc ⟨⟨"1", xsdInteger, none, none⟩, rfl⟩)
#guard !check {axioms := [negative untagged]} {axioms := [negative (Literal.string "b")]}

-- Polarity, property, shared subject, and every additional axiom matter.
#guard !check (doc string) {axioms := [.negativeDataPropertyAssertion [] p a untagged]}
#guard !check (doc string) {axioms := [.dataPropertyAssertion [] q a untagged]}
#guard !check (doc string) {axioms := [.dataPropertyAssertion [] p b untagged]}
#guard !check {axioms := [negative string, more]}
  {axioms := [.negativeDataPropertyAssertion [] p (.anon "other") untagged, more]}
#guard !check {axioms := [more, assertion string]} (doc untagged)
#guard !check (doc untagged) {axioms := [more, assertion string]}
#guard !check {axioms := [.classAssertion [] (.dataHasValue p string) a]}
  {axioms := [.classAssertion [] (.dataHasValue p untagged) a]}
#guard !check {axioms := [assertion string, .subObjectPropertyOf [] (.chain [.prop p,.prop q]) (.prop q)]}
  {axioms := [assertion untagged, .subObjectPropertyOf [] (.chain [.prop q,.prop p]) (.prop q)]}

#guard !check {doc string with imports := [p]} (doc untagged)
#guard !check (doc string) {doc untagged with imports := [p]}
#guard !check {doc string with imports := [q]} {doc untagged with imports := [q]}

end L4Factoidal.OWL.StringAxiomAlignment.Tests
