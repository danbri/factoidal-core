import L4Factoidal.OWL.VerifiedDirect

/-! The W3C response obligations and the availability of a witness
are separate. A failure takes precedence even for a trivial input. -/
namespace L4Factoidal.OWL.Mapping.Resolve.Verified.Tests
open L4Factoidal.RDF Struct

private def p : WfIri := ⟨"urn:test:p",rfl⟩
private def i : WfIri := ⟨"urn:test:i",rfl⟩
private def j : WfIri := ⟨"urn:test:j",rfl⟩
private def c : WfIri := ⟨"urn:test:Class",rfl⟩
private def unresolved : Ontology := { imports := [p] }
private def left : Ontology := { axioms := [.classAssertion [] (.cls c) (.named i)] }
private def right : Ontology := { axioms := [.classAssertion [] (.cls c) (.named j)] }
private def witness := check {} left (some right)
private def empty := check {} {} none

#guard empty.answer == some true
#guard empty.response none == .definite true
#guard empty.extra.isNone
#guard empty.objects.isNone
#guard empty.response (some .parsing) == .error
#guard empty.response (some .unsupportedDatatype) == .error
#guard empty.response (some .lexicalLimit) == .error
#guard empty.response (some .computation) == .error
#guard (check {} unresolved none).response none == .unknown
#guard (check {} unresolved (some {})).response none == .unknown
#guard (check {} {} (some unresolved)).response none == .unknown
#guard (check {} {} (some unresolved)).extra.isNone
#guard witness.response none == .definite false
#guard witness.response (some .computation) == .error
#guard witness.objects == some 2
#guard witness.description == "L4Factoidal.OWL.Finite.countermodel"
#guard (check {maxAxioms := 0} left (some right)).response none == .unknown

-- A conditional certificate requires a map law and denoting literals.
private def xml (s : String) : WfLiteral := ⟨⟨s,rdfXMLLiteral,none,none⟩,rfl⟩
private def xmlPair : Ontology := { axioms := [.functionalDataProperty [] p,
  .dataPropertyAssertion [] p (.named i) (xml "red"),
  .dataPropertyAssertion [] p (.named i) (xml "blue")] }
private def xmlResult := check {} xmlPair none
#guard xmlResult.prior.answer.isNone
#guard xmlResult.answer == some false
#guard xmlResult.description == "L4Factoidal.OWL.XmlLiteralCheck.check"
#guard xmlResult.response (some .unsupportedDatatype) == .error
#guard xmlResult.response (some .parsing) == .error
#guard (check {} { xmlPair with imports := [p] } none).response none == .unknown

end L4Factoidal.OWL.Mapping.Resolve.Verified.Tests
