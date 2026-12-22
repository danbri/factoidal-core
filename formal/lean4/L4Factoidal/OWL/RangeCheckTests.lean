import L4Factoidal.OWL.RangeCheck

/-! Direct Semantics Tables 4–6, 10. Negative controls test refusal by
a sufficient checker. They make no claims of non-entailment. -/
namespace L4Factoidal.OWL.RangeCheck.Tests
open L4Factoidal.RDF Struct

private def a : WfIri := ⟨"urn:class:a", rfl⟩
private def b : WfIri := ⟨"urn:class:b", rfl⟩
private def c : WfIri := ⟨"urn:class:c", rfl⟩
private def p : WfIri := ⟨"urn:property:p", rfl⟩
private def q : WfIri := ⟨"urn:property:q", rfl⟩
private def i : WfIri := ⟨"urn:individual:i", rfl⟩
private def j : WfIri := ⟨"urn:individual:j", rfl⟩
private def note : Annotation := .mk [] p (.iri i)

private def member (k x : WfIri) := Axiom.classAssertion [] (.cls k) (.named x)
private def edge (r x y : WfIri) := Axiom.objectPropertyAssertion [] (.prop r) (.named x) (.named y)
private def allP (k : WfIri) := ClassExpr.allValuesFrom (.prop p) (.cls k)
private def someQ (k : WfIri) := ClassExpr.someValuesFrom (.prop q) (.cls k)
private def rangeP := Axiom.objectPropertyRange [note] (.prop p) (.cls b)
private def domainQ := Axiom.objectPropertyDomain [] (.prop q) (.cls b)
private def universal (k : WfIri) := Axiom.subClassOf [] (.cls k) (allP b)
private def existential (k : WfIri) := Axiom.subClassOf [note] (someQ k) (.cls b)
private def inverse := Axiom.inverseObjectProperties [note] (.prop q) (.prop p)

-- The two presentations of a range and of a domain.
#guard check [rangeP] [universal DS.thing]
#guard check [universal DS.thing] [rangeP, .declaration [] .objectProperty p]
#guard check [domainQ] [existential DS.thing]
#guard check [existential DS.thing] [domainQ]
#guard !check [universal a] [rangeP]
#guard !check [existential a] [domainQ]
#guard !check [rangeP] [.objectPropertyDomain [] (.prop p) (.cls b)]

-- AllValuesFrom needs a matching source and edge. It cannot supply a witness.
private def fromA := [member a i, universal a, edge p i j]
#guard check fromA [member b j,member DS.thing j,.declaration [] .cls b]
#guard check (fromA.reverse ++ fromA) [member b j]
#guard !check [member a i, universal a] [edge p i j]
#guard !check [member a i, universal a, edge p j i] [member b j]
#guard !check [member a i, universal a, edge q i j] [member b j]
#guard !check [member a j, universal a, edge p i j] [member b j]
#guard !check [universal a, edge p i j] [member b j]
#guard check [rangeP, edge p i j] [member b j]
#guard check [domainQ, edge q i j] [member b i]
#guard !check [rangeP, edge p i j] [member b i]

-- A known inverse edge supplies an existential witness. Its filler
-- must satisfy the restriction, which can be the universal class.
private def equiv := Axiom.equivalentClasses [note] [.cls b, someQ DS.thing]
private def fromInverse := [inverse,edge p i j,equiv]
#guard check fromInverse [member b j,edge q j i]
#guard check [.inverseObjectProperties [] (.prop p) (.prop q),edge p i j,
  .equivalentClasses [] [someQ DS.thing,.cls a,.cls b]] [member b j]
#guard check [.objectPropertyAssertion [] (.inverse q) (.named i) (.named j),
  existential a,member a i] [member b j]
#guard !check [edge p i j,equiv] [member b j]
#guard !check fromInverse [member b i]
#guard !check [inverse,edge p i j,existential a] [member b j]
#guard check [inverse,edge p i j,existential a,member a i] [member b j]
#guard !check [existential DS.thing] [equiv]
#guard !check [inverse,edge p i j,.subClassOf [] (.cls b) (someQ DS.thing)] [member b j]

-- Declarations and annotations impose no logical condition. No
-- inference is permitted from a blank label matching the text of an IRI.
#guard check [] [.annotationAssertion [] p (.anon "x") (.iri a), .declaration [] .cls b,
  .annotationPropertyRange [] p b,.annotationPropertyDomain [] p a,
  .subAnnotationPropertyOf [] p q, member DS.thing i]
#guard !check [.classAssertion [] (.cls a) (.anon i.val), universal a, edge p i j] [member b j]
#guard !check fromA [member b j, .negativeObjectPropertyAssertion [] (.prop p) (.named j) (.named i)]

end L4Factoidal.OWL.RangeCheck.Tests
