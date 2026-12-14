import L4Factoidal.OWL.MappingInheritanceCheck

/-! Direct Semantics Tables 6 and 10. A failed check leaves the
entailment question open, including for inverses and property chains. -/
namespace L4Factoidal.OWL.Mapping.Inheritance.PropertyTests
open L4Factoidal.RDF Struct

private def p : WfIri := ⟨"urn:prop:p", rfl⟩
private def q : WfIri := ⟨"urn:prop:q", rfl⟩
private def r : WfIri := ⟨"urn:prop:r", rfl⟩
private def s : WfIri := ⟨"urn:prop:s", rfl⟩
private def x : WfIri := ⟨"urn:individual:x", rfl⟩
private def y : WfIri := ⟨"urn:individual:y", rfl⟩
private def z : WfIri := ⟨"urn:individual:z", rfl⟩
private def note : Annotation := .mk [] ⟨"urn:note", rfl⟩ (.iri x)
private def sub (a b : WfIri) : Axiom :=
  .subObjectPropertyOf [] (.single (.prop a)) (.prop b)
private def eqv (a b : WfIri) : Axiom :=
  .equivalentObjectProperties [] [.prop a, .prop b]
private def fact (a i j : WfIri) : Axiom :=
  .objectPropertyAssertion [] (.prop a) (.named i) (.named j)

-- Equivalence, both single inclusions, and transfer of a named pair.
#guard check [] [sub p p]
#guard check [eqv p q] [sub p q, sub q p]
#guard check [sub p q, sub q p] [eqv q p]
#guard !check [sub p q] [eqv p q]
#guard !check [sub q p] [eqv p q]
#guard check [eqv p q, fact q x y] [fact p x y, .declaration [] .objectProperty p]

-- The cycle between r and s does not make q a superproperty of r.
private def links : List Axiom :=
  [.equivalentObjectProperties [note] [.prop p, .prop q],
   .subObjectPropertyOf [note] (.single (.prop q)) (.prop r), sub r s, sub s r, sub r s,
   .objectPropertyAssertion [note] (.prop p) (.named x) (.named y)]

#guard check links [sub p s, eqv s r, fact s x y, fact q x y]
#guard check links.reverse [.objectPropertyAssertion [note] (.prop r) (.named x) (.named y)]
#guard !check links [sub s q]
#guard !check links [eqv p r]
#guard !check links [fact s y x]
#guard !check links [fact s z y]
#guard !check links [fact s x z]
#guard !check [fact p x y, fact p z x, sub p q] [fact q z y]

-- Test every named member, including a pair separated by an inverse.
private def tripleEq : Axiom := .equivalentObjectProperties [] [.prop r, .prop p, .prop q]
private def mixed : Axiom := .equivalentObjectProperties [] [.prop p, .inverse r, .prop q]
#guard check [tripleEq] [eqv p q, sub q r, sub r p]
#guard check [sub p q, sub q r, sub r p] [tripleEq]
#guard !check links [tripleEq]
#guard check [mixed] [eqv p q]
#guard !check [mixed] [sub p r]
#guard !check links [mixed]

-- A class and an object property may have the same IRI. A proof path
-- must stay in the relevant interpretation, even at intermediate nodes.
private def asClass (a b : WfIri) : Axiom := .subClassOf [] (.cls a) (.cls b)
#guard !check [asClass p q] [sub p q]
#guard !check [eqv p q] [asClass p q]
#guard !check [sub p q, asClass q r, fact p x y] [fact r x y]
#guard !check [asClass p q, sub q r, .classAssertion [] (.cls p) (.named x)]
  [.classAssertion [] (.cls r) (.named x)]

-- Anonymous labels matching an IRI's text never witness a named pair.
#guard !check [sub p q, .objectPropertyAssertion [] (.prop p) (.anon "urn:individual:x") (.named y)]
  [fact q x y]
#guard !check [sub p q, .objectPropertyAssertion [] (.prop p) (.named x) (.anon "urn:individual:y")]
  [fact q x y]
#guard !check links [.objectPropertyAssertion [] (.prop q) (.anon "urn:individual:x") (.named y)]
#guard !check links [.objectPropertyAssertion [] (.prop q) (.named x) (.anon "urn:individual:y")]

private def chain : Axiom := .subObjectPropertyOf [] (.chain [.prop p, .prop q]) (.prop r)
#guard !check [chain] [sub p r]
#guard !check [chain, fact p x y, fact q y z] [fact r x z]
#guard !check links [chain]
#guard !check [.subObjectPropertyOf [] (.single (.inverse p)) (.prop q)] [sub p q]
#guard !check links [.subObjectPropertyOf [] (.single (.prop p)) (.inverse q)]
#guard !check links [.objectPropertyAssertion [] (.inverse q) (.named y) (.named x)]

end L4Factoidal.OWL.Mapping.Inheritance.PropertyTests
