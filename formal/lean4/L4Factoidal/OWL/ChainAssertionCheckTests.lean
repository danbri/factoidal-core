/-
Controls for the structural entailment check. These start with axioms,
independently of the RDF mapping and OWL 2 DL global restrictions.
-/
import L4Factoidal.OWL.ChainAssertionCheck

namespace L4Factoidal.OWL.ChainAssertionCheck.Tests
open Struct

private def p : ObjPropExpr := .prop ⟨"urn:p", rfl⟩
private def q : ObjPropExpr := .prop ⟨"urn:q", rfl⟩
private def r : ObjPropExpr := .prop ⟨"urn:r", rfl⟩
private def s : ObjPropExpr := .prop ⟨"urn:s", rfl⟩
private def a : Individual := .named ⟨"urn:a", rfl⟩
private def b : Individual := .named ⟨"urn:b", rfl⟩
private def c : Individual := .named ⟨"urn:c", rfl⟩
private def u := Individual.anon "urn:b"
private def edge := Axiom.objectPropertyAssertion []
private def rule (ps : List ObjPropExpr) := Axiom.subObjectPropertyOf [] (.chain ps)
private def note := Annotation.mk [] ⟨"urn:note", rfl⟩ (.iri ⟨"urn:value", rfl⟩)

-- The superproperty may itself be a member of the chain.
#guard check [edge p a b, edge q b c, rule [p, q] r] [edge r a c]
#guard check [rule [p, q] p, edge q b c, edge p a b] [edge p a c]
#guard !check [edge p a b, edge q b c, rule [q, p] r] [edge r a c]
#guard !check [edge p a b, edge q b c, rule [p, q] r] [edge r c a]
#guard !check [edge p a b, edge q b c, rule [p, q] r] [edge r a c, edge r a b]
#guard !check [edge p a b, edge q b c, rule [p, q] r] [.negativeObjectPropertyAssertion [] r a c]

-- A branch with no continuation does not hide a second branch.
-- The anonymous label and a named individual's IRI are separate terms.
private def long := rule [p, DL.inv q, s] (DL.inv r)
private def first := Axiom.objectPropertyAssertion [note] (DL.inv p) u a
private def last := edge s b c
#guard check [long, edge p a b, first, edge q b u, last]
  [edge r c a, edge (DL.inv r) a c, .declaration [] .objectProperty ⟨"urn:r", rfl⟩]
#guard !check [long, first, edge q u b, last] [edge r c a]
#guard !check [long, first, edge q b u, last] [edge r a c]
#guard !check [long, edge p a b, edge q b u, last] [edge r c a]
#guard !check [long, first, edge q b (.anon "other"), last] [edge r c a]

-- One loop can witness many steps. A non-loop cannot be reused without
-- a path back to its source.
private def repeatRule := rule (List.replicate 37 p) r
#guard check [repeatRule, edge p a a, edge p a b] [edge r a b]
#guard !check [repeatRule, edge p a b] [edge r a b]
#guard check [rule [p, p] r, edge p a b, edge p b a] [edge r a a]
#guard !check [rule [p, p] r, edge p a b, edge p a b] [edge r a b]

-- Simple inclusions, explicit chains of illegal arity, and direct assertions.
#guard check [.subObjectPropertyOf [] (.single p) r, edge p a b] [edge r a b]
#guard !check [rule [p] r, edge p a b] [edge r a b]
#guard !check [rule [] r] [edge r a a]
#guard check [edge p a b] [.objectPropertyAssertion [note] (DL.inv p) b a]

example (x y z : Axiom) :
    check [x, y, x] [z] = check [y, x] [z, z] := by
  apply check_congr <;> intro ax <;> simp [or_comm]

end L4Factoidal.OWL.ChainAssertionCheck.Tests
