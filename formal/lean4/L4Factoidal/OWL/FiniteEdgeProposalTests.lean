/-
Controls for finite interpretation proposals with a fixed object relation.
Every reported size belongs to a witness returned by Finite.verify.
-/
import L4Factoidal.OWL.FiniteEdgeProposal

namespace L4Factoidal.OWL.Finite.EdgeProposalTests
open L4Factoidal.RDF Struct

private def p : WfIri := ⟨"urn:p", rfl⟩
private def q : WfIri := ⟨"urn:q", rfl⟩
private def a : Individual := .named ⟨"urn:a", rfl⟩
private def b : Individual := .named ⟨"urn:b", rfl⟩
private def c : Individual := .named ⟨"urn:c", rfl⟩
private def d : Individual := .named ⟨"urn:d", rfl⟩
private def x : ClassExpr := .cls ⟨"urn:x", rfl⟩
private def y : ClassExpr := .cls ⟨"urn:y", rfl⟩
private def z : ClassExpr := .cls ⟨"urn:z", rfl⟩
private def w : ClassExpr := .cls ⟨"urn:w", rfl⟩
private def fact := Axiom.classAssertion []
private def edge := Axiom.objectPropertyAssertion [] (.prop p)
private def eqs := Axiom.equivalentClasses []
private def someP := ClassExpr.someValuesFrom (.prop p)

private def size (xs : List Axiom) (ys : Option (List Axiom) := none) (cfg : Limits := {}) :=
  (proposeEdges cfg xs ys).map fun hit => hit.n + 1

private def base := [edge a b, eqs [x,someP y], fact y b, fact (.complement y) a]
#guard size base == some 2
#guard size (base.reverse ++ base) == some 2
#guard size base (some [fact x b]) == some 2
#guard size base (some [fact x a]) == none
#guard size base (some [fact y b, fact x b]) == some 2
#guard size (fact (.complement x) a :: base) == none
#guard size (fact y a :: base) == none
#guard size (eqs [y, .intersection [w, z]] :: base) (some [fact w b]) == none

-- Only the target has a path to z. An isolated named object can
-- supply a terminal witness, with or without a fresh intermediate.
private def fragment := [fact x a, edge a b, fact z c, eqs [someP y,x]]
#guard size (eqs [y,someP z] :: fragment) == some 3
#guard size ([eqs [w,someP z],eqs [y,someP w]] ++ fragment) == some 4

-- Two different names can denote the same successor. An additional
-- negative assertion on that name prevents this proposal.
private def shared := [edge a b, edge a c, edge b d, fact z d,
  eqs [y,someP z], fact (.allValuesFrom (.prop p) y) a]
#guard size shared == some 3
#guard size (fact (.complement y) c :: shared) == none

-- Auxiliary object and data properties are independent, even when
-- they share an IRI. Presence at a point can be empty or nonempty.
private def aux := [eqs [x,.minCard 1 (.prop q) none],
  eqs [x,.dataExactCard 0 q none], fact (.dataMinCard 1 q none) b]
#guard size (base ++ aux) == some 2
#guard size (fact (.dataMinCard 1 q none) a :: base ++ aux) == none
#guard size (fact (.maxCard 0 (.prop q) none) a :: base ++ aux) == none

-- Resource exhaustion and unsupported shapes cannot supply a witness.
#guard size base none { maxProposalSteps := 0 } == none
#guard size base none { maxEdgeSteps := 0 } == none
#guard size base none { maxProposalTerms := 1 } == none
#guard size base none { maxAxioms := 1 } == none
#guard size base none { maxDepth := 0 } == none
#guard size base (some [fact x b]) { maxAssignments := 0 } == none
#guard size base (some [fact x (.anon "fresh")]) == none
#guard size (.objectPropertyAssertion [] (.prop q) a b :: base) == none
#guard size [fact y b,edge a b] == none

end L4Factoidal.OWL.Finite.EdgeProposalTests
