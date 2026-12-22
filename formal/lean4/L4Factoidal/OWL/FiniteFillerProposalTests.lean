/-
Controls for sharing positive existential witnesses on finite domains.
An upper bound counts distinct successors, even when several restrictions
use the same object or an operand occurs more than once.
-/
import L4Factoidal.OWL.FiniteFillerProposal

namespace L4Factoidal.OWL.Finite.FillerProposalTests
open L4Factoidal.RDF Struct

private def p : WfIri := ⟨"urn:p", rfl⟩
private def q : WfIri := ⟨"urn:q", rfl⟩
private def a : Individual := .anon "a"
private def x : ClassExpr := .cls ⟨"urn:x", rfl⟩
private def y : ClassExpr := .cls ⟨"urn:y", rfl⟩
private def z : ClassExpr := .cls ⟨"urn:z", rfl⟩
private def w : ClassExpr := .cls ⟨"urn:w", rfl⟩
private def extra : ClassExpr := .cls ⟨"urn:extra", rfl⟩
private def root : ClassExpr := .cls ⟨"urn:root", rfl⟩
private def someP := ClassExpr.someValuesFrom (.prop p)
private def maxP (n : Nat) := ClassExpr.maxCard n (.prop p) none
private def fact (c : ClassExpr) := Axiom.classAssertion [] c a
private def apart := Axiom.disjointClasses [] [x,y,z,w]
private def query (cs : List ClassExpr) (k : Nat) : List Axiom :=
  let demands := cs.flatMap fun c => [someP c, someP (.intersection [c,extra])]
  [fact root, apart, .equivalentClasses [] [root, .intersection (maxP k :: demands)]]

private def size (xs : List Axiom) (cfg : Limits := {}) :=
  (proposeFillers cfg xs).map fun w => w.n + 1

#guard size (query [x,y,z,w] 4) == some 5
#guard size (query [x,y,z,w] 3) == none
#guard size (query [x,y,z,w] 7) == some 5
#guard size (query [x,x,y] 2) == some 3
#guard size ((query [x,y] 2).reverse ++ query [x,y] 2) == some 3

-- Permutations of the same conjuncts use the same point. The top
-- class alone can share a point with any stronger demand.
private def shared := [fact (someP (.intersection [x,y])),
  fact (someP (.intersection [y,x,x])), fact (someP (.cls DS.thing)), fact (maxP 1)]
#guard size shared == some 2
#guard size (apart :: shared) == none
#guard size (fact (.cls DS.nothing) :: shared) == none
#guard size [fact root, .subClassOf [] root (someP x)] == some 2
#guard size [fact (someP x), fact (.someValuesFrom (.inverse p) x)] == some 3
#guard size [fact (someP x), fact (.someValuesFrom (.prop q) x)] == some 3

-- An additional constraint on all successors can invalidate a proposal.
#guard size (fact (.allValuesFrom (.prop p) (.complement y)) :: shared) == none
#guard size [fact x] == none
#guard size [fact (someP (someP x))] == none
#guard size shared { maxAxioms := 1 } == none
#guard size shared { maxProposalSteps := 0 } == none
#guard size shared { maxProposalTerms := 2 } == none
#guard size shared { maxDepth := 0 } == none

-- Twenty-four incomparable demands need one more point than the cap
-- permits. Removing one fits exactly.
private def many := [x,y,z,w].flatMap fun left =>
  [extra,root,.cls q].flatMap fun right =>
    [ObjPropExpr.prop p,.inverse p].map fun prop =>
      fact (.someValuesFrom prop (.intersection [left,right]))
#guard size many == none
#guard size many.tail == some 24

end L4Factoidal.OWL.Finite.FillerProposalTests
