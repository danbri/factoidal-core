import L4Factoidal.OWL.FiniteVerification

/-! Regression tests for the optional Boolean producer. Every successful
result here passes the same checks as a hand-written interpretation. -/
namespace L4Factoidal.OWL.Finite.ProposalTests
open L4Factoidal.RDF Struct

private def p : WfIri := ⟨"urn:p",rfl⟩
private def q : WfIri := ⟨"urn:q",rfl⟩
private def a : Individual := .named ⟨"urn:a",rfl⟩
private def b : Individual := .named ⟨"urn:b",rfl⟩
private def c : Individual := .named ⟨"urn:c",rfl⟩
private def edge := Axiom.objectPropertyAssertion [] (.prop p) a b
private def different := Axiom.differentIndividuals [] [a,b]

private def size (xs : List Axiom) (goal : Option (List Axiom) := none) (cfg : Limits := {}) :=
  (propose cfg xs goal).map fun w => w.n + 1

-- One name can stand for either of two objects. Neither distinct
-- names nor duplicate occurrences imply additional domain elements.
private def aliases := [different, .sameIndividual [] [a,c],
  .classAssertion [] (.oneOf [b,c,c]) a, .differentIndividuals [] [a,b,a]]
#guard size aliases == some 2
#guard size (aliases.reverse ++ aliases) == some 2
#guard size (.differentIndividuals [] [a,c] :: aliases) == none

private def counts := [Axiom.classAssertion [] (.exactCard 2 (.prop p) (some (.cls q))) a,
  .classAssertion [] (.complement (.cls q)) a, .classAssertion [] (.maxCard 2 (.prop p) none) a]
#guard size counts == some 3
#guard size (.classAssertion [] (.minCard 3 (.prop p) none) a :: counts) == none
#guard size counts none { maxDepth := 0 } == none
#guard size counts none { maxProposalSteps := 0 } == none
#guard size counts none { maxProposalTerms := 1 } == none
#guard size counts none { maxAxioms := 2 } == none

-- Independent roles of one IRI and a data domain that need not be finite.
private def roles := [
  Axiom.classAssertion [] (.dataMinCard 1 p none) a,
  .classAssertion [] (.dataMaxCard 0 p none) b,
  .classAssertion [] (.complement (.cls p)) a, edge,
  .classAssertion [] (.allValuesFrom (.prop p) (.cls p)) a,
  .classAssertion [] (.someValuesFrom (.inverse p) (.oneOf [a])) b]
#guard size roles == some 2
#guard size (.classAssertion [] (.dataMaxCard 0 p none) a :: roles) == none
#guard size [.classAssertion [] (.dataMinCard 2 p none) a] == none

private def chain := [
  Axiom.subObjectPropertyOf [] (.chain [.prop p,.prop q]) (.prop p),
  .objectPropertyAssertion [] (.prop q) a b,
  .objectPropertyAssertion [] (.prop q) b c]
private def transitive := Axiom.objectPropertyCharacteristic [] .transitive (.prop p)
#guard size chain (some [transitive]) == some 2
#guard size (transitive :: chain) (some [transitive]) == none
#guard size chain (some [transitive]) {maxChainLength := 1} == none
#guard (Verification.solve {} chain (some [transitive])).map (·.answer) == some false

-- Failure for a single assignment is insufficient. Rebinding the
-- conclusion's anonymous individual to the target always works.
private def required := Axiom.objectPropertyAssertion [] (.prop p) a (.anon "fresh")
#guard size [different,edge] (some [required]) == none
#guard size [different,edge] (some [.objectPropertyAssertion [] (.prop p) a a]) == some 2
#guard size [different,edge] (some [edge]) == none
#guard size [different,edge] (some []) == none
#guard size [] (some [edge]) {maxAssignments := 0} == none

example {V : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D)
    (hit : Witness chain (some [transitive])) (scope : DS.Scope.axiom v transitive) :
    ¬ DS.Entails v (fun t => t ∈ chain) (fun t => t ∈ [transitive]) :=
  hit.negative v (by simpa using scope)

end L4Factoidal.OWL.Finite.ProposalTests
