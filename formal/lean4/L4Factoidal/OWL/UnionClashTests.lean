import L4Factoidal.OWL.UnionClash

/-! Branching, complete union operands and shared witnesses.
Negative OWL checks are refusals by this procedure. -/
namespace L4Factoidal.OWL.UnionClash.Tests
open L4Factoidal.RDF Struct

-- The propositional checker permits both members of a pair to be absent.
-- With both ends forced, the intermediate clauses propagate along a path.
private def path (n : Nat) := (List.range n).map fun i => (2*i, 2*i+1)
private def links (n : Nat) := (List.range n).map fun i => [2*i+1, 2*i+2]
#guard DisjointClauses.check ([[0],[17]] ++ links 8) (path 9)
#guard DisjointClauses.check ((links 8).reverse ++ [[0],[17]]) ((path 9).reverse ++ path 9)
#guard !DisjointClauses.check ([[0],[17]] ++ links 7) (path 9)
#guard !DisjointClauses.check ([[0],[17]] ++ links 8) (path 8)
#guard !DisjointClauses.check [[2]] [(0,1),(0,2),(1,2)]
#guard DisjointClauses.check ([[]] : List (List Nat)) []
#guard !DisjointClauses.check ([] : List (List Nat)) []

-- Automatic clients count distinct pairs. Refusal at the budget need
-- not reflect satisfiability even of the propositional constraints.
#guard DisjointClauses.bounded [[0],[23]] (path 12) == false
#guard DisjointClauses.bounded ([[0],[23]] ++ links 11) (path 12 ++ path 12)
#guard !DisjointClauses.bounded ([[0],[25]] ++ links 12) (path 13)
#guard DisjointClauses.check ([[0],[25]] ++ links 12) (path 13)

private def subject := ClassExpr.cls ⟨"urn:class:subject",rfl⟩
private def other := ClassExpr.cls ⟨"urn:class:other",rfl⟩
private def a := ClassExpr.cls ⟨"urn:class:a",rfl⟩
private def b := ClassExpr.cls ⟨"urn:class:b",rfl⟩
private def c := ClassExpr.cls ⟨"urn:class:c",rfl⟩
private def d := ClassExpr.cls ⟨"urn:class:d",rfl⟩
private def witness := Axiom.classAssertion [] subject (.anon "u")
private def named := Axiom.classAssertion [] subject (.named ⟨"urn:ind:i",rfl⟩)
private def either (x y : ClassExpr) := Axiom.subClassOf [] subject (.union [x,y])
private def first := Axiom.disjointClasses [] [a,b]
private def second := Axiom.disjointClasses [] [c,d]
private def required := [either a c, either a d, either b c, either b d]
private def constraints := first :: second :: required

-- All four required unions must hold for the same object.
#guard check (witness :: constraints)
#guard check (named :: constraints.reverse ++ constraints)
#guard check ([named,.disjointClasses [] [d,c],.disjointClasses [] [b,a]] ++ required)
#guard check (witness :: .disjointClasses [] [other,subject] :: constraints)
#guard !check constraints
#guard !check (witness :: first :: required)
#guard !check (witness :: second :: required)
#guard !check (witness :: first :: second :: required.tail)
#guard !check (witness :: first :: second :: .subClassOf [] other (.union [a,c]) :: required.tail)
#guard !check (.classAssertion [] other (.anon "u") :: constraints)

-- Unsupported operands must never disappear from a retained union.
-- A repeated operand in DisjointClasses does not give two distinct classes.
#guard !check (witness :: first :: second ::
  .subClassOf [] subject (.union [a,c,.complement b]) :: required.tail)
#guard !check [witness,.disjointClasses [] [a,a],either a a]
#guard !check [witness,first,either a b]
#guard !check []

example {V : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D) {xs : List Axiom}
    (h : check xs = true) : ¬ DS.Satisfiable v (fun a => a ∈ xs) :=
  sound v h

end L4Factoidal.OWL.UnionClash.Tests
