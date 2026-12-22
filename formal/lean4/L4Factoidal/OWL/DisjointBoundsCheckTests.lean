/-
Structural controls for OWL 2 Direct Semantics lower bounds on
superproperties. Negative checks record absence of a proof here.
-/
import L4Factoidal.OWL.DisjointBoundsCheck

namespace L4Factoidal.OWL.DisjointBoundsCheck.Tests
open L4Factoidal.RDF Struct

private def p : ObjPropExpr := .prop ⟨"urn:p", rfl⟩
private def q : ObjPropExpr := .prop ⟨"urn:q", rfl⟩
private def r : ObjPropExpr := .prop ⟨"urn:r", rfl⟩
private def inv : ObjPropExpr := .inverse ⟨"urn:p", rfl⟩
private def a : ClassExpr := .cls ⟨"urn:A", rfl⟩
private def b : ClassExpr := .cls ⟨"urn:B", rfl⟩
private def c : ClassExpr := .cls ⟨"urn:C", rfl⟩
private def top := ClassExpr.cls DS.thing
private def sub (x y : ObjPropExpr) := Axiom.subObjectPropertyOf [] (.single x) y
private def range := Axiom.objectPropertyRange []
private def classes := Axiom.disjointClasses []
private def properties := Axiom.disjointObjectProperties []
private def inclusions := [sub p r, sub q r]
private def ranges := [range p a, range q b]
private def basis := inclusions ++ ranges ++ [classes [a,b]]
private def request (cs : List ClassExpr) (k : Nat) (t : Option ClassExpr := none) :=
  Axiom.subClassOf [] (.intersection cs) (.minCard k r t)
private def sum (n m k : Nat) := request [.minCard n p none, .minCard m q none] k
private def five := sum 2 3 5

-- WebOnt-description-logic-901 through -904, in order.
#guard check basis [five]
#guard !check basis [sum 2 3 6]
#guard check basis [sum 200 300 500]
#guard !check basis [sum 200 300 600]
#guard check (basis.reverse ++ basis) [sum 0 3 3, five, sum 3 2 4, five]
#guard !check basis [five, sum 2 3 6]

-- Two subproperties alone may share every successor.
#guard !check inclusions [five]
#guard !check (ranges ++ inclusions) [five]
#guard !check (sub r p :: sub q r :: ranges ++ [classes [a,b]]) [five]
#guard !check (sub p r :: sub r q :: ranges ++ [classes [a,b]]) [five]
#guard !check (inclusions ++ [range p a, range r b, classes [a,b]]) [five]
#guard !check (inclusions ++ [range p a, range q a, classes [a,a]]) [five]
#guard !check (inclusions ++ ranges ++ [classes [a,c]]) [five]
#guard !check (inclusions ++ ranges ++ [.equivalentClasses [] [a,b]]) [five]
#guard check (inclusions ++ ranges ++ [classes [c,b,a,a]]) [five]

-- A reordered or repeated range expression has one structural identity.
private def ab := ClassExpr.union [a,b]
private def ba := ClassExpr.union [b,a,a]
#guard check (inclusions ++ [range p ab, range q c, classes [c,ba]]) [five]
#guard !check (inclusions ++ [range p ab, range q ba, classes [ab,ba]]) [five]

-- Explicit property disjointness also suffices. Repeated operands
-- cannot justify counting the same successor family twice.
#guard check (properties [q,p] :: inclusions) [five]
#guard !check (properties [p,p] :: inclusions) [five]
#guard !check (properties [p,p] :: inclusions)
  [request [.minCard 2 p none, .minCard 3 p none] 5]
#guard !check (properties [p,q] :: inclusions)
  [request [.minCard 2 p none, .minCard 2 p none] 4]

-- Exact and qualified restrictions supply lower bounds. A qualifier
-- on the conclusion needs its own evidence.
private def qualified := [.exactCard 3 q (some b), c, .minCard 2 p (some a)]
#guard check basis [request qualified 5, request qualified 5 (some top)]
#guard !check basis [request qualified 5 (some c)]
#guard check (range r c :: basis) [request qualified 5 (some c)]
#guard !check basis [request [.minCard 2 p none, .maxCard 3 q none] 5]
#guard !check basis [request [.minCard 2 inv none, .minCard 3 q none] 5]
#guard check [sub inv r, sub q r, range inv a, range q b, classes [a,b]]
  [request [.minCard 2 inv none, .minCard 3 q none] 5]

end L4Factoidal.OWL.DisjointBoundsCheck.Tests
