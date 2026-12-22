/-
Structural controls for the WebOnt-maxCardinality-001 pattern and
further OWL 2 Direct Semantics object cardinality assertions.
-/
import L4Factoidal.OWL.ObjectBoundClash

namespace L4Factoidal.OWL.ObjectBoundClash.Tests
open L4Factoidal.RDF Struct

private def s : Individual := .named ⟨"urn:s", rfl⟩
private def a : Individual := .named ⟨"urn:a", rfl⟩
private def b : Individual := .named ⟨"urn:b", rfl⟩
private def c : Individual := .named ⟨"urn:c", rfl⟩
private def d : Individual := .anon "urn:a"
private def r : WfIri := ⟨"urn:r", rfl⟩
private def p : ObjPropExpr := .prop r
private def inv : ObjPropExpr := .inverse r
private def q : ObjPropExpr := .prop ⟨"urn:q", rfl⟩
private def x : ClassExpr := .cls ⟨"urn:X", rfl⟩
private def y : ClassExpr := .cls ⟨"urn:Y", rfl⟩
private def memberOf := Axiom.classAssertion []
private def edge := Axiom.objectPropertyAssertion []
private def diff := Axiom.differentIndividuals []
private def maxTwo := memberOf (.maxCard 2 p none) s
private def exactTwo := memberOf (.exactCard 2 p none) s
private def three := [edge p s a, edge p s b, edge p s c]
private def pairs := [diff [a,b], diff [a,c], diff [b,c]]

-- Every pair has explicit evidence. A single n-ary axiom also suffices.
#guard check (maxTwo :: three ++ pairs)
#guard check (exactTwo :: three.reverse ++ [diff [c,b], diff [b,a], diff [c,a]])
#guard check (diff [b,c,a] :: maxTwo :: three)
#guard check (maxTwo :: edge p s d :: three ++ pairs)
#guard check (exactTwo :: diff [a,b,c] :: three ++ three)
#guard !check (memberOf (.maxCard 3 p none) s :: three ++ pairs)
#guard !check (memberOf (.minCard 2 p none) s :: three ++ pairs)

-- Missing links, missing inequalities and duplicates cannot raise a bound.
#guard !check (maxTwo :: three)
#guard !check (maxTwo :: diff [a,b] :: diff [a,c] :: three)
#guard !check (maxTwo :: diff [a,b,a] :: diff [c,c] :: three)
#guard !check (maxTwo :: diff [a,b,c] :: [edge p s a, edge p s b, edge p s b])
#guard !check (maxTwo :: pairs ++ [edge p s a, edge p s b, edge q s c])
#guard !check (exactTwo :: pairs ++ [edge p s a, edge p s b, edge p a c])
#guard !check (exactTwo :: pairs ++ [edge p s a, edge p s b, edge p c s])

-- The inverse of an asserted edge has the opposite orientation.
#guard check (maxTwo :: pairs ++ [edge p s a, edge inv b s, edge inv c s])
#guard check [memberOf (.maxCard 0 inv none) s, edge p a s]
#guard !check [memberOf (.maxCard 0 inv none) s, edge p s a]
#guard check [memberOf (.exactCard 0 p none) s, edge p s a]
#guard !check [memberOf (.maxCard 0 p none) s]

-- Named and anonymous identifiers with identical spelling may co-denote.
private def mixed := [memberOf (.maxCard 1 p none) d, edge p d a, edge p d d]
#guard !check mixed
#guard !check (diff [a,a] :: mixed)
#guard check (diff [a,d] :: mixed)

-- Qualified successors need matching membership in the same interpretation.
private def bounded := memberOf (.exactCard 1 p (some x)) s
private def links := [edge p s a, edge p s b, diff [a,b]]
#guard check (bounded :: memberOf x a :: memberOf x b :: links)
#guard !check (bounded :: memberOf x a :: memberOf y b :: links)
#guard !check (bounded :: memberOf x a :: memberOf x d :: links)
#guard check (memberOf (.maxCard 1 p (some (.cls DS.thing))) s :: links)
#guard check (memberOf (.maxCard 1 p (some (.union [x,y]))) s ::
  memberOf (.union [y,x,x]) a :: memberOf (.union [x,y]) b :: links)

end L4Factoidal.OWL.ObjectBoundClash.Tests
