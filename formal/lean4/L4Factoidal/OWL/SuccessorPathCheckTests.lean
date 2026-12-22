/-
WebOnt-someValuesFrom-003 and further structural controls for a single
shared anonymous assignment under OWL 2 Direct Semantics.
-/
import L4Factoidal.OWL.SuccessorPathCheck

namespace L4Factoidal.OWL.SuccessorPathCheck.Tests
open L4Factoidal.RDF Struct

private def fred : Individual := .named ⟨"urn:fred", rfl⟩
private def other : Individual := .named ⟨"urn:other", rfl⟩
private def person : ClassExpr := .cls ⟨"urn:person", rfl⟩
private def student : ClassExpr := .cls ⟨"urn:student", rfl⟩
private def parent : ObjPropExpr := .prop ⟨"urn:parent", rfl⟩
private def child : ObjPropExpr := .inverse ⟨"urn:parent", rfl⟩
private def x : Individual := .anon "x"
private def y : Individual := .anon "y"
private def z : Individual := .anon "z"
private def hasParent := ClassExpr.someValuesFrom parent person
private def fact := Axiom.classAssertion []
private def sub := Axiom.subClassOf []
private def edge := Axiom.objectPropertyAssertion [] parent
private def top := fact (.cls DS.thing)
private def seed := fact person fred
private def recursive := sub person hasParent
private def basis := [seed, recursive]
private def equivalent := Axiom.equivalentClasses [] [person, hasParent]
private def path := [edge fred x, edge x y]

-- WebOnt-someValuesFrom-003. Equivalence in either order supplies the
-- required direction. A one-way subclass axiom also suffices.
#guard check [equivalent, seed] [top fred, edge fred x, top x, edge x y, top y]
#guard check [seed, .equivalentClasses [] [hasParent,student,person]] path
#guard check basis path
#guard check (basis ++ basis) (path.reverse ++ path)
#guard check basis [edge x y, fact person y, edge fred x, fact person fred, fact person x]
#guard check basis [edge x y, edge fred x, edge fred z, edge z y]
#guard check (fact student x :: basis) (edge y z :: path)

-- Level inference is driven by the goal rather than a fixed depth cap.
private def node : Nat → Individual
  | 0 => fred
  | n + 1 => .anon (toString n)
private def chain (n : Nat) : List Axiom :=
  (List.range n).map fun i => edge (node i) (node (i+1))
#guard check basis (chain 20).reverse
#guard !check basis (edge (node 20) (node 5) :: chain 20)

-- The same label may recur at the same level. A loop or conflicting
-- depth requires additional semantic evidence.
#guard !check basis [edge fred x, edge x x]
#guard !check basis (edge y x :: path)
#guard !check basis (edge fred y :: path)
#guard !check basis [edge fred x, edge x fred]
#guard !check basis [edge fred other]
#guard !check basis [edge other x]
#guard !check basis (fact person other :: path)
#guard !check basis (fact student x :: path)
#guard !check basis (.differentIndividuals [] [x,y] :: path)
#guard !check basis [.objectPropertyAssertion [] child fred x, edge x y]

-- Missing seed, wrong direction, nonrecursive filler or mismatched role.
#guard !check [equivalent] path
#guard !check [fact person x, equivalent] path
#guard !check [fact student fred, recursive] path
#guard !check [seed, sub hasParent person] path
#guard !check [seed, sub person (.someValuesFrom parent student)] path
#guard !check [seed, sub person (.someValuesFrom child person)] path
#guard check [seed, sub person (.someValuesFrom child person)]
  [.objectPropertyAssertion [] child fred x, .objectPropertyAssertion [] child x y]

-- Structural identity of the recurring expression is sufficient.
private def members := ClassExpr.intersection [person, student]
private def swapped := ClassExpr.intersection [student, person, student]
#guard check [fact members fred, sub swapped (.someValuesFrom parent members)] path

end L4Factoidal.OWL.SuccessorPathCheck.Tests
