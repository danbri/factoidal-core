import L4Factoidal.OWL.FiniteClasses

/-! Class-axiom checks in a single two-element interpretation. -/
namespace L4Factoidal.OWL.Finite.ClassTests
open L4Factoidal.RDF Struct

private def left : WfIri := ⟨"urn:class:left", rfl⟩
private def right : WfIri := ⟨"urn:class:right", rfl⟩
private def both : WfIri := ⟨"urn:class:both", rfl⟩
private def other : WfIri := ⟨"urn:class:other", rfl⟩
private def p : WfIri := ⟨"urn:relation:p", rfl⟩
private def i : WfIri := ⟨"urn:individual:i", rfl⟩
private def m : Model 1 where
  classesAt c x := c == both || ((c == left || c == other) && x == 0) || (c == right && x == 1)
  edges q x y := q == p && x == 0 && y == 1
  named a := if a == i then 1 else 0
  anonymous _ := 0

#guard m.classes (.subClassOf [] (.cls left) (.cls both)) == some true
#guard m.classes (.subClassOf [] (.cls both) (.cls left)) == some false
#guard m.classes (.equivalentClasses [] [.cls left, .cls other, .complement (.cls right)]) == some true
#guard m.classes (.equivalentClasses [] [.cls left, .cls other, .cls both]) == some false
#guard m.classes (.classAssertion [] (.cls right) (.named i)) == some true
#guard m.classes (.classAssertion [] (.cls right) (.anon i.val)) == some false

-- Same structural identity when the operand set is the same.
private def a : ClassExpr := .intersection [.cls both, .cls left]
private def b : ClassExpr := .intersection [.cls left, .cls both, .cls both]
#guard m.classes (.disjointClasses [] [a,b,.cls right]) == some true
#guard m.classes (.disjointUnion [] both [a,b,.cls right]) == some true
-- A different class name with the same nonempty extension violates disjointness.
#guard m.classes (.disjointClasses [] [a,.cls other]) == some false
#guard m.classes (.disjointUnion [] both [a,.cls right,.cls other]) == some false
-- The operands are disjoint here, but their union is larger than left.
#guard m.classes (.disjointUnion [] left [a,.cls right]) == some false

#guard m.classes (.objectPropertyDomain [] (.prop p) (.cls left)) == some true
#guard m.classes (.objectPropertyRange [] (.prop p) (.cls left)) == some false
#guard m.classes (.objectPropertyDomain [] (.inverse p) (.cls left)) == some false
#guard m.classes (.objectPropertyRange [] (.inverse p) (.cls left)) == some true

-- A missing test under negation must leave the entire axiom open.
private def unsupported : ClassExpr :=
  .complement (.dataSomeValuesFrom [p] (.datatype DS.rdfsLiteral))
#guard m.classes (.classAssertion [] unsupported (.named i)) == none
#guard m.classes (.equivalentClasses [] [.cls left, unsupported]) == none
#guard m.classes (.disjointUnion [] both [.cls right, unsupported]) == none
#guard m.classes (.subClassOf [] (.cls DS.nothing) unsupported) == none
#guard m.classes (.sameIndividual [] [.named i, .anon i.val]) == none

end L4Factoidal.OWL.Finite.ClassTests
