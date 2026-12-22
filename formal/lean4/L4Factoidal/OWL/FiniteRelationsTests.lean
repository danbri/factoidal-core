import L4Factoidal.OWL.FiniteRelations

/-! Direct Semantics Tables 6 and 10 on a fixed three-object interpretation. -/
namespace L4Factoidal.OWL.Finite.RelationTests
open L4Factoidal.RDF Struct

private def p : WfIri := ⟨"urn:property:p",rfl⟩
private def q : WfIri := ⟨"urn:property:q",rfl⟩
private def r : WfIri := ⟨"urn:property:r",rfl⟩
private def s : WfIri := ⟨"urn:property:s",rfl⟩
private def i : WfIri := ⟨"urn:individual:i",rfl⟩
private def j : WfIri := ⟨"urn:individual:j",rfl⟩
private def k : WfIri := ⟨"urn:individual:k",rfl⟩

-- p follows 0 → 1 → 2 and q retraces the path. The proposed edges
-- of the top and bottom properties are deliberately incorrect.
private def m : Model 2 where
  edges a x y :=
    if a == p then x.val + 1 == y.val
    else if a == q then y.val + 1 == x.val
    else if a == r then x == 0 && y == 2
    else if a == s then x == y && x != 2
    else a == DS.bottomObject
  named a := if a == k then 1 else 0
  anonymous b := if b == "last" then 2 else 0

private def chain (ps : List ObjPropExpr) (a : WfIri) :=
  m.relations (.subObjectPropertyOf [] (.chain ps) (.prop a))

-- p followed by q covers loops on 0 and 1. Reversing the order gives
-- loops on 1 and 2. The second p in the repeated chain is essential.
#guard chain [.prop p,.prop q] s == some true
#guard chain [.prop q,.prop p] s == some false
#guard chain [.prop p,.inverse p] s == some true
#guard chain [.prop p,.prop p] r == some true
#guard m.relations (.subObjectPropertyOf [] (.single (.prop p)) (.prop r)) == some false

#guard m.relations (.inverseObjectProperties [] (.prop p) (.prop q)) == some true
#guard m.relations (.inverseObjectProperties [] (.prop p) (.inverse q)) == some false
#guard m.relations (.equivalentObjectProperties [] [.prop p,.inverse q]) == some true
#guard m.relations (.equivalentObjectProperties [] [.prop p,.inverse q,.prop q]) == some false
#guard m.relations (.disjointObjectProperties [] [.prop p,.prop p,.prop q]) == some true
#guard m.relations (.disjointObjectProperties [] [.prop p,.inverse q]) == some false

private def characteristic (ch : ObjPropChar) (a : WfIri) :=
  m.relations (.objectPropertyCharacteristic [] ch (.prop a))

#guard characteristic .functional p == some true
#guard characteristic .inverseFunctional p == some true
#guard characteristic .irreflexive p == some true
#guard characteristic .asymmetric p == some true
#guard characteristic .symmetric p == some false
#guard characteristic .transitive p == some false
#guard characteristic .reflexive p == some false
#guard characteristic .transitive DS.topObject == some true
#guard characteristic .symmetric DS.topObject == some true
#guard characteristic .reflexive DS.topObject == some true
#guard characteristic .asymmetric DS.topObject == some false
#guard characteristic .irreflexive DS.bottomObject == some true

-- One source with three targets distinguishes functionality from
-- inverse functionality. Inverting the property exchanges the tests.
private def fan : Model 2 := { edges := fun _ x _ => x == 0 }
#guard fan.relations (.objectPropertyCharacteristic [] .functional (.prop p)) == some false
#guard fan.relations (.objectPropertyCharacteristic [] .inverseFunctional (.prop p)) == some true
#guard fan.relations (.objectPropertyCharacteristic [] .functional (.inverse p)) == some true
#guard fan.relations (.objectPropertyCharacteristic [] .inverseFunctional (.inverse p)) == some false

-- Several names may denote 0. Repeated operands impose no additional
-- distinction. Equal text on a blank node and an IRI gives two operands.
#guard m.relations (.sameIndividual [] [.named i,.named j,.anon i.val]) == some true
#guard m.relations (.sameIndividual [] [.named i,.named j,.named k]) == some false
#guard m.relations (.differentIndividuals [] [.named i,.named i,.named k]) == some true
#guard m.relations (.differentIndividuals [] [.named i,.named j]) == some false
#guard m.relations (.differentIndividuals [] [.named i,.anon i.val]) == some false
#guard m.relations (.objectPropertyAssertion [] (.inverse p) (.anon "last") (.named k)) == some true
#guard m.relations (.negativeObjectPropertyAssertion [] (.prop p) (.named k) (.anon "last")) ==
  some false
#guard m.relations (.negativeObjectPropertyAssertion [] (.prop q) (.named k) (.anon "last")) ==
  some true
#guard m.relations (.classAssertion [] (.cls DS.thing) (.named i)) == none

end L4Factoidal.OWL.Finite.RelationTests
