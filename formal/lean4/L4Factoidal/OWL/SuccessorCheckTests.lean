import L4Factoidal.OWL.SuccessorCheck

namespace L4Factoidal.OWL.SuccessorCheck.Tests
open L4Factoidal.RDF Struct

private def a : WfIri := ⟨"urn:a",rfl⟩
private def b : WfIri := ⟨"urn:b",rfl⟩
private def p : ObjPropExpr := .prop ⟨"urn:p",rfl⟩
private def q : ObjPropExpr := .inverse ⟨"urn:p",rfl⟩
private def edge (r : ObjPropExpr) (x : WfIri) (y : Individual) :=
  Axiom.objectPropertyAssertion [] r (.named x) y
private def restriction (r : ObjPropExpr) (c : WfIri) :=
  Axiom.classAssertion [] (.someValuesFrom r (.cls c)) (.named a)
private def existsP := restriction p DS.thing
private def witness := edge p a (.anon "x")
private def extras : List Axiom :=
  [.declaration [] .namedIndividual a, .classAssertion [] (.cls DS.thing) (.named a)]

#guard check [witness] [existsP]
#guard check [existsP] [witness]
#guard check (witness :: extras) (existsP :: extras)
#guard check [edge p a (.named b)] [existsP]
#guard check [existsP] [witness,edge p a (.anon "y"),witness,existsP]
#guard check [restriction q DS.thing] [edge q a (.anon "x")]
#guard !check [existsP] [edge p a (.named b)]
#guard !check [existsP] [edge p b (.anon "x")]
#guard !check [existsP] [edge q a (.anon "x")]
#guard !check [existsP] [witness, .classAssertion [] (.cls b) (.anon "x")]
#guard !check [witness] [restriction p b]
#guard !check [] [existsP]

-- Two separate existential restrictions are insufficient for a shared
-- target. A negative assertion can also rule out one proposed witness.
#guard !check [existsP,restriction q DS.thing] [witness,edge q a (.anon "x")]
#guard !check [existsP] [witness,.negativeObjectPropertyAssertion [] p (.named a) (.anon "x")]

end L4Factoidal.OWL.SuccessorCheck.Tests
