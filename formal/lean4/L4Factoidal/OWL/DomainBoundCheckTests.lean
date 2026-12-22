/-
Controls for bounds imposed on the object domain by a common target.
-/
import L4Factoidal.OWL.DomainBoundCheck

namespace L4Factoidal.OWL.DomainBoundCheckTests
open Struct DomainBoundCheck

private def p : ObjPropExpr := .prop ⟨"urn:p",rfl⟩
private def q : ObjPropExpr := .prop ⟨"urn:q",rfl⟩
private def r : ObjPropExpr := .prop ⟨"urn:r",rfl⟩
private def s : ObjPropExpr := .prop ⟨"urn:s",rfl⟩
private def u : ClassExpr := .cls ⟨"urn:U",rfl⟩
private def c : ClassExpr := .cls ⟨"urn:C",rfl⟩
private def top : ClassExpr := .cls DS.thing
private def i : Individual := .named ⟨"urn:i",rfl⟩
private def j : Individual := .named ⟨"urn:j",rfl⟩

private def sub := Axiom.subClassOf []
private def inv := Axiom.inverseObjectProperties [] p q
private def target := sub top (.someValuesFrom p (.oneOf [i]))
private def limit (e : ClassExpr) := Axiom.classAssertion [] e i
private def upper (n : Nat) := limit (.maxCard n q none)
private def witness := Axiom.classAssertion [] u (.anon "x")
private def lower := sub u (.minCard 3 r none)
private def base := [witness,lower,inv,target,upper 2]

#guard check base
#guard check base.reverse
#guard check (base ++ base)
#guard !check [lower,inv,target,upper 2]
#guard !check [witness,lower,inv,target,upper 3]
#guard !check [witness,lower,target,upper 2]
#guard !check [witness,lower,inv,target,.classAssertion [] (.maxCard 2 q none) j]
#guard !check [witness,lower,inv,sub u (.hasValue p i),upper 2]
#guard !check [witness,lower,inv,sub top (.someValuesFrom p (.oneOf [i,j])),upper 2]

-- Converse syntax and either order of a property inclusion and inversion.
#guard check [witness,lower,target,limit (.maxCard 2 (.inverse ⟨"urn:p",rfl⟩) none)]
#guard check [witness,lower,target,.subObjectPropertyOf [] (.single p) s,
  .inverseObjectProperties [] s q,upper 2]
#guard check [witness,lower,target,inv,.subObjectPropertyOf [] (.single q) s,
  limit (.maxCard 2 s none)]
#guard !check [witness,lower,target,inv,.subObjectPropertyOf [] (.single s) q,
  limit (.maxCard 2 s none)]

-- A singleton can be known via an equivalence or an explicit has-value.
#guard check [witness,lower,inv,sub top (.someValuesFrom p c),
  .equivalentClasses [] [.oneOf [i],c],upper 2]
#guard check [witness,lower,inv,sub top (.hasValue p i),upper 2]

-- Qualified lower bounds suffice. An upper bound needs full coverage.
#guard check [witness,sub u (.exactCard 3 r (some c)),inv,target,
  limit (.exactCard 2 q (some top))]
#guard !check [witness,lower,inv,target,limit (.maxCard 2 q (some c))]
#guard check [witness,lower,inv,target,limit (.maxCard 2 q (some c)),sub top c]
#guard !check [witness,sub u (.dataMinCard 3 ⟨"urn:data",rfl⟩ none),inv,target,upper 2]

-- The domain is nonempty independently of any minimum assertions.
#guard check [inv,target,upper 0]
#guard !check [inv,target,upper 1]

end L4Factoidal.OWL.DomainBoundCheckTests
