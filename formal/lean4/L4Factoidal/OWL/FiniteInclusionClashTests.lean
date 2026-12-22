import L4Factoidal.OWL.FiniteInclusionClash

/-! Finite class inclusions and vacuous subclass conclusions. A negative
guard checks that the bounded search leaves an inference open. -/
namespace L4Factoidal.OWL.FiniteInclusionClash.Tests
open L4Factoidal.RDF Struct

private def a := ClassExpr.cls ⟨"urn:a",rfl⟩
private def b := ClassExpr.cls ⟨"urn:b",rfl⟩
private def c := ClassExpr.cls ⟨"urn:c",rfl⟩
private def d := ClassExpr.cls ⟨"urn:d",rfl⟩
private def u := ClassExpr.cls ⟨"urn:u",rfl⟩
private def e := ClassExpr.cls ⟨"urn:e",rfl⟩
private def top := ClassExpr.cls DS.thing
private def bottom := ClassExpr.cls DS.nothing
private def i := Individual.named ⟨"urn:i",rfl⟩
private def j := Individual.named ⟨"urn:j",rfl⟩
private def k := Individual.named ⟨"urn:k",rfl⟩
private def sub := Axiom.subClassOf []
private def eqv (x y : ClassExpr) := Axiom.equivalentClasses [] [x,y]
private def inv := Axiom.objectPropertyCharacteristic [] .inverseFunctional
private def r := ObjPropExpr.prop ⟨"urn:r",rfl⟩
private def s := ObjPropExpr.prop ⟨"urn:s",rfl⟩
private def t := ObjPropExpr.prop ⟨"urn:t",rfl⟩
private def p := ObjPropExpr.prop ⟨"urn:p",rfl⟩
private def q := ObjPropExpr.prop ⟨"urn:q",rfl⟩
private def limit := sub a (.union [.oneOf [i],.oneOf [j],.oneOf [k]])
private def population := eqv a (.oneOf [i,j,k])
private def united := eqv u (.union [b,c])
private def apart := Axiom.disjointClasses [] [b,c]
private def route := [sub u (.someValuesFrom r d),sub d (.someValuesFrom s a),
  sub a (.someValuesFrom t b),sub b (.someValuesFrom p a)]
private def injective := [inv r,inv s,inv t,inv p]
private def forceC := [sub b (.someValuesFrom q c),inv q]
private def skeleton := route ++ injective ++ forceC
private def problem := skeleton ++ [united,apart]
private def goals := [sub d bottom,sub a bottom,sub a top,sub b bottom,sub c bottom]

-- U contains B and C. U → D → A → B transfers all lower bounds,
-- and B → A bounds B by the finite cover of A. Thus C is empty.
-- B → C propagates emptiness to the other classes.
#guard checkEntails (problem ++ [limit]) goals
#guard checkEntails ([limit] ++ problem.reverse ++ problem) goals.reverse
#guard checkEntails (problem ++ [sub a (.oneOf [i,i])]) goals
#guard checkEntails (problem ++ [sub a (.oneOf [i])]) [sub u e]
#guard checkEntails (route ++ injective ++ [united,apart,limit]) [sub c bottom]
#guard !checkEntails (route ++ injective ++ [united,apart,limit]) [sub b bottom]
#guard !checkEntails (problem ++ [limit]) (goals ++ [sub e bottom])
#guard !checkEntails (problem ++ [limit]) (goals ++ [.classAssertion [] a i])
#guard !checkEntails problem goals
#guard !checkEntails (problem ++ [sub a (.union [.oneOf [i],e])]) goals
#guard !checkEntails (skeleton ++ [limit,united]) goals
#guard !checkEntails (skeleton ++ [limit,apart,sub u (.union [b,c])]) goals
#guard !checkEntails (skeleton ++ [limit,united,.disjointClasses [] [b,b]]) goals

-- Inverse functionality suffices. Functionality alone permits merging
-- the images of distinct sources.
private def partialRoute := route ++ [inv s,inv t,inv p,united,apart,limit]
#guard !checkEntails (partialRoute ++ [.objectPropertyCharacteristic [] .functional r])
  [sub c bottom]
#guard checkEntails (partialRoute ++ [inv r]) [sub c bottom]
#guard checkEntails (route ++ injective ++ [limit,sub (.union [c,b]) u,
  .disjointClasses [] [c,b,e]]) [sub c bottom]

-- A cover alone does not force an instance. Reversing the inclusion
-- as well supplies a witness. No unique-name assumption is made.
#guard !check (problem ++ [limit])
#guard !check (problem ++ [sub a (.oneOf [i,j,k])])
#guard !check (problem ++ [sub (.oneOf [i,j,k]) a])
#guard check (problem ++ [population])
#guard check (problem ++ [eqv (.oneOf [i,i]) a])
#guard check (problem ++ [limit,sub (.oneOf [.anon "x"]) c])
#guard !check (problem ++ [limit,sub (.oneOf [i]) e])
#guard !check (problem ++ [limit,sub (.oneOf []) c])
#guard !check (route ++ injective ++ [united,apart,population])

end L4Factoidal.OWL.FiniteInclusionClash.Tests
