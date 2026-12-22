import L4Factoidal.OWL.SharedSuccessorClash

/-! Shared successors under Direct Semantics. Positive controls require
a contradiction. Negative controls leave the case open. -/
namespace L4Factoidal.OWL.SharedSuccessorClash.Tests
open L4Factoidal.RDF Struct

private def role : WfIri := ⟨"urn:p",rfl⟩
private def data : WfIri := ⟨"urn:count",rfl⟩
private def p := ObjPropExpr.prop role
private def q := ObjPropExpr.prop ⟨"urn:q",rfl⟩
private def r := ObjPropExpr.prop ⟨"urn:r",rfl⟩
private def s := ObjPropExpr.prop ⟨"urn:s",rfl⟩
private def a := ClassExpr.cls ⟨"urn:A",rfl⟩
private def b := ClassExpr.cls ⟨"urn:B",rfl⟩
private def c := ClassExpr.cls ⟨"urn:C",rfl⟩
private def d := ClassExpr.cls ⟨"urn:D",rfl⟩
private def e := ClassExpr.cls ⟨"urn:E",rfl⟩
private def f := ClassExpr.cls ⟨"urn:F",rfl⟩
private def g := ClassExpr.cls ⟨"urn:G",rfl⟩
private def top := ClassExpr.cls DS.thing
private def x := Individual.anon "subject"
private def y := Individual.named ⟨"urn:other",rfl⟩
private def ex := ClassExpr.someValuesFrom
private def allVia := ClassExpr.allValuesFrom
private def inv := ClassExpr.complement
private def both := ClassExpr.intersection
private def either := ClassExpr.union
private def equiv := Axiom.equivalentClasses []
private def has (t : ClassExpr) := Axiom.classAssertion [] t x
private def sub := Axiom.subClassOf []
private def below (u v : ObjPropExpr) := Axiom.subObjectPropertyOf [] (.single u) v
private def one := Axiom.objectPropertyCharacteristic [] .functional
private def maxOne (u : ObjPropExpr) := ClassExpr.maxCard 1 u none

-- A required subproperty edge shares its target with the two
-- existential witnesses, one through each functional superproperty.
private def parts := [ex p a, ex q (inv a), ex r top]
private def links := [below r p,below r q]
private def functions := [one p,one q]
private def source := [has c,equiv [c,both parts]]
private def base := source ++ links ++ functions
#guard check base
#guard check (base.reverse ++ base)
#guard check (source ++ links ++ [sub top (maxOne p),sub top (maxOne q)])
#guard check (source ++ links ++ [has (maxOne p),has (maxOne q)])
#guard check (source ++ links ++ [has (.exactCard 1 p none),one q])
#guard check ([has (ex p a),has (ex q (inv a)),has (ex r b)] ++ links ++ functions)
#guard !check (source ++ links ++ [one p])
#guard !check (source ++ links ++ [one q])
#guard !check (source ++ functions ++ [below p r,below q r])
#guard !check ([has (ex p a),has (ex q (inv a))] ++ links ++ functions)
#guard !check (source ++ links ++ [one r])
#guard !check (source ++ links ++ [one p,has (.maxCard 1 q (some b))])
#guard !check (source ++ links ++ [one p,.classAssertion [] (maxOne q) y])
#guard !check (source ++ links ++ [one p,one (.inverse role)])
#guard !check (source ++ [below r p,below s q] ++ functions)

-- The resulting requirements can conflict through subclass inclusions
-- or through upper and lower data cardinality bounds on the same value.
private def positive := [has (both [ex p a,ex q b,ex r top])]
private def asserted := positive ++ functions ++ links
#guard check (asserted ++ [sub a (inv b)])
#guard check (asserted ++ [sub a c,sub c (inv b)])
#guard check (asserted ++ [.disjointClasses [] [a,b,c]])
#guard check (asserted ++ [equiv [a,.dataMaxCard 0 data none],equiv [b,.dataMinCard 1 data none]])
#guard !check (asserted ++ [.disjointClasses [] [a,a,c]])
#guard !check (asserted ++ [equiv [a,.dataMaxCard 1 data none],equiv [b,.dataMinCard 1 data none]])

-- Two subproperties of one functional property share a witness. A
-- denied existential and a bound expressed by negation also apply.
private def forbidden := [has (ex p a),has (ex q b),has (inv (ex p (both [a,b])))]
#guard check (forbidden ++ [one r,below p r,below q r])
#guard !check (forbidden ++ [below p r,below q r])
#guard check [has (ex p a),has (ex p b),has (inv (.minCard 2 p none)),.disjointClasses [] [a,b]]
#guard !check [has (ex p a),has (ex p b),has (inv (.minCard 3 p none)),.disjointClasses [] [a,b]]

-- A universal applies without any uniqueness requirement. The four
-- clauses at the successor exclude all assignments to two memberships.
-- The unrelated unions at the parent need no case split.
private def left := sub c (both [either [a,b],either [a,inv b]])
private def right := sub d (both [either [inv a,b],either [inv a,inv b]])
private def noise := both ((List.range 32).map fun n => either [a,.minCard n r none])
private def root := [has e,sub e (both [f,g,noise]),sub f (ex p c)]
#guard check (root ++ [sub g (allVia p d),left,right])
#guard check (root ++ [sub g (allVia q d),left,right,below p q])
#guard !check (root ++ [sub g (allVia q d),left,right])
#guard !check (root ++ [sub g (allVia p d),left,sub d (either [inv a,b])])
#guard !check [has (allVia p c),has (allVia p d),left,right]
#guard !check [has (ex p c),has (ex p d),left,right]

-- Two successive witness choices use local bounds at different objects.
-- Omitting either one lets the corresponding witnesses be independent.
private def u := ObjPropExpr.prop ⟨"urn:u",rfl⟩
private def v := ObjPropExpr.prop ⟨"urn:v",rfl⟩
private def levels := [below p r,below q r,below u s,below v s,.disjointClasses [] [a,b]]
private def nested := [ex p (both [maxOne s,ex u a]),ex q (both [maxOne s,ex v b])]
#guard check (has (both (inv (.minCard 2 r none) :: nested)) :: levels)
#guard !check (has (both nested) :: levels)
#guard !check (has (both [maxOne r,ex p (ex u a),ex q (ex v b)]) :: levels)
#guard !check (has (both [maxOne r,maxOne s,ex p (ex u a),ex q (ex v b)]) :: levels)

end L4Factoidal.OWL.SharedSuccessorClash.Tests
