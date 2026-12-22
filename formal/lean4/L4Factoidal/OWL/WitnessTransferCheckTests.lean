import L4Factoidal.OWL.WitnessTransferCheck

/-! Requirements on the same successor. In every negative control
the search must decline, including when the same names recur. -/
namespace L4Factoidal.OWL.WitnessTransferCheck.Tests
open L4Factoidal.RDF Struct

private def r := ObjPropExpr.prop ⟨"urn:r",rfl⟩
private def s := ObjPropExpr.prop ⟨"urn:s",rfl⟩
private def p := ObjPropExpr.prop ⟨"urn:p",rfl⟩
private def u := ObjPropExpr.prop ⟨"urn:u",rfl⟩
private def v := ObjPropExpr.prop ⟨"urn:v",rfl⟩
private def a := ClassExpr.cls ⟨"urn:a",rfl⟩
private def b := ClassExpr.cls ⟨"urn:b",rfl⟩
private def c := ClassExpr.cls ⟨"urn:c",rfl⟩
private def d : WfIri := ⟨"urn:d",rfl⟩
private def x := Individual.anon "x"
private def fact (e : ClassExpr) := Axiom.classAssertion [] e x
private def ex := ClassExpr.someValuesFrom
private def allVia := ClassExpr.allValuesFrom
private def neg := ClassExpr.complement
private def both := ClassExpr.intersection
private def equiv := Axiom.equivalentClasses []
private def inv := Axiom.inverseObjectProperties []
private def below (f g : ObjPropExpr) := Axiom.subObjectPropertyOf [] (.single f) g
private def one := Axiom.objectPropertyCharacteristic [] .functional
private def limit (f : ObjPropExpr) := ClassExpr.maxCard 1 f none

-- One round learns that an s-edge exists, the next that its
-- target must be the original r-target. Hence the source is in a.
private def source := [fact (neg a), fact (ex r (both [allVia v a,allVia u (ex s a)]))]
private def links := [inv u r,inv s v,below s r]
private def base := source ++ links ++ [one r]
#guard check base
#guard check (base.reverse ++ base)
#guard check (source ++ links ++ [fact (limit r)])
#guard !check (source ++ links)
#guard !check (source ++ [inv r u,below s r,one r])
-- If r itself is below s, the inverse universal applies immediately.
#guard check (source ++ [inv u r,inv v s,below r s])
#guard !check (source ++ [inv u r,inv v s,below p s,one r])
#guard !check (source ++ links ++ [fact (.maxCard 1 r (some b))])
#guard !check (source ++ links ++ [.classAssertion [] (limit r) (.anon "other")])

-- One s-edge identifies two otherwise independent witnesses.
private def two := [fact (ex r a),fact (ex p (both [neg a,allVia u (ex s (.cls DS.thing))])),
  inv p u,one p,below s p,below s r]
#guard check (two ++ [one r])
#guard !check two
#guard check [fact (neg a),fact (limit r),fact (ex r (allVia v a)),fact (ex s b),
  inv s v,below s r]

-- The inverse restriction forces the starting object to be the
-- unique predecessor, so this object must be in ∀s.a.
private def predecessor (q : ObjPropExpr) :=
  [fact (ex s (neg a)),fact (ex r (both [limit q,ex q (allVia s a)]))]
#guard check (predecessor r.converse)
#guard check (predecessor u ++ [inv u r])
#guard !check (predecessor u)
#guard !check [fact (ex s (neg a)),fact (ex r (ex r.converse (allVia s a)))]

-- Recognise an intersection as a filler of an existential on a
-- left-hand side. An open branch must survive without uniqueness.
private def joint := [fact (ex p a),fact (ex s b),below s r,below p r,
  equiv [c,both [b,a]],.subClassOf [] (ex p c) (.dataMaxCard 0 d none),
  fact (.dataMinCard 1 d none)]
#guard check (joint ++ [one r])
#guard !check joint
#guard check [fact (ex r a),fact (allVia r b),fact (allVia r (.dataMinCard 1 d none)),
  equiv [both [a,b],.dataExactCard 0 d none]]
#guard !check [fact (ex r a),fact (ex r b),fact (allVia r (.dataMinCard 1 d none)),
  equiv [both [a,b],.dataExactCard 0 d none]]
#guard !check (List.replicate maxAxioms (fact a) ++ base)

end L4Factoidal.OWL.WitnessTransferCheck.Tests
