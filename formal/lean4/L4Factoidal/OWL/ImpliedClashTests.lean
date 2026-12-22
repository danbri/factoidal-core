import L4Factoidal.OWL.ImpliedClash

/-! Controls for refutation at a single object and its required successors. -/
namespace L4Factoidal.OWL.ImpliedClash.Tests
open L4Factoidal.RDF Struct

private def a : ClassExpr := .cls ⟨"urn:test:a",rfl⟩
private def b : ClassExpr := .cls ⟨"urn:test:b",rfl⟩
private def c : ClassExpr := .cls ⟨"urn:test:c",rfl⟩
private def d : ClassExpr := .cls ⟨"urn:test:d",rfl⟩
private def p : WfIri := ⟨"urn:test:p",rfl⟩
private def q : WfIri := ⟨"urn:test:q",rfl⟩
private def r := ObjPropExpr.prop p
private def i := Individual.named p
private def fact (e : ClassExpr) := Axiom.classAssertion [] e i
private def sub (e f : ClassExpr) := Axiom.subClassOf [] e f
private def eqv (e f : ClassExpr) := Axiom.equivalentClasses [] [e,f]
private def neg (e : ClassExpr) := ClassExpr.complement e
private def bottom := ClassExpr.cls DS.nothing
private def top := ClassExpr.cls DS.thing

#guard !check []
#guard !check [sub a b,sub b a,sub a bottom]
#guard check [fact bottom]
#guard check [eqv bottom top]
#guard check [fact (.someValuesFrom r bottom)]
#guard !check [fact (.allValuesFrom r bottom)]
#guard !check [fact (.someValuesFrom r a),fact (.allValuesFrom (.inverse p) bottom)]
#guard !check [fact a,.classAssertion [] (neg a) (.anon p.val)]
#guard check [fact (neg (neg a)),fact (neg a)]

private def path := [fact a,sub a c,sub c (.allValuesFrom r c),
  sub (.allValuesFrom r c) d,sub a (neg d)]
#guard check path
#guard check (path.reverse ++ path)
#guard check [eqv a (.intersection [b,c]),fact a,sub c d,sub d (neg b)]
#guard check [eqv a (.intersection [b,c]),fact a,sub (.intersection [c,b,b]) (neg a)]
#guard !check [fact b,sub a b,sub a (neg b)]
#guard check [fact (.union [a,b]),sub a (neg (.union [a,d])),sub b (neg b)]
#guard !check [fact (.union [a,b]),sub a (neg a)]

private def bounds (l u : ClassExpr) := [eqv a (.intersection [l,u]),fact a]
#guard check (bounds (.minCard 2 r none) (.maxCard 1 r none))
#guard check (bounds (.minCard 1 r (some b)) (.exactCard 0 r none))
#guard !check (bounds (.minCard 1 r none) (.maxCard 0 r (some b)))
#guard !check (bounds (.minCard 1 r none) (.exactCard 0 (.inverse p) none))
#guard !check (bounds (.minCard 1 r none) (.dataMaxCard 0 p none))
#guard check (bounds (.dataExactCard 1 p none) (.dataMaxCard 0 p none))
#guard check (bounds (.dataMinCard 1 p none) (.dataExactCard 0 p none))
#guard !check (bounds (.dataMinCard 1 p none) (.dataExactCard 0 q none))
#guard !check (bounds (.dataExactCard 1 p none) (.dataMaxCard 1 p none))

private def two := [fact (.someValuesFrom r b),fact (.someValuesFrom r c),sub b (neg c)]
#guard !check two
#guard !check (fact (.maxCard 2 r none) :: two)
#guard check (fact (.maxCard 1 r none) :: two)
#guard check (fact (.allValuesFrom r c) :: two)
#guard check [fact (.someValuesFrom (.inverse p) c),sub c b,
  fact (.allValuesFrom (.inverse p) (neg b))]

-- Negating an upper bound preserves the property and the qualifier.
-- Both branches of the union must fail at the same successor.
private def fork := [fact (.someValuesFrom r (neg (.maxCard 1 (.prop q) none))),
  fact (.allValuesFrom r (.union [a,neg (.minCard 2 (.prop q) none)])),
  fact (.allValuesFrom r b)]
#guard check (sub a (neg b) :: fork)
#guard !check fork
#guard check [fact (neg (.maxCard 4 r (some c))),fact (.maxCard 4 r none)]
#guard !check [fact (neg (.maxCard 4 r (some c))),fact (.maxCard 4 r (some d))]
#guard check [fact (neg (.minCard 5 r none)),fact (.minCard 5 r (some d))]
#guard !check [fact (neg (.minCard 5 r (some d))),fact (.minCard 5 r none)]
#guard check [fact (neg (.dataMaxCard 1 p none)),fact (.dataMaxCard 1 p none)]
#guard !check [fact (neg (.dataMaxCard 1 p none)),fact (.dataMaxCard 1 q none)]
#guard check [fact (neg (.dataMinCard 2 p none)),fact (.dataMinCard 2 p none)]
#guard !check [fact (neg (.dataMinCard 2 p none)),fact (.dataMinCard 1 p none)]

end L4Factoidal.OWL.ImpliedClash.Tests
