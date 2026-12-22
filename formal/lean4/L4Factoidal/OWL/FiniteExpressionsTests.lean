import L4Factoidal.OWL.FiniteExpressions

/-! Table 4 on three objects. Two names denote the same successor.
An anonymous label with the same spelling denotes another object. -/
namespace L4Factoidal.OWL.Finite.Model.ExpressionTests
open L4Factoidal.RDF Struct

private def a : WfIri := ⟨"urn:test:A",rfl⟩
private def p : WfIri := ⟨"urn:test:p",rfl⟩
private def i : WfIri := ⟨"urn:test:i",rfl⟩
private def j : WfIri := ⟨"urn:test:j",rfl⟩

private def sample : Model 2 where
  classesAt c x := c == a && x == 1
  edges r x y := r == p && ((x == 0 && y != 0) || (x == 1 && y == 1))
  named name := if name == i || name == j then 1 else 0
  anonymous _ := 2

-- Cardinality uses the distinct denotations in the domain.
private def aliases : ClassExpr := .oneOf [.named i, .named j]
private def both : ClassExpr := .union [aliases, .oneOf [.anon i.val]]
private def run (c : ClassExpr) (x : Point 2) := covers c && sample.expr c x

#guard run (.exactCard 2 (.prop p) none) 0
#guard run (.minCard 2 (.prop p) (some both)) 0
#guard !run (.maxCard 1 (.prop p) (some both)) 0
#guard run (.exactCard 1 (.prop p) (some aliases)) 0
#guard !run (.minCard 2 (.prop p) (some aliases)) 0
#guard run (.maxCard 1 (.prop p) (some aliases)) 0
#guard run (.exactCard 0 (.prop p) none) 2
#guard run (.exactCard 1 (.inverse p) (some (.complement aliases))) 1

-- The qualifier must hold at the successor, including under inversion.
private def selected : ClassExpr := .intersection [.cls a, .hasSelf (.prop p)]
#guard run (.someValuesFrom (.prop p) selected) 0
#guard !run (.allValuesFrom (.prop p) selected) 0
#guard run (.allValuesFrom (.prop p) selected) 2
#guard !run (.someValuesFrom (.prop p) selected) 2
#guard run (.someValuesFrom (.inverse p) (.exactCard 2 (.prop p) none)) 1
#guard run (.hasValue (.prop p) (.anon i.val)) 0
#guard !run (.hasValue (.prop p) (.anon i.val)) 1
#guard run (.hasValue (.prop p) (.named i)) 1

-- Built-ins override the candidate's empty proposals.
#guard run (.exactCard 3 (.prop DS.topObject) (some (.cls DS.thing))) 0
#guard run (.maxCard 0 (.prop DS.bottomObject) none) 0
#guard !run (.cls DS.nothing) 0

-- Unsupported data restrictions cannot supply evidence under negation,
-- in a dead branch, or as a qualifier of a cardinality test.
private def outside : ClassExpr := .dataAllValuesFrom [p] (.datatype a)
#guard !covers (.complement outside)
#guard !covers (.union [.cls DS.thing, outside])
#guard !covers (.maxCard 3 (.prop DS.bottomObject) (some outside))

private def data : Model 1 where
  dataAt d x := d == p && x == 0
private def full := ClassExpr.dataMinCard 1 p none
private def empty := ClassExpr.dataExactCard 0 p none
#guard covers full && covers empty
#guard data.expr full 0 && !data.expr full 1
#guard !data.expr empty 0 && data.expr empty 1
#guard covers (.dataMinCard 0 p (some (.datatype a)))
#guard data.expr (.dataMaxCard 0 DS.bottomData none) 0
#guard !data.expr (.dataMaxCard 0 DS.topData none) 1
#guard covers (.dataHasValue p (Literal.string ""))
#guard data.expr (.dataHasValue p (Literal.string "")) 0
#guard !data.expr (.dataHasValue p (Literal.string "")) 1
#guard !covers (.dataMinCard 1 p (some (.datatype a)))
#guard !covers (.dataExactCard 1 p none)
#guard !covers (.dataMaxCard 1 p none)
#guard !covers (.dataExactCard 0 p (some (.datatype a)))

end L4Factoidal.OWL.Finite.Model.ExpressionTests
