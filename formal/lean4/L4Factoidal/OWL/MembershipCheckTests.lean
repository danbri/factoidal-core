/-
Ground class assertion controls for MembershipCheck. Existing facts
include explicit complements. An unknown class is never treated as empty.
-/
import L4Factoidal.OWL.MembershipCheck

namespace L4Factoidal.OWL.MembershipCheck.Tests
open Struct

private def a : Individual := .named ⟨"urn:a", rfl⟩
private def b : Individual := .named ⟨"urn:b", rfl⟩
private def t := Individual.anon "t"
private def p : ObjPropExpr := .prop ⟨"urn:p", rfl⟩
private def q : ObjPropExpr := .prop ⟨"urn:q", rfl⟩
private def x : ClassExpr := .cls ⟨"urn:x", rfl⟩
private def y : ClassExpr := .cls ⟨"urn:y", rfl⟩
private def z : ClassExpr := .cls ⟨"urn:z", rfl⟩
private def w : ClassExpr := .cls ⟨"urn:w", rfl⟩
private def neg := ClassExpr.complement
private def ands := ClassExpr.intersection
private def eqs := Axiom.equivalentClasses []
private def sub := Axiom.subClassOf []
private def fact := Axiom.classAssertion []
private def edge := Axiom.objectPropertyAssertion []
private def pair := eqs [x, ands [y, neg z]]

-- Both directions of an equivalence, with a one-way inclusion.
#guard check [pair, fact x a] [fact (neg z) a, fact y a]
#guard check [pair, fact y a, fact (neg z) a, sub x w] [fact w a]
#guard !check [pair, fact y a] [fact x a]
#guard !check [pair, fact y a, fact (neg z) b] [fact x a]
#guard !check [sub x y, fact y a] [fact x a]
#guard !check [pair, fact x a] [fact y a, fact z a]
#guard !check [pair, fact x a] [fact y a, edge p a b]

-- Repeated and permuted operands, and membership at a shared witness.
private def many := eqs [w, ands [neg z, y, y], x]
private def existsX := eqs [.someValuesFrom p x, z]
private def path := [existsX, edge p a t, many, fact y t, fact (neg z) t]
private def goals := [fact z a, fact (.cls DS.thing) b, .declaration [] .cls ⟨"urn:z", rfl⟩]
#guard check path goals
#guard check (path.reverse ++ path) (goals ++ goals.reverse)
#guard !check [existsX, edge q a t, fact x t] goals
#guard !check [existsX, edge p t a, fact x t] goals
#guard !check [existsX, edge p a t, fact x (.anon "other")] goals

-- All other conjuncts must hold, including repeated occurrences modulo
-- membership. Exclusion must be explicit and concern this individual.
private def banned := sub (ands [x, neg z, y, neg z]) w
private def required := [fact x a, fact y a, fact (neg w) a]
#guard check (banned :: required) [fact z a]
#guard check [pair, fact (neg x) a, fact y a] [fact z a]
#guard !check [banned, fact x a, fact (neg w) a] [fact z a]
#guard !check [banned, fact x a, fact y a] [fact z a]
#guard !check [banned, fact x a, fact y a, fact (neg w) b] [fact z a]

-- No circular justification. The client cap uses distinct subjects.
#guard !check [sub x y, sub y x, fact z a] [fact x a]
#guard check (pair :: List.replicate (maxIndividuals + 1) (fact x a)) [fact y a]
#guard !check (pair :: ((List.range (maxIndividuals + 1)).map fun n =>
  fact x (.anon (toString n)))) [fact y (.anon "0")]

end L4Factoidal.OWL.MembershipCheck.Tests
