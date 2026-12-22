/-
OWL 2 Direct Semantics controls for property equivalence, including
WebOnt-equivalentProperty-004 as parsed structural axioms.
-/
import L4Factoidal.OWL.FunctionalEquivalenceCheck

namespace L4Factoidal.OWL.FunctionalEquivalenceCheck.Tests
open L4Factoidal.RDF Struct

private def p : ObjPropExpr := .prop ⟨"urn:p", rfl⟩
private def q : ObjPropExpr := .prop ⟨"urn:q", rfl⟩
private def r : ObjPropExpr := .inverse ⟨"urn:r", rfl⟩
private def d : ClassExpr := .cls ⟨"urn:d", rfl⟩
private def e : ClassExpr := .cls ⟨"urn:e", rfl⟩
private def v : Individual := .named ⟨"urn:v", rfl⟩
private def w : Individual := .anon "urn:v"
private def x : Individual := .named ⟨"urn:x", rfl⟩
private def fn := Axiom.objectPropertyCharacteristic [] .functional
private def dom := Axiom.objectPropertyDomain []
private def eqc := Axiom.equivalentClasses []
private def eqp := Axiom.equivalentObjectProperties []
private def sub := Axiom.subClassOf []
private def subp (a b : ObjPropExpr) := Axiom.subObjectPropertyOf [] (.single a) b
private def edge := Axiom.objectPropertyAssertion []
private def thing := Axiom.classAssertion [] (.cls DS.thing)
private def pv := ClassExpr.hasValue p v
private def qv := ClassExpr.hasValue q v
private def qw := ClassExpr.hasValue q w
private def domains := [dom p d, dom q d]
private def functions := [fn q, fn p]
private def constraints := domains ++ functions
private def defs := [eqc [d,pv], eqc [d,qv]]
private def basis := constraints ++ defs
private def goalEq := eqp [p,q]

-- Both domains are d and both functions are forced to take value v.
#guard check (thing v :: basis) [goalEq]
#guard check (basis.reverse ++ basis) [eqp [q,p,q], subp p q, subp q p]
#guard check (eqc [qv,d,pv] :: constraints) [goalEq]
#guard check (constraints ++ [sub d pv, sub d qv]) [goalEq]
#guard check (fn r :: dom r d :: sub d (.hasValue r v) :: basis) [eqp [r,p,q]]
#guard !check basis [eqp [r,p,q]]
#guard !check basis [goalEq, subp p r]

-- A one-way inclusion only requires the source role's functionality
-- and domain. The opposite direction needs independent evidence.
private def forward := fn p :: dom p d :: defs
#guard check forward [subp p q]
#guard !check forward [subp q p]
#guard !check forward [goalEq]
#guard !check (domains ++ defs) [goalEq]
#guard !check (functions ++ defs) [goalEq]
#guard !check (constraints ++ [sub pv d, sub d qv]) [goalEq]
#guard !check (constraints ++ [sub d pv, sub e qv]) [goalEq]
#guard !check (constraints ++ [sub d pv, sub d (.hasValue r v)]) [goalEq]
#guard !check (constraints ++ [sub d pv, sub d (.someValuesFrom q d)]) [goalEq]

-- Named and anonymous identifiers with the same spelling need a
-- reason for equality. Both uses of the same anonymous label agree.
private def distinctSpellings := constraints ++ [sub d pv, sub d qw]
#guard !check distinctSpellings [goalEq]
#guard check (.sameIndividual [] [w,x,v] :: distinctSpellings) [goalEq]
#guard !check (.sameIndividual [] [x,v] :: distinctSpellings) [goalEq]
#guard check (constraints ++ [sub d (.hasValue p w), sub d qw]) [goalEq]

-- The subclass expression is compared structurally.
private def ab := ClassExpr.union [d,e]
private def ba := ClassExpr.union [e,d,e]
#guard check (functions ++ [dom p ab, dom q ba, sub ba pv, eqc [qv,ab]]) [goalEq]

-- Explicit equivalence, mutual subproperties, and edge transfer.
#guard check [goalEq, edge q x v] [thing x, edge p x v, thing v]
#guard check [goalEq] [subp p q, subp q p]
#guard check [subp q p, subp p q] [goalEq]
#guard check (edge q x v :: basis) [edge p x v]
#guard !check [goalEq, edge q x v] [edge p v x]
#guard !check [subp p q] [goalEq]
#guard !check [subp q p, .subObjectPropertyOf [] (.chain [p,p]) q] [goalEq]

end L4Factoidal.OWL.FunctionalEquivalenceCheck.Tests
