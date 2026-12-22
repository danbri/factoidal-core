/-
Controls for pointwise Boolean entailment, including the class patterns
in WebOnt-Class-005-direct, WebOnt-equivalentClass-006, WebOnt-unionOf-003
and WebOnt-unionOf-004. These are structural inputs. RDF parsing and
OWL 2 DL eligibility are separate tests.
-/
import L4Factoidal.OWL.BooleanClassCheck

namespace L4Factoidal.OWL.BooleanClassCheck.Tests
open L4Factoidal.RDF Struct

private def u : WfIri := ⟨"urn:u", rfl⟩
private def v : WfIri := ⟨"urn:v", rfl⟩
private def w : WfIri := ⟨"urn:w", rfl⟩
private def a : Individual := .named u
private def b : Individual := .named v
private def c : ClassExpr := .cls u
private def d : ClassExpr := .cls v
private def e : ClassExpr := .cls w
private def top : ClassExpr := .cls DS.thing
private def bot : ClassExpr := .cls DS.nothing
private def decl : Axiom := .declaration [] .cls w

-- Excluded middle and De Morgan's law hold at every object.
#guard check [.classAssertion [] top a] [.classAssertion [] (.union [c,.complement c]) a]
#guard check [] [.equivalentClasses [] [.intersection [.complement c,.complement d],
  .complement (.union [c,d])]]
#guard !check [] [.equivalentClasses [] [.intersection [.complement c,.complement d],
  .complement (.intersection [c,d])]]
#guard check [] [.equivalentClasses [] [bot, .intersection [c,.complement c]]]
#guard check [] [.equivalentClasses [] [top, .union [d,.complement d], .complement bot]]
#guard !check [] [.equivalentClasses [] [top, .union [d,.complement d], bot]]

private def singletons : List Axiom :=
  [.equivalentClasses [] [c,.oneOf [a]], .equivalentClasses [] [d,.oneOf [b]]]
private def unionDef : Axiom := .equivalentClasses [] [e,.union [c,d]]
private def enumDef : Axiom := .equivalentClasses [] [e,.oneOf [a,b]]

-- Both directions of a definition, with no distinct-name assumption.
#guard check (enumDef :: singletons) [unionDef]
#guard check (unionDef :: singletons) [enumDef]
#guard check (unionDef :: singletons) [.equivalentClasses [] [.oneOf [b,a,b], e]]
#guard !check [enumDef] [unionDef]
#guard !check (unionDef :: singletons) [.equivalentClasses [] [e,.oneOf [a]]]
#guard !check singletons [.subClassOf [] c (.complement d)]
#guard check [] [.classAssertion [] (.oneOf [a,b]) a]
#guard !check [] [.classAssertion [] (.complement (.oneOf [b])) a]

-- Assertion scope, subclass transitivity, and distinct uses of the same IRI.
private def x : Individual := .anon "urn:u"
private def chain : List Axiom := [.subClassOf [] d e, .subClassOf [] c d]
#guard check chain [.subClassOf [] c e, decl]
#guard !check chain [.subClassOf [] e c]
#guard check (.classAssertion [] c x :: chain) [.classAssertion [] e x]
#guard !check (.classAssertion [] c x :: chain) [.classAssertion [] e a]
#guard !check [.classAssertion [] c a] [.classAssertion [] c b]
#guard !check [.classAssertion [] c a] [.subClassOf [] top c]
#guard !check [] [.classAssertion [] c a]

-- Unsupported assumptions do not prevent a proof. Every goal must pass.
private def other : Axiom := .subClassOf [] c (.hasSelf (.prop u))
#guard check (other :: chain) [.subClassOf [] c e]
#guard !check (other :: chain) [.subClassOf [] c e, other]
#guard !check [] [.subClassOf [] bot (.union [top,.hasSelf (.prop v)])]
#guard !check [] [.subClassOf [] bot (.complement (.complement (.complement
  (.complement (.complement (.complement (.complement (.complement c))))))))]
#guard !check [] [.subClassOf [] bot (.oneOf [a,b,x,.anon "1",.anon "2",.anon "3",.anon "4",.anon "5",
  .anon "6",.anon "7",.anon "8",.anon "9"])]
#guard !check (List.replicate 128 decl) [decl]

-- Vacuity, cardinality and direction. A qualified zero excludes only
-- qualifying successors. A lower bound does not identify a successor.
private def p := ObjPropExpr.prop u
private def r := ObjPropExpr.inverse u
private def existsP := ClassExpr.someValuesFrom p top
private def zeroP := ClassExpr.maxCard 0 p none
private def allP := ClassExpr.allValuesFrom p e

#guard check [] [.equivalentClasses [] [existsP, .minCard 1 p none, .complement zeroP]]
#guard check [] [.equivalentClasses [] [zeroP, .exactCard 0 p none, .allValuesFrom p bot]]
#guard check [] [.equivalentClasses [] [.exactCard 8 r none,
  .intersection [.minCard 8 r none,.maxCard 8 r none]]]
#guard check [] [.subClassOf [] zeroP allP]
#guard check [.classAssertion [] zeroP a] [.classAssertion [] allP a]
#guard !check [.classAssertion [] zeroP a] [.classAssertion [] allP b]
#guard !check [] [.subClassOf [] allP zeroP]
#guard !check [] [.subClassOf [] zeroP (.allValuesFrom r e)]
#guard !check [] [.subClassOf [] (.maxCard 0 p (some c)) allP]
#guard !check [] [.subClassOf [] existsP (.someValuesFrom p c)]
#guard !check [] [.subClassOf [] (.exactCard 1 p none) (.exactCard 1 r none)]

-- I5.2 uses an ordinary class as a filler. It is empty in every
-- satisfying interpretation only with both conflicting bounds.
private def lo := Axiom.subClassOf [] e (.minCard 1 r none)
private def hi := Axiom.subClassOf [] e (.maxCard 0 r none)
private def names : List Axiom :=
  [.equivalentClasses [] [c,existsP], .equivalentClasses [] [d,allP]]
private def dual := Axiom.equivalentClasses [] [d,.complement c]

#guard check (lo :: hi :: names) [dual]
#guard check (hi :: lo :: names.reverse ++ names) [dual]
#guard !check names [dual]
#guard !check (hi :: names) [dual]
#guard !check (lo :: names) [dual]
#guard !check (.subClassOf [] e zeroP :: lo :: names) [dual]
#guard !check (.classAssertion [] (.complement e) a :: names) [dual]

end L4Factoidal.OWL.BooleanClassCheck.Tests
