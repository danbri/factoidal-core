import L4Factoidal.OWL.SelfClash

/-! Class membership incompatible with ObjectHasSelf. The subject can
be an anonymous individual under the same assignment in both assertions. -/
namespace L4Factoidal.OWL.SelfClash.Tests
open L4Factoidal.RDF Struct

private def p : WfIri := ⟨"urn:about", rfl⟩
private def q : WfIri := ⟨"urn:other", rfl⟩
private def a : Individual := .named ⟨"urn:a", rfl⟩
private def b : Individual := .named ⟨"urn:b", rfl⟩
private def u : Individual := .anon "urn:a"
private def c : ClassExpr := .cls ⟨"urn:footnote", rfl⟩
private def d : ClassExpr := .cls ⟨"urn:note", rfl⟩
private def selfP := ClassExpr.hasSelf (.prop p)
private def dis := Axiom.disjointClasses []
private def fact := Axiom.classAssertion []
private def edge := Axiom.objectPropertyAssertion [] (.prop p)
private def premise := [dis [c,selfP], fact c a, edge a a]

#guard check premise
#guard check (premise.reverse ++ premise)
#guard check [fact c a, edge a a, dis [selfP,d,c]]
#guard check [dis [selfP,c], fact c u, edge u u]
#guard check [dis [c,.hasSelf (.inverse p)], edge a a, fact c a]
#guard check [dis [selfP,c], fact c a, .objectPropertyAssertion [] (.inverse p) a a]
#guard check [fact (.intersection [c,d]) u, edge u u, dis [selfP,.intersection [d,c]]]
#guard !check []
#guard !check [dis [selfP,c], fact c a]
#guard !check [dis [selfP,c], fact d a, edge a a]
#guard !check [dis [selfP,c], fact c a, edge b b]
#guard !check [dis [selfP,c], fact c a, edge a b]
#guard !check [dis [selfP,c], fact c u, edge a a]
#guard !check [dis [selfP,c], fact c a, .objectPropertyAssertion [] (.prop q) a a]
#guard !check [dis [selfP,c], fact c a, .negativeObjectPropertyAssertion [] (.prop p) a a]
#guard !check [dis [selfP,selfP], fact selfP a, edge a a]

end L4Factoidal.OWL.SelfClash.Tests
