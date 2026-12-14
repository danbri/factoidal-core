import L4Factoidal.OWL.MappingInheritanceCheck

/-! Named subclass, equivalence and class assertion entailment controls. -/
namespace L4Factoidal.OWL.Mapping.Inheritance.Tests
open L4Factoidal.RDF Struct

private def a : WfIri := ⟨"urn:class:A", rfl⟩
private def b : WfIri := ⟨"urn:class:B", rfl⟩
private def c : WfIri := ⟨"urn:class:C", rfl⟩
private def d : WfIri := ⟨"urn:class:D", rfl⟩
private def e : WfIri := ⟨"urn:class:E", rfl⟩
private def i : WfIri := ⟨"urn:individual:i", rfl⟩
private def j : WfIri := ⟨"urn:individual:j", rfl⟩
private def p : WfIri := ⟨"urn:annotation:p", rfl⟩
private def q : WfIri := ⟨"urn:annotation:q", rfl⟩
private def note : Annotation := .mk [] p (.iri i)
private def sub (x y : WfIri) : Axiom := .subClassOf [] (.cls x) (.cls y)
private def member (x n : WfIri) : Axiom := .classAssertion [] (.cls x) (.named n)

-- Three edges from A to D. B and C form a cycle. E is disconnected.
private def premises : List Axiom :=
  [sub c b, sub c d, sub a b, .subClassOf [note] (.cls b) (.cls c), sub c d,
   .classAssertion [note] (.cls a) (.named i), member e j]

private def conclusion : List Axiom :=
  [sub a d, member d i, .classAssertion [note] (.cls c) (.named i), .declaration [] .cls d]

#guard check premises conclusion
#guard check premises.reverse (conclusion ++ conclusion)
#guard check premises [sub b c, sub c b, member a i, member e j]
#guard check [] [sub a a]
#guard check [] []
#guard !check premises [sub d a]
#guard !check premises [sub a e]
#guard !check premises [member d j]
#guard !check premises (member e i :: conclusion)
#guard !check [member a i, sub a b, sub c d] [member d i]

-- Every named operand of an equivalence can be used in either
-- direction. Goal equivalence needs paths in both directions.
private def equivalent : Axiom := .equivalentClasses [note] [.cls a, .cls b]
private def linked := [member a i, member b j, equivalent, sub b c]
private def consequences := [sub a b, sub b a, member b i, member a j, member c i]
#guard check linked consequences
#guard check [sub a b, sub b a] [equivalent]
#guard check premises [.equivalentClasses [] [.cls b, .cls c]]
#guard !check [sub a b] [equivalent]
#guard !check [sub b a] [equivalent]
#guard !check linked [sub c a]
#guard !check linked [.equivalentClasses [] [.cls a, .cls b, .cls c]]
#guard check (sub c a :: linked) [.equivalentClasses [] [.cls a, .cls b, .cls c]]
#guard check [.equivalentClasses [] [.cls a, .cls b, .cls c]]
  [sub c a, sub b c, .equivalentClasses [] [.cls b, .cls a]]

-- A mixed premise supplies links among its named operands. No
-- compound operand may be silently dropped from a conclusion.
private def mixed : Axiom := .equivalentClasses [] [.cls a, .complement (.cls c), .cls b]
#guard check [mixed] [sub a b, sub b a]
#guard !check [mixed] [sub a c]
#guard !check linked [mixed]

-- The label text of an anonymous individual never supplies named
-- evidence. Goals requiring anonymous assignments are left undecided.
private def anon : Individual := .anon "urn:individual:i"
#guard !check [.classAssertion [] (.cls a) anon, sub a b] [member b i]
#guard !check premises [.classAssertion [] (.cls d) anon]
#guard !check [.subClassOf [] (.complement (.cls a)) (.cls b)] [sub a b]

-- All five axiom forms ignored by the Direct Semantics.
#guard check [] [.declaration [] .namedIndividual i, .annotationAssertion [] p anon (.iri a),
  .subAnnotationPropertyOf [] p q, .annotationPropertyDomain [] p b,
  .annotationPropertyRange [] q c]

theorem inherited {V : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D) :
    DS.Entails v (fun x => x ∈ premises) (fun x => x ∈ conclusion) :=
  sound v (by decide +kernel)

theorem via_equivalence {V : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D) :
    DS.Entails v (fun x => x ∈ linked) (fun x => x ∈ consequences) :=
  sound v (by decide +kernel)

#print axioms inherited
#print axioms via_equivalence

end L4Factoidal.OWL.Mapping.Inheritance.Tests
