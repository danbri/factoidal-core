/-
Inconsistent String Pattern with Disjoint Dataproperties, a proposed
Direct Semantics case in third_party/testing/owl/all.rdf.
http://owl.semanticweb.org/id/Inconsistent-2Dpattern-2Ddisjointness

The structural premise retains all four declarations and the explicit
xsd:string literals from the Functional Syntax document. The proofs
check logical vocabulary and facet scope and inconsistency for the
same map. Parsing and complete OWL 2 DL validation are separate.
-/
import L4Factoidal.OWL.DirectScope
import L4Factoidal.OWL.PatternMap
import L4Factoidal.OWL.PatternCheck

namespace L4Factoidal.OWL.PatternScopeTests
open L4Factoidal.RDF Struct

private def a : WfIri := ⟨"http://example.org/a", rfl⟩
private def dp1 : WfIri := ⟨"http://example.org/dp1", rfl⟩
private def dp2 : WfIri := ⟨"http://example.org/dp2", rfl⟩
private def c : WfIri := ⟨"http://example.org/A", rfl⟩

/-- The two possible fillers for dp2 are already fillers for the
disjoint property dp1 at the same individual. -/
def premise : List Axiom :=
  [.declaration [] .namedIndividual a,
   .declaration [] .dataProperty dp1,
   .declaration [] .dataProperty dp2,
   .declaration [] .cls c,
   .disjointDataProperties [] [dp1, dp2],
   .dataPropertyAssertion [] dp1 (.named a) (Literal.string "ab"),
   .dataPropertyAssertion [] dp1 (.named a) (Literal.string "ac"),
   .subClassOf [] (.cls c) (.dataSomeValuesFrom [dp2]
     (.restriction xsdString [(DS.Pattern.iri, Literal.string "a(b|c)")])),
   .classAssertion [] (.cls c) (.named a)]

variable {V : Type}

def vocabulary (D : DS.DatatypeMap V) : DS.Vocabulary D where
  classes x := x = DS.thing ∨ x = DS.nothing ∨ x = c
  objects x := x = DS.topObject ∨ x = DS.bottomObject
  data x := x = DS.topData ∨ x = DS.bottomData ∨ x = dp1 ∨ x = dp2
  individuals i := i = .named a
  datatypes t := t = DS.rdfsLiteral ∨ D.names t
  hasThing := .inl rfl
  hasNothing := .inr (.inl rfl)
  hasTopObject := .inl rfl
  hasBottomObject := .inr rfl
  hasTopData := .inl rfl
  hasBottomData := .inr (.inl rfl)
  hasLiteral := .inl rfl
  hasNames h := .inr h

private def pattern : DS.Pattern.Form := .group ['a'] ['b', '|', 'c'] []

theorem scope {D : DS.DatatypeMap V} (laws : DS.Pattern.Laws D) :
    ∀ f ∈ premise, DS.Scope.axiom (vocabulary D) f := by
  have legal : pattern.legal := by decide +kernel
  have name := D.facet_name (laws.allowed legal)
  have facet : DS.Scope.facet (vocabulary D) xsdString DS.Pattern.iri (Literal.string "a(b|c)") :=
    ⟨(vocabulary D).hasNames name, _, laws.literal legal, laws.allowed legal⟩
  have prop1 : (vocabulary D).data dp1 := .inr (.inr (.inl rfl))
  have prop2 : (vocabulary D).data dp2 := .inr (.inr (.inr rfl))
  have cls : (vocabulary D).classes c := .inr (.inr rfl)
  simp only [premise, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, true_and, DS.Scope.axiom, DS.Scope.expr, DS.Scope.range]
  exact ⟨⟨prop1, prop2⟩,
    ⟨prop1, rfl, _, laws.strings.value_string (s := "ab") (by decide +kernel)⟩,
    ⟨prop1, rfl, _, laws.strings.value_string (s := "ac") (by decide +kernel)⟩,
    ⟨cls, rfl, prop2, name, facet⟩, cls, rfl⟩

variable (T : DS.Strings.Tags)

theorem inconsistent_scoped :
    (∀ f ∈ premise, DS.Scope.axiom (vocabulary (DS.Time.witness T)) f) ∧
    ¬ DS.Satisfiable (vocabulary (DS.Time.witness T)) (fun f => f ∈ premise) :=
  ⟨scope (DS.Time.pattern_laws T),
    PatternCheck.sound _ (DS.Time.pattern_laws T) (xs := premise) (by decide +kernel)⟩

#print axioms scope
#print axioms inconsistent_scoped

end L4Factoidal.OWL.PatternScopeTests
