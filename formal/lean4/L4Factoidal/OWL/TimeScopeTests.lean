/-
Two approved OWL 2 Direct Semantics cases from third_party/testing/owl/all.rdf.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Time_Instants
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

The starting points are the disambiguated structural premises, including
the three declarations in each document. List membership presents the
axiom set. The proofs establish logical vocabulary and facet scope and
the expected consistency result on the same datatype map. Parsing and
complete OWL 2 DL validation are separate.
-/
import L4Factoidal.OWL.DirectScope
import L4Factoidal.OWL.TimeMap
import L4Factoidal.OWL.TimeCheck

namespace L4Factoidal.OWL.TimeScopeTests
open L4Factoidal.RDF Struct Struct.DL.DatatypeVocabulary DS.Time

private def dp : WfIri := ⟨"http://example.org/dp", rfl⟩
private def c : WfIri := ⟨"http://example.org/A", rfl⟩
private def a : WfIri := ⟨"http://example.org/a", rfl⟩
private def lo : WfIri := ⟨xsd "minInclusive", rfl⟩
private def hi : WfIri := ⟨xsd "maxInclusive", rfl⟩

private def date (s : String) : WfLiteral := ⟨⟨s, dateTime, none, none⟩, rfl⟩
private def early := date "2007-10-08T20:44:11.656+01:00"
private def july := date "2008-07-08T20:44:11.656+01:00"
private def october := date "2008-10-08T20:44:11.656+01:00"

private def atDate (year : Int) (month : Nat) : Value :=
  ⟨year, month, 8, 20, 44, mkRat 11656 1000, some 60⟩

private theorem early_value : code early = some (atDate 2007 10) := by
  rw [← readCode_eq]
  decide +kernel

private theorem july_value : code july = some (atDate 2008 7) := by
  rw [← readCode_eq]
  decide +kernel

private theorem october_value : code october = some (atDate 2008 10) := by
  rw [← readCode_eq]
  decide +kernel

/-- Consistent-dateTime. One filler at the inclusive boundary meets
the existential and the universal restrictions together. -/
def consistent : List Axiom :=
  [.declaration [] .namedIndividual a,
   .declaration [] .dataProperty dp,
   .declaration [] .cls c,
   .subClassOf [] (.cls c) (.dataSomeValuesFrom [dp] (.restriction dateTime [(lo, october)])),
   .subClassOf [] (.cls c) (.dataAllValuesFrom [dp] (.restriction dateTime [(hi, october)])),
   .classAssertion [] (.cls c) (.named a)]

/-- Contradicting-dateTime-restrictions. The required October 2007
value is earlier than the July 2008 lower bound. -/
def contradicting : List Axiom :=
  [.declaration [] .namedIndividual a,
   .declaration [] .dataProperty dp,
   .declaration [] .cls c,
   .subClassOf [] (.cls c) (.dataHasValue dp early),
   .subClassOf [] (.cls c) (.dataAllValuesFrom [dp]
     (.restriction dateTime [(lo, july), (hi, october)])),
   .classAssertion [] (.cls c) (.named a)]

variable {V : Type}

def vocabulary (D : DS.DatatypeMap V) : DS.Vocabulary D where
  classes x := x = DS.thing ∨ x = DS.nothing ∨ x = c
  objects x := x = DS.topObject ∨ x = DS.bottomObject
  data x := x = DS.topData ∨ x = DS.bottomData ∨ x = dp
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

section
variable {D : DS.DatatypeMap V} {e : Value → V} (laws : Agrees D e)

private theorem property : (vocabulary D).data dp := .inr (.inr rfl)
private theorem className : (vocabulary D).classes c := .inr (.inr rfl)

include laws

private theorem timeName : D.names dateTime := laws.name (by decide)

private theorem bound {g : WfIri} {s : String} {x : Value}
    (hg : Bound g.val) (h : code (date s) = some x) :
    DS.Scope.facet (vocabulary D) dateTime g (date s) :=
  ⟨(vocabulary D).hasNames (timeName laws), _, laws.value h, laws.facet_space (code_mem h) hg⟩

theorem consistent_scope : ∀ f ∈ consistent, DS.Scope.axiom (vocabulary D) f := by
  simp only [consistent, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, true_and, DS.Scope.axiom, DS.Scope.expr, DS.Scope.range]
  exact ⟨⟨className, rfl, property, timeName laws, bound laws (by decide) october_value⟩,
    ⟨className, rfl, property, timeName laws, bound laws (by decide) october_value⟩,
    className, rfl⟩

theorem contradicting_scope : ∀ f ∈ contradicting, DS.Scope.axiom (vocabulary D) f := by
  simp only [contradicting, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, true_and, DS.Scope.axiom, DS.Scope.expr, DS.Scope.range]
  exact ⟨⟨className, property, _, laws.value early_value⟩,
    ⟨className, rfl, property, timeName laws, bound laws (by decide) july_value,
      bound laws (by decide) october_value⟩,
    className, rfl⟩

end

variable (T : DS.Strings.Tags)

/-- Both tests use this concrete datatype map for any choice of
the language-tag grammar. -/
theorem consistent_scoped :
    (∀ f ∈ consistent, DS.Scope.axiom (vocabulary (witness T)) f) ∧
    DS.Satisfiable (vocabulary (witness T)) (fun f => f ∈ consistent) :=
  ⟨consistent_scope (agrees T),
    TimeCheck.model_sound _ (agrees T) (xs := consistent) (by decide +kernel)⟩

theorem contradicting_scoped :
    (∀ f ∈ contradicting, DS.Scope.axiom (vocabulary (witness T)) f) ∧
    ¬ DS.Satisfiable (vocabulary (witness T)) (fun f => f ∈ contradicting) :=
  ⟨contradicting_scope (agrees T),
    TimeCheck.clash_sound _ (agrees T) (xs := contradicting) (by decide +kernel)⟩

#print axioms consistent_scope
#print axioms contradicting_scope
#print axioms consistent_scoped
#print axioms contradicting_scoped

end L4Factoidal.OWL.TimeScopeTests
