/-
Three scoped OWL 2 Direct Semantics examples from the W3C test suite.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Floating-Point_Numbers

These tests start from disambiguated logical axioms, with local names
and declarations omitted. Membership in each list denotes an axiom set.
We prove the vocabulary, literal and facet premises and inconsistency.
Parsing, declarations and OWL 2 DL validation are outside these tests.
-/
import L4Factoidal.OWL.DirectScope
import L4Factoidal.OWL.FloatingMap
import L4Factoidal.OWL.FloatingClashes
import L4Factoidal.OWL.FloatingFacetCheck

namespace L4Factoidal.OWL.FloatingScopeTests
open L4Factoidal.RDF Struct Struct.DL.DatatypeVocabulary DS.Floating

private def p : WfIri := ⟨"urn:example:p", rfl⟩
private def c : WfIri := ⟨"urn:example:C", rfl⟩
private def a : Individual := .named ⟨"urn:example:a", rfl⟩
private def single (s : String) : WfLiteral :=
  ⟨⟨s, Format.single.iri, none, none⟩, rfl⟩
private def lo : WfIri := ⟨xsd "minExclusive", rfl⟩
private def hi : WfIri := ⟨xsd "maxExclusive", rfl⟩
private def minus : WfLiteral := ⟨⟨"-0", xsdInteger, none, none⟩, rfl⟩
private def unsigned : WfLiteral := ⟨⟨"0", ⟨xsd "unsignedInt", rfl⟩, none, none⟩, rfl⟩

variable (T : DS.Strings.Tags)

/-- Every choice of the language-tag grammar works. The examples use
the same datatype map and only one ordinary name in each required sort. -/
def vocabulary : DS.Vocabulary (witness T) where
  classes x := x = DS.thing ∨ x = DS.nothing ∨ x = c
  objects x := x = DS.topObject ∨ x = DS.bottomObject
  data x := x = DS.topData ∨ x = DS.bottomData ∨ x = p
  individuals i := i = a
  datatypes t := t = DS.rdfsLiteral ∨ (witness T).names t
  hasThing := .inl rfl
  hasNothing := .inr (.inl rfl)
  hasTopObject := .inl rfl
  hasBottomObject := .inr rfl
  hasTopData := .inl rfl
  hasBottomData := .inr (.inl rfl)
  hasLiteral := .inl rfl
  hasNames h := .inr h

private theorem property : (vocabulary T).data p := .inr (.inr rfl)
private theorem className : (vocabulary T).classes c := .inr (.inr rfl)

private theorem literal {s : String} {x : Value}
    (h : readCode (single s) = some (.single, x)) : (vocabulary T).literals (single s) :=
  ⟨_, (agrees T).value (readCode_sound h)⟩

private theorem bound {g : WfIri} {s : String} {x : Value}
    (hg : Bound g.val) (h : readCode (single s) = some (.single, x)) :
    DS.Scope.facet (vocabulary T) Format.single.iri g (single s) :=
  ⟨(vocabulary T).hasNames ((agrees T).name .single), _, (agrees T).value (readCode_sound h),
    (agrees T).facet_space (code_mem (readCode_sound h)) hg⟩

/-- Datatype-Float-Discrete-001. Neither endpoint belongs to the open
interval between zero and the smallest positive single-precision value. -/
def gap : List Axiom :=
  [.classAssertion [] (.dataSomeValuesFrom [p] (.restriction Format.single.iri
    [(lo, single "0.0"), (hi, single "1.401298464324817e-45")])) a]

theorem gap_scoped_inconsistent :
    (∀ f ∈ gap, DS.Scope.axiom (vocabulary T) f) ∧
    ¬ DS.Satisfiable (vocabulary T) (fun f => f ∈ gap) := by
  constructor
  · intro f hf
    cases List.mem_singleton.mp hf
    rw [DS.Scope.axiom, DS.Scope.expr, DS.Scope.range]
    refine ⟨⟨rfl, ?_, (agrees T).name .single, ?_⟩, rfl⟩
    · intro q hq
      cases List.mem_singleton.mp hq
      exact property T
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨bound T (x := .finite 0) (by decide) (by decide +kernel),
        bound T (x := .finite 1) (by decide) (by decide +kernel)⟩
  · exact FloatingFacetCheck.sound (vocabulary T) (agrees T) (xs := gap) (by decide +kernel)

/-- Minus Infinity is not in owl:real. The other candidate denotes
integer zero, precisely the value excluded by the negative assertion. -/
def alternatives : List Axiom :=
  [.subClassOf [] (.cls c) (.dataAllValuesFrom [p] (.datatype DS.Numeric.realIRI)),
   .subClassOf [] (.cls c) (.dataSomeValuesFrom [p] (.oneOf [single "-INF", minus])),
   .classAssertion [] (.cls c) a, .negativeDataPropertyAssertion [] p a unsigned]

theorem alternatives_scoped_inconsistent :
    (∀ f ∈ alternatives, DS.Scope.axiom (vocabulary T) f) ∧
    ¬ DS.Satisfiable (vocabulary T) (fun f => f ∈ alternatives) := by
  constructor
  · have named := (vocabulary T).hasNames ((agrees T).real.name
      (dt := DS.Numeric.realIRI) (by decide))
    have intZero : DS.Numeric.code minus = some 0 := by
      rw [← DS.Numeric.readCode_eq]
      decide +kernel
    have uintZero : DS.Numeric.code unsigned = some 0 := by
      rw [← DS.Numeric.readCode_eq]
      decide +kernel
    simp only [alternatives, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true, DS.Scope.axiom, DS.Scope.expr, DS.Scope.range]
    exact ⟨⟨className T, rfl, property T, named⟩,
      ⟨className T, rfl, property T, literal T (x := .negInf) (by decide +kernel),
        ⟨_, (agrees T).real.value intZero⟩⟩,
      ⟨className T, rfl⟩, property T, rfl, ⟨_, (agrees T).real.value uintZero⟩⟩
  · exact FloatingClashes.sound (vocabulary T) (agrees T) (xs := alternatives) (by decide +kernel)

/-- Plus and Minus Zero are Distinct. A functional data property
cannot have both of these single-precision values at one subject. -/
def zeros : List Axiom :=
  [.dataPropertyAssertion [] p a (single "+0.0"),
   .dataPropertyAssertion [] p a (single "-0.0"), .functionalDataProperty [] p]

theorem zeros_scoped_inconsistent :
    (∀ f ∈ zeros, DS.Scope.axiom (vocabulary T) f) ∧
    ¬ DS.Satisfiable (vocabulary T) (fun f => f ∈ zeros) := by
  constructor
  · simp only [zeros, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true, DS.Scope.axiom]
    exact ⟨⟨property T, rfl, literal T (x := .finite 0) (by decide +kernel)⟩,
      ⟨property T, rfl, literal T (x := .negativeZero) (by decide +kernel)⟩, property T⟩
  · exact FloatingClashes.sound (vocabulary T) (agrees T) (xs := zeros) (by decide +kernel)

#print axioms gap_scoped_inconsistent
#print axioms alternatives_scoped_inconsistent
#print axioms zeros_scoped_inconsistent

end L4Factoidal.OWL.FloatingScopeTests
