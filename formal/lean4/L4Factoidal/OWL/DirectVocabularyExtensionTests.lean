/-
Change of vocabulary, OWL 2 Direct Semantics (2012), §§2.1–2.5.
An empty datatype map and two objects suffice to test NAMED. These
examples are independent of any claim of conformance for a checker.
-/
import L4Factoidal.OWL.DirectVocabularyExtension

namespace L4Factoidal.OWL.DS.VocabularyExtension.Tests
open L4Factoidal.RDF Struct

private def D := DatatypeMap.empty Empty
private def small := Vocabulary.minimal D

/-- No named individuals belong to this vocabulary. The definition
of an interpretation allows either choice of NAMED below. -/
private def sample (both : Bool) : Interpretation small Bool Unit where
  objNonempty := ⟨false⟩
  defaultData := ()
  embed := Empty.elim
  injective := by intro _ _ a; cases a
  cls c _ := c = thing
  obj p _ _ := p = topObject
  dp p _ _ := p = topData
  named _ := false
  anonymous _ := true
  datatype t _ := t = rdfsLiteral
  isNamed _ := both = true
  thing _ := rfl
  nothing _ := by change DS.nothing ≠ DS.thing; decide
  topObject _ _ := rfl
  bottomObject _ _ := by change DS.bottomObject ≠ DS.topObject; decide
  topData _ _ := rfl
  bottomData _ _ := by change DS.bottomData ≠ DS.topData; decide
  literalTop _ := rfl
  agrees _ e := False.elim e
  named_mem _ h := False.elim h

private def x : WfIri := ⟨"urn:test:x",rfl⟩
private def key : Axiom := .hasKey [] (.cls thing) [.prop topObject] []
private def K : Ontology := (· = key)
private def empty : Ontology := fun _ => False

private theorem keyScope : Scoped small K := by
  rintro a (rfl : a = key)
  refine ⟨by rw [Scope.expr]; exact small.hasThing,?_,by simp⟩
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  exact small.hasTopObject

private theorem vacuous : (sample false).Model K := by
  apply Interpretation.satisfies_model
  rintro a (rfl : a = key)
  exact fun _ _ _ impossible => False.elim (Bool.false_ne_true impossible)

private theorem violated : ¬ (sample true).Model K := by
  rintro ⟨σ,h⟩
  have k := h key rfl
  have bad : false = true := by
    apply k false true (by rw [Interpretation.expr]; rfl) rfl
      (by rw [Interpretation.expr]; rfl) rfl
    · intro p hp
      obtain rfl := List.mem_singleton.mp hp
      exact ⟨false,rfl,rfl,rfl⟩
    · simp
  contradiction

/-- In the larger vocabulary, NAMED cannot be empty. The new model
still satisfies the key with both objects in the class. -/
theorem formerly_empty :
    ∃ j : Interpretation (DL.allNames D) Bool Unit,
      (∃ x, j.isNamed x) ∧ j.Model K ∧ ∀ x, j.cls thing x := by
  obtain ⟨j,h⟩ := transfer (sample false) (DL.allNames D)
  exact ⟨j,⟨_,j.named_mem x trivial⟩,(h.model keyScope).mpr vacuous,j.thing⟩

/-- The second interpretation really fails a key in a conclusion.
Preserving satisfaction alone would be insufficient here. -/
theorem still_violated :
    ∃ j : Interpretation (DL.allNames D) Bool Unit, j.Model empty ∧ ¬ j.Model K :=
  (allNames_countermodel Bool Unit (P := empty) (fun _ h => False.elim h) keyScope).mpr
    ⟨sample true,⟨fun _ => false,fun _ h => False.elim h⟩,violated⟩

private def punned : Vocabulary D :=
  { small with
    classes c := small.classes c ∨ c = x
    individuals i := i = .named x
    hasThing := .inl small.hasThing
    hasNothing := .inl small.hasNothing }

/-- The name is fresh for the empty premise. The class and individual
uses are covered independently in the shared vocabulary. -/
private def conclusion : Ontology := (· = .classAssertion [] (.cls x) (.named x))

theorem supplied :
    Entails (DL.allNames D) empty conclusion ↔ Entails punned empty conclusion := by
  apply allNames_entails (fun _ h => False.elim h)
  rintro _ (rfl : _ = Axiom.classAssertion [] (.cls x) (.named x))
  exact ⟨by rw [Scope.expr]; exact Or.inr rfl,rfl⟩

theorem missing : ¬ Scoped small conclusion := by
  intro h
  exact (h (.classAssertion [] (.cls x) (.named x)) rfl).2

#print axioms formerly_empty
#print axioms still_violated
#print axioms supplied
#print axioms missing
end L4Factoidal.OWL.DS.VocabularyExtension.Tests
