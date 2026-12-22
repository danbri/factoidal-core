/-
Model and countermodel controls for OWL 2 Direct Semantics §§2.3.7–2.5
and Structural Specification §5.6.2. No search procedure or mapping
from concrete documents is used.
-/
import L4Factoidal.OWL.DirectQueryAnswers
import L4Factoidal.OWL.DirectImportsModel

namespace L4Factoidal.OWL.DS.ModelTests
open L4Factoidal.RDF Struct Struct.Imports

private def A : WfIri := ⟨"urn:example:A", rfl⟩
private def B : WfIri := ⟨"urn:example:B", rfl⟩
private def vocabulary : Vocabulary (DatatypeMap.empty Empty) :=
  { Vocabulary.minimal (DatatypeMap.empty Empty) with
    classes := fun c => (c = thing ∨ c = nothing) ∨ (c = A ∨ c = B)
    individuals := fun _ => True
    hasThing := .inl (.inl rfl)
    hasNothing := .inl (.inr rfl) }

private def interp : Interpretation vocabulary Bool Unit where
  objNonempty := ⟨true⟩
  defaultData := ()
  embed := Empty.elim
  injective := by intro _ _ a; exact nomatch a
  cls c x := c = thing ∨ (c = A ∧ x = true) ∨ (c = B ∧ x = false)
  obj r _ _ := r = topObject
  dp r _ _ := r = topData
  named _ := false
  anonymous _ := false
  datatype t _ := t = rdfsLiteral
  isNamed x := x = false
  thing _ := .inl rfl
  nothing _ := by
    rintro (h | ⟨h, _⟩ | ⟨h, _⟩) <;> exact absurd h (by decide)
  topObject _ _ := rfl
  bottomObject _ _ := by decide
  topData _ _ := rfl
  bottomData _ _ := by decide
  literalTop _ := rfl
  agrees _ h := False.elim h
  named_mem _ _ := rfl

private def pos (b : String) : Axiom := .classAssertion [] (.cls A) (.anon b)
private def neg (b : String) : Axiom := .classAssertion [] (.complement (.cls A)) (.anon b)
private def single (a : Axiom) : Ontology := fun x => x = a

private theorem pos_iff (σ : String → Bool) (b : String) :
    (interp.reassign σ).holds (pos b) ↔ σ b = true := by
  rw [pos, Interpretation.holds, Interpretation.expr]
  change (A = thing ∨ (A = A ∧ σ b = true) ∨ (A = B ∧ σ b = false)) ↔ _
  simp [show A ≠ thing by decide, show A ≠ B by decide]

private theorem neg_iff (σ : String → Bool) (b : String) :
    (interp.reassign σ).holds (neg b) ↔ σ b ≠ true := by
  rw [neg, Interpretation.holds, Interpretation.expr]
  exact not_congr (pos_iff σ b)

/-- §2.4. The original assignment makes the assertion false. -/
theorem model_not_satisfaction :
    interp.Model (single (pos "b")) ∧ ¬ interp.Satisfies (single (pos "b")) := by
  constructor
  · refine ⟨fun _ => true, ?_⟩
    rintro a (rfl : a = _)
    exact (pos_iff _ _).mpr rfl
  · intro h
    exact Bool.false_ne_true ((pos_iff interp.anonymous "b").mp (h _ rfl))

/-- A new anonymous label in the conclusion may use the same object.
Entailment does not preserve the original assignment to that label. -/
theorem anonymous_renaming (x y : String) :
    Entails vocabulary (single (pos x)) (single (pos y)) := by
  rintro _ _ I ⟨σ, h⟩
  refine ⟨fun _ => σ x, ?_⟩
  rintro a (rfl : a = pos y)
  have hx := h (pos x) rfl
  rw [pos, Interpretation.holds, Interpretation.expr] at hx ⊢
  exact hx

/-- A shared label in one source needs one common witness. -/
theorem shared_impossible (b : String) :
    ¬ Satisfiable vocabulary (fun a => a = pos b ∨ a = neg b) := by
  rintro ⟨_, _, I, σ, h⟩
  have hp := h (pos b) (.inl rfl)
  have hn := h (neg b) (.inr rfl)
  rw [neg, Interpretation.holds, Interpretation.expr] at hn
  exact hn hp

private def edge (i j : Bool) : Prop := i ≠ j
private def sources : Bool → Ontology
  | false => single (pos "b")
  | true => single (neg "b")

/-- The same label in different sources is local to each one.
Merging them as an unscoped set of axioms would lose this model. -/
theorem imports_scoped :
    interp.ModelsImports edge false sources ∧
    ¬ interp.Model (fun a => ∃ i, Closure edge false i ∧ sources i a) := by
  constructor
  · intro o _
    cases o with
    | false => exact model_not_satisfaction.1
    | true =>
      refine ⟨fun _ => false, ?_⟩
      rintro a (rfl : a = neg "b")
      exact (neg_iff _ _).mpr Bool.false_ne_true
  · intro h
    apply shared_impossible "b"
    refine ⟨_, _, interp, interp.model_subset h ?_⟩
    rintro _ (rfl | rfl)
    · exact ⟨false, .self, rfl⟩
    · exact ⟨true, .step .self Bool.false_ne_true, rfl⟩

private def separated : Bool → Ontology
  | false => single (pos "x")
  | true => single (neg "y")

private def uses : Axiom → String → Prop
  | .classAssertion _ _ (.anon b), s => s = b
  | _, _ => False

private theorem separated_apart : Apart uses separated := by
  intro i j a b x ha hb hx hy
  cases i <;> cases j <;> simp [separated, single] at ha hb <;>
    subst a <;> subst b <;> simp [pos, neg, uses] at hx hy <;> simp_all

/-- Standardising apart makes the axiom closure satisfiable. This
also checks the scope premise of the general theorem on both sources. -/
theorem after_separation : interp.Model
    (axiomClosure edge false separated uses separated_apart) := by
  apply (interp.model_axiomClosure_iff edge false separated separated_apart ?_).mpr
  · intro i _
    cases i with
    | false =>
      refine ⟨fun _ => true, ?_⟩
      rintro a (rfl : a = pos "x")
      exact (pos_iff _ _).mpr rfl
    | true =>
      refine ⟨fun _ => false, ?_⟩
      rintro a (rfl : a = neg "y")
      exact (neg_iff _ _).mpr Bool.false_ne_true
  · intro i _ a ha
    cases i <;> simp [separated, single] at ha <;> subst a <;>
      simp [pos, neg, Scope.axiom, Scope.expr, Scope.localVocab, vocabulary, uses]

private def both {n : Nat} (i j : Fin n) : BCQ.Query n 0 :=
  ⟨fun a => a = .cls A (.var i) ∨ a = .cls B (.var j),
    ⟨[.cls A (.var i), .cls B (.var j)], by simp⟩⟩

/-- A conjunction shares its variables. Each atom is satisfiable
in this model, but their two extensions do not overlap. -/
theorem one_valuation :
    BCQ.TrueIn interp (both (0 : Fin 2) 1) ∧
    ¬ BCQ.TrueIn interp (both (0 : Fin 1) 0) := by
  constructor
  · refine ⟨fun i => i == 0, Fin.elim0, ?_⟩
    rintro _ (rfl | rfl)
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr ⟨rfl, rfl⟩)
  · rintro ⟨x, y, h⟩
    have ha : interp.cls A (x 0) := h _ (.inl rfl)
    have hb : interp.cls B (x 0) := h _ (.inr rfl)
    cases e : x 0 <;> rw [e] at ha hb
    · exact absurd ha (by unfold interp; decide)
    · exact absurd hb (by unfold interp; decide)

private def member : BCQ.Query 1 0 :=
  ⟨fun a => a = .cls A (.var 0), ⟨[.cls A (.var 0)], by simp⟩⟩

/-- Every model of A(_:b) has an A. A need not contain the denotation
of any individual name. This interpretation sends all names to false
and gives the anonymous individual the value true. -/
theorem existence_without_tuple :
    BCQ.Answer vocabulary (single (pos "b")) member ∧
    ∀ t, ¬ member.answers vocabulary (single (pos "b")) t := by
  constructor
  · rintro o d J ⟨σ, h⟩
    have ha : (J.reassign σ).holds (pos "b") := h _ rfl
    rw [pos, Interpretation.holds, Interpretation.expr] at ha
    refine ⟨fun _ => σ "b", Fin.elim0, ?_⟩
    rintro _ (rfl : _ = BCQ.Atom.cls A (.var 0))
    exact ha
  · intro t ans
    obtain ⟨σ,h⟩ := (member.answers_iff t _).mp ans Bool Unit interp
      model_not_satisfaction.1
    have ha : interp.cls A false := h _ rfl
    exact absurd ha (by unfold interp; decide)

/-- Every occurrence of the same variable uses the same name. -/
theorem repeat_variable (t : BCQ.Tuple 1 0) :
    ¬ (both (0 : Fin 1) 0).answers vocabulary (single (pos "b")) t := by
  intro ans
  apply one_valuation.2
  refine BCQ.answer_of_tuple t ?_ ans Bool Unit interp model_not_satisfaction.1
  rintro _ (rfl | rfl) <;> trivial

theorem named_tuple (i : WfIri) :
    member.answers vocabulary
      (single (.classAssertion [] (.cls A) (.named i))) ⟨fun _ => i,Fin.elim0⟩ := by
  intro o d J model
  apply J.model_subset model
  rintro _ ⟨a, (rfl : a = BCQ.Atom.cls A (.var 0)), rfl⟩
  rfl

#print axioms existence_without_tuple
#print axioms repeat_variable
#print axioms named_tuple
#print axioms model_not_satisfaction
#print axioms anonymous_renaming
#print axioms shared_impossible
#print axioms imports_scoped
#print axioms after_separation
#print axioms one_valuation

end L4Factoidal.OWL.DS.ModelTests
