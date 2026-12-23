/-
OWL 2 Conformance §§3.1.2.3–4 and 4, Direct Semantics §§2.2–2.5.
https://www.w3.org/TR/2009/REC-owl2-conformance-20091027/
https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/

Both editions allow an entailment checker to test consistency against
an inconsistent ontology. The first sentence of §4 reverses the order
of the two tests. We use the response polarities of §§3.1.2.3–4 and
derive them from the definitions of models and entailment.

The target is the logical axiom of the Appendix. This makes no claim
about parsing its printed Namespace directive or about profile checks.
Each ontology argument denotes an entire axiom closure, with imports
resolved and anonymous individuals standardised apart.
-/
import L4Factoidal.OWL.DirectTestInputs
import L4Factoidal.OWL.DirectKeyEditions
import L4Factoidal.OWL.ConsistencyResponses

namespace L4Factoidal.OWL.DS

variable {V : Type} {D : DatatypeMap V} (v : Vocabulary D)

/-- The axiom set of Oin in §4. -/
def inconsistentTarget : Ontology :=
  fun a => a = .subClassOf [] (.cls thing) (.cls nothing)

/-- The target uses only the built-in classes of the premise vocabulary. -/
theorem target_scoped : ∀ a, inconsistentTarget a → Scope.axiom v a := by
  rintro a (rfl : a = .subClassOf [] (.cls thing) (.cls nothing))
  simp only [Scope.axiom, Scope.expr]
  exact ⟨v.hasThing, v.hasNothing⟩

/-- Table 5 would place every object in the empty class. Section 2.2
requires a nonempty object domain even in the absence of individuals. -/
theorem target_unsatisfiable : ¬ Satisfiable v inconsistentTarget := by
  rintro ⟨o, d, I, σ, sat⟩
  obtain ⟨x⟩ := I.objNonempty
  have sub := sat (.subClassOf [] (.cls thing) (.cls nothing)) rfl
  simp only [Interpretation.holds, Interpretation.expr] at sub
  exact I.nothing x (sub x (I.thing x))

namespace Context

variable {standard : DatatypeMap V} (C : Context standard)

def appendixTarget : C.Theory := ⟨inconsistentTarget, target_scoped C.vocab⟩

theorem entails_target_iff (P : C.Theory) :
    C.Consequence P C.appendixTarget ↔ ¬ C.Consistent P :=
  entails_unsatisfiable_iff C.vocab (target_unsatisfiable C.vocab)

end Context

namespace FirstEdition

/-- The target has no key. This permits a transfer for the target
alone, even when the premise contains keys whose meaning differs. -/
theorem target_unsatisfiable : ¬ Satisfiable v inconsistentTarget := by
  have free : KeyFree inconsistentTarget := by
    simp [KeyFree, inconsistentTarget]
  rintro ⟨o, d, I, model⟩
  exact DS.target_unsatisfiable v ⟨o, d, I, (keyFree_model I free).mp model⟩

/-- Use the 2009 occurrence test in the premise, without assuming that
its consistency is invariant across editions. -/
theorem entails_target_iff (P : Ontology) :
    Entails v P inconsistentTarget ↔ ¬ Satisfiable v P := by
  constructor
  · rintro h ⟨o, d, I, model⟩
    exact target_unsatisfiable v ⟨o, d, I, h o d I model⟩
  · exact fun bad o d I model => (bad ⟨o, d, I, model⟩).elim

/-- Under the common structural and datatype assumptions of
DirectKeyEditions, both Direct readings give the same reduced answer.
The premise may have keys, with all individual names in scope. -/
theorem reduction_agreement {P : Ontology} (names : NamesIn v P) :
    Entails v P inconsistentTarget ↔ DS.Entails v P inconsistentTarget := by
  rw [entails_target_iff, DS.entails_unsatisfiable_iff v (DS.target_unsatisfiable v),
    satisfiable_iff names]

end FirstEdition

#print axioms target_scoped
#print axioms target_unsatisfiable
#print axioms Context.entails_target_iff
#print axioms FirstEdition.target_unsatisfiable
#print axioms FirstEdition.entails_target_iff
#print axioms FirstEdition.reduction_agreement

end L4Factoidal.OWL.DS

namespace L4Factoidal.OWL.Conformance.Task
open Profiles.Identification

variable {V : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D)
  (input : Purpose → DS.Ontology) {Q : DS.Ontology}

/-- 2012 §3.1.2.3. The original task observes only the premise.
The checker can use any inconsistent target in the same vocabulary. -/
theorem consistency_iff (target : ¬ DS.Satisfiable v Q) :
    ValidReading v .consistency input ↔ ¬ DS.Entails v (input .premise) Q := by
  rw [DS.entails_unsatisfiable_iff v target, Classical.not_not]
  rfl

/-- 2012 §3.1.2.4. Entailment of the target witnesses inconsistency. -/
theorem inconsistency_iff (target : ¬ DS.Satisfiable v Q) :
    ValidReading v .inconsistency input ↔ DS.Entails v (input .premise) Q :=
  (DS.entails_unsatisfiable_iff v target).symm

/-- The SHOULD answer in §§3.1.2.3–4 is sound exactly for a valid
original label, assuming the reduction encounters no failure. -/
theorem reduced_expected_iff {t : Task} (kind : t.isEntailment = false)
    (target : ¬ DS.Satisfiable v Q) :
    ValidReading v t input ↔
      Answer.meetsMust (DS.Entails v (input .premise) Q) none (.definite t.asEntailment.expected) :=
  reduction_expected kind (DS.entails_unsatisfiable_iff v target)

/-- For a valid original test, the mandatory conditions on the
entailment answer are exactly the parsing, datatype and computation
failure rule plus exclusion of the wrong reduced polarity. This retains
the distinction between Error and Unknown. The reduction never requires
the inconsistent target to be a valid catalogue conclusion. -/
theorem reduced_response_iff {t : Task} (kind : t.isEntailment = false)
    (valid : ValidReading v t input) (target : ¬ DS.Satisfiable v Q)
    (f : Option Failure) (a : Answer) :
    a.meetsMust (DS.Entails v (input .premise) Q) f ↔
      (f ≠ none → a = .error) ∧ t.asEntailment.meetsMust a :=
  reduction_must kind valid (DS.entails_unsatisfiable_iff v target) f a

#print axioms consistency_iff
#print axioms inconsistency_iff
#print axioms reduced_expected_iff
#print axioms reduced_response_iff

end L4Factoidal.OWL.Conformance.Task
