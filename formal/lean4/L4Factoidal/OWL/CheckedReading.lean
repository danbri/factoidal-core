/-
OWL 2 Conformance §3.1.2. This client keeps the semantic answer and
the additional consistency question separate. The *returned* Boolean
determines which model is required. An expected test label appears
only when judging a completed review.
-/
import L4Factoidal.OWL.CheckedStructure

namespace L4Factoidal.OWL.CheckedStructure
open Conformance RdfBased.JointDatatypes Profiles.Identification

structure Review where
  answer : Option Bool := none
  model : Option Bool := none
  deriving Repr, DecidableEq

def Config.review (cfg : Config) (p : Source) : Option Source → Review
  | none => { answer := cfg.consistency p }
  | some q =>
    match cfg.entailment p q with
    | none => {}
    | some b => ⟨some b,cfg.consistency (if b then p else q)⟩

/-- A disagreement refutes the label. An agreeing entailment answer
also needs a model, on the side fixed by the direction of the answer. -/
def Review.judge (r : Review) (t : Conformance.Task) : Option Bool := do
  let b ← r.answer
  if b != t.expected then return false
  if t.isEntailment then r.model else some true

namespace Config
variable {cfg : Config} {o : Options} {p q : Source} {b : Bool}

/-- Soundness.
Says: The judgement of either label on a premise alone is equivalent
to the selected satisfaction condition, including disagreements.
Does not say: An unresolved premise has a model. -/
theorem consistency_judgement (law : cfg.policy.Allows o) (input : Purpose → DS.Ontology)
    (hp : p.theory = input .premise) (t : Conformance.Task) (kind : t.isEntailment = false)
    (hit : (cfg.review p none).judge t = some b) :
    Conformance.Task.ValidReading (JointScope.vocab o) t input ↔ b = true := by
  cases h : cfg.consistency p with
  | none => simp [review,h,Review.judge] at hit
  | some answer =>
    have truth := (consistency_sound law h).2
    rw [hp] at truth
    cases t <;> cases answer <;> simp [review,h,Review.judge,
      Conformance.Task.expected,Conformance.Task.isEntailment] at kind hit
    all_goals subst b
    all_goals simp [Conformance.Task.ValidReading,Conformance.Task.valid,← truth]

/-- Soundness.
Says: For a positive label the premise must have a model. For a
negative label the target must have a model. A definite judgement
settles all the validity requirements in the same vocabulary.
Does not say: The two supplied documents are the only normative form. -/
theorem entailment_judgement (law : cfg.policy.Allows o) (input : Purpose → DS.Ontology)
    (hp : p.theory = input .premise) (t : Conformance.Task) (kind : t.isEntailment = true)
    (hq : q.theory = input (t.goal.getD .premise))
    (hit : (cfg.review p (some q)).judge t = some b) :
    Conformance.Task.ValidReading (JointScope.vocab o) t input ↔ b = true := by
  cases h : cfg.entailment p q with
  | none => simp [review,h,Review.judge] at hit
  | some answer =>
    have truth := (entailment_sound law h).2.2
    rw [hp,hq] at truth
    cases t <;> cases answer <;> simp [review,h,Review.judge,
      Conformance.Task.expected,Conformance.Task.isEntailment,Conformance.Task.goal] at kind hit truth
    · subst b
      simp [Conformance.Task.positive_iff,truth]
    · have model := (consistency_sound law hit).2
      rw [hp] at model
      simp [Conformance.Task.positive_iff,truth,← model]
    · have model := (consistency_sound law hit).2
      rw [hq] at model
      simp [Conformance.Task.goal] at model
      simp [Conformance.Task.negative_iff,truth,← model]
    · subst b
      simp [Conformance.Task.negative_iff,truth]

end Config
#print axioms Config.consistency_judgement
#print axioms Config.entailment_judgement
end L4Factoidal.OWL.CheckedStructure
