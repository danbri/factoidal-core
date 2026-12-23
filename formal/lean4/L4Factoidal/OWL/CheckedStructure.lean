/-
A partial OWL 2 DL client for the 2012 Direct Semantics, on selected
structural readings. The two operations take neither a catalogue label
nor an expected answer. A failure supplied by a caller takes precedence
over the result. Non-acceptance by this client is never a proof of
ill-formedness or inconsistency.

The vocabulary is the joint datatype interpretation. The universal
policy checks every prerequisite without further grammar hypotheses.
The fragments policy requires JointFragments.Laws for that same map.
-/
import L4Factoidal.OWL.CheckedSource
import L4Factoidal.OWL.VerifiedReading
import L4Factoidal.OWL.EnumerationOverlapCheck
import L4Factoidal.OWL.EnumerationCounterCheck

namespace L4Factoidal.OWL.CheckedStructure
open Struct Mapping.Resolve RdfBased.JointDatatypes Conformance

structure Config where
  policy : Policy := .universal
  limits : Finite.Limits := {}

/-- A claim about an axiom set, independent of its enumeration. -/
def Source.theory (p : Source) : DS.Ontology := p.logical.written.axioms

/-- The pattern clash certificate depends on the regular expression
contract even when the checked input is otherwise in scope. -/
private def permitsEvidence : Policy → Direct.Evidence → Bool
  | .universal, .existing (.conditional .patternClash) => false
  | _, _ => true

namespace Config

variable (cfg : Config)

def consistency (p : Source) : Option Bool :=
  if p.accepts cfg.policy then
    let r := Verified.check cfg.limits p.logical none
    if permitsEvidence cfg.policy r.prior then r.answer else none
  else none

def entailment (p q : Source) : Option Bool :=
  if p.accepts cfg.policy && q.accepts cfg.policy then
    let answer := (Verified.check cfg.limits p.logical (some q.logical)).answer
    if answer.isNone && p.logical.imports.isEmpty && q.logical.imports.isEmpty then
      if EnumerationOverlapCheck.check p.logical.axioms q.logical.axioms then some true
      else if EnumerationCounterCheck.check p.logical.axioms q.logical.axioms then some false
      else none
    else answer
  else none

variable {cfg} {o : Options} {p q : Source} {b : Bool}

/-- Soundness.
Says: Every permitted consistency certificate has the datatype laws
required for its use on this joint map.
Does not say: A rejected certificate establishes the opposite answer. -/
private theorem evidence {ev : Direct.Evidence} (law : cfg.policy.Allows o)
    (ok : permitsEvidence cfg.policy ev = true) : ev.requires (direct o) := by
  apply (ev.joint_iff o).mpr
  intro pattern
  subst ev
  cases h : cfg.policy with
  | universal => simp [h, permitsEvidence] at ok
  | fragments =>
    rw [h] at law
    exact JointFragments.Laws.supports law

/-- Soundness.
Says: Either definite answer establishes scope and the exact truth
value of satisfiability of the represented axiom set.
Does not say: Every such input receives a definite answer. -/
theorem consistency_sound (law : cfg.policy.Allows o)
    (hit : cfg.consistency p = some b) :
    p.accepts cfg.policy = true ∧ (b = true ↔ DS.Satisfiable (JointScope.vocab o) p.theory) := by
  unfold consistency at hit
  split at hit
  · rename_i ok
    dsimp only at hit
    split at hit
    · rename_i permitted
      exact ⟨ok, (Verified.consistency_written (JointScope.vocab o) (Source.scope law ok)
        (evidence law permitted) (fun e _ => e.joint o) hit).2⟩
    · contradiction
  · contradiction

/-- Soundness.
Says: Both sources pass the same policy. The two truth values respectively
prove entailment and its negation under that policy.
Does not say: Entailed conclusions have consistent premises. -/
theorem entailment_sound (law : cfg.policy.Allows o)
    (hit : cfg.entailment p q = some b) :
    p.accepts cfg.policy = true ∧ q.accepts cfg.policy = true ∧
      (b = true ↔ DS.Entails (JointScope.vocab o) p.theory q.theory) := by
  unfold entailment at hit
  split at hit
  · rename_i ok
    obtain ⟨hp,hq⟩ := Bool.and_eq_true_iff.mp ok
    dsimp only at hit
    split at hit
    · split at hit
      · rename_i overlap
        cases hit
        exact ⟨hp,hq,iff_of_true rfl (EnumerationOverlapCheck.sound (JointScope.vocab o)
          (numeric o) (xs := p.logical.axioms) (ys := q.logical.axioms) overlap)⟩
      split at hit
      · rename_i counter
        cases hit
        exact ⟨hp,hq,iff_of_false Bool.false_ne_true (EnumerationCounterCheck.sound
          (JointScope.vocab o) (numeric o) (xs := p.logical.axioms)
          (ys := q.logical.axioms) counter)⟩
      · contradiction
    exact ⟨hp,hq,(Verified.entailment_written (JointScope.vocab o)
      (Source.scope law hp) (Source.scope law hq)
      (((Direct.entailment p.logical q.logical).joint_iff o).mpr
        (fun h => (Verified.entailment_no_pattern _ _ h).elim)) hit).2.2⟩
  · contradiction

/-- Family soundness.
Says: A definite consistency reply is about the import closure of
every family represented by this source, with its DL conditions.
Does not say: A supplied retrieval is the only possible reading. -/
theorem consistency_family {Id : Type} {F : DL.Family Id} {i : Id}
    (law : cfg.policy.Allows o) (read : p.reading.Valid F i)
    (hit : cfg.consistency p = some b) :
    F.Conditions (direct o) i ∧
      (b = true ↔ DS.Satisfiable (JointScope.vocab o) (F.axiomSet i)) := by
  obtain ⟨hp,truth⟩ := consistency_sound law hit
  rw [← read.cover]
  exact ⟨Source.conditions law hp read,truth⟩

/-- Family soundness.
Says: Entailment uses two complete families on one map. Their document
identifiers and roots can have unrelated types.
Does not say: Premise declarations can be used to parse a conclusion. -/
theorem entailment_family {I J : Type} {F : DL.Family I} {G : DL.Family J} {i : I} {j : J}
    (law : cfg.policy.Allows o) (left : p.reading.Valid F i) (right : q.reading.Valid G j)
    (hit : cfg.entailment p q = some b) :
    F.Conditions (direct o) i ∧ G.Conditions (direct o) j ∧
      (b = true ↔ DS.Entails (JointScope.vocab o) (F.axiomSet i) (G.axiomSet j)) := by
  obtain ⟨hp,hq,truth⟩ := entailment_sound law hit
  rw [← left.cover,← right.cover]
  exact ⟨Source.conditions law hp left,Source.conditions law hq right,truth⟩

/-- Monotonicity.
Says: A definite consistency answer with no grammar hypotheses survives
the addition of the grammar laws, at the same limits.
Does not say: A missed answer remains unknown. -/
theorem consistency_preserved {limits : Finite.Limits}
    (hit : (Config.mk .universal limits).consistency p = some b) :
    (Config.mk .fragments limits).consistency p = some b := by
  unfold consistency at hit
  split at hit
  · rename_i accepted
    dsimp only at hit
    split at hit
    · rw [consistency,if_pos (Source.preserves accepted)]
      exact hit
    · contradiction
  · contradiction

/-- Monotonicity.
Says: With unchanged search limits the broader policy retains each
definite entailment answer.
Does not say: An answer on another reading must agree. -/
theorem entailment_preserved {limits : Finite.Limits}
    (hit : (Config.mk .universal limits).entailment p q = some b) :
    (Config.mk .fragments limits).entailment p q = some b := by
  unfold entailment at hit
  split at hit
  · rename_i accepted
    obtain ⟨hp,hq⟩ := Bool.and_eq_true_iff.mp accepted
    rw [entailment,if_pos (Bool.and_eq_true_iff.mpr
      ⟨Source.preserves hp,Source.preserves hq⟩)]
    exact hit
  · contradiction

end Config

/-- §2.2.1. A known input or execution failure is distinct from
a search which finished without a certificate. -/
def response (failure : Option Conformance.Failure) (result : Option Bool) : Answer :=
  match failure with
  | some _ => .error
  | none => (result.map Answer.definite).getD .unknown

/-- Refinement.
Says: A sound partial answer respects the response obligations and
gives priority to any supplied failure.
Does not say: This function can detect a failure in the reader. -/
private theorem permitted {r : Option Bool} {P : Prop} (f : Option Conformance.Failure)
    (sound : ∀ {b : Bool}, r = some b → (b = true ↔ P)) : (response f r).permitted P f := by
  cases f with
  | some _ => exact (error_required _ _ _).mpr rfl
  | none =>
    cases r with
    | none => exact ⟨(unknown_iff _ _).mpr rfl,by simp [response]⟩
    | some _ => exact (sound_definite _ _).mpr (sound rfl)

variable {cfg : Config} {o : Options}

/-- Refinement.
Says: The consistency operation satisfies §2.2.1 on its supplied input.
Does not say: Unknown meets the completeness recommendation. -/
theorem consistency_response (law : cfg.policy.Allows o) (p : Source) (f : Option Conformance.Failure) :
    (response f (cfg.consistency p)).permitted (DS.Satisfiable (JointScope.vocab o) p.theory) f :=
  permitted f (fun h => (Config.consistency_sound law h).2)

/-- Refinement.
Says: The entailment operation satisfies §2.2.1 on its supplied inputs.
Does not say: A failed search witnesses non-entailment. -/
theorem entailment_response (law : cfg.policy.Allows o) (p q : Source) (f : Option Conformance.Failure) :
    (response f (cfg.entailment p q)).permitted
      (DS.Entails (JointScope.vocab o) p.theory q.theory) f :=
  permitted f (fun h => (Config.entailment_sound law h).2.2)

#print axioms Config.consistency_sound
#print axioms Config.entailment_sound
#print axioms Config.consistency_family
#print axioms Config.entailment_family
#print axioms Config.consistency_preserved
#print axioms Config.entailment_preserved
#print axioms consistency_response
#print axioms entailment_response
end L4Factoidal.OWL.CheckedStructure
