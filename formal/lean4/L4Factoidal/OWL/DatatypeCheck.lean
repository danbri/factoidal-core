/-
Additional evidence for parsed local OWL 2 structural documents.
Every definite answer names the part of the datatype map it needs.
These tests are separate from StructuralCheck, whose soundness does
not require any particular standard datatypes. As there, a W3C reading
requires valid input, scope and faithful parsing. No test ID, expected
polarity or parser is an input to these checks.
-/
import L4Factoidal.OWL.StructureModelRefinement
import L4Factoidal.OWL.BooleanCheck
import L4Factoidal.OWL.IntegerFacetClashes
import L4Factoidal.OWL.IntegerIntervalCheck
import L4Factoidal.OWL.IntegerRangeCheck
import L4Factoidal.OWL.IntegerRangeWitness
import L4Factoidal.OWL.NumericWitness
import L4Factoidal.OWL.StringCheck
import L4Factoidal.OWL.StringDisjointCheck
import L4Factoidal.OWL.PrimitiveClashes
import L4Factoidal.OWL.PrimitiveWitness
import L4Factoidal.OWL.PatternMap
import L4Factoidal.OWL.PatternCheck
import L4Factoidal.OWL.TimeCheck
import L4Factoidal.OWL.FloatingClashes
import L4Factoidal.OWL.FloatingFacetCheck

namespace L4Factoidal.OWL.DatatypeCheck
open Struct

inductive Evidence where
  | booleanModel | booleanConsequence
  | numericModel | numericClash | numericConsequence | numericCountermodel
  | primitiveClash | primitiveModel | floatingClash
  | timeModel | timeClash | patternClash
  | stringClash | stringConsequence
  | unknown
  deriving DecidableEq, Repr

def Evidence.answer : Evidence → Option Bool
  | .booleanModel | .booleanConsequence | .numericModel | .numericConsequence
  | .stringConsequence | .primitiveModel | .timeModel => some true
  | .numericClash | .numericCountermodel | .stringClash | .primitiveClash | .floatingClash | .timeClash | .patternClash => some false
  | .unknown => none

variable {V : Type} {D : DS.DatatypeMap V}

def Evidence.requires (D : DS.DatatypeMap V) : Evidence → Prop
  | .booleanModel | .booleanConsequence => ∃ e, BooleanSemantics.Agrees D e
  | .numericModel | .numericClash | .numericConsequence | .numericCountermodel => ∃ e, DS.Numeric.Agrees D e
  | .stringClash | .stringConsequence => Nonempty (DS.Strings.Laws D)
  | .primitiveClash | .primitiveModel => DS.Primitive.Disjoint D
  | .floatingClash => ∃ e r, DS.Floating.Agrees D e r
  | .timeModel | .timeClash => ∃ e, DS.Time.Agrees D e
  | .patternClash => Nonempty (DS.Pattern.Laws D)
  | .unknown => True

/-- All current map requirements can hold simultaneously. Scope and
DL eligibility of any particular document are separate questions. -/
theorem Evidence.joint (ev : Evidence) (T : DS.Strings.Tags) :
    ev.requires (DS.Time.witness T) := by
  have p := DS.Time.primitive_agreement T DS.Floating.reference
  cases ev <;> first
    | exact p.booleans
    | exact p.numbers
    | exact p.strings
    | exact p
    | exact ⟨_, _, DS.Time.floating_agreement T⟩
    | exact ⟨_, DS.Time.agrees T⟩
    | exact ⟨DS.Time.pattern_laws T⟩
    | trivial

def consistency (o : Ontology) : Evidence :=
  if !o.imports.isEmpty then .unknown
  else if NumericClashes.check o.axioms || IntegerFacetClashes.check o.axioms then .numericClash
  else if StringCheck.clash o.axioms then .stringClash
  else if BooleanCheck.consistent o.axioms then .booleanModel
  else if IntegerIntervalCheck.consistent o.axioms || NumericWitness.check o.axioms ||
      IntegerRangeWitness.consistent o.axioms then .numericModel
  else if PrimitiveClashes.check o.axioms then .primitiveClash
  else if PrimitiveWitness.check o.axioms then .primitiveModel
  else if FloatingClashes.check o.axioms || FloatingFacetCheck.check o.axioms then .floatingClash
  else if TimeCheck.clash o.axioms then .timeClash
  else if TimeCheck.model o.axioms then .timeModel
  else if PatternCheck.check o.axioms then .patternClash
  else if IntegerRangeCheck.clash o.axioms then .numericClash
  else .unknown

def entailment (p q : Ontology) : Evidence :=
  if !p.imports.isEmpty || !q.imports.isEmpty then .unknown
  else if BooleanCheck.follows p.axioms q.axioms then .booleanConsequence
  else if StringCheck.follows p.axioms q.axioms ||
      StringDisjointCheck.check p.axioms q.axioms then .stringConsequence
  else if IntegerIntervalCheck.follows p.axioms q.axioms ||
      IntegerRangeCheck.check p.axioms q.axioms then .numericConsequence
  else if IntegerRangeWitness.negative p.axioms q.axioms then .numericCountermodel
  else .unknown

set_option maxHeartbeats 450000 in
theorem consistency_sound (v : DS.Vocabulary D) {o : Ontology} {b : Bool}
    (laws : (consistency o).requires D) (h : (consistency o).answer = some b) :
    o.imports = [] ∧ (b = true ↔ DS.Satisfiable v o.written.axioms) := by
  generalize observed : consistency o = result at laws h
  unfold consistency at observed
  split at observed
  · cases observed; contradiction
  · next localOnly =>
    refine ⟨by simpa using localOnly, ?_⟩
    repeat' split at observed
    all_goals cases observed <;> cases h
    · rename_i found
      obtain ⟨_, a⟩ := laws
      refine iff_of_false (by decide) ?_
      rcases Bool.or_eq_true_iff.mp found with small | bounds
      · exact NumericClashes.sound v a small
      · exact IntegerFacetClashes.sound v a bounds
    · obtain ⟨a⟩ := laws
      exact iff_of_false (by decide) (StringCheck.clash_sound v a (by assumption))
    · obtain ⟨_, a⟩ := laws
      exact iff_of_true rfl (BooleanCheck.consistent_sound v a (by assumption))
    · rename_i found
      obtain ⟨_, a⟩ := laws
      refine iff_of_true rfl ?_
      rcases Bool.or_eq_true_iff.mp found with prior | range
      · rcases Bool.or_eq_true_iff.mp prior with interval | witness
        · exact IntegerIntervalCheck.consistent_sound v a interval
        · exact NumericWitness.sound v a witness
      · exact IntegerRangeWitness.consistent_sound v a range
    · exact iff_of_false (by decide) (PrimitiveClashes.sound v laws (by assumption))
    · exact iff_of_true rfl (PrimitiveWitness.sound v laws (by assumption))
    · rename_i found
      obtain ⟨_, _, a⟩ := laws
      refine iff_of_false (by decide) ?_
      rcases Bool.or_eq_true_iff.mp found with clash | empty
      · exact FloatingClashes.sound v a clash
      · exact FloatingFacetCheck.sound v a empty
    · obtain ⟨_, a⟩ := laws
      exact iff_of_false (by decide) (TimeCheck.clash_sound v a (by assumption))
    · obtain ⟨_, a⟩ := laws
      exact iff_of_true rfl (TimeCheck.model_sound v a (by assumption))
    · obtain ⟨a⟩ := laws
      exact iff_of_false (by decide) (PatternCheck.sound v a (by assumption))
    · obtain ⟨_, a⟩ := laws
      exact iff_of_false (by decide) (IntegerRangeCheck.clash_sound v a (by assumption))

theorem entailment_sound (v : DS.Vocabulary D) {p q : Ontology} {b : Bool}
    (laws : (entailment p q).requires D) (h : (entailment p q).answer = some b) :
    p.imports = [] ∧ q.imports = [] ∧ (b = true ↔ DS.Entails v p.written.axioms q.written.axioms) := by
  generalize observed : entailment p q = result at laws h
  unfold entailment at observed
  split at observed
  · cases observed; contradiction
  · next localOnly =>
    simp at localOnly
    refine ⟨localOnly.1, localOnly.2, ?_⟩
    repeat' split at observed
    all_goals cases observed <;> cases h
    · obtain ⟨_, a⟩ := laws
      exact iff_of_true rfl (BooleanCheck.follows_sound v a (by assumption))
    · rename_i found
      obtain ⟨a⟩ := laws
      refine iff_of_true rfl ?_
      rcases Bool.or_eq_true_iff.mp found with follows | disjoint
      · exact StringCheck.follows_sound v a follows
      · exact StringDisjointCheck.sound v a disjoint
    · rename_i found
      obtain ⟨_, a⟩ := laws
      refine iff_of_true rfl ?_
      rcases Bool.or_eq_true_iff.mp found with interval | range
      · exact IntegerIntervalCheck.follows_sound v a interval
      · exact IntegerRangeCheck.sound v a range
    · obtain ⟨_, a⟩ := laws
      exact iff_of_false (by decide) (IntegerRangeWitness.negative_sound v a (by assumption))

private def external : Ontology := { imports := [⟨"urn:import", rfl⟩] }
#guard consistency external == .unknown
#guard entailment external {} == .unknown
#guard entailment {} external == .unknown

#print axioms Evidence.joint
#print axioms consistency_sound
#print axioms entailment_sound

end L4Factoidal.OWL.DatatypeCheck
