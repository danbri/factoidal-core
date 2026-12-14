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
import L4Factoidal.OWL.NumericWitness
import L4Factoidal.OWL.StringCheck
import L4Factoidal.OWL.PrimitiveClashes
import L4Factoidal.OWL.PrimitiveWitness

namespace L4Factoidal.OWL.DatatypeCheck
open Struct

inductive Evidence where
  | booleanModel | booleanConsequence
  | numericModel | numericClash | numericConsequence
  | primitiveClash | primitiveModel
  | stringClash | stringConsequence
  | unknown
  deriving DecidableEq, Repr

def Evidence.answer : Evidence → Option Bool
  | .booleanModel | .booleanConsequence | .numericModel | .numericConsequence
  | .stringConsequence | .primitiveModel => some true
  | .numericClash | .stringClash | .primitiveClash => some false
  | .unknown => none

variable {V : Type} {D : DS.DatatypeMap V}

def Evidence.requires (D : DS.DatatypeMap V) : Evidence → Prop
  | .booleanModel | .booleanConsequence => ∃ e, BooleanSemantics.Agrees D e
  | .numericModel | .numericClash | .numericConsequence => ∃ e, DS.Numeric.Agrees D e
  | .stringClash | .stringConsequence => Nonempty (DS.Strings.Laws D)
  | .primitiveClash | .primitiveModel => DS.Primitive.Disjoint D
  | .unknown => True

def consistency (o : Ontology) : Evidence :=
  if !o.imports.isEmpty then .unknown
  else if NumericClashes.check o.axioms || IntegerFacetClashes.check o.axioms then .numericClash
  else if StringCheck.clash o.axioms then .stringClash
  else if BooleanCheck.consistent o.axioms then .booleanModel
  else if IntegerIntervalCheck.consistent o.axioms || NumericWitness.check o.axioms then .numericModel
  else if PrimitiveClashes.check o.axioms then .primitiveClash
  else if PrimitiveWitness.check o.axioms then .primitiveModel
  else .unknown

def entailment (p q : Ontology) : Evidence :=
  if !p.imports.isEmpty || !q.imports.isEmpty then .unknown
  else if BooleanCheck.follows p.axioms q.axioms then .booleanConsequence
  else if StringCheck.follows p.axioms q.axioms then .stringConsequence
  else if IntegerIntervalCheck.follows p.axioms q.axioms then .numericConsequence
  else .unknown

theorem consistency_sound (v : DS.Vocabulary D) {o : Ontology} {b : Bool}
    (laws : (consistency o).requires D) (h : (consistency o).answer = some b) :
    o.imports = [] ∧ (b = true ↔ DS.Satisfiable v o.written.axioms) := by
  unfold consistency at *
  split at h
  · contradiction
  · rename_i localOnly
    refine ⟨by simpa using localOnly, ?_⟩
    rw [if_neg localOnly] at laws
    split at h
    · next found =>
      cases h
      rw [if_pos found] at laws
      obtain ⟨_, a⟩ := laws
      refine iff_of_false (by decide) ?_
      rcases Bool.or_eq_true_iff.mp found with small | bounds
      · exact NumericClashes.sound v a small
      · exact IntegerFacetClashes.sound v a bounds
    · next num =>
      rw [if_neg num] at laws
      split at h
      · next found =>
        cases h
        rw [if_pos found] at laws
        exact iff_of_false (by decide) (StringCheck.clash_sound v (Classical.choice laws) found)
      · next str =>
        rw [if_neg str] at laws
        split at h
        · next found =>
          cases h
          rw [if_pos found] at laws
          obtain ⟨_, a⟩ := laws
          exact iff_of_true rfl (BooleanCheck.consistent_sound v a found)
        · next noBool =>
          rw [if_neg noBool] at laws
          split at h
          · next found =>
            cases h
            rw [if_pos found] at laws
            obtain ⟨_, a⟩ := laws
            refine iff_of_true rfl ?_
            rcases Bool.or_eq_true_iff.mp found with interval | witness
            · exact IntegerIntervalCheck.consistent_sound v a interval
            · exact NumericWitness.sound v a witness
          · next noNumbers =>
            rw [if_neg noNumbers] at laws
            split at h
            · next found =>
              cases h
              rw [if_pos found] at laws
              exact iff_of_false (by decide) (PrimitiveClashes.sound v laws found)
            · next noClash =>
              rw [if_neg noClash] at laws
              split at h
              · next found =>
                cases h
                rw [if_pos found] at laws
                exact iff_of_true rfl (PrimitiveWitness.sound v laws found)
              · contradiction

theorem entailment_sound (v : DS.Vocabulary D) {p q : Ontology} {b : Bool}
    (laws : (entailment p q).requires D) (h : (entailment p q).answer = some b) :
    p.imports = [] ∧ q.imports = [] ∧ (b = true ↔ DS.Entails v p.written.axioms q.written.axioms) := by
  unfold entailment at *
  split at h
  · contradiction
  · next localOnly =>
    rw [if_neg localOnly] at laws
    simp at localOnly
    refine ⟨localOnly.1, localOnly.2, ?_⟩
    split at h
    · next found =>
      cases h
      rw [if_pos found] at laws
      obtain ⟨_, a⟩ := laws
      exact iff_of_true rfl (BooleanCheck.follows_sound v a found)
    · next noBool =>
      rw [if_neg noBool] at laws
      split at h
      · next found =>
        cases h
        rw [if_pos found] at laws
        exact iff_of_true rfl (StringCheck.follows_sound v (Classical.choice laws) found)
      · next noStr =>
        rw [if_neg noStr] at laws
        split at h
        · next found =>
          cases h
          rw [if_pos found] at laws
          obtain ⟨_, a⟩ := laws
          exact iff_of_true rfl (IntegerIntervalCheck.follows_sound v a found)
        · contradiction

private def external : Ontology := { imports := [⟨"urn:import", rfl⟩] }
#guard consistency external == .unknown
#guard entailment external {} == .unknown
#guard entailment {} external == .unknown

#print axioms consistency_sound
#print axioms entailment_sound

end L4Factoidal.OWL.DatatypeCheck
