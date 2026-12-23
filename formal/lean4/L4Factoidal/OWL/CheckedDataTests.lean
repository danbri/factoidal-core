/-
Direct Semantics over the five Approved structural premises used by
the RDF-Based forward mapping tests. The last control transcribes
Plus and Minus Zero Integer from third_party/testing/owl/all.rdf.
The original Functional Syntax headers are a separate question.
-/
import L4Factoidal.OWL.CheckedStructure
import L4Factoidal.OWL.MappingForwardInputs

namespace L4Factoidal.OWL.CheckedStructure.DataTests
open Struct Mapping.ForwardData.Examples
open RdfBased.JointDatatypes (Options numeric primitive)

private def answer (d : Ontology) : Option Bool :=
  (Source.standalone d).bind (Config.consistency {})

/-- Agreement.
Says: All definite consistency answers agree with the Direct meaning of
the original axiom set on every joint datatype map.
Does not say: Every input receives a definite answer. -/
private theorem checked {d : Ontology} {b : Bool} (hit : answer d = some b) (o : Options) :
    b = true ↔ DS.Satisfiable (JointScope.vocab o) d.written.axioms := by
  obtain ⟨_,read,ok⟩ := Option.bind_eq_some_iff.mp hit
  have law : ({} : Config).policy.Allows o := trivial
  have truth := (Config.consistency_sound law ok).2
  rw [Source.theory,Source.standalone_logical read] at truth
  exact truth

def Refuted (d : Ontology) : Prop :=
  ∀ o : Options, ¬ DS.Satisfiable (JointScope.vocab o) d.written.axioms

/-- Functionality control.
Says: Two distinct required integer ages violate functionality.
Does not say: Functional properties require a filler. -/
theorem distinct_ages : Refuted ages :=
  fun o => NumericClashes.sound (JointScope.vocab o) (numeric o)
    (xs := ages.axioms) (by decide +kernel)

/-- Floating control.
Says: The two floating zeros clash on this functional property.
Does not say: Integer zeros have distinct identities. -/
theorem float_zero : Refuted (zeros single "+0.0" "-0.0") := by
  intro o model
  exact Bool.false_ne_true ((checked (d := zeros single "+0.0" "-0.0") (b := false)
    (by decide +kernel) o).mpr model)

/-- Range control.
Says: The required string lies outside the integer value space.
Does not say: Every range axiom requires a value. -/
theorem string_integer : Refuted wrongRange :=
  fun o => PrimitiveClashes.sound (JointScope.vocab o) (primitive o)
    (xs := wrongRange.axioms) (by decide +kernel)

/-- Complement control.
Says: A required value forces membership in the excluded class.
Does not say: Each value of this property forces that membership. -/
theorem excluded_member : Refuted (exclusion ageClass) := by
  intro o
  rw [DS.satisfiable_iff_satisfied]
  rintro ⟨_,_,I,sat⟩
  have rule := sat (.subClassOf [] (.dataHasValue p (integer "18")) (.cls ageClass))
    (by simp [Ontology.written,exclusion,input])
  have value := sat (age (integer "18")) (by simp [Ontology.written,exclusion,input])
  have excluded := sat (.classAssertion [] (.complement (.cls ageClass)) (.named a))
    (by simp [Ontology.written,exclusion,input])
  rw [DS.Interpretation.holds,DS.Interpretation.expr] at excluded
  rw [DS.Interpretation.holds] at rule
  exact excluded (rule (I.individual (.named a)) value)

/-- Restriction control.
Says: The required integer witness must also be a string.
Does not say: The RL/RDF rules alone require that witness. -/
theorem incompatible : Refuted (restrictions dp) :=
  fun o => PrimitiveClashes.sound (JointScope.vocab o) (primitive o)
    (xs := (restrictions dp).axioms) (by decide +kernel)

def integerZeros := input a dp [.declaration [] .cls c,
  .subClassOf [] (.cls c) (.dataAllValuesFrom [dp] (.oneOf [integer "0"])),
  .classAssertion [] (.cls c) (.named a),
  .classAssertion [] (.dataSomeValuesFrom [dp] (.oneOf [integer "-0"])) (.named a)]

/-- Consistency control.
Says: The two integer enumerations admit a shared witness.
Does not say: Every such existential and universal pair has a model. -/
theorem integer_zero (o : Options) :
    DS.Satisfiable (JointScope.vocab o) integerZeros.written.axioms :=
  NumericWitness.sound (JointScope.vocab o) (numeric o) (xs := integerZeros.axioms)
    (by decide +kernel)

#guard [ages,zeros single "+0.0" "-0.0",wrongRange,exclusion ageClass,
  restrictions dp].all (fun d => answer d == some false)
#guard answer integerZeros == some true

-- Check both answer polarities on other presentations of these inputs.
#guard [ages,zeros single "+0.0" "-0.0",wrongRange,exclusion ageClass,
    restrictions dp,integerZeros].all fun d =>
  answer { d with axioms := d.axioms.reverse } == answer d &&
  answer { d with axioms := d.axioms ++ d.axioms } == answer d

-- A standalone caller must resolve imports before using this source.
#guard (Source.standalone { ages with imports := [c] }).isNone
-- Mere conflict evidence does not repair a missing property declaration.
#guard (answer { ages with axioms := ages.axioms.take 1 ++ ages.axioms.drop 2 }).isNone

#print axioms distinct_ages
#print axioms float_zero
#print axioms string_integer
#print axioms excluded_member
#print axioms incompatible
#print axioms integer_zero

end L4Factoidal.OWL.CheckedStructure.DataTests
