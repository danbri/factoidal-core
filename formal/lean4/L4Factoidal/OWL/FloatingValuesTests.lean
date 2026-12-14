/-
Controls for OWL 2 Structural Specification §4.2 and XML Schema 1.1
Part 2 §§3.3.4.1 and 3.3.5.1. A tick is relative to a format.
-/
import L4Factoidal.OWL.FloatingValues

namespace L4Factoidal.OWL.DS.Floating.Tests
open L4Factoidal.RDF Struct.DL.DatatypeVocabulary Value

example : format ⟨xsd "float", rfl⟩ = some .single := by decide
example : format ⟨xsd "double", rfl⟩ = some .double := by decide
example : format xsdDecimal = none := by decide
example : format ⟨xsd "Float", rfl⟩ = none := by decide

example : Format.single.precision = 24 ∧ Format.single.scale = 149 ∧
    (Format.single.steps : Int) - Format.single.scale = 104 := by decide
example : Format.double.precision = 53 ∧ Format.double.scale = 1074 ∧
    (Format.double.steps : Int) - Format.double.scale = 971 := by decide

example (f : Format) : space f (finite 0) ∧ space f negativeZero ∧
    space f posInf ∧ space f negInf ∧ space f nan :=
  ⟨space_zero f, trivial, trivial, trivial, trivial⟩

example (f : Format) : space f (finite 1) ∧ space f (finite (-1)) :=
  ⟨space_one f, space_opposite_ticks (space_one f)⟩

example (f : Format) : space f (finite ↑f.maxTicks) ∧ space f (finite (-↑f.maxTicks)) :=
  ⟨space_max f, space_opposite_ticks (space_max f)⟩

example (f : Format) : ¬ space f (finite (↑f.maxTicks + 1)) := by
  intro h
  have := finite_bound h
  omega

-- Single precision loses the odd count immediately after 2^24 ticks.
-- Double precision still has this count in its own grid.
example : ¬ space .single (finite 16777217) := gap_after_precision .single
example : space .double (finite 16777217) :=
  ⟨0, by decide, 16777217, by decide, rfl⟩
example : space .single (finite 16777218) :=
  ⟨1, by decide, 8388609, by decide, rfl⟩
example : ¬ space .double (finite 9007199254740993) := gap_after_precision .double

-- Identity for cardinality and equality for comparison are distinct.
example : finite 0 ≠ negativeZero ∧ equal (finite 0) negativeZero ∧
    equal negativeZero (finite 0) := by decide
example : ¬ less negativeZero (finite 0) ∧ ¬ less (finite 0) negativeZero := by decide
example : nan = nan ∧ ¬ equal nan nan ∧ ¬ less nan nan := by decide
example (x : Value) : ¬ (less nan x ∨ equal nan x ∨ less x nan) := by
  simp [comparable_iff]
example : less negInf (finite (-1)) ∧ less (finite (-1)) negativeZero ∧
    less negativeZero (finite 1) ∧ less (finite 1) posInf := by decide
example : equal posInf posInf ∧ equal negInf negInf ∧ less negInf posInf := by decide

private def lo : WfIri := ⟨xsd "minInclusive", rfl⟩
private def hi : WfIri := ⟨xsd "maxInclusive", rfl⟩
private def above : WfIri := ⟨xsd "minExclusive", rfl⟩
private def below : WfIri := ⟨xsd "maxExclusive", rfl⟩

example : facet lo negativeZero (finite 0) ∧ facet hi (finite 0) negativeZero := by decide
example : ¬ facet above negativeZero (finite 0) ∧ ¬ facet below (finite 0) negativeZero :=
  by decide
example (x : Value) :
    facet lo (finite 0) x ∧ facet below (finite 1) x ↔ x = finite 0 ∨ x = negativeZero := by
  simpa (config := { decide := true }) [facet, lo, below] using zero_interval x
example (g : WfIri) (x : Value) : ¬ facet g nan x ∧ ¬ facet g x nan :=
  ⟨nan_bound g x, nan_value g x⟩
example : ¬ facet ⟨xsd "pattern", rfl⟩ negInf posInf := by decide
example : facet hi posInf posInf ∧ ¬ facet above posInf posInf := by decide

end L4Factoidal.OWL.DS.Floating.Tests
