/-
Controls for OWL 2 §4.7 and the XSD 1.1 timeline. These examples
use values after lexical mapping.
-/
import L4Factoidal.OWL.TimeOrder

namespace L4Factoidal.OWL.DS.Time.Tests
open L4Factoidal.RDF Struct.DL.DatatypeVocabulary

-- E.3.4. Year zero is a leap year. Division rounds toward minus infinity.
example : dayNumber 1 1 1 = 0 := by decide
example : dayNumber 0 1 1 = -366 := by decide
example : dayNumber 0 12 31 = -1 := by decide
example : dayNumber (-1) 12 31 = -367 := by decide
example : dayNumber 1900 3 1 = dayNumber 1900 2 28 + 1 := by decide
example : dayNumber 2000 3 1 = dayNumber 2000 2 28 + 2 := by decide
example : dayNumber (-400) 3 1 = dayNumber (-400) 2 28 + 2 := by decide

private def begin : Value := ⟨1, 1, 1, 0, 0, 0, some 0⟩
private def west : Value := ⟨0, 12, 31, 19, 0, 0, some (-300)⟩

example : timeOnTimeline begin = 0 := by decide +kernel
example : equal west begin ∧ west ≠ begin := by decide +kernel
example : equal (midnight 0 12 31 (some 0)) begin := by decide +kernel
example : timeOnTimeline {begin with zone := some 15} = -900 := by decide +kernel
example : less begin {begin with second := 1 / 100000000000000000000} := by decide +kernel

-- OWL 2 Structural Specification §4.7. Two values can violate
-- functionality even when neither is earlier than the other.
private def est : Value := ⟨1956, 6, 25, 4, 0, 0, some (-300)⟩
private def cet : Value := ⟨1956, 6, 25, 10, 0, 0, some 60⟩
private def lower : Value := ⟨1956, 1, 1, 4, 0, 0, some (-300)⟩
private def utc : Value := ⟨1956, 1, 1, 10, 0, 0, some 0⟩
private def unzoned := {utc with zone := none}
private def lo : WfIri := ⟨xsd "minInclusive", rfl⟩
private def hi : WfIri := ⟨xsd "maxInclusive", rfl⟩
private def above : WfIri := ⟨xsd "minExclusive", rfl⟩
private def below : WfIri := ⟨xsd "maxExclusive", rfl⟩

example : est ≠ cet ∧ equal est cet := by decide +kernel
example : ¬ less est cet ∧ ¬ less cet est := by decide +kernel
example : facet lo est cet ∧ facet hi est cet := by decide +kernel
example : ¬ facet above est cet ∧ ¬ facet below est cet := by decide +kernel
example : facet lo lower est ∧ facet lo lower cet := by decide +kernel
example : facet lo lower utc ∧ ¬ facet lo lower unzoned := by decide +kernel
example : less unzoned est := by decide +kernel

-- A missing offset differs from UTC even when the timelines coincide.
example : timeOnTimeline utc = timeOnTimeline unzoned ∧ ¬ equal utc unzoned :=
  by decide +kernel
example : less unzoned {unzoned with minute := 1} := by decide +kernel

private def localMidnight : Value := ⟨1, 1, 2, 0, 0, 0, none⟩
private def earliest : Value := ⟨1, 1, 1, 10, 0, 0, some 0⟩
private def latest : Value := ⟨1, 1, 2, 14, 0, 0, some 0⟩

example : ¬ (less earliest localMidnight ∨ equal earliest localMidnight ∨
    less localMidnight earliest) := by decide +kernel
example : ¬ (less latest localMidnight ∨ equal latest localMidnight ∨
    less localMidnight latest) := by decide +kernel
example : less ⟨1, 1, 1, 9, 59, 59999 / 1000, some 0⟩ localMidnight := by decide +kernel
example : less localMidnight {latest with second := 1 / 1000} := by decide +kernel
example : ¬ facet lo earliest localMidnight ∧ ¬ facet hi latest localMidnight :=
  by decide +kernel

end L4Factoidal.OWL.DS.Time.Tests
