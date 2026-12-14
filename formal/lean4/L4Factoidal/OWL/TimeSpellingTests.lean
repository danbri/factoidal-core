/-
Controls for XSD 1.1 Part 2 §§3.3.7.2, 3.4.28.1 and D.2.2.
These test the spelling layer, before calendar and clock constraints.
-/
import L4Factoidal.OWL.TimeSpelling

namespace L4Factoidal.OWL.DS.Time.SpellingTests

private def zero : Pair := ('0','0')
private def sample : Spelling :=
  ⟨false, "2000".toList, ('0','2'), ('2','9'), ('0','7'), ('0','8'), ('0','9'), [], .absent⟩

theorem plain :
    sample.shape ∧ sample.render = "2000-02-29T07:08:09".toList ∧ sample.zone.value = none := by
  decide +kernel

theorem expanded :
    let p := { sample with
      minus := true
      year := "10000".toList
      fraction := "0070".toList
      zone := .offset true ('0','5') ('3','0') }
    p.shape ∧ p.render = "-10000-02-29T07:08:09.0070-05:30".toList ∧
      p.zone.value = some (-330) := by decide +kernel

/-- The four-digit zero and a padded year both meet production [56].
Padding to five digits or writing a plus sign in the year does not. -/
theorem year_forms :
    { sample with year := "0000".toList }.shape ∧
    { sample with year := "0001".toList }.shape ∧
    ¬ { sample with year := "001".toList }.shape ∧
    ¬ { sample with year := "00001".toList }.shape ∧
    ¬ { sample with year := "+1999".toList }.shape := by decide +kernel

theorem digits_only :
    ¬ { sample with year := "２０００".toList }.shape ∧
    ¬ { sample with minute := ('0','A') }.shape ∧
    ¬ { sample with fraction := "0.".toList }.shape ∧
    ¬ { sample with zone := .offset false ('0','0') ('1','x') }.shape := by decide +kernel

theorem offsets :
    let east := Suffix.offset false ('1','4') zero
    let west := Suffix.offset true ('1','4') zero
    east.shape ∧ east.value = some 840 ∧ west.shape ∧ west.value = some (-840) ∧
    (Suffix.offset false ('1','3') ('5','9')).shape ∧
    ¬ (Suffix.offset false ('1','4') ('0','1')).shape ∧
    ¬ (Suffix.offset true ('1','5') zero).shape ∧
    ¬ (Suffix.offset true ('0','1') ('6','0')).shape := by decide +kernel

/-- Distinct timezone fragments may contribute the very same offset. -/
theorem utc_fragments :
    let z := Suffix.zulu
    let plus := Suffix.offset false zero zero
    let minus := Suffix.offset true zero zero
    z.render = "Z".toList ∧ plus.render = "+00:00".toList ∧ minus.render = "-00:00".toList ∧
      z.value = some 0 ∧ z.value = plus.value ∧ z.value = minus.value ∧
      z.value ≠ Suffix.absent.value := by decide +kernel

/-- A fractional digit cannot be silently discarded from a spelling. -/
theorem trailing_zero :
    let p := { sample with fraction := ['1'], zone := .zulu }
    let q := { p with fraction := ['1','0'] }
    p.render ≠ q.render := by
  intro p q h
  have ne : p ≠ q := by decide +kernel
  exact ne (Spelling.injective (by decide +kernel) (by decide +kernel) h)

#print axioms plain
#print axioms expanded
#print axioms year_forms
#print axioms digits_only
#print axioms offsets
#print axioms utc_fragments
#print axioms trailing_zero

end L4Factoidal.OWL.DS.Time.SpellingTests
