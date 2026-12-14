/-
Controls for OWL 2 Structural Specification §4.7 and XSD 1.1 Part 2 §5.4.
These use the mathematical lexical map, independently of any reader.
-/
import L4Factoidal.OWL.TimeSupport

namespace L4Factoidal.OWL.DS.Time.Support.Tests
open L4Factoidal.RDF

private def last : Spelling :=
  ⟨false, "9999".toList, ('1','2'), ('3','1'), ('2','3'), ('5','9'), ('5','9'),
    "999".toList, .zulu⟩

private def endDay : Spelling :=
  { last with hour := ('2','4'), minute := ('0','0'), second := ('0','0'), fraction := [] }

/-- The limits are exact local year and second bounds. -/
theorem final_millisecond :
    lexical dateTimeStamp "9999-12-31T23:59:59.999Z" = some last.value ∧
    ValueMinimum last.value := by
  have legal : last.legal dateTimeStamp := by decide +kernel
  exact ⟨lexical_iff.mpr ⟨last, legal, by decide +kernel, rfl⟩,
    (valueMinimum_iff (Spelling.value_mem legal).1).mpr (by decide +kernel)⟩

theorem more_digits :
    lexical dateTimeStamp "9999-12-31T23:59:59.999000Z" = some last.value :=
  lexical_iff.mpr ⟨pad last 3, pad_legal (by decide +kernel) 3, by decide +kernel, pad_value _ _⟩

theorem below_millisecond :
    let p := { last with fraction := "9991".toList }
    lexical dateTimeStamp "9999-12-31T23:59:59.9991Z" = some p.value ∧
    ¬ ValueMinimum p.value := by
  dsimp only
  let p := { last with fraction := "9991".toList }
  have legal : p.legal dateTimeStamp := by unfold p; decide +kernel
  refine ⟨lexical_iff.mpr ⟨p, legal, ?_, rfl⟩, ?_⟩
  · unfold p
    decide +kernel
  · rw [valueMinimum_iff (Spelling.value_mem legal).1]
    decide +kernel

/-- The spelling is legal. Its normalised value exceeds the minimum. -/
theorem rollover :
    lexical dateTimeStamp "9999-12-31T24:00:00Z" = some endDay.value ∧
    endDay.value.year = 10000 ∧ ¬ ValueMinimum endDay.value := by
  refine ⟨lexical_iff.mpr ⟨endDay, by decide +kernel, by decide +kernel, rfl⟩,
    by decide +kernel, fun h => ?_⟩
  exact (by decide +kernel : ¬ endDay.value.year < 10000) h.2.1

/-- The converse boundary. A negative written year can yield year zero. -/
theorem rollover_to_zero :
    let p := { endDay with minus := true, year := "0001".toList }
    lexical dateTime "-0001-12-31T24:00:00Z" = some p.value ∧ ValueMinimum p.value := by
  dsimp only
  let p := { endDay with minus := true, year := "0001".toList }
  have legal : p.legal dateTime := by unfold p; decide +kernel
  refine ⟨lexical_iff.mpr ⟨p, legal, ?_, rfl⟩, ?_⟩
  · unfold p
    decide +kernel
  · rw [valueMinimum_iff (Spelling.value_mem legal).1]
    decide +kernel

/-- A capability may cover precisely the value minimum. It need not
cover the whole lexical space. -/
private def baseline : Capability := fun t s x => lexical t s = some x ∧ ValueMinimum x

theorem strictly_weaker : Minimum baseline ∧ ¬ Full baseline := by
  refine ⟨fun _ _ _ h ok => ⟨h, ok⟩, fun h => ?_⟩
  exact rollover.2.2 (h _ _ _ rollover.1).2

/-- A processor reporting only to downstream consumers can satisfy
the reporting obligation. Substitution on uncertainty still fails. -/
private def limited (substitution : Prop) : Capacity Nat where
  setsLimit _ _ n := n = 10000
  documents _ _ n := n = 10000
  exceeded _ i := i = .value endDay.value
  validityUncertain _ i := i = .value endDay.value
  cannotRepresent _ _ := False
  reportsToUser _ _ := False
  reportsDownstream _ _ := True
  treatedAsInvalid _ _ := False
  silentlyChanged _ _ := substitution

theorem disclosure : Disclosures (limited False) :=
  ⟨fun _ _ _ _ h => h, fun _ _ _ _ _ => .inr trivial, fun _ _ _ _ _ => ⟨id, id⟩⟩

theorem substitution : ¬ Disclosures (limited True) :=
  fun h => (h.preserves dateTimeStamp (.inr rfl) (.value endDay.value) rfl rfl).2 trivial

#print axioms final_millisecond
#print axioms more_digits
#print axioms below_millisecond
#print axioms rollover
#print axioms rollover_to_zero
#print axioms strictly_weaker
#print axioms substitution

end L4Factoidal.OWL.DS.Time.Support.Tests
