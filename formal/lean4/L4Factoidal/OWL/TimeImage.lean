/-
Image of the lexical mappings for OWL 2 Structural Specification §4.7.
XSD 1.1 Part 2 §§3.3.7, 3.4.28, D.2.2 and E.3.5.
https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/#dateTime

Every valid seven-field value admits a spelling. Preserve local fields
and the offset, including its absence. No processor limit on year or
fractional precision enters the argument.
-/
import L4Factoidal.OWL.TimeLexical
import L4Factoidal.OWL.TimeSeconds

namespace L4Factoidal.OWL.DS.Time
open L4Factoidal.RDF

private theorem positive_head (n : Nat) (pos : 0 < n) :
    (Nat.toDigits 10 n).head? ≠ some '0' := by
  by_cases small : n < 10
  · simp [Nat.toDigits_of_lt_base small, Nat.ne_of_gt pos]
  have large : 10 ≤ n := by omega
  have ih := positive_head (n / 10) (by omega)
  rw [Nat.toDigits_of_base_le (by decide) large]
  cases eq : Nat.toDigits 10 (n / 10) with
  | nil => exact False.elim (Nat.toDigits_ne_nil eq)
  | cons c cs =>
    rw [eq] at ih
    exact ih
termination_by n
decreasing_by omega

/-- Four-digit years admit leading zeroes. Longer years use the
ordinary positive decimal representation of their absolute value. -/
private theorem year_digits (n : Nat) :
    ∃ ds : List Char, Numeric.digits ds ∧ 4 ≤ ds.length ∧
      (ds.length = 4 ∨ ds.head? ≠ some '0') ∧ Numeric.magnitude ds = n := by
  by_cases small : n < 10^4
  · obtain ⟨ds, digits, len, mag⟩ := padded_digits small
    exact ⟨ds, digits, Nat.le_of_eq len.symm, .inl len, mag⟩
  · have large : 4 < (Nat.toDigits 10 n).length :=
      Nat.lt_of_not_ge (fun len => small ((Nat.length_toDigits_le_iff (by decide) (by decide)).mp len))
    refine ⟨Nat.toDigits 10 n, ?_, Nat.le_of_lt large, .inr (positive_head n (by omega)),
      Nat.ofDigitChars_ten_toDigits⟩
    exact fun _ h => Nat.isDigit_of_mem_toDigits (by decide) (by decide) h

/-- Use an explicit numeric offset even at zero, and omit the suffix
exactly when the value has no timezone. -/
private theorem zone_digits {z : Option Int}
    (legal : ∀ i, z = some i → -840 ≤ i ∧ i ≤ 840) :
    ∃ s : Suffix, s.shape ∧ s.value = z := by
  cases z with
  | none => exact ⟨.absent, trivial, rfl⟩
  | some i =>
    obtain ⟨lo, hi⟩ := legal i rfl
    have bound : i.natAbs ≤ 840 := by omega
    obtain ⟨h, hh, eh⟩ := pair_digits (n := i.natAbs / 60) (by omega)
    obtain ⟨m, hm, em⟩ := pair_digits (n := i.natAbs % 60) (by omega)
    refine ⟨.offset (decide (i < 0)) h m, ⟨hh, hm, ?_, ?_⟩, ?_⟩
    · omega
    · rw [eh, em, Nat.div_add_mod]
      exact bound
    · simp only [Suffix.value, eh, em, Nat.div_add_mod, decide_eq_true_eq, Option.some.injEq]
      split <;> omega

/-- The ordinary hour branch suffices. The end-of-day branch in
the grammar supplies alternate spellings of the following midnight. -/
theorem spelling_of_space {t : WfIri} {x : Value} (hx : space t x) :
    ∃ p : Spelling, p.legal t ∧ p.value = x := by
  obtain ⟨⟨date, h, m, lo, hi, finite, offset⟩, acceptsZone⟩ := hx
  obtain ⟨year, digits, len, lead, mag⟩ := year_digits x.year.natAbs
  obtain ⟨month, sm, em⟩ := pair_digits (n := x.month) (by have := date.2.1; omega)
  obtain ⟨day, sd, ed⟩ := pair_digits (n := x.day) (by have := date.day_bound; omega)
  obtain ⟨hour, sh, eh⟩ := pair_digits (n := x.hour) (by omega)
  obtain ⟨minute, sn, en⟩ := pair_digits (n := x.minute) (by omega)
  obtain ⟨second, frac, ss, lt, sf, eq⟩ := secondsPart lo hi finite
  obtain ⟨zone, sz, ez⟩ := zone_digits offset
  let p : Spelling :=
    ⟨decide (x.year < 0), year, month, day, hour, minute, second, frac, zone⟩
  have ey : p.yearValue = x.year := by
    simp only [Spelling.yearValue, p, mag, decide_eq_true_eq]
    split <;> omega
  have es : p.secondValue = x.second := eq
  have hourBound : p.hour.val < 24 := eh.symm ▸ h
  refine ⟨p, ⟨⟨digits, len, lead, sm, sd, sh, sn, ss, sf, sz⟩, ?_, .inl ?_, ?_⟩, ?_⟩
  · change calendar p.yearValue month.val day.val
    rwa [ey, em, ed]
  · exact ⟨hourBound, en.symm ▸ m, lt, es.symm ▸ lo, es.symm ▸ hi⟩
  · change accepts t zone.value
    rwa [ez]
  · rw [Spelling.value, if_neg (Nat.ne_of_lt hourBound), ey, es]
    change Value.mk x.year month.val day.val hour.val minute.val x.second zone.value = x
    rw [em, ed, eh, en, ez]

/-- The lexical image is exactly the value space, for both time
datatypes and with both sides empty at unrelated datatype names. -/
theorem lexical_image (t : WfIri) (x : Value) :
    (∃ s, lexical t s = some x) ↔ space t x := by
  constructor
  · rintro ⟨_, h⟩
    exact lexical_mem h
  · intro h
    obtain ⟨p, legal, value⟩ := spelling_of_space h
    exact ⟨String.ofList p.render, lexical_iff.mpr ⟨p, legal, by simp, value⟩⟩

#print axioms spelling_of_space
#print axioms lexical_image

end L4Factoidal.OWL.DS.Time
