/- OWL 2 §4.1 and XSD 1.1 §5.4. Tests of the requirement predicates. -/
import L4Factoidal.OWL.NumericSupport
import L4Factoidal.OWL.NumericReader

namespace L4Factoidal.OWL.DS.Numeric.Support.Tests
open L4Factoidal.RDF RealValue

local instance (ds : List Char) : Decidable (digits ds) :=
  decidable_of_iff (ds.all Char.isDigit = true) List.all_eq_true

theorem real_has_values_without_forms (v : RealValue) :
    space realIRI v ∧ ¬ ∃ s q, lexical realIRI s = some q ∧ v = ofRat q := by
  rw [lexical_image]
  exact ⟨space_real _, fun h => h.1 rfl⟩

theorem decimal_endpoints :
    DecimalMinimum ((9999999999999999 : Int) : Rat) ∧
    DecimalMinimum ((-9999999999999999 : Int) : Rat) ∧
    ¬ DecimalMinimum ((10000000000000000 : Int) : Rat) := by
  simp only [decimal_minimum_int]
  decide

theorem scale_endpoints :
    DecimalMinimum (mkRat (-1) (10^16)) ∧ ¬ DecimalMinimum (mkRat 1 (10^17)) := by
  constructor
  · exact ⟨-1, 16, by decide, by decide, Rat.mkRat_eq_div _ _⟩
  · intro h
    exact (by decide +kernel : ¬ (mkRat 1 (10^17)).den ≤ 10^16) h.bounds.2

-- The XSD minimum is stated for values. This spelling has more than
-- sixteen fractional digits, yet its value has a one-digit witness.
theorem padded_decimal :
    Required allSpellings xsdDecimal "+0001.00000000000000000000" := by
  refine .inr ⟨.inl rfl, 1, ?_,
    (decimal_minimum_int 1).mpr (by decide)⟩
  rw [lexical, if_neg (by decide), if_pos rfl, ← Reader.decimal_eq]
  decide +kernel

theorem long_endpoints :
    RationalMinimum "-9223372036854775808/9223372036854775807" :=
  (rational_minimum_iff (s := "-9223372036854775808/9223372036854775807")
    (n := "-9223372036854775808".toList) (d := "9223372036854775807".toList)
    (z := -9223372036854775808) (by decide +kernel)
    (by rw [← Reader.integer_eq]; decide +kernel)).mpr (by decide +kernel)

theorem padded_rational : RationalMinimum "+0009223372036854775807/0001" :=
  (rational_minimum_iff (s := "+0009223372036854775807/0001")
    (n := "+0009223372036854775807".toList) (d := "0001".toList)
    (z := 9223372036854775807) (by decide +kernel)
    (by rw [← Reader.integer_eq]; decide +kernel)).mpr (by decide +kernel)

-- Both of these fractions denote 1. OWL's MUST refers to the
-- numerator and denominator of the lexical form as written.
theorem unreduced :
    RationalMinimum "1/1" ∧
    lexical rationalIRI "9223372036854775808/9223372036854775808" = some 1 ∧
    ¬ RationalMinimum "9223372036854775808/9223372036854775808" := by
  have one : lexical rationalIRI "9223372036854775808/9223372036854775808" = some 1 := by
    rw [lexical, if_pos rfl, ← Reader.rational_eq]
    decide +kernel
  refine ⟨?_, one, ?_⟩
  · exact (rational_minimum_iff (s := "1/1") (n := "1".toList) (d := "1".toList)
      (z := 1) (by decide +kernel)
      (by rw [← Reader.integer_eq]; decide +kernel)).mpr (by decide +kernel)
  · rw [rational_minimum_iff (s := "9223372036854775808/9223372036854775808")
      (n := "9223372036854775808".toList) (d := "9223372036854775808".toList)
      (z := 9223372036854775808) (by decide +kernel) (by rw [← Reader.integer_eq]; decide +kernel)]
    decide +kernel

theorem denominator_overflow :
    ¬ RationalMinimum "0/9223372036854775808" := by
  rw [rational_minimum_iff (s := "0/9223372036854775808")
    (n := "0".toList) (d := "9223372036854775808".toList)
    (z := 0) (by decide +kernel) (by rw [← Reader.integer_eq]; decide +kernel)]
  decide +kernel

theorem strict_minimum (forms : XsdForms) :
    ∃ c, Minimum forms c ∧ ¬ Full c := by
  refine ⟨fun dt s q => Required forms dt s ∧ lexical dt s = some q,
    fun _ _ _ r h => ⟨r, h⟩, ?_⟩
  intro full
  have required := (full _ _ _ unreduced.2.1).1
  exact unreduced.2.2 ((required_rational forms _).mp required)

variable {Limit : Type} {c : Capacity Limit}

theorem no_unannounced_failure (h : Disclosures c) (x : Input)
    (over : c.exceeded xsdDecimal x) (fails : c.cannotRepresent xsdDecimal x)
    (silent : ¬ c.reportsToUser xsdDecimal x) : c.reportsDownstream xsdDecimal x :=
  (h.reports _ (.inl rfl) _ over (.inr fails)).resolve_left silent

theorem no_false_invalid (x : Input) (over : c.exceeded xsdInteger x)
    (unknown : c.validityUncertain xsdInteger x) (invalid : c.treatedAsInvalid xsdInteger x) :
    ¬ Disclosures c :=
  fun h => (h.preserves _ (.inr (by decide : integerType xsdInteger)) _ over unknown).1 invalid

theorem no_hidden_limits (lim : Limit) (set : c.setsLimit xsdDecimal .implementation lim)
    (hidden : ¬ c.documents xsdDecimal .implementation lim) : ¬ Disclosures c :=
  fun h => hidden (h.documents _ (.inl rfl) _ _ set)

#print axioms real_has_values_without_forms
#print axioms decimal_endpoints
#print axioms scale_endpoints
#print axioms padded_decimal
#print axioms long_endpoints
#print axioms padded_rational
#print axioms unreduced
#print axioms denominator_overflow
#print axioms strict_minimum
#print axioms no_unannounced_failure
#print axioms no_false_invalid
#print axioms no_hidden_limits

end L4Factoidal.OWL.DS.Numeric.Support.Tests
