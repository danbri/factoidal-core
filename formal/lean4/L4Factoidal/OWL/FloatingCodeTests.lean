/-
End-to-end lexical and reference rounding controls, XSD 1.1 §§3.3.4–5.
The theorems lift computations of the executable reader to the denotation
of each typed literal in the chosen reference mapping.
-/
import L4Factoidal.OWL.FloatingCode

namespace L4Factoidal.OWL.DS.Floating.CodeTests
open L4Factoidal.RDF

private def literal (f : Format) (s : String) : WfLiteral :=
  ⟨⟨s, f.iri, none, none⟩, by cases f <;> rfl⟩

/-- The OWL 2 test for an empty interval uses this upper endpoint.
It rounds to one unit of 2^(-149) in single precision. -/
theorem smallest_single :
    code (literal .single "1.401298464324817e-45") = some (.single, .finite 1) :=
  readCode_sound (by decide +kernel)

theorem smallest_double :
    code (literal .double "4.9406564584124654e-324") = some (.double, .finite 1) :=
  readCode_sound (by decide +kernel)

theorem signed_zero :
    code (literal .single "-0.0") = some (.single, .negativeZero) ∧
    code (literal .single "+0.0") = some (.single, .finite 0) ∧
    code (literal .double "-.000E-3") = some (.double, .negativeZero) :=
  ⟨readCode_sound (by decide +kernel), readCode_sound (by decide +kernel),
    readCode_sound (by decide +kernel)⟩

theorem specials :
    code (literal .double "+INF") = some (.double, .posInf) ∧
    code (literal .single "INF") = some (.single, .posInf) ∧
    code (literal .single "-INF") = some (.single, .negInf) ∧
    code (literal .double "NaN") = some (.double, .nan) :=
  ⟨readCode_sound (by decide +kernel), readCode_sound (by decide +kernel),
    readCode_sound (by decide +kernel), readCode_sound (by decide +kernel)⟩

/-- Integer spacing doubles at 2^24. The first halfway case rounds down
and the next rounds up. The two even significands are the outer pair. -/
theorem single_ties :
    code (literal .single "16777217") = some (.single, .finite (16777216 * 2^149)) ∧
    code (literal .single "16777219") = some (.single, .finite (16777220 * 2^149)) :=
  ⟨readCode_sound (by decide +kernel), readCode_sound (by decide +kernel)⟩

theorem double_ties :
    code (literal .double "9007199254740993") =
      some (.double, .finite (9007199254740992 * 2^1074)) ∧
    code (literal .double "9007199254740995") =
      some (.double, .finite (9007199254740996 * 2^1074)) :=
  ⟨readCode_sound (by decide +kernel), readCode_sound (by decide +kernel)⟩

/-- The decimal spellings bracket the midpoint between negative zero
and the first negative subnormal. -/
theorem underflow :
    code (literal .single "-7.006492321624085e-46") = some (.single, .negativeZero) ∧
    code (literal .single "-7.006492321624086e-46") = some (.single, .finite (-1)) ∧
    code (literal .double "2e-324") = some (.double, .finite 0) ∧
    code (literal .double "3e-324") = some (.double, .finite 1) :=
  ⟨readCode_sound (by decide +kernel), readCode_sound (by decide +kernel),
    readCode_sound (by decide +kernel), readCode_sound (by decide +kernel)⟩

/-- Single precision overflows at the midpoint 2^128 − 2^103.
The preceding integer rounds to the largest finite single. -/
theorem overflow_single :
    code (literal .single "340282356779733661637539395458142568447") =
      some (.single, .finite Format.single.maxTicks) ∧
    code (literal .single "340282356779733661637539395458142568448") =
      some (.single, .posInf) ∧
    code (literal .single "-3.5E38") = some (.single, .negInf) :=
  ⟨readCode_sound (by decide +kernel), readCode_sound (by decide +kernel),
    readCode_sound (by decide +kernel)⟩

theorem overflow_double :
    code (literal .double "1.7976931348623157E308") =
      some (.double, .finite Format.double.maxTicks) ∧
    code (literal .double "1.7976931348623159E308") = some (.double, .posInf) :=
  ⟨readCode_sound (by decide +kernel), readCode_sound (by decide +kernel)⟩

/-- The tag makes a difference even when the lexical form is identical.
A double represents the first single-precision tie exactly. -/
theorem wider_precision :
    code (literal .double "16777217") = some (.double, .finite (16777217 * 2^1074)) :=
  readCode_sound (by decide +kernel)

theorem exclusions :
    readCode ⟨⟨"1", xsdInteger, none, none⟩, rfl⟩ = none ∧
    readCode (literal .single "-NaN") = none ∧
    readCode (literal .double "1e4097") = none := by decide +kernel

#print axioms smallest_single
#print axioms smallest_double
#print axioms signed_zero
#print axioms specials
#print axioms single_ties
#print axioms double_ties
#print axioms underflow
#print axioms overflow_single
#print axioms overflow_double
#print axioms wider_precision
#print axioms exclusions

end L4Factoidal.OWL.DS.Floating.CodeTests
