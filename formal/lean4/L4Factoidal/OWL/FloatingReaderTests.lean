/-
XSD 1.1 floatRep and doubleRep lexical forms. These controls exercise
the reader before precision-specific rounding and the implementation's
explicit exponent budget.
-/
import L4Factoidal.OWL.FloatingReader

namespace L4Factoidal.OWL.DS.Floating.Reader.Tests

#guard read "INF" = .parsed .posInf
#guard read "+INF" = .parsed .posInf
#guard read "-INF" = .parsed .negInf
#guard read "NaN" = .parsed .nan
#guard read "-0" = .parsed (.number 0 true)
#guard read "+0." = .parsed (.number 0 false)
#guard read "-.0e+3" = .parsed (.number 0 true)
#guard read "2." = .parsed (.number 2 false)
#guard read ".125E+02" = .parsed (.number (25/2) false)
#guard read "-125.0e-03" = .parsed (.number (-1/8) true)
#guard read "0001E-0" = .parsed (.number 1 false)
#guard read "+NaN" = .invalid
#guard read "-NaN" = .invalid
#guard read "inf" = .invalid
#guard read "INFe2" = .invalid
#guard read "" = .invalid
#guard read "." = .invalid
#guard read "1 " = .invalid
#guard read "E1" = .invalid
#guard read "1e" = .invalid
#guard read "1e+" = .invalid
#guard read "2e1.5" = .invalid
#guard read "1e2E3" = .invalid
#guard read "3/2" = .invalid

#guard (Reader.parse "1e4096").isSome
#guard (Reader.parse "1E-4096").isSome
#guard read "1e+4097" = .overBudget
#guard read "1E-0004097" = .overBudget
#guard read "1.0e1000000" = .overBudget
#guard read "1.0e1000000x" = .invalid
#guard read "1.2.3E4097" = .invalid

#guard readWith (.limited 0) "NaN" = .parsed .nan
#guard readWith (.limited 0) "-0." = .parsed (.number 0 true)
#guard readWith (.limited 0) ".5e-000" = .parsed (.number (1/2) false)
#guard readWith (.limited 0) "-1e+1" = .overBudget
#guard readWith (.limited 2) "-1e+02" = .parsed (.number (-100) true)
#guard readWith (.limited 2) "-1e-02" = .parsed (.number (-1/100) true)
#guard readWith (.limited 2) "-1e-03" = .overBudget
#guard readWith .unlimited "-1e-03" = .parsed (.number (-1/1000) true)
#guard readWith .unlimited "1e2E3" = .invalid

/-- The very same numeral can receive a resource refusal or its
exact denotation depending on the chosen budget. -/
theorem change_budget :
    readWith (.limited 1) "5e-2" = .overBudget ∧
    parseWith (.limited 2) "5e-2" = some (.number (1/20) false) ∧
    parseWith .unlimited "5e-2" = some (.number (1/20) false) := by decide +kernel

theorem malformed (b : Budget) : readWith b "1E-2.0" = .invalid := by
  rw [invalidWith_iff, ← parseWith_unlimited]
  decide +kernel

/-- The bounded reader can decline a valid numeral. In particular,
a power of ten beyond its bound cannot establish a lexical error. -/
theorem beyond_limit :
    Reader.parse "1e4097" = none ∧ Floating.parse "1e4097" ≠ none := by
  have over : read "1e4097" = .overBudget := by decide +kernel
  refine ⟨by decide +kernel, fun h => ?_⟩
  rw [(invalid_iff _).mpr h] at over
  contradiction

#print axioms change_budget
#print axioms malformed
#print axioms beyond_limit

end L4Factoidal.OWL.DS.Floating.Reader.Tests
