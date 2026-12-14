/- OWL 2 §4.1 and XSD 1.1 §§3.3.3.1, 3.4.13.1 lexical examples. -/
import L4Factoidal.OWL.NumericReader

namespace L4Factoidal.OWL.DS.Numeric.Tests

theorem integer_examples :
    Reader.integer "-1" = some (-1) ∧ Reader.integer "0" = some 0 ∧
    Reader.integer "12678967543233" = some 12678967543233 ∧
    Reader.integer "+100000" = some 100000 := by decide +kernel

theorem decimal_examples :
    Reader.decimal "-1.23" = some (mkRat (-123) 100) ∧
    Reader.decimal "12678967.543233" = some (mkRat 12678967543233 1000000) ∧
    Reader.decimal "+100000.00" = some 100000 ∧ Reader.decimal "210" = some 210 := by decide +kernel

theorem decimal_point :
    Reader.decimal "+.5" = some (mkRat 1 2) ∧ Reader.decimal "-.00250" = some (mkRat (-1) 400) ∧
    Reader.decimal "1." = some 1 ∧ Reader.decimal "+0012." = some 12 := by decide +kernel

theorem common_zero :
    Reader.integer "-0" = Reader.integer "+000" ∧ Reader.integer "-0" = some 0 ∧
    Reader.decimal "-.00" = Reader.decimal "+0." ∧ Reader.decimal "-.00" = some 0 ∧
    Reader.rational "-00/001" = Reader.rational "+0/9" ∧ Reader.rational "-00/001" = some 0 := by decide +kernel

theorem exact_third :
    Reader.rational "+01/003" = some (mkRat 1 3) ∧
    Reader.rational "-2/006" = some (mkRat (-1) 3) ∧
    Reader.rational "1/3" ≠ Reader.decimal "0.3333333333333333" := by decide +kernel

theorem beyond_long :
    Reader.integer "18446744073709551616" = some 18446744073709551616 ∧
    Reader.decimal "18446744073709551616.125" = some (mkRat 147573952589676412929 8) ∧
    Reader.rational "-36893488147419103232/18446744073709551616" = some (-2) := by decide +kernel

theorem invalid_integer :
    Reader.integer "" = none ∧ Reader.integer "+" = none ∧ Reader.integer "-" = none ∧
    Reader.integer "1." = none ∧ Reader.integer "1.0" = none ∧ Reader.integer "--1" = none ∧
    Reader.integer "+-1" = none ∧ Reader.integer "1e1" = none := by decide +kernel

theorem invalid_decimal :
    Reader.decimal "." = none ∧ Reader.decimal "+." = none ∧ Reader.decimal "+.1." = none ∧
    Reader.decimal ".-1" = none ∧ Reader.decimal "1e-1" = none ∧ Reader.decimal "NaN" = none ∧
    Reader.decimal "INF" = none ∧ Reader.decimal "1/2" = none := by decide +kernel

theorem positive_unsigned_denominator :
    Reader.rational "1/+1" = none ∧ Reader.rational "1/-1" = none ∧
    Reader.rational "1/0" = none ∧ Reader.rational "0/000" = none ∧
    Reader.rational "0/-0" = none ∧ Reader.rational "1/1.0" = none := by decide +kernel

theorem fraction_syntax :
    Reader.rational "/2" = none ∧ Reader.rational "2/" = none ∧ Reader.rational "2" = none ∧
    Reader.rational "1/2/3" = none ∧ Reader.rational "1//3" = none ∧ Reader.rational "1.0/2" = none ∧
    Reader.rational "-/1" = none := by decide +kernel

theorem raw_whitespace :
    Reader.integer " 1" = none ∧ Reader.decimal "1.0\t" = none ∧ Reader.decimal "1\n.0" = none ∧
    Reader.rational " 1/2" = none ∧ Reader.rational "1 /2" = none ∧ Reader.rational "1/ 2" = none ∧
    Reader.rational "1/2\r" = none := by decide +kernel

theorem ascii_only :
    Reader.integer "١" = none ∧ Reader.integer "−1" = none ∧ Reader.decimal "１.５" = none ∧
    Reader.rational "4/２" = none ∧ Reader.rational "1⁄2" = none := by decide +kernel

#print axioms integer_examples
#print axioms decimal_examples
#print axioms decimal_point
#print axioms common_zero
#print axioms exact_third
#print axioms beyond_long
#print axioms invalid_integer
#print axioms invalid_decimal
#print axioms positive_unsigned_denominator
#print axioms fraction_syntax
#print axioms raw_whitespace
#print axioms ascii_only

end L4Factoidal.OWL.DS.Numeric.Tests
