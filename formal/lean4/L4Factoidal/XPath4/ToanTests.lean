/-
Checks of the TOAN functions (`XPath4.Toan`, namespace `urn:factoidal:toan`) through the XPath
4.0 evaluator, as an XSLT 4.0 stylesheet calls them. Issue
https://github.com/danbri/factoidal-core/issues/1593 (equation page of the portfolio).

These are executable checks of the results on fixed inputs, not proofs.

The expected failures at the end name https://github.com/danbri/factoidal-core/issues/1594
(TOAN: no solve, integrate, factor, or numeric sin/exp/ln). Each guard states today's refusal;
it fails when the case starts to work, and then it is changed to assert the result.
-/
import L4Factoidal.XPath4.Ext
import L4Factoidal.XPath4.Eval

namespace L4Factoidal.XPath4.ToanTests

open L4Factoidal.XPath4

private def run (src : String) : String :=
  let env : Env := { ns := ("toan", "urn:factoidal:toan") :: ({} : Env).ns }
  match evalString src env with
  | .ok s => showSeq s
  | .error e => "error " ++ e.code ++ ": " ++ e.msg

/-- The demo family of the portfolio page: f(x) = a x^3 + b x + c. -/
private def cubic : String :=
  "'<math xmlns=\"http://www.w3.org/1998/Math/MathML\"><apply><plus/>" ++
  "<apply><times/><ci>a</ci><apply><power/><ci>x</ci><cn>3</cn></apply></apply>" ++
  "<apply><times/><ci>b</ci><ci>x</ci></apply><ci>c</ci></apply></math>'"

/-- f with a = 1/2, b = -2, c = 1. -/
private def bound : String :=
  s!"toan:subst(toan:subst(toan:subst({cubic}, 'a', '1/2'), 'b', '-2'), 'c', '1')"

-- Exact values: f(2) = 4 - 4 + 1 = 1; f(1) = 1/2 - 2 + 1 = -1/2.
#guard run s!"toan:value(toan:subst({bound}, 'x', '2'))" == "1"
#guard run s!"toan:value(toan:subst({bound}, 'x', '1'))" == "-1/2"
-- A free symbol has no value: the result is the empty sequence.
#guard run s!"count(toan:value({bound}))" == "0"
-- The derivative f'(x) = 3/2 x^2 - 2, at x = 2: 6 - 2 = 4.
#guard run s!"toan:value(toan:subst(toan:diff({bound}, 'x'), 'x', '2'))" == "4"
-- Symbolic constants: d/dx (a x^3 + b x + c) at x = 0 is b.
#guard run s!"toan:subst(toan:diff({cubic}, 'x'), 'x', '0')" ==
  "<math xmlns=\"http://www.w3.org/1998/Math/MathML\"><ci>b</ci></math>"
-- A finite sum with symbolic constants: sum over k = 1..4 of f(k) = 100 a + 10 b + 4 c.
#guard run s!"toan:value(toan:subst(toan:subst(toan:subst(toan:sum(toan:subst({cubic}, 'x', '<math xmlns=\"http://www.w3.org/1998/Math/MathML\"><ci>k</ci></math>'), 'k', 1, 4), 'a', '1'), 'b', '0'), 'c', '0'))" == "100"
#guard run s!"toan:value(toan:subst(toan:subst(toan:subst(toan:sum(toan:subst({cubic}, 'x', '<math xmlns=\"http://www.w3.org/1998/Math/MathML\"><ci>k</ci></math>'), 'k', 1, 4), 'a', '0'), 'b', '1'), 'c', '0'))" == "10"
-- Samples: f at -2, -1, 0, 1, 2 is 1, 5/2, 1, -1/2, 1 (as doubles).
#guard run s!"toan:sample({bound}, 'x', '-2', '2', 4)" == "1 2.5 1 -0.5 1"
-- Presentation MathML for the display.
#guard (run s!"toan:present({bound})").startsWith "<math xmlns=\"http://www.w3.org/1998/Math/MathML\"><mrow>"
-- Refusals name the argument.
#guard run "toan:simplify('<b/>')" == "error FORG0001: toan:simplify: argument 1 is not a Content MathML expression"
#guard run s!"toan:subst({cubic}, 'a', '1e9')" == "error FORG0001: toan:subst: argument 3 is not a number or a Content MathML expression"
#guard run s!"toan:sample({bound}, 'x', '0', '1', 5000)" == "error FORG0001: toan:sample: the count must be 1 to 2000"
#guard run "toan:solve('x')" == "error XPST0017: unknown function toan:solve"

/-! ## Expected failures, https://github.com/danbri/factoidal-core/issues/1594 -/

-- EXPECTED FAILURE (issue 1594, item 1): no equation solving. When `toan:solve` exists, assert
-- the roots of x^2 - 4 here.
#guard (run "toan:solve('<math xmlns=\"http://www.w3.org/1998/Math/MathML\"><ci>x</ci></math>', 'x')").startsWith "error XPST0017"
-- EXPECTED FAILURE (issue 1594, item 2): no integration. The integral of x over 0..2 is 2; today
-- the reader refuses `int` with `bvar`.
#guard (run "toan:value('<math xmlns=\"http://www.w3.org/1998/Math/MathML\"><apply><int/><bvar><ci>x</ci></bvar><lowlimit><cn>0</cn></lowlimit><uplimit><cn>2</cn></uplimit><ci>x</ci></apply></math>')").startsWith "error FORG0001"
-- EXPECTED FAILURE (issue 1594, item 3): no factoring. x^2 - 1 stays as it is; a factoring
-- simplify would give (x - 1)(x + 1) and this guard fails.
#guard ((run "toan:simplify('<math xmlns=\"http://www.w3.org/1998/Math/MathML\"><apply><minus/><apply><power/><ci>x</ci><cn>2</cn></apply><cn>1</cn></apply></math>')").splitOn "<times/>").length == 1
-- EXPECTED FAILURE (issue 1594, item 4): sin has no numeric value (sin 0 is 0).
#guard run "count(toan:value('<math xmlns=\"http://www.w3.org/1998/Math/MathML\"><apply><sin/><cn>0</cn></apply></math>'))" == "0"
-- EXPECTED FAILURE (issue 1594, item 4): exp has no numeric value (exp 0 is 1).
#guard run "count(toan:value('<math xmlns=\"http://www.w3.org/1998/Math/MathML\"><apply><exp/><cn>0</cn></apply></math>'))" == "0"
-- EXPECTED FAILURE (issue 1594, item 6): the square root of 2 has no value.
#guard run "count(toan:value('<math xmlns=\"http://www.w3.org/1998/Math/MathML\"><apply><root/><cn>2</cn></apply></math>'))" == "0"

end L4Factoidal.XPath4.ToanTests
