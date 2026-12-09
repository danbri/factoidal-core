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
#guard run "toan:nosuch('x')" == "error XPST0017: unknown function toan:nosuch"

/-! ## The thrown ball: expand, units, solve, approx -/

private def mm (s : String) : String := "'<math xmlns=\"http://www.w3.org/1998/Math/MathML\">" ++ s ++ "</math>'"
/-- h = h0 + v0 t - 1/2 g t^2 -/
private def height : String := mm ("<apply><minus/><apply><plus/><ci>h0</ci><apply><times/><ci>v0</ci><ci>t</ci></apply></apply>" ++
  "<apply><times/><cn type=\"rational\">1<sep/>2</cn><ci>g</ci><apply><power/><ci>t</ci><cn>2</cn></apply></apply></apply>")
private def kinetic : String := mm "<apply><times/><cn type=\"rational\">1<sep/>2</cn><ci>m</ci><apply><power/><ci>v</ci><cn>2</cn></apply></apply>"
private def potential : String := mm "<apply><times/><ci>m</ci><ci>g</ci><ci>h</ci></apply>"
private def decls : String := "'h0=m;v0=m s^-1;g=m s^-2;t=s;m=kg;v=m s^-1;h=m'"
/-- E = Ek(v = dh/dt) + Ep(h), multiplied out: no t remains. -/
private def energy : String :=
  s!"toan:expand('<math xmlns=\"http://www.w3.org/1998/Math/MathML\"><apply><plus/>' || " ++
  s!"replace(substring-after(toan:subst({kinetic}, 'v', toan:diff({height}, 't')), '>'), '</math>', '') || " ++
  s!"replace(substring-after(toan:subst({potential}, 'h', {height}), '>'), '</math>', '') || '</apply></math>')"

-- Conservation of energy: E = 1/2 m v0^2 + g h0 m, with no t.
#guard !((run energy).splitOn "<ci>t</ci>").length > 1
#guard run s!"toan:value(toan:subst(toan:subst(toan:subst(toan:subst({energy}, 'm', '2'), 'v0', '3'), 'g', '10'), 'h0', '1'))" == "29"
-- Units: energy in m^2 kg s^-2; height in m; energy plus height refused.
#guard run s!"toan:units({energy}, {decls})" == "m^2 kg s^-2"
#guard run s!"toan:units({height}, {decls})" == "m"
#guard (run s!"toan:units('<math xmlns=\"http://www.w3.org/1998/Math/MathML\"><apply><plus/><ci>m</ci><ci>h</ci></apply></math>', {decls})").startsWith "error FORG0001: toan:units: the units do not match"
-- The highest point: v0 - g t = 0 gives t = v0 / g.
#guard run s!"toan:solve(toan:diff({height}, 't'), '0', 't')" ==
  "<math xmlns=\"http://www.w3.org/1998/Math/MathML\"><apply><divide/><ci>v0</ci><ci>g</ci></apply></math>"
-- The landing with h0 = 0, v0 = 10, g = 10: t = 0 and t = 2, exact.
#guard run s!"string-join(sort(toan:solve(toan:subst(toan:subst(toan:subst({height}, 'h0', '0'), 'v0', '10'), 'g', '10'), '0', 't') ! toan:value(.)), ' ')" == "0 2"
-- The landing with h0 = 2, v0 = 5, g = 981/100: two answers with a square root; approx gives the times.
#guard (run s!"string-join(toan:solve(toan:subst(toan:subst(toan:subst({height}, 'h0', '2'), 'v0', '5'), 'g', '981/100'), '0', 't') ! string(round(toan:approx(.) * 1000)), ' ')") == "-307 1327"
-- A degree 3 equation is refused.
#guard (run "toan:solve('<math xmlns=\"http://www.w3.org/1998/Math/MathML\"><apply><power/><ci>x</ci><cn>3</cn></apply></math>', '8', 'x')").startsWith "error FORG0001: toan:solve: degree 3"

/-! ## Expected failures, https://github.com/danbri/factoidal-core/issues/1594 -/

-- EXPECTED FAILURE (issue 1594, item 1): only degree 1 and 2 are solved. x^3 = 8 has the answer
-- x = 2; today it is refused. When it is solved, assert the answer here.
#guard (run "toan:solve('<math xmlns=\"http://www.w3.org/1998/Math/MathML\"><apply><power/><ci>x</ci><cn>3</cn></apply></math>', '8', 'x')").startsWith "error FORG0001"
-- EXPECTED FAILURE (issue 1594, item 2): no integration. The integral of x over 0..2 is 2; today
-- the reader refuses `int` with `bvar`.
#guard (run "toan:value('<math xmlns=\"http://www.w3.org/1998/Math/MathML\"><apply><int/><bvar><ci>x</ci></bvar><lowlimit><cn>0</cn></lowlimit><uplimit><cn>2</cn></uplimit><ci>x</ci></apply></math>')").startsWith "error FORG0001"
-- EXPECTED FAILURE (issue 1594, item 3): no factoring. x^2 - 1 stays as it is; a factoring
-- simplify would give (x - 1)(x + 1) and this guard fails.
#guard ((run "toan:simplify('<math xmlns=\"http://www.w3.org/1998/Math/MathML\"><apply><minus/><apply><power/><ci>x</ci><cn>2</cn></apply><cn>1</cn></apply></math>')").splitOn "<times/>").length == 1
-- EXPECTED FAILURE (issue 1594, item 4): sin has no exact value (sin 0 is 0); toan:approx gives a
-- double, toan:value gives none.
#guard run "count(toan:value('<math xmlns=\"http://www.w3.org/1998/Math/MathML\"><apply><sin/><cn>0</cn></apply></math>'))" == "0"
-- EXPECTED FAILURE (issue 1594, item 4): exp has no numeric value (exp 0 is 1).
#guard run "count(toan:value('<math xmlns=\"http://www.w3.org/1998/Math/MathML\"><apply><exp/><cn>0</cn></apply></math>'))" == "0"
-- EXPECTED FAILURE (issue 1594, item 6): the square root of 2 has no value.
#guard run "count(toan:value('<math xmlns=\"http://www.w3.org/1998/Math/MathML\"><apply><root/><cn>2</cn></apply></math>'))" == "0"

end L4Factoidal.XPath4.ToanTests
