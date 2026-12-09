/-
L4Factoidal.XPath4.Toan — the TOAN computer algebra ("Think of a Number",
`L4Factoidal.Math`) as XPath 4.0 extension functions, so that an XSLT 4.0 or
XQuery 4.0 program can call it.

Issue: https://github.com/danbri/factoidal-core/issues/1593 (equation page of the
portfolio). XPath 4.0 §2.2.4 lets a host add functions in a namespace of its own;
this module is reached through the extension hook `EXPath.expathLookup`.

Namespace `urn:factoidal:toan`. An expression is a string of Content MathML
(MathML 3 chapter 4), read by `MathML.parseMathML`. Every function that gives an
expression gives Content MathML (`MathML.toContentMathML`), so the results can be
given back to these functions.

  toan:simplify($e)                    the normal form of `Math.simplify`
  toan:diff($e, $var)                  d/dvar, simplified (`Math.diffSimplified`)
  toan:subst($e, $var, $value)         $value: Content MathML, or a number `-3`, `1.25`, `7/2`
  toan:sum($e, $index, $lo, $hi)       finite sum over integer bounds (`Math.summation`)
  toan:product($e, $index, $lo, $hi)   finite product (`Math.finiteProduct`)
  toan:present($e)                     Presentation MathML of the expression
  toan:value($e)                       the exact value, `p` or `p/q`; empty when the
                                       expression has a free symbol or no value
  toan:expand($e)                      products and small powers distributed over sums (`Math.expand`)
  toan:units($e, $decls)               the SI units of $e under declarations `v0=m s^-1;g=m s^-2`,
                                       or a refusal when a sum mixes units (`Math.Units.dimOf`)
  toan:solve($lhs, $rhs, $var)         the answers of $lhs = $rhs for $var, degree 1 or 2
                                       (`Math.solveIn`; rational answers are checked, `solveRat`)
  toan:approx($e)                      the value as xs:double, with roots, sin, exp, ln
                                       (`Math.approx`); empty when it has none
  toan:sample($e, $var, $from, $to, $n)  the values at $n + 1 equally spaced points
                                       from $from to $to, as xs:double (NaN where the
                                       expression has no value); the points are exact
                                       rationals and each value is exact before the
                                       conversion to xs:double

A refusal is the error `toan:FORG0001` with a message that names the argument.
Numbers in arguments are plain decimals or `p/q`, at most 40 characters, with no
exponent (an exponent from a document could ask for a power of ten of any size).
At most 2,000 sample points.

Does not say: that TOAN solves equations above degree 2, integrates or factors, or that
`toan:value` gives `sin`, `exp` or `ln` an exact value; it does not (expected failures in
`XPath4/ToanTests.lean`, https://github.com/danbri/factoidal-core/issues/1594).
-/
import L4Factoidal.XPath4.Lib
import L4Factoidal.MathML.FromXml
import L4Factoidal.MathML.Present
import L4Factoidal.Math.Series
import L4Factoidal.Math.Diff
import L4Factoidal.Math.Solve
import L4Factoidal.Math.Units

namespace L4Factoidal.XPath4.Toan

open L4Factoidal.MathML
open L4Factoidal.Math
open L4Factoidal.XPath4

/-- The namespace of the TOAN functions. -/
def nsTOAN : String := "urn:factoidal:toan"

/-- The refusal of a TOAN function. -/
def refuse {α} (fn msg : String) : M α := err "FORG0001" ("toan:" ++ fn ++ ": " ++ msg)

/-- A plain decimal (`-12`, `0.25`) or a fraction of two integers (`7/2`), as an exact
    rational in lowest terms. No exponent, at most 40 characters. -/
def readNumber (s : String) : Option (Int × Int) :=
  let s := s.trimAscii.toString
  if s.isEmpty || s.length > 40 || s.any (fun c => c == 'e' || c == 'E') then none
  else match s.splitOn "/" with
    | [p, q] =>
      match p.trimAscii.toString.toInt?, q.trimAscii.toString.toInt? with
      | some n, some d => if d == 0 then none else some (normRat n d)
      | _, _ => none
    | [_] => decimalToRat s
    | _ => none

#guard readNumber "7/2" == some (7, 2)
#guard readNumber "-0.25" == some (-1, 4)
#guard readNumber "4/0" == none
#guard readNumber "1e9" == none
#guard readNumber "x" == none

/-- The expression of a number. -/
def numberExpr (r : Int × Int) : MathML.Expr := if r.2 == 1 then .int r.1 else .rat r.1 r.2

/-- The string value of argument `i` (an atomic value, or the string value of a node). -/
def argStr (env : Env) (args : List Seq) (i : Nat) : M String := do
  match ← env.atomizeOpt (argN args i) with
  | some a => pure a.str
  | none => pure ""

/-- Argument `i` as an expression. -/
def argExpr (fn : String) (env : Env) (args : List Seq) (i : Nat) : M MathML.Expr := do
  let s ← argStr env args i
  match parseMathML s with
  | some e => pure e
  | none => refuse fn s!"argument {i + 1} is not a Content MathML expression"

/-- Argument `i` as an exact number. -/
def argNumber (fn : String) (env : Env) (args : List Seq) (i : Nat) : M (Int × Int) := do
  let s ← argStr env args i
  match readNumber s with
  | some r => pure r
  | none => refuse fn s!"argument {i + 1} is not a number (a decimal or p/q): {s}"

/-- Argument `i` as an integer. -/
def argInt (fn : String) (env : Env) (args : List Seq) (i : Nat) : M Int := do
  let r ← argNumber fn env args i
  if r.2 == 1 then pure r.1 else refuse fn s!"argument {i + 1} is not an integer"

/-- Argument `i` as an expression: Content MathML, or a number. -/
def argValue (fn : String) (env : Env) (args : List Seq) (i : Nat) : M MathML.Expr := do
  let s ← argStr env args i
  if s.trimAscii.toString.startsWith "<" then
    match parseMathML s with
    | some e => pure e
    | none => refuse fn s!"argument {i + 1} is not a Content MathML expression"
  else match readNumber s with
    | some r => pure (numberExpr r)
    | none => refuse fn s!"argument {i + 1} is not a number or a Content MathML expression"

/-- The exact value of an expression with no free symbol, or `none`. -/
def exactValue (e : MathML.Expr) : Option (Int × Int) :=
  match MathML.eval (fun _ => none) e with
  | some (.num r) => some r
  | _ => none

/-- An exact rational as a double. -/
def ratToFloat (r : Int × Int) : Float := Float.ofInt r.1 / Float.ofInt r.2

/-- The value of `e` at `var = x`, as a double; NaN when there is none. -/
def valueAt (e : MathML.Expr) (var : String) (x : Int × Int) : Float :=
  match exactValue (subst var (numberExpr x) e) with
  | some r => ratToFloat r
  | none => (0.0 : Float) / 0.0

/-- The `n + 1` points from `lo` to `hi`, equally spaced, exact. -/
def samplePoints (lo hi : Int × Int) (n : Nat) : List (Int × Int) :=
  let step := mulRat (addRat hi (normRat (-lo.1) lo.2)) (normRat 1 (n : Int))
  (List.range (n + 1)).map (fun (k : Nat) => addRat lo (mulRat step (normRat (Int.ofNat k) 1)))

/-- The most sample points that `toan:sample` gives. -/
def maxSamples : Nat := 2000

/-- An expression result. -/
def exprResult (e : MathML.Expr) : M Seq := pure (sStr (toContentMathML e))

/-- The function table of the namespace `urn:factoidal:toan`. -/
def table : List (String × LibFn) := [
  ("simplify", fun _ env a => do exprResult (simplify (← argExpr "simplify" env a 0))),
  ("diff", fun _ env a => do
    let e ← argExpr "diff" env a 0
    exprResult (diffSimplified (← argStr env a 1).trimAscii.toString e)),
  ("subst", fun _ env a => do
    let e ← argExpr "subst" env a 0
    let v ← argValue "subst" env a 2
    exprResult (simplify (subst (← argStr env a 1).trimAscii.toString v e))),
  ("sum", fun _ env a => do
    let e ← argExpr "sum" env a 0
    let i := (← argStr env a 1).trimAscii.toString
    exprResult (summation e i (← argInt "sum" env a 2) (← argInt "sum" env a 3))),
  ("product", fun _ env a => do
    let e ← argExpr "product" env a 0
    let i := (← argStr env a 1).trimAscii.toString
    exprResult (finiteProduct e i (← argInt "product" env a 2) (← argInt "product" env a 3))),
  ("present", fun _ env a => do pure (sStr (toPresentationMathML (← argExpr "present" env a 0)))),
  ("value", fun _ env a => do
    match exactValue (← argExpr "value" env a 0) with
    | some r => pure (sStr (showRat r))
    | none => pure []),
  ("expand", fun _ env a => do exprResult (expand (← argExpr "expand" env a 0))),
  ("units", fun _ env a => do
    let e ← argExpr "units" env a 0
    let declSrc ← argStr env a 1
    match Units.parseDecls declSrc with
    | none => refuse "units" s!"argument 2 is not a list name=units;...: {declSrc}"
    | some decls =>
      match Units.dimOf (fun n => decls.lookup n) e with
      | some d => pure (sStr (Units.showUnits d))
      | none => refuse "units" "the units do not match (a sum of terms with different units, a function of a quantity with units, or a symbol with no declared units)"),
  ("solve", fun _ env a => do
    let l ← argValue "solve" env a 0
    let r ← argValue "solve" env a 1
    let var := (← argStr env a 2).trimAscii.toString
    match solveIn var l r with
    | .ok roots => pure (roots.map (fun e => Item.atom (Atomic.ofStr (toContentMathML e))))
    | .error why => refuse "solve" why),
  ("approx", fun _ env a => do
    match approx (fun _ => none) (← argExpr "approx" env a 0) with
    | some v => pure [Item.atom (Atomic.ofDbl v)]
    | none => pure []),
  ("sample", fun _ env a => do
    let e ← argExpr "sample" env a 0
    let var := (← argStr env a 1).trimAscii.toString
    let lo ← argNumber "sample" env a 2
    let hi ← argNumber "sample" env a 3
    let n ← argInt "sample" env a 4
    if n < 1 || n.toNat > maxSamples then refuse "sample" s!"the count must be 1 to {maxSamples}"
    else pure ((samplePoints lo hi n.toNat).map (fun x => Item.atom (Atomic.ofDbl (valueAt e var x)))))
]

/-- The implementation of a TOAN function. -/
def toanLookup (q : QN) : Option LibFn :=
  if q.uri == nsTOAN then table.lookup q.loc else none

end L4Factoidal.XPath4.Toan
