/-
Native regression checks for the shared mathematics recursion repairs (#1085).
Run `lake exe l4math-recursion [count [depth [case-prefix]]]` from formal/lean4.
Defaults: count=200000, depth=20000. A single count uses min(count, 20000)
for depth. A prefix selects cases before they execute, for separate timing/RSS.
For the small-stack run set LEAN_STACK_SIZE_KB=512 and unset
LEAN_MAIN_USE_THREAD, after passing tests/stack/run.sh --control-only.
These are executable checks, not mathematical soundness or resource proofs.
-/
import L4Factoidal.Math.Diff
import L4Factoidal.Math.Expand
import L4Factoidal.MathML.FromXml

open L4Factoidal.MathML L4Factoidal.Math

namespace MathRecursionChecks

private def inputRow (index : Nat) : List Expr :=
  match index % 4 with
  | 0 => []
  | 1 => [.sym "x", .int 7, .sym "y"]
  | 2 => [.app "unrecognised" [.sym "x"]]
  | _ => [.mat [[.sym "x"], []]]

private def rowMatches (index : Nat) (row : List Expr) : Bool :=
  match index % 4, row with
  | 0, [] => true
  | 1, [.int 1, .int 0, .int 0] => true
  | 2, [.app "diff_unsupported" [.app "unrecognised" [.sym "x"]]] => true
  | 3, [.mat [[.int 1], []]] => true
  | _, _ => false

private def diffWideRows (count : Nat) : Bool :=
  -- Exercise the real Expr.mat dispatcher, not the diffRows helper.
  let input := (List.range count).map inputRow
  match diff "x" (.mat input) with
  | .mat rows =>
      let result := rows.foldl (fun (state : Nat × Bool) row =>
        (state.1 + 1, state.2 && rowMatches state.1 row)) (0, true)
      result.1 == count && result.2
  | _ => false

private def generalPower : Bool :=
  -- d(x^x) = x^x * (1 * ln(x) + x * (1 / x)), before simplification.
  match diff "x" (.app "power" [.sym "x", .sym "x"]) with
  | .app "times" [.app "power" [.sym "x", .sym "x"],
      .app "plus" [.app "times" [.int 1, .app "ln" [.sym "x"]],
        .app "times" [.sym "x", .app "divide" [.int 1, .sym "x"]]]] => true
  | _ => false

private def literalPowers : Bool :=
  let integerOK := match diff "x" (.app "power" [.sym "x", .int 3]) with
    | .app "times" [.app "times" [.int 3, .app "power" [.sym "x", .int 2]], .int 1] => true
    | _ => false
  let rationalOK := match diff "x" (.app "power" [.sym "x", .rat 3 2]) with
    | .app "times" [.app "times" [.rat 3 2, .app "power" [.sym "x", .rat 1 2]], .int 1] => true
    | _ => false
  integerOK && rationalOK

-- Small, explicit expected values check the public `expand` dispatcher. Large
-- cases below call expandE/expandL so that this test isolates their traversal
-- from the separate final simplification performed by `expand`.
private def expansionCase (name : String) (input expected : Expr) :
    String × (Unit → Bool) :=
  ("expand/public/" ++ name, fun (_ : Unit) => exprKey (expand input) == exprKey expected)

private def publicExpandCases : List (String × (Unit → Bool)) :=
  let x : Expr := .sym "x"
  let doubled : Expr := .app "plus" [x, x]
  let twiceX : Expr := .app "times" [.int 2, x]
  let denominator : Expr := .app "power" [.app "plus" [.sym "a", .sym "b"], .int 2]
  [ expansionCase "divide-zero"
      (.app "divide" [x, .int 0]) (.app "divide" [x, .int 0])
  , expansionCase "divide-rational-zero"
      (.app "divide" [x, .rat 0 3]) (.app "divide" [x, .rat 0 3])
  , expansionCase "divide-composite-denominator-unexpanded"
      (.app "divide" [.app "minus" [x, .int 0], denominator])
      (.app "divide" [x, denominator])
  , expansionCase "divide-integer-reciprocal"
      (.app "divide" [x, .int 2]) (.app "times" [.rat 1 2, x])
  , expansionCase "divide-rational-reciprocal"
      (.app "divide" [x, .rat 2 3]) (.app "times" [.rat 3 2, x])
  , expansionCase "minus-arity-zero" (.app "minus" []) (.app "minus" [])
  , expansionCase "minus-arity-one"
      (.app "minus" [x]) (.app "times" [.int (-1), x])
  , expansionCase "minus-arity-two" (.app "minus" [x, x]) (.int 0)
  , expansionCase "minus-arity-three"
      (.app "minus" [x, .int 3, .int 1]) (.app "minus" [x, .int 3, .int 1])
  , expansionCase "power-negative"
      (.app "power" [doubled, .int (-1)]) (.app "power" [twiceX, .int (-1)])
  , expansionCase "power-zero" (.app "power" [doubled, .int 0]) (.int 1)
  , expansionCase "power-one" (.app "power" [doubled, .int 1]) twiceX
  , expansionCase "power-twelve"
      (.app "power" [doubled, .int 12])
      (.app "times" [.int 4096, .app "power" [x, .int 12]])
  , expansionCase "power-thirteen"
      (.app "power" [doubled, .int 13]) (.app "power" [twiceX, .int 13])
  , expansionCase "power-noninteger"
      (.app "power" [doubled, .rat 3 2]) (.app "power" [twiceX, .rat 3 2])
  , expansionCase "product-distributes"
      (.app "times" [.app "plus" [x, .int 1], .int 2])
      (.app "plus" [twiceX, .int 2])
  , expansionCase "matrix-empty" (.mat []) (.mat [])
  , expansionCase "matrix-ragged-empty-duplicate-nested"
      (.mat [[], [doubled], [.int 7, .sym "y"], [doubled], [],
        [.mat [[], [.app "minus" [.int 9, .int 2]]]]])
      (.mat [[], [twiceX], [.int 7, .sym "y"], [twiceX], [], [.mat [[], [.int 7]]]])
  ]

private def expansionCell (index : Nat) : Expr :=
  let n := Int.ofNat index
  match index % 4 with
  | 0 => .int n
  | 1 => .app "plus" [.int n, .int 1]
  | 2 => .app "opaque" [.int n]
  | _ => .vec [.int n, .int 7]

private def expansionCellMatches (index : Nat) (cell : Expr) : Bool :=
  match index % 4, cell with
  | 0, .int n => n == Int.ofNat index
  | 1, .int n => n == Int.ofNat index + 1
  | 2, .app "opaque" [.int n] => n == Int.ofNat index
  | 3, .vec [.int n, .int 7] => n == Int.ofNat index
  | _, _ => false

private def expansionCellsMatch (count : Nat) (cells : List Expr) : Bool :=
  let result := cells.foldl (fun (state : Nat × Bool) cell =>
    (state.1 + 1, state.2 && expansionCellMatches state.1 cell)) (0, true)
  result.1 == count && result.2

private def expandWideExpression (count : Nat) : Bool :=
  let input := (List.range count).map expansionCell
  match expandE (.app "opaque" input) with
  | .app "opaque" cells => expansionCellsMatch count cells
  | _ => false

private def expandWideList (count : Nat) : Bool :=
  expansionCellsMatch count (expandL ((List.range count).map expansionCell))

private def expansionRow (index : Nat) : List Expr :=
  let n := Int.ofNat index
  match index % 4 with
  | 0 => []
  | 1 => [.app "plus" [.int n, .int 1], .int n]
  | 2 => [.app "opaque" [.int n]]
  | _ => [.mat [[], [.app "plus" [.int n, .int 1]]]]

private def expansionRowMatches (index : Nat) (row : List Expr) : Bool :=
  match index % 4, row with
  | 0, [] => true
  | 1, [.int a, .int b] => a == Int.ofNat index + 1 && b == Int.ofNat index
  | 2, [.app "opaque" [.int n]] => n == Int.ofNat index
  | 3, [.mat [[], [.int n]]] => n == Int.ofNat index + 1
  | _, _ => false

private def expandWideRows (count : Nat) : Bool :=
  match expandE (.mat ((List.range count).map expansionRow)) with
  | .mat rows =>
      let result := rows.foldl (fun (state : Nat × Bool) row =>
        (state.1 + 1, state.2 && expansionRowMatches state.1 row)) (0, true)
      result.1 == count && result.2
  | _ => false

private def expansionLayer (index : Nat) (inside : Expr) : Expr :=
  match index % 3 with
  | 0 => .app "opaque" [.int (Int.ofNat index), inside]
  | 1 => .vec [.int (Int.ofNat index), inside]
  | _ => .mat [[.int (Int.ofNat index)], [inside], []]

-- Consume one outer layer per tail call. Do not compare or serialize the whole
-- deep Expr: either would introduce an unrelated recursion into the canary.
private def expansionDepthMatches : Nat → Expr → Bool
  | 0, .int 3 => true
  | remaining + 1, .app "opaque" [.int index, inside] =>
      if remaining % 3 == 0 && index == Int.ofNat remaining then
        expansionDepthMatches remaining inside
      else false
  | remaining + 1, .vec [.int index, inside] =>
      if remaining % 3 == 1 && index == Int.ofNat remaining then
        expansionDepthMatches remaining inside
      else false
  | remaining + 1, .mat [[.int index], [inside], []] =>
      if remaining % 3 == 2 && index == Int.ofNat remaining then
        expansionDepthMatches remaining inside
      else false
  | _, _ => false

private def expandDeepExpression (depth : Nat) : Bool :=
  let input := (List.range depth).foldl (fun inside index => expansionLayer index inside)
    (.app "plus" [.int 1, .int 2])
  expansionDepthMatches depth (expandE input)

private abbrev MathXmlNode := L4Factoidal.XML.Node

private def mathmlNode (tag : String) (children : List MathXmlNode) : MathXmlNode :=
  .element tag [] children

private def mathmlNumber (text : String) : MathXmlNode :=
  mathmlNode "cn" [.text text]

private def mathmlIdentifier (text : String) : MathXmlNode :=
  mathmlNode "ci" [.text text]

private def mathmlSymbol (dictionary : Option String) (text : String) : MathXmlNode :=
  .element "csymbol"
    (match dictionary with | none => [] | some cd => [{ name := "cd", value := cd }])
    [.text text]

private def mathmlRational (a b : String) : MathXmlNode :=
  .element "cn" [{ name := "type", value := "rational" }]
    [.text a, mathmlNode "sep" [], .text b]

-- Only small golden results use exprKey; the scalable results below have
-- direct tail validators. Expr has no global BEq instance.
private def mathmlExpected (fuel : Nat) (node : MathXmlNode) (expected : Option Expr) : Bool :=
  (exprOfFuel fuel node).map exprKey == expected.map exprKey

private def mathmlGoldenCases : List (String × (Unit → Bool)) :=
  let seven := mathmlNumber "7"
  let oneRow := mathmlNode "matrix" [mathmlNode "matrixrow" [seven]]
  let degree := mathmlNode "apply" [mathmlNode "root" [], mathmlNumber "27",
    mathmlNode "degree" [.text "ignored", mathmlNumber "3", mathmlNode "unknown" []]]
  let applyHead := fun head => mathmlNode "apply" [head, mathmlNumber "2"]
  [ ("mathml/golden/leaf-fuel-zero-one", fun (_ : Unit) =>
      mathmlExpected 0 seven none && mathmlExpected 1 seven (some (.int 7)))
  , ("mathml/golden/math-semantics-fuel-first-child", fun (_ : Unit) =>
      ["math", "semantics"].all (fun tag =>
        let node := mathmlNode tag [.comment "ignored", seven, mathmlNode "unknown" []]
        mathmlExpected 1 node none && mathmlExpected 2 node (some (.int 7))) &&
      mathmlExpected 3 (mathmlNode "math" [mathmlNode "semantics" [seven]]) (some (.int 7)))
  , ("mathml/golden/matrixrow-no-extra-fuel", fun (_ : Unit) =>
      mathmlExpected 1 (mathmlNode "matrix" []) (some (.mat [])) &&
      mathmlExpected 1 (mathmlNode "matrix" [mathmlNode "matrixrow" []]) (some (.mat [[]])) &&
      mathmlExpected 1 oneRow none && mathmlExpected 2 oneRow (some (.mat [[.int 7]])))
  , ("mathml/golden/degree-fuel-first-child-keeps-position", fun (_ : Unit) =>
      mathmlExpected 1 degree none &&
      mathmlExpected 2 degree (some (.app "root" [.int 27, .int 3])) &&
      mathmlExpected 2 (mathmlNode "apply" [mathmlNode "root" [], mathmlNode "degree" []]) none)
  , ("mathml/golden/matrix-ragged-empty-duplicate", fun (_ : Unit) =>
      mathmlExpected 2 (mathmlNode "matrix"
        [mathmlNode "matrixrow" [], mathmlNode "matrixrow" [seven],
         mathmlNode "matrixrow" [seven, mathmlNumber "8"],
         mathmlNode "matrixrow" [seven], mathmlNode "matrixrow" []])
        (some (.mat [[], [.int 7], [.int 7, .int 8], [.int 7], []])))
  , ("mathml/golden/bad-matrix-rows-refuse", fun (_ : Unit) =>
      mathmlExpected 2 (mathmlNode "matrix" [mathmlNode "vector" []]) none &&
      mathmlExpected 2 (mathmlNode "matrix" [mathmlNode "matrixrow" [mathmlNode "unknown" []]]) none &&
      mathmlExpected 2 (mathmlNode "matrixrow" [seven]) none)
  , ("mathml/golden/application-order-unknown-head", fun (_ : Unit) =>
      mathmlExpected 2 (mathmlNode "apply"
        [mathmlNode "unknown" [], mathmlNumber "2", .text "ignored",
         mathmlNumber "1", mathmlNumber "2"])
        (some (.app "unknown" [.int 2, .int 1, .int 2])))
  , ("mathml/golden/strict-symbols-and-truth-values", fun (_ : Unit) =>
      mathmlExpected 1 (mathmlSymbol (some "arith1") " plus ")
        (some (.app "csymbol" [.sym "plus"])) &&
      mathmlExpected 2 (mathmlNode "apply"
        [mathmlSymbol (some "integer1") "remainder", mathmlNumber "9", mathmlNumber "4"])
        (some (.app "rem" [.int 9, .int 4])) &&
      mathmlExpected 1 (mathmlSymbol (some "logic1") "true") (some (.bool true)) &&
      mathmlExpected 1 (mathmlSymbol (some "logic1") "false") (some (.bool false)) &&
      mathmlExpected 2 (applyHead (mathmlSymbol (some "logic1") "true")) none)
  , ("mathml/golden/identifier-context-and-reserved-keys", fun (_ : Unit) =>
      mathmlExpected 2 (applyHead (mathmlIdentifier " f ")) (some (.app "f" [.int 2])) &&
      mathmlExpected 2 (applyHead (mathmlSymbol none " f ")) (some (.app "f" [.int 2])) &&
      mathmlExpected 2 (applyHead (mathmlIdentifier "plus")) none &&
      mathmlExpected 2 (applyHead (mathmlSymbol none "plus")) none &&
      mathmlExpected 1 (mathmlIdentifier "plus") (some (.sym "plus")) &&
      mathmlExpected 1 (mathmlSymbol none "f") none)
  , ("mathml/golden/malformed-and-unknown-refuse", fun (_ : Unit) =>
      mathmlExpected 2 (mathmlNode "unknown" []) none &&
      mathmlExpected 2 (.text "7") none &&
      mathmlExpected 2 (mathmlNode "apply" []) none &&
      mathmlExpected 2 (mathmlNode "math" [.text "7"]) none &&
      mathmlExpected 2 (mathmlSymbol (some "missing") "plus") none &&
      mathmlExpected 2 (applyHead (mathmlSymbol (some "arith1") "missing")) none)
  , ("mathml/golden/numeral-shape-and-refusal", fun (_ : Unit) =>
      mathmlExpected 1 (mathmlNumber "1.50e2") (some (.int 150)) &&
      mathmlExpected 1 (mathmlRational "2" "4") (some (.rat 2 4)) &&
      mathmlExpected 1 (mathmlNumber "1e+") none &&
      mathmlExpected 1 (mathmlRational "1" "0") none)
  , ("mathml/golden/public-namespace-and-malformed-xml", fun (_ : Unit) =>
      ((parseMathML "<math xmlns=\"http://www.w3.org/1998/Math/MathML\"><cn>7</cn></math>").map exprKey
        == some (exprKey (.int 7))) &&
      (parseMathML "<math xmlns=\"urn:foreign\"><cn>7</cn></math>").isNone &&
      (parseMathML "<math><cn>7</math>").isNone)
  ]

private def mathmlOrderedNumbers (count : Nat) (values : List Expr) : Bool :=
  let result := values.foldl (fun (state : Nat × Bool) value =>
    let good := match value with | .int n => n == Int.ofNat state.1 | _ => false
    (state.1 + 1, state.2 && good)) (0, true)
  result.1 == count && result.2

private def mathmlWideArguments (count : Nat) : Bool :=
  let input := mathmlNode "apply" (mathmlIdentifier "f" ::
    (List.range count).map (fun i => mathmlNumber (toString i)))
  match exprOfFuel 2 input with
  | some (.app "f" values) => mathmlOrderedNumbers count values
  | _ => false

private def mathmlWideRow (index : Nat) : MathXmlNode :=
  let cells := match index % 3 with
    | 0 => []
    | 1 => [mathmlNumber (toString index)]
    | _ => [mathmlNumber (toString index), mathmlNumber (toString (index + 1))]
  mathmlNode "matrixrow" cells

private def mathmlWideRows (count : Nat) : Bool :=
  let input := mathmlNode "matrix" ((List.range count).map mathmlWideRow)
  match exprOfFuel 2 input with
  | some (.mat rows) =>
      let result := rows.foldl (fun (state : Nat × Bool) row =>
        let good := match state.1 % 3, row with
          | 0, [] => true
          | 1, [.int n] => n == Int.ofNat state.1
          | 2, [.int n, .int m] => n == Int.ofNat state.1 && m == Int.ofNat state.1 + 1
          | _, _ => false
        (state.1 + 1, state.2 && good)) (0, true)
      result.1 == count && result.2
  | _ => false

private def mathmlWrapperChain (layers : Nat) : MathXmlNode :=
  (List.range layers).foldl (fun inside index =>
    mathmlNode (if index % 2 == 0 then "math" else "semantics") [inside])
    (mathmlNumber "7")

private def mathmlAssemblyChain (layers : Nat) : MathXmlNode :=
  (List.range layers).foldl (fun inside index =>
    let marker := mathmlNumber (toString index)
    match index % 3 with
    | 0 => mathmlNode "apply" [mathmlIdentifier "f", marker, inside]
    | 1 => mathmlNode "vector" [marker, inside]
    | _ => mathmlNode "matrix" [mathmlNode "matrixrow" [marker],
        mathmlNode "matrixrow" [inside], mathmlNode "matrixrow" []])
    (mathmlNumber "7")

-- Tail validation, with no whole-tree equality, key generation or printing.
private def mathmlAssemblyMatches : Nat → Expr → Bool
  | 0, .int 7 => true
  | remaining + 1, .app "f" [.int index, inside] =>
      if remaining % 3 == 0 && index == Int.ofNat remaining then
        mathmlAssemblyMatches remaining inside
      else false
  | remaining + 1, .vec [.int index, inside] =>
      if remaining % 3 == 1 && index == Int.ofNat remaining then
        mathmlAssemblyMatches remaining inside
      else false
  | remaining + 1, .mat [[.int index], [inside], []] =>
      if remaining % 3 == 2 && index == Int.ofNat remaining then
        mathmlAssemblyMatches remaining inside
      else false
  | _, _ => false

private def mathmlDeepReader (requested : Nat) : Bool :=
  -- The existing public limit is a contract under test, not a test-size knob.
  if L4Factoidal.MathML.maxDepth != 10000 then false else
  let layers := min requested 9999
  let wrappersOK := match exprOf (mathmlWrapperChain layers) with
    | some (.int 7) => true
    | _ => false
  let assemblyOK := match exprOf (mathmlAssemblyChain layers) with
    | some value => mathmlAssemblyMatches layers value
    | _ => false
  let exhausted := (exprOfFuel layers (mathmlWrapperChain layers)).isNone &&
    (exprOfFuel layers (mathmlAssemblyChain layers)).isNone
  let publicBoundary := if requested < 10000 then true else
    (exprOf (mathmlWrapperChain 10000)).isNone &&
    (exprOf (mathmlAssemblyChain 10000)).isNone
  wrappersOK && assemblyOK && exhausted && publicBoundary

private def mathmlCases (count depth : Nat) : List (String × (Unit → Bool)) :=
  mathmlGoldenCases ++
  [ (s!"mathml/args-wide/{count}", fun (_ : Unit) => mathmlWideArguments count)
  , (s!"mathml/rows-wide/{count}", fun (_ : Unit) => mathmlWideRows count)
  , (s!"mathml/deep/{min depth 9999}/boundary-{decide (depth >= 10000)}", fun (_ : Unit) => mathmlDeepReader depth)
  ]

end MathRecursionChecks

def main (args : List String) : IO UInt32 := do
  let parsed : Option (Nat × Nat × String) := match args with
    | [] => some (200000, 20000, "")
    | [n] => n.toNat?.map (fun count => (count, min count 20000, ""))
    | [n, d] => n.toNat?.bind (fun count => d.toNat?.map (fun depth => (count, depth, "")))
    | [n, d, casePrefix] =>
        n.toNat?.bind (fun count => d.toNat?.map (fun depth => (count, depth, casePrefix)))
    | _ => none
  let some (count, depth, casePrefix) := parsed
    | IO.eprintln "usage: l4math-recursion [count [depth [case-prefix]]] (natural numbers)"
      return 2
  let cases : List (String × (Unit → Bool)) :=
    [ ("diff/general-power", fun (_ : Unit) => MathRecursionChecks.generalPower)
    , ("diff/integer-and-rational-powers", fun (_ : Unit) => MathRecursionChecks.literalPowers)
    , (s!"diff/ordered-empty-unsupported-nested-rows/{count}",
        fun (_ : Unit) => MathRecursionChecks.diffWideRows count)
    ] ++ MathRecursionChecks.publicExpandCases ++
    [ (s!"expand/expr-wide/{count}", fun (_ : Unit) => MathRecursionChecks.expandWideExpression count)
    , (s!"expand/list-wide/{count}", fun (_ : Unit) => MathRecursionChecks.expandWideList count)
    , (s!"expand/rows-wide/{count}", fun (_ : Unit) => MathRecursionChecks.expandWideRows count)
    , (s!"expand/deep/{depth}", fun (_ : Unit) => MathRecursionChecks.expandDeepExpression depth)
    ] ++ MathRecursionChecks.mathmlCases count depth
  let selected := cases.filter (fun entry => entry.1.startsWith casePrefix)
  if selected.isEmpty then
    IO.eprintln s!"no case matches prefix: {casePrefix}"
    return 2
  let mut failed := 0
  for (name, run) in selected do
    let passed := run ()
    IO.println s!"{if passed then "PASS" else "FAIL"} {name}"
    if !passed then failed := failed + 1
  IO.println s!"math recursion: {selected.length - failed} pass, {failed} fail (out of {selected.length})"
  return if failed == 0 then 0 else 1
