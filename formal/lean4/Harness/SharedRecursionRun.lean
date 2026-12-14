import L4Factoidal.Util.ArrayQSort
import L4Factoidal.Intl.Tag
import L4Factoidal.PageCanvas.TextClusters
import L4Factoidal.Rendering.Animation.Value

/-!
Actual-entry regression checks for the locale, text-selection and animation
recursion findings in the full Linux build of #1694. Run after the unchanged
tests/stack/run.sh negative control, with LEAN_STACK_SIZE_KB=512.

The sorting implementation deliberately retains quicksort's partition order,
including unstable ties and unordered Float comparisons. These checks therefore
include concrete tied-record order, signed zero and NaN payloads, range clamping,
and the callers' observable output. They do not claim a better worst-case time
bound. Animation checks exercise original public names, fuel boundaries, token
suffixes, refusals, arithmetic, and deep inputs without formatting deep results.
-/

namespace SharedRecursionChecks

open L4Factoidal
open Rendering.Animation (Tok)
open Rendering.Animation.Value
open Rendering.Animation.Fix (one half)
open PageCanvas.TextClusters (Cluster selectionSpans)
open Intl.Tag (sortStrs canonical localeInfo)
open Util.ArrayQSort (qsort)

private def fields (v : SizeSum) : Int × Int × Int × Int × Bool :=
  (v.s, v.p, v.x, v.n, v.num)

private def parsedIs (v : Option (SizeSum × List Tok)) (s p x n : Int)
    (num : Bool) (rest : List Tok := []) : Bool :=
  match v with
  | some (v, r) => fields v == (s, p, x, n, num) && r == rest
  | none => false

private def calcIs (v : Option (String × SizeSum × List Tok)) (basis : String)
    (s p x : Int) (rest : List Tok := []) : Bool :=
  match v with
  | some (b, v, r) => b == basis && fields v == (s, p, x, 0, false) && r == rest
  | none => false

private def sortGolden : Bool :=
  let ties : Array (Nat × String) := #[(1, "a"), (1, "b"), (1, "c"), (1, "d")]
  qsort (#[] : Array Nat) (· < ·) 100 0 == #[] &&
  qsort #[9, 5, 3, 4, 1, 8] (· < ·) 1 3 == #[9, 3, 4, 5, 1, 8] &&
  qsort #[9, 5, 3, 4, 1, 8] (· < ·) 100 0 == #[9, 5, 3, 4, 1, 8] &&
  qsort #[9, 5, 3, 4, 1, 8] (· < ·) 1 100 == #[9, 1, 3, 4, 5, 8] &&
  (qsort ties (fun a b => a.1 < b.1)).map (·.2) == #["d", "a", "b", "c"]

private def sortUnordered : Bool :=
  let nanA := Float.ofBits 0x7ff8000000000001
  let nanB := Float.ofBits 0x7ff8000000000002
  let input : Array (Float × Nat) := #[(nanA, 1), (0, 2), (nanB, 3)]
  let got := qsort input (fun a b => a.1 < b.1)
  let zeros : Array (Float × Nat) := #[(Float.ofBits 0x8000000000000000, 1), (0, 2)]
  let zs := qsort zeros (fun a b => a.1 < b.1)
  got.map (·.2) == #[3, 1, 2] &&
  got.map (fun p => p.1.toBits) == #[nanB.toBits, nanA.toBits, (0 : Float).toBits] &&
  zs.map (·.2) == #[2, 1] &&
  zs.map (fun p => p.1.toBits) == #[(0 : Float).toBits, 0x8000000000000000]

/-- A median-of-three adversarial permutation; width is a positive multiple of four.
The test records its input size, without claiming the exact worst-case threshold. -/
private def killer (requested : Nat) : Array Nat := Id.run do
  let n := max 4 (4 * (requested / 4))
  let half := n / 2
  let mut out : Array Nat := Array.emptyWithCapacity n
  for i in [0:half / 2] do
    out := out.push (2 * i + 1)
    out := out.push (2 * i + 1 + half)
  for i in [0:half] do
    out := out.push (2 * i + 2)
  return out

private def sortWide (count : Nat) : Bool := Id.run do
  let input := killer count
  let got := qsort input (· < ·)
  if got.size != input.size then return false
  for i in [0:got.size] do
    if got[i]! != i + 1 then return false
  return true

private def localeGolden : Bool :=
  sortStrs ["z", "ä", "a", "a", "Z", "", "😀"] == ["", "Z", "a", "a", "z", "ä", "😀"] &&
  canonical "EN-us-u-nu-LATN-ca-GREGORY" == some "en-US-u-ca-gregory-nu-latn" &&
  canonical "en-u-ca-gregory-ca-buddhist" == some "en-u-ca-gregory" &&
  canonical "en-b-ccc-a-aaa-x-z" == some "en-a-aaa-b-ccc-x-z" &&
  canonical "en-a-bbb-a-ccc" == none &&
  localeInfo "en-US" "week" == some ["7", "1", "6", "7"]

private def localeWide (count : Nat) : Bool := Id.run do
  -- Fixed-width decimal keys retain the numeric order of the adversarial input.
  let input := killer count
  let width := (toString input.size).length
  let key := fun n =>
    let s := toString n
    String.ofList (List.replicate (width - s.length) '0') ++ s
  let got := sortStrs (input.toList.map key)
  let mut expected := 1
  for s in got do
    if s != key expected then return false
    expected := expected + 1
  return expected == input.size + 1

private def cluster (start : Nat) (x0 x1 : Float) : Cluster :=
  {start, stop := start + 1, x0, x1}

private def selectionGolden : Bool :=
  let tied := #[cluster 0 0 1, cluster 1 0 2, cluster 2 0 3, cluster 3 0 4]
  let separated := #[cluster 0 20 30, cluster 1 0 10, cluster 2 10 20, cluster 3 50 60]
  selectionSpans tied 0 4 == #[(0, 4), (0, 1), (0, 2), (0, 3)] &&
  selectionSpans separated 0 4 == #[(0, 30), (50, 10)] &&
  selectionSpans separated 2 1 == #[(0, 0)] &&
  selectionSpans #[] 0 1 == #[] &&
  selectionSpans #[] 1 0 == #[(0, 0)]

private def selectionWide (count : Nat) : Bool :=
  let input := killer count
  let cs := input.map fun n => cluster (n - 1) (n - 1).toFloat n.toFloat
  selectionSpans cs 0 input.size == #[(0, input.size.toFloat)]

private def animationFuel : Bool :=
  let ts := [Tok.dim one "px"]
  (sizeOperand 0 ts).isNone &&
  (sizeProduct 0 {} ts).isNone &&
  (sizeSumRest 0 {} ts).isNone &&
  (sizeSumOf 0 ts).isNone &&
  (calcSizeOf 0 ts).isNone &&
  (sizeSumOf 1 ts).isNone &&
  parsedIs (sizeSumOf 2 ts) 0 0 one 0 false

private def animationArithmetic : Bool :=
  parsedIs (sizeSumOf 64 [.dim (2 * one) "px", .ident "+", .num (3 * one),
    .ident "*", .dim (4 * one) "px", .comma]) 0 0 (14 * one) 0 false [.comma] &&
  parsedIs (sizeProduct 8 {x := one} [.slash, .num (3 * one)])
    0 0 333333333 0 false &&
  parsedIs (sizeSumRest 8 {x := 5 * one} [.ident "-", .dim (2 * one) "px"])
    0 0 (3 * one) 0 false &&
  parsedIs (sizeOperand 8 [.ident "-", .ident "-", .lp (2 * one) (3 * one)])
    0 (3 * one) (2 * one) 0 false

private def animationRefusals : Bool :=
  (sizeProduct 8 {x := one} [.slash, .num 0]).isNone &&
  (sizeProduct 8 {x := one} [.slash, .dim one "px"]).isNone &&
  (sizeProduct 8 {x := one} [.ident "*", .dim one "px"]).isNone &&
  (sizeSumOf 8 [.num one, .ident "+", .dim one "px"]).isNone &&
  (sizeOperand 8 [.op "bad", .dim one "px", .close]).isNone &&
  (sizeOperand 8 [.op "calc", .dim one "px"]).isNone &&
  (calcSizeOf 8 [.num one]).isNone &&
  (calcSizeOf 8 [.ident "not-a-size-keyword"]).isNone

private def animationCalc : Bool :=
  calcIs (calcSizeOf 64 (parse "calc-size(20%, size)")) "100%" (one / 5) 0 0 &&
  calcIs (calcSizeOf 64 (parse "calc-size(calc-size(auto, 0.5 * size), 3 * size)"))
    "auto" (3 * half) 0 0 &&
  calcIs (calcSizeOf 64 [.dim (20 * one) "px", .comma]) "any" 0 0 (20 * one) [.comma] &&
  (lerpCalcSize half (parse "calc-size(auto, size)")
    (parse "calc-size(auto, 2 * size)")).map toText ==
      some "calc-size(auto, 1.5 * size + 0% + 0px)" &&
  (lerpCalcSize half (parse "calc-size(auto, size)")
    (parse "calc-size(min-content, size)")).isNone

private def animationUnary (depth : Nat) : Bool :=
  let ts := List.replicate depth (.ident "-") ++ [.dim (7 * one) "px", .comma]
  parsedIs (sizeOperand (depth + 1) ts) 0 0
    (if depth % 2 == 0 then 7 * one else -7 * one) 0 false [.comma] &&
  (sizeOperand depth ts).isNone

private def animationParens (depth : Nat) : Bool :=
  let ts := List.replicate depth (.op "") ++ [.dim (7 * one) "px"] ++
    List.replicate depth .close ++ [.comma]
  parsedIs (sizeOperand (2 * depth + 1) ts) 0 0 (7 * one) 0 false [.comma] &&
  (sizeOperand (2 * depth) ts).isNone

private def productTokens (count : Nat) : List Tok := Id.run do
  let mut out : Array Tok := Array.emptyWithCapacity (2 * count)
  for _ in [0:count] do
    out := out.push (.ident "*")
    out := out.push (.num one)
  return out.toList

private def animationProducts (count : Nat) : Bool :=
  let ts := productTokens count
  parsedIs (sizeProduct (count + 1) {x := one} ts) 0 0 one 0 false &&
  (sizeProduct count {x := one} ts).isNone

private def sumTokens (count : Nat) : List Tok := Id.run do
  let mut out : Array Tok := Array.emptyWithCapacity (2 * count)
  for _ in [0:count] do
    out := out.push (.ident "+")
    out := out.push (.dim one "px")
  return out.toList

private def animationSums (count : Nat) : Bool :=
  let ts := sumTokens count
  parsedIs (sizeSumRest (count + 1) {x := one} ts)
    0 0 ((Int.ofNat count + 1) * one) 0 false &&
  (sizeSumRest count {x := one} ts).isNone &&
  parsedIs (sizeSumOf (count + 2) (.dim one "px" :: ts))
    0 0 ((Int.ofNat count + 1) * one) 0 false &&
  (sizeSumOf (count + 1) (.dim one "px" :: ts)).isNone

private def calcTokens (depth : Nat) : List Tok := Id.run do
  let mut out : Array Tok := Array.emptyWithCapacity (4 * depth + 5)
  for _ in [0:depth] do out := out.push (.op "calc-size")
  for t in [Tok.op "calc-size", .ident "auto", .comma, .ident "size", .close] do
    out := out.push t
  for _ in [0:depth] do
    out := out.push .comma
    out := out.push (.ident "size")
    out := out.push .close
  return out.toList

private def animationNested (depth : Nat) : Bool :=
  let ts := calcTokens depth
  calcIs (calcSizeOf (depth + 3) ts) "auto" one 0 0 &&
  (calcSizeOf (depth + 2) ts).isNone

def cases (count depth : Nat) : List (String × (Unit → Bool)) :=
  [ ("sort/ranges-and-unstable-ties", fun (_ : Unit) => sortGolden)
  , ("sort/nan-payloads-and-signed-zero", fun (_ : Unit) => sortUnordered)
  , (s!"sort/adversarial/{max 4 (4 * (count / 4))}", fun (_ : Unit) => sortWide count)
  , ("locale/order-alias-duplicate-key-refusal-week", fun (_ : Unit) => localeGolden)
  , (s!"locale/adversarial/{max 4 (4 * (count / 4))}", fun (_ : Unit) => localeWide count)
  , ("selection/ties-adjacency-empty-reversed", fun (_ : Unit) => selectionGolden)
  , (s!"selection/adversarial/{max 4 (4 * (count / 4))}", fun (_ : Unit) => selectionWide count)
  , ("animation/fuel-zero-and-minimal-sum", fun (_ : Unit) => animationFuel)
  , ("animation/precedence-rounding-negation-suffix", fun (_ : Unit) => animationArithmetic)
  , ("animation/arithmetic-syntax-and-keyword-refusals", fun (_ : Unit) => animationRefusals)
  , ("animation/bases-nesting-public-interpolation", fun (_ : Unit) => animationCalc)
  , (s!"animation/unary/{depth}", fun (_ : Unit) => animationUnary depth)
  , (s!"animation/parentheses/{depth}", fun (_ : Unit) => animationParens depth)
  , (s!"animation/products/{depth}", fun (_ : Unit) => animationProducts depth)
  , (s!"animation/sums/{depth}", fun (_ : Unit) => animationSums depth)
  , (s!"animation/nested-bases/{depth}", fun (_ : Unit) => animationNested depth)
  ]

end SharedRecursionChecks

def main (args : List String) : IO UInt32 := do
  let parsed : Option (Nat × Nat × String) := match args with
    | [] => some (8192, 10000, "")
    | [n] => n.toNat?.map (fun count => (count, 10000, ""))
    | [n, d] => n.toNat?.bind (fun count => d.toNat?.map (fun depth => (count, depth, "")))
    | [n, d, casePrefix] => n.toNat?.bind (fun count =>
        d.toNat?.map (fun depth => (count, depth, casePrefix)))
    | _ => none
  let some (count, depth, casePrefix) := parsed
    | IO.eprintln "usage: l4shared-recursion [count [depth [case-prefix]]]"
      return 2
  let selected := (SharedRecursionChecks.cases count depth).filter
    (fun entry => entry.1.startsWith casePrefix)
  if selected.isEmpty then
    IO.eprintln s!"no case matches prefix: {casePrefix}"
    return 2
  let mut failed := 0
  for (name, run) in selected do
    let passed := run ()
    IO.println s!"{if passed then "PASS" else "FAIL"} {name}"
    if !passed then failed := failed + 1
  IO.println s!"shared recursion: {selected.length - failed} pass, {failed} fail (out of {selected.length})"
  return if failed == 0 then 0 else 1
