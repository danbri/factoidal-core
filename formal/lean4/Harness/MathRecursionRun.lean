/-
Native regression checks for the shared mathematics recursion repairs (#1085).
Run `lake exe l4math-recursion [matrix-row-count]` from formal/lean4.
For the small-stack run set LEAN_STACK_SIZE_KB=512 and unset
LEAN_MAIN_USE_THREAD, after passing tests/stack/run.sh --control-only.
These are executable checks, not mathematical soundness or resource proofs.
-/
import L4Factoidal.Math.Diff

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

end MathRecursionChecks

def main (args : List String) : IO UInt32 := do
  let count ← match args with
    | [] => pure 200000
    | [n] => match n.toNat? with
      | some count => pure count
      | none => IO.eprintln "matrix-row-count must be a natural number"; return 2
    | _ => IO.eprintln "usage: l4math-recursion [matrix-row-count]"; return 2
  let cases :=
    [ ("diff/general-power", MathRecursionChecks.generalPower)
    , ("diff/integer-and-rational-powers", MathRecursionChecks.literalPowers)
    , (s!"diff/ordered-empty-unsupported-nested-rows/{count}",
        MathRecursionChecks.diffWideRows count)
    ]
  let mut failed := 0
  for (name, passed) in cases do
    IO.println s!"{if passed then "PASS" else "FAIL"} {name}"
    if !passed then failed := failed + 1
  IO.println s!"math recursion: {cases.length - failed} pass, {failed} fail (out of {cases.length})"
  return if failed == 0 then 0 else 1
