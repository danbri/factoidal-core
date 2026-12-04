import L4Factoidal.FrameCost.ScrollPlan

/-! Line server for `FrameCost.ScrollPlan.plan`, used by `tools/ios/replay-frame-loop.py
--keep-bands` until the engine library exports the plan (`web_scroll_plan`, record section 12 of
`docs/designissues/2026-12-03-gpu-compositor-layers.md`). It is the same Lean function; the server
only reads and writes numbers. Run (from formal/lean4, after `lean -o` of the module):

    lean --run ../../tools/ios/scroll-plan-server.lean

Each input line: `scroll delta velocity view limit pending bandFrames maxRows rowBytes budget
current n` then `top height` for each of the n held bands (`pending` -1: none; `current` 1 or 0).
Each output line is JSON:
`{"display":["band",k,offset]|["wait",k,offset,behind]|["render"],"hold":[..],
"ask":[scroll,urgent]|null,"velocity":v}`. -/
open L4Factoidal.FrameCost L4Factoidal.FrameCost.ScrollPlan

def toInt (s : String) : Int := (s.toInt?).getD 0

def answer (words : Array Int) : String := Id.run do
  let n := (words[11]!).toNat
  let held := (List.range n).map fun k => (⟨(words[12+2*k]!).toNat, (words[13+2*k]!).toNat⟩ : Band)
  let input : Input := {
    scroll := (words[0]!).toNat, delta := words[1]!, velocity := words[2]!, view := (words[3]!).toNat,
    limit := (words[4]!).toNat, held,
    pending := if words[5]! < 0 then none else some (words[5]!).toNat,
    bandFrames := max 1 (words[6]!).toNat,
    limits := ⟨(words[7]!).toNat, (words[8]!).toNat, (words[9]!).toNat⟩,
    current := words[10]! ≠ 0 }
  let p := plan input
  let display := match p.display with
    | .band k o => s!"[\"band\",{k},{o}]"
    | .wait k o b => s!"[\"wait\",{k},{o},{b}]"
    | .render => "[\"render\"]"
  let ask := match p.ask with
    | some a => s!"[{a.scroll},{if a.urgent then "true" else "false"}]"
    | none => "null"
  let hold := ",".intercalate (p.hold.map toString)
  return s!"\{\"display\":{display},\"hold\":[{hold}],\"ask\":{ask},\"velocity\":{p.velocity}}"

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  -- Ends at the end of the input, an outside event (the replay host closes the pipe).
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let words := ((line.trimAscii.toString.splitOn " ").filter (· ≠ "")).toArray.map toInt
    stdout.putStrLn (if words.size < 12 then "{\"error\":\"short line\"}" else answer words)
    stdout.flush
