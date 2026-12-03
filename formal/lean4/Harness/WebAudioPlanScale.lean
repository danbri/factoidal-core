import L4Factoidal.WebAudio.Render

/-!
Harness/WebAudioPlanScale: the time of `Render.Plan.of` and of its parts on graphs of n, 2n, 4n and
8n chains (issue https://github.com/danbri/factoidal-core/issues/1384, audio plan cost; the n, 2n,
4n check of `skills/danbri-function-precrime-checkers`). Run: `lake exe webaudio-plan-scale`, or
`tests/stack/webaudio_plan_scaling.sh`.

Graphs: node 0 is the destination; chain `i` is an oscillator into a gain into the destination.
`fb` adds a `DelayNode` and a gain in a loop fed by the first gain (the path of `Graph.orderCyc`).

For each row and size the time is the minimum of `runs` runs. The check: for each doubling,
`time(2x) <= 2.5 * max(time(x), floor)`, with the floor of the row (`rows`). Model: one pass over the nodes and the
connections (with hash sets) gives about 2.0 to 2.2 per doubling; a quadratic cost gives 4.

Rows:
* `cycle-pass` (real check): `Graph.cycleTest` of the step connections of the `fb` graph, and its
  test of every step. Before e1f2e1fcb the pass was made again for each step (cubic).
* `in-edges` (real check): `Render.inEdgesOf`, one pass over the connections. Before, one filter of
  all connections for each node (quadratic).
* `plan-chains`, `plan-feedback` (expected failure, issue 1384): the whole `Plan.of`. Kahn's loop of
  `Graph.kahn` and `kahnSet` (a scan of `rem` from its start, `predsOf` a filter of all connections,
  `rem.filter` and `acc ++ [v]` in each round) is quadratic in the number of steps. Measured
  2026-12-03, native -O3: 0.93, 4.1, 16.7 and 48 ms for 201, 401, 801 and 1,601 nodes.

Exit code 1 when a real row has a doubling above the bound, or when an expected-failure row has
none (then make it a real check).
-/
open L4Factoidal.WebAudio

/-- `n` chains (oscillator, gain) into the destination; with `fb`, a delay and a gain in a
feedback loop, fed by the gain of chain 0 and feeding the destination. -/
def chains (n : Nat) (fb : Bool) : Graph.Graph := Id.run do
  let mut ks : Array Graph.Kind := #[.destination]
  let mut es : Array Graph.Edge := #[]
  for i in [0:n] do
    let o := 1 + 2 * i
    ks := (ks.push .oscillator).push .gain
    es := (es.push ⟨o, 0, o + 1, 0⟩).push ⟨o + 1, 0, 0, 0⟩
  if fb then
    let d := ks.size
    ks := (ks.push .delay).push .gain
    es := ((((es.push ⟨2, 0, d, 0⟩).push ⟨d, 0, d + 1, 0⟩).push ⟨d + 1, 0, d, 0⟩).push ⟨d + 1, 0, 0, 0⟩)
  return ⟨ks, es.toList, []⟩

/-- The graph, made in `IO` so that the compiler does not move it out of the timed loop. -/
@[noinline] def mkIO (n : Nat) (fb : Bool) : IO Graph.Graph := pure (chains n fb)

/-- The step connections of the graph, made in `IO` (outside the timed part). -/
@[noinline] def stepsIO (g : Graph.Graph) : IO (List (Graph.Step × Graph.Step)) :=
  pure (Graph.stepEdges g)

/-- What a row times: a function of the graph and its step connections to a number that is
printed only if it is 0 (so that it is computed before the second clock read). -/
def work (row : String) (g : Graph.Graph) (se : List (Graph.Step × Graph.Step)) : Nat :=
  match row with
  | "cycle-pass" =>
    let t := Graph.cycleTest se
    ((Graph.nodeSteps g).filter t.test).length + 1
  | "in-edges" => (Render.inEdgesOf g.kinds.size g.edges).size
  | _ =>
    let p := Render.Plan.of g
    p.steps.length + p.muted.length + p.cycleDelay.size + p.inEdges.size

/-- Milliseconds of one run of the row, the minimum of `runs` runs. -/
def timeRow (row : String) (n : Nat) (fb : Bool) (runs : Nat) : IO Float := do
  let mut best : Nat := 0
  for r in [0:runs] do
    let g ← mkIO n fb
    let se ← stepsIO g
    if se.length == 0 then IO.println "no steps"
    let t0 ← IO.monoNanosNow
    let k := work row g se
    if k == 0 then IO.println "empty"
    let t1 ← IO.monoNanosNow
    if r == 0 || t1 - t0 < best then best := t1 - t0
  return best.toFloat / 1.0e6

def bound : Float := 2.5

/-- (row, graph with feedback, expected failure of issue 1384, floor in ms). The floor of each row
is about a quarter of its time at n (measured 2026-12-03), so that timer noise on a small time is
not read as growth. -/
def rows : List (String × Bool × Bool × Float) :=
  [("cycle-pass", true, false, 0.05), ("in-edges", false, false, 0.005),
   ("plan-chains", false, true, 0.5), ("plan-feedback", true, true, 0.5)]

/-- `webaudio-plan-scale [n] [runs]`: sizes n, 2n, 4n, 8n (default 100), `runs` runs each
(default 5). -/
def main (args : List String) : IO UInt32 := do
  let n := (args.getD 0 "100").toNat?.getD 100
  let runs := (args.getD 1 "5").toNat?.getD 5
  let mut bad := 0
  for (name, fb, xfail, floorMs) in rows do
    let mut prev : Option Float := none
    let mut over := 0
    for k in [0:4] do
      let size := n * 2 ^ k
      let t ← timeRow name size fb runs
      match prev with
      | none => IO.println s!"{name} n={size}: {t} ms"
      | some p =>
        let ratio := t / (if p < floorMs then floorMs else p)
        if ratio > bound then over := over + 1
        IO.println s!"{name} n={size}: {t} ms, ratio {ratio}{if ratio > bound then " above the bound" else ""}"
      prev := some t
    if xfail then
      if over == 0 then
        IO.println s!"FAIL {name}: unexpected pass of the expected failure of issue 1384; make the row a real check"
        bad := bad + 1
      else
        IO.println s!"XFAIL {name} (https://github.com/danbri/factoidal-core/issues/1384: Kahn's loop is quadratic)"
    else if over == 0 then
      IO.println s!"PASS {name}"
    else
      IO.println s!"FAIL {name}: {over} doublings above {bound}"
      bad := bad + 1
  IO.println s!"webaudio-plan-scale: {bad} rows failed"
  return (if bad == 0 then 0 else 1)
