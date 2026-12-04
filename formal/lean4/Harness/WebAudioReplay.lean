import L4Factoidal.WebAudio.RenderSide

/-!
Harness/WebAudioReplay: the rendering side of one real-time context, replayed offline from a
message record (issue https://github.com/danbri/factoidal-core/issues/1384: the cost of one sound
quantum grows with page time).

The record comes from a run of the engine with `FOAFNAUT_AUDIO_DUMP=PATH` (`WebAudioRun`, section
"Message record"): the opening (op 190) and each batch of messages with the context frame at which
the run applied it. The replay applies each batch at the same frame (`RenderSide.applyBatch`) and
renders the quanta between them (`RenderSide.quantum`), so the samples and the counts by context
time are those of the run, with no sink, no page and no other thread, at any machine load.

`lake exe webaudio-replay MODE DUMP SECONDS [args]`

- `counts DUMP SECONDS`: for each second of context time, the counts of `Render.Counts` (kernels
  computed, nodes left out, buffer sources by state, biquad tails, parameter events) and the median
  wall time of its quanta (with the load average at the end).
- `compare DUMP SECONDS`: the samples with `skipIdle` on and off (`Render.Plan.skipIdle`): the
  largest absolute difference, the frames that differ, and the samples of the run that are not 0.
- `instr DUMP AT QUANTA`: render to `AT` seconds, then `QUANTA` quanta in `measuredQuanta` (a
  function of its own, for `valgrind --tool=callgrind --toggle-collect=...measuredQuanta...`), with
  the wall time and the thread CPU time per quantum. `instr-task`: the same on a dedicated task that
  reads the records from an `IO.Ref` written by the main thread, as `WebAudioRun.serve` reads its
  inbox (so the values are marked as shared between threads, as in the engine).
-/
open L4Factoidal.WebAudio

abbrev Msgs := Array (Nat × Array ByteArray)

/-- A little-endian number of `k` bytes at `i`. -/
def leAt (b : ByteArray) (i k : Nat) : Nat :=
  (List.range k).foldr (fun j acc => acc * 256 + (b.get! (i + j)).toNat) 0

/-- The records of a dump: (frame, messages). Stops at the first record that is cut short. -/
def parseDump (b : ByteArray) : Array (Nat × Msgs) := Id.run do
  let mut out : Array (Nat × Msgs) := #[]
  let mut i := 4
  -- one record per round; ends at the end of the bytes (input-proportional: a loop)
  for _ in [0:b.size] do
    if i + 12 > b.size then break
    let frame := leAt b i 8
    let cnt := leAt b (i + 8) 4
    i := i + 12
    let mut msgs : Msgs := #[]
    let mut ok := true
    for _ in [0:cnt] do
      if i + 8 > b.size then ok := false; break
      let code := leAt b i 4
      let nf := leAt b (i + 4) 4
      i := i + 8
      let mut fs : Array ByteArray := #[]
      for _ in [0:nf] do
        if i + 4 > b.size then ok := false; break
        let len := leAt b i 4
        i := i + 4
        if i + len > b.size then ok := false; break
        fs := fs.push (b.extract i (i + len))
        i := i + len
      if !ok then break
      msgs := msgs.push (code, fs)
    if !ok then break
    out := out.push (frame, msgs)
  return out

/-- The plan of the state with `skipIdle` set. -/
def withSkip (skip : Bool) (rs : RenderSide.State) : RenderSide.State :=
  { rs with plan := { rs.plan with skipIdle := skip } }

/-- Quanta rendered in a function of its own, for an instruction count of these only. -/
@[noinline] def measuredQuanta (k : Nat) (rs : RenderSide.State) : RenderSide.State × FloatArray :=
  RenderSide.fill k rs ⟨#[]⟩

/-- The replay: the opening, then the batches at their frames, rendering up to `endFrame`. `each`
runs after every quantum with the state and the frames of the quantum. -/
def replay (recs : Array (Nat × Msgs)) (skip : Bool) (endFrame : Nat)
    (each : RenderSide.State → FloatArray → Nat → IO Unit) : IO (Option RenderSide.State) := do
  let some (_, open0) := recs[0]? | return none
  let some (_, f190) := open0[0]? | return none
  let some rs0 := RenderSide.ofOpen f190 | return none
  -- the context runs (the live run applied the page's `resume` in a batch; the counts start there)
  let mut rs := withSkip skip rs0
  let mut next := 1
  let q := rs.c.state.quantum
  -- one quantum per round, to `endFrame`
  for _ in [0:endFrame / q + recs.size + 1] do
    -- the batches due at this frame
    for _ in [0:recs.size] do
      match recs[next]? with
      | some (f, msgs) =>
        if f ≤ rs.c.state.frame then
          rs := withSkip skip (RenderSide.applyBatch rs msgs)
          next := next + 1
        else break
      | none => break
    if rs.c.state.frame ≥ endFrame then break
    if rs.state != .running then
      -- a suspended context renders nothing: go to the next batch
      match recs[next]? with
      | some _ => continue
      | none => break
    let t0 ← IO.monoNanosNow
    let (rs', frames) := RenderSide.quantum rs
    rs := rs'
    let t1 ← IO.monoNanosNow
    each rs frames (t1 - t0)
  return some rs

/-- The CPU time of the calling thread, in nanoseconds: user and system time of
`/proc/thread-self/stat` (Linux, in ticks of 10 ms, so measure many quanta); 0 where it can not be
read. (`schedstat` gives 0 for threads other than the main one on this kernel.) -/
def threadCpuNs : IO Nat := do
  try
    let t ← IO.FS.readFile "/proc/thread-self/stat"
    -- the fields after the command name, which is in parentheses
    let rest := ((t.splitOn ") ").getD 1 "").splitOn " "
    -- fields 14 and 15 of the file (utime, stime) are 11 and 12 after the name
    return ((rest.getD 11 "0").toNat! + (rest.getD 12 "0").toNat!) * 10000000
  catch _ => return 0

/-- Render to `at_` seconds, then `k` quanta in `measuredQuanta`; returns a line with the wall and
thread CPU time per quantum. -/
def instrRun (recs : Array (Nat × Msgs)) (fps at_ k : Nat) : IO String := do
  let some rs ← replay recs true (at_ * fps) fun _ _ _ => pure ()
    | return "replay failed"
  let c0 ← threadCpuNs
  let t0 ← IO.monoNanosNow
  let (_, f) := measuredQuanta k rs
  let t1 ← IO.monoNanosNow
  let c1 ← threadCpuNs
  return s!"at {at_} s: {k} quanta, {f.size} values, wall {(t1 - t0) / k} ns and thread CPU {(c1 - c0) / k} ns per quantum"

def loadAvg : IO String := do
  try return ((← IO.FS.readFile "/proc/loadavg").splitOn " ").take 3 |> String.intercalate " "
  catch _ => return "?"

def main (args : List String) : IO UInt32 := do
  match args with
  | [mode, path, secs] | [mode, path, secs, _] =>
    let recs := parseDump (← IO.FS.readBinFile path)
    let seconds := secs.toNat!
    let some (_, open0) := recs[0]? | IO.eprintln "no records"; return 2
    let some rs0 := RenderSide.ofOpen ((open0[0]?.map (·.2)).getD #[]) | IO.eprintln "no opening"; return 2
    let fps := rs0.rate.toUInt64.toNat
    IO.println s!"records {recs.size}, rate {fps}, quantum {rs0.c.state.quantum}"
    match mode with
    | "counts" =>
      let times ← IO.mkRef (#[] : Array (Array Nat))
      let some rs ← replay recs true (seconds * fps) fun rs _ ns => do
          let sec := (rs.c.state.frame - rs.c.state.quantum) / fps
          times.modify fun a => (if a.size ≤ sec then a ++ Array.replicate (sec + 1 - a.size) #[] else a).modify sec (·.push ns)
        | IO.eprintln "replay failed"; return 2
      let ts ← times.get
      IO.println "second quanta skipped computed idle bufNotStarted bufPlaying bufEnded biquadTail paramEvents medianUs computedByKind"
      let rows := rs.bySecond.push rs.secCounts
      for i in [0:rows.size] do
        let c := rows[i]!
        let s := (ts.getD i #[]).qsort (· < ·)
        let med := s.getD (s.size / 2) 0
        let kinds := (Array.range 12).filter (fun j => c.computed.getD j 0 > 0) |>.map fun j =>
          s!"{Render.kindSlotNames[j]!}={c.computed[j]!}"
        IO.println s!"{i} {c.quanta} {c.skipped} {c.computedAll} {c.idleAll} {c.bufNotStarted / max 1 c.quanta} {c.bufPlaying / max 1 c.quanta} {c.bufEnded / max 1 c.quanta} {c.biquadTail} {c.paramEvents} {med / 1000}.{(med % 1000) / 100} {" ".intercalate kinds.toList}"
      IO.println s!"load {← loadAvg}"
      return 0
    | "compare" =>
      let a ← IO.mkRef (#[] : Array FloatArray)
      let b ← IO.mkRef (#[] : Array FloatArray)
      let _ ← replay recs true (seconds * fps) fun _ f _ => a.modify (·.push f)
      let _ ← replay recs false (seconds * fps) fun _ f _ => b.modify (·.push f)
      let xa ← a.get
      let xb ← b.get
      let mut maxd : Float := 0.0
      let mut differ := 0
      let mut nonzero := 0
      let mut values := 0
      for i in [0:min xa.size xb.size] do
        let p := xa[i]!
        let r := xb[i]!
        for j in [0:min p.size r.size] do
          -- compare as the sink takes them (binary32)
          let u := (p.get! j).toFloat32.toFloat
          let v := (r.get! j).toFloat32.toFloat
          values := values + 1
          if u != 0.0 then nonzero := nonzero + 1
          let dd := (u - v).abs
          if dd > maxd || (dd.isNaN) then maxd := dd
          if u.toBits != v.toBits then
            if differ < 8 then IO.println s!"differ: quantum {i} value {j}: on {u} off {v}"
            differ := differ + 1
      IO.println s!"quanta on {xa.size}, off {xb.size}; values {values}, not 0 {nonzero}; differ {differ}; largest |difference| {maxd}"
      return 0
    | "instr" =>
      let k := (args.getD 3 "100").toNat!
      IO.println s!"{← instrRun recs fps seconds k} (main thread); load {← loadAvg}"
      return 0
    | "instr-task" =>
      -- as the engine: the render on a dedicated task, its messages read from an `IO.Ref` that the
      -- main thread wrote (both mark what they hold as shared between threads)
      let k := (args.getD 3 "100").toNat!
      let inbox ← IO.mkRef (#[] : Array (Nat × Msgs))
      let t ← IO.asTask (do
        -- wait for the main thread's write (a bounded wait: at most about 100 s)
        for _ in [0:100000] do
          if !(← inbox.get).isEmpty then break
          IO.sleep 1
        let r ← inbox.get
        instrRun r fps seconds k) Task.Priority.dedicated
      inbox.set recs
      match ← IO.wait t with
      | .ok line => IO.println s!"{line} (dedicated task, records through an IO.Ref); load {← loadAvg}"
      | .error e => IO.eprintln s!"{e}"; return 2
      return 0
    | _ => IO.eprintln "mode: counts, compare or instr"; return 2
  | _ => IO.eprintln "usage: webaudio-replay counts|compare DUMP SECONDS | instr DUMP AT QUANTA"; return 2
