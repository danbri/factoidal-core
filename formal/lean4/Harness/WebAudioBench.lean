import L4Factoidal.WebAudio.Context

/-!
Harness/WebAudioBench: time of one render quantum of three graphs (issue
https://github.com/danbri/factoidal-core/issues/1169, stage B performance). Run: `lake exe webaudio-bench`.
Prints milliseconds per quantum (median of 5 runs) and a checksum of the output bits.
(a) one sine oscillator into the destination; (b) one `AudioBufferSourceNode` (1 s stereo buffer)
through a gain; (c) a graph with the shape of the sound of `labs/demos/foafnaut/pages/particle-rex.html`;
(d) one oscillator into a `ConvolverNode` with a stereo impulse response of 1.5 s at 48 kHz (72,000
frames, decaying noise, normalize on); (e) the convolver of (d) fed by 200 short sources (100
oscillators, 100 `AudioBufferSourceNode`s of 0.1 s), each started and stopped at its own time in the
first 0.8 s, with a dry path to the destination; (f) as (e) with all 200 sources playing at once;
(g) the convolver of (d) with silent input (the cost of the tail once it has ended); (h) and (i):
(e) and (f) with a gain in place of the convolver; (k) the convolver kernel alone for 0 to 5
doublings of the block size (mean and largest time of a quantum).
-/
open L4Factoidal.WebAudio

def ex {α : Type} (r : Except Context.Error α) : IO α :=
  match r with
  | .ok a => pure a
  | .error _ => throw (IO.userError "context call failed")

def sr : Float := 48000.0

def newCtx : IO Context.OfflineContext := ex (Context.OfflineContext.new 2 1000000 sr)

def graphA : IO Context.OfflineContext := do
  let c ← newCtx
  let (c, o) ← ex c.createOscillator
  let c ← ex (c.connect o 0 0 0)
  ex (c.start o 0.0)

def graphB : IO Context.OfflineContext := do
  let c ← newCtx
  let (c, s) ← ex c.createBufferSource
  let (c, g) ← ex c.createGain
  let buf ← ex (c.createBuffer 2 48000 sr)
  let mk (k : Nat) : FloatArray := Id.run do
    let mut a := FloatArray.emptyWithCapacity 48000
    for i in [0:48000] do
      a := a.push (Float.sin (6.283185307179586 * (220.0 + k.toFloat * 110.0) * i.toFloat / 48000.0))
    return a
  let buf := { buf with data := #[mk 0, mk 1] }
  let c ← ex (c.setBuffer s (some buf))
  let c ← ex (c.setLoop s true)
  let c ← ex (c.connect s 0 g 0)
  let c ← ex (c.connect g 0 0 0)
  ex (c.startBuffer s)

/-- Shape of the Particle Rex sound: master gain, feedback delay with wet gain, pad of three
oscillators through gains and a lowpass, three tone oscillators with gain automation. -/
def graphC : IO Context.OfflineContext := do
  let c ← newCtx
  let (c, master) ← ex c.createGain
  let c ← ex (c.setParamValue master 0 0.7)
  let c ← ex (c.connect master 0 0 0)
  let (c, dly) ← ex (c.createDelay 1.0)
  let c ← ex (c.setParamValue dly 0 0.32)
  let (c, fb) ← ex c.createGain
  let c ← ex (c.setParamValue fb 0 0.4)
  let c ← ex (c.connect dly 0 fb 0)
  let c ← ex (c.connect fb 0 dly 0)
  let (c, wet) ← ex c.createGain
  let c ← ex (c.setParamValue wet 0 0.45)
  let c ← ex (c.connect dly 0 wet 0)
  let c ← ex (c.connect wet 0 master 0)
  let (c, pad) ← ex c.createGain
  let c ← ex (c.setParamValue pad 0 0.0)
  let (c, lp) ← ex c.createBiquadFilter
  let c ← ex (c.setParamValue lp 0 650.0)
  let c ← ex (c.connect pad 0 lp 0)
  let c ← ex (c.connect lp 0 master 0)
  let mut c := c
  let types := [Oscillator.OscType.sine, .sine, .triangle]
  let mults := [1.0, 1.5, 2.005]
  let gains := [0.05, 0.03, 0.018]
  for i in [0:3] do
    let (c', o) ← ex c.createOscillator
    let (c', g) ← ex c'.createGain
    c := c'
    c ← ex (c.setOscillatorType o (types.getD i .sine))
    c ← ex (c.setParamValue o 0 (110.0 * mults.getD i 1.0))
    c ← ex (c.setParamValue g 0 (gains.getD i 0.0))
    c ← ex (c.connect o 0 g 0)
    c ← ex (c.connect g 0 pad 0)
    c ← ex (c.start o 0.0)
    c ← ex (c.setTargetAtTime o 0 (55.0 * mults.getD i 1.0) 0.0 0.8)
  c ← ex (c.setTargetAtTime pad 0 1.0 0.0 1.2)
  let tones : List (Oscillator.OscType × Float × Float × Float × Float × Float) :=
    [(.sine, 600.0, 0.3, 0.1, 0.0, 0.0), (.square, 520.0, 0.1, 0.045, 760.0, 0.05),
     (.sawtooth, 110.0, 0.5, 0.2, 28.0, 0.1)]
  for (ty, f, d, v, f2, t) in tones do
    let (c', o) ← ex c.createOscillator
    let (c', g) ← ex c'.createGain
    c := c'
    c ← ex (c.setOscillatorType o ty)
    c ← ex (c.setValueAtTime o 0 f t)
    if f2 > 0.0 then c ← ex (c.exponentialRampToValueAtTime o 0 f2 (t + d))
    c ← ex (c.setValueAtTime g 0 0.0001 t)
    c ← ex (c.linearRampToValueAtTime g 0 v (t + 0.01))
    c ← ex (c.exponentialRampToValueAtTime g 0 0.0001 (t + d))
    c ← ex (c.connect o 0 g 0)
    c ← ex (c.connect g 0 master 0)
    c ← ex (c.connect g 0 dly 0)
    c ← ex (c.start o t)
    c ← ex (c.stop o (t + d + 0.05))
  return c

/-- Decaying noise: `len` frames, channel `ch`, an exponential decay of time constant 0.3 s. -/
def irChannel (len ch : Nat) : FloatArray := Id.run do
  let mut a := FloatArray.emptyWithCapacity len
  let mut x : UInt64 := 0x9E3779B97F4A7C15 + ch.toUInt64
  for i in [0:len] do
    x := x * 6364136223846793005 + 1442695040888963407
    let u := (x >>> 11).toFloat / 9007199254740992.0 * 2.0 - 1.0
    a := a.push (u * Float.exp (-(i.toFloat / sr) / 0.3)).toFloat32.toFloat
  return a

/-- A convolver with a stereo IR of `len` frames, its output to the destination. -/
def withConvolver (c : Context.OfflineContext) (len : Nat := 72000) : IO (Context.OfflineContext × Nat) := do
  let (c, v) ← ex c.createConvolver
  let buf ← ex (c.createBuffer 2 len sr)
  let buf := { buf with data := #[irChannel len 0, irChannel len 1] }
  let t0 ← IO.monoNanosNow
  let c ← ex (c.setConvolverBuffer v (some buf))
  let t1 ← IO.monoNanosNow
  IO.println s!"  setting the {len}-frame stereo buffer (kernel made): {(t1 - t0).toFloat / 1.0e6} ms"
  let c ← ex (c.connect v 0 0 0)
  return (c, v)

def graphD : IO Context.OfflineContext := do
  let c ← newCtx
  let (c, v) ← withConvolver c
  let (c, o) ← ex c.createOscillator
  let c ← ex (c.connect o 0 v 0)
  ex (c.start o 0.0)

/-- 200 short sources into a mix gain; the mix into the convolver and to the destination.
`together`: all start at 0 and play to the end. -/
def manySources (together : Bool) (conv : Bool := true) : IO Context.OfflineContext := do
  let c ← newCtx
  let (c, v) ← if conv then withConvolver c else ex c.createGain
  let (c, mix) ← ex c.createGain
  let c ← ex (c.setParamValue mix 0 0.02)
  let c ← ex (c.connect mix 0 v 0)
  let c ← ex (c.connect mix 0 0 0)
  let mut c := c
  let short ← ex (c.createBuffer 1 4800 sr)
  let short := { short with data := #[irChannel 4800 7] }
  for i in [0:200] do
    let t := if together then 0.0 else (i % 100).toFloat * 0.008
    let d := if together then 100.0 else 0.1 + (i % 7).toFloat * 0.02
    if i % 2 == 0 then
      let (c', o) ← ex c.createOscillator
      c := c'
      c ← ex (c.setParamValue o 0 (200.0 + 7.0 * i.toFloat))
      c ← ex (c.connect o 0 mix 0)
      c ← ex (c.start o t)
      c ← ex (c.stop o (t + d))
    else
      let (c', b) ← ex c.createBufferSource
      c := c'
      c ← ex (c.setBuffer b (some short))
      c ← ex (c.setLoop b together)
      c ← ex (c.connect b 0 mix 0)
      c ← ex (c.startBuffer b t)
      c ← ex (c.stop b (t + d))
  return c

def graphG : IO Context.OfflineContext := do
  let c ← newCtx
  let (c, _) ← withConvolver c
  return c

def checksum (acc : UInt64) (b : Array FloatArray) : UInt64 := Id.run do
  let mut h := acc
  for ch in b do
    for x in ch.data do
      h := (h ^^^ x.toFloat32.toFloat.toBits) * 1099511628211
  return h

def run (c : Context.OfflineContext) (pl : Render.Plan) (quanta : Nat) : IO (Float × UInt64) := do
  let mut st := c.state
  let mut h : UInt64 := 14695981039346656037
  let t0 ← IO.monoNanosNow
  for _ in [0:quanta] do
    let r := Render.renderQuantumWith st pl
    st := r.1
    h := checksum h r.2
  let t1 ← IO.monoNanosNow
  return ((t1 - t0).toFloat / 1.0e6 / quanta.toFloat, h)

/-- The convolver kernel alone (`Convolver.process`), mono input of noise, the stereo IR of (d), for
each number of block doublings (`levels`): mean and largest time of a quantum over `quanta` quanta,
and the time to make the kernel. -/
def kernelLevels (quanta : Nat) : IO Unit := do
  let ir := #[irChannel 72000 0, irChannel 72000 1]
  let input := irChannel (quanta * 128) 9
  for levels in [0, 1, 2, 3, 4, 5] do
    let t0 ← IO.monoNanosNow
    let s0 := ({} : Convolver.State).setBuffer 128 (some (ir, 72000, sr)) levels
    IO.print s!"k levels {levels}: {s0.stages.size} stages, "
    let t1 ← IO.monoNanosNow
    let mut st := s0
    let mut worst : Nat := 0
    let mut h : UInt64 := 14695981039346656037
    let t2 ← IO.monoNanosNow
    for q in [0:quanta] do
      let a ← IO.monoNanosNow
      let blk : Kernels.Block := #[Kernels.mkChan 128 fun i => Kernels.getF input (q * 128 + i)]
      let r := Convolver.process 128 st #[blk]
      st := r.1
      h := checksum h (r.2.getD 0 #[])
      let b ← IO.monoNanosNow
      if b - a > worst then worst := b - a
    let t3 ← IO.monoNanosNow
    IO.println s!"kernel made in {(t1 - t0).toFloat / 1.0e6} ms; {(t3 - t2).toFloat / 1.0e6 / quanta.toFloat} ms/quantum mean, {worst.toFloat / 1.0e6} ms largest ({quanta} quanta) checksum {h}"

/-- The median of a short array: the element with as many smaller as larger ones (insertion sort
as loops; the array has 5 elements). -/
def median (xs : Array Float) : Float := Id.run do
  let mut s : Array Float := #[]
  for x in xs do
    let mut pos := s.size
    for k in [0:s.size] do
      if x < s.getD k 0.0 && pos == s.size then pos := k
    s := s.insertIdxIfInBounds pos x
  return s.getD (s.size / 2) 0.0

def bench (name : String) (mk : IO Context.OfflineContext) (quanta : Nat) (runs : Nat := 5) : IO Unit := do
  let c ← mk
  -- the plan is made before the clock starts (a `let` in `run` was moved by the compiler to its use,
  -- inside the timed part; printing its size forces it here)
  let p0 ← IO.monoNanosNow
  let pl := Render.Plan.of c.state.graph
  IO.print s!"  plan of {c.state.graph.kinds.size} nodes, {pl.steps.length} steps: "
  IO.println s!"{((← IO.monoNanosNow) - p0).toFloat / 1.0e6} ms (Graph.order)"
  let mut ts : Array Float := #[]
  let mut h : UInt64 := 0
  for _ in [0:runs] do
    let (t, h') ← run c pl quanta
    ts := ts.push t
    h := h'
  IO.println s!"{name}: {median ts} ms/quantum (median of 5, {quanta} quanta) checksum {h}"

/-- `webaudio-bench [a|b|c ...] [once]`: the named graphs, or all. -/
def main (args : List String) : IO Unit := do
  -- `once`: one run of 20 quanta (for a profiler)
  let once := args.contains "once"
  let args := args.filter (· != "once")
  let want (x : String) := args.isEmpty || args.contains x
  let bench (name : String) (mk : IO Context.OfflineContext) (q : Nat) : IO Unit :=
    if once then bench name mk 20 1 else bench name mk q
  if want "a" then bench "a oscillator" graphA 300
  if want "b" then bench "b buffer-gain" graphB 300
  if want "c" then bench "c particle-rex" graphC 300
  if want "d" then bench "d convolver 72000x2" graphD 300
  if want "e" then bench "e convolver + 200 short sources" (manySources false) 300
  if want "f" then bench "f convolver + 200 sources at once" (manySources true) 300
  if want "k" then kernelLevels (if once then 20 else 1500)
  if want "h" then bench "h 200 short sources, no convolver" (manySources false false) 300
  if want "i" then bench "i 200 sources at once, no convolver" (manySources true false) 300
  if want "g" then bench "g convolver, silent input" graphG 300
