import L4Factoidal.WebAudio.RenderSide

/-!
Harness/WebAudioVoices: the cost of the rendering side of one real-time context
(`L4Factoidal.WebAudio.RenderSide`) with many voices, without the engine, the page or the sink
(issue https://github.com/danbri/factoidal-core/issues/1169, plan section 13).

`lake exe webaudio-voices MODE VOICES QUANTA [once]` (`once`: no second run with every node computed)

- `plain`: as the page `t-n40plain.html`: a bus `GainNode` into the destination; per voice an
  oscillator (frequency 200 + 20 k Hz) into its own `GainNode` (0.05) into the bus; voice k starts
  at 0.1 + 0.05 k s and stops 0.8 s later.
- `ident`: per voice, as the `sine` of the cut-paper ident: an oscillator with a
  `setValueAtTime`, a `GainNode` with `setValueAtTime`, `linearRampToValueAtTime` and
  `setTargetAtTime`, a `StereoPannerNode` into the bus; and every fourth voice a "hiss": a
  `ConstantSourceNode` through a `BiquadFilterNode` with a frequency ramp, a gain and a panner. The
  bus goes through a low-pass filter and two gains to the destination.

All the messages are applied in one batch (`RenderSide.applyBatch`), as one page turn sends them;
then QUANTA quanta are rendered one at a time (`RenderSide.quantum`) with `noteEnded` and
`takeReport` after each, as `WebAudioRun.serve` does. Prints the time of the batch, the time per
quantum (mean and largest) and a checksum of the rendered samples (FNV-1a over their binary64
bits), so that two builds can be compared for the same samples.
-/
open L4Factoidal.WebAudio

private def d (x : Float) : ByteArray := Api.f64le x
private def n (k : Nat) : ByteArray := Api.ofStr (toString k)
private def t (x : String) : ByteArray := Api.ofStr x

abbrev Msgs := Array (Nat × Array ByteArray)

/-- Messages that build the graph; node ids are given in order from 1 (0 is the destination). -/
structure Builder where
  msgs : Msgs := #[]
  next : Nat := 1

def Builder.node (b : Builder) (kind : String) : Builder × Nat :=
  ({ b with msgs := b.msgs.push (176, #[n 1, t kind]), next := b.next + 1 }, b.next)

def Builder.add (b : Builder) (m : Nat × Array ByteArray) : Builder := { b with msgs := b.msgs.push m }

def Builder.conn (b : Builder) (src dst : Nat) : Builder := b.add (177, #[n 1, n src, n 0, n dst, n 0, t "0"])

def Builder.call (b : Builder) (id p : Nat) (verb : String) (args : Array Float) : Builder :=
  b.add (179, #[n 1, n id, n p, t verb] ++ args.map d)

def Builder.start (b : Builder) (id : Nat) (at_ : Float) : Builder := b.add (181, #[n 1, n id, d at_])
def Builder.stop (b : Builder) (id : Nat) (at_ : Float) : Builder := b.add (182, #[n 1, n id, d at_])

def plain (voices : Nat) : Msgs := Id.run do
  let (b, bus) := ({} : Builder).node "gain"
  let mut b := b.conn bus 0
  for k in [0:voices] do
    let (b1, x) := b.node "oscillator"
    let (b2, v) := b1.node "gain"
    let st := 0.1 + 0.05 * k.toFloat
    b := ((((((b2.call x 0 "setValue" #[200.0 + 20.0 * k.toFloat]).call v 0 "setValue" #[0.05]).conn x v).conn v bus).start x st).stop x (st + 0.8))
  return b.msgs

def ident (voices : Nat) : Msgs := Id.run do
  let (b, bus) := ({} : Builder).node "gain"
  let (b, muffle) := b.node "biquadFilter"
  let (b, master) := b.node "gain"
  let (b, wet) := b.node "gain"
  let mut b := ((((b.conn bus muffle).conn muffle master).conn muffle wet).conn wet master).conn master 0
  b := (b.call wet 0 "setValue" #[0.35]).call master 0 "setValue" #[1.3]
  for k in [0:voices] do
    let st := 0.1 + 0.02 * k.toFloat
    let f := 87.307 * (2.0 + (k % 7).toFloat)
    let (b1, x) := b.node "oscillator"
    let (b2, v) := b1.node "gain"
    let (b3, p) := b2.node "stereoPanner"
    b := ((b3.call x 0 "setValueAtTime" #[f, st]).call v 0 "setValue" #[0.0]).call v 0 "setValueAtTime" #[0.0, st]
    b := (b.call v 0 "linearRampToValueAtTime" #[0.05, st + 0.004]).call v 0 "setTargetAtTime" #[0.0, st + 0.004, 0.08]
    b := ((((b.call p 0 "setValue" #[0.3]).conn x v).conn v p).conn p bus).start x st |>.stop x (st + 0.6)
    if k % 4 == 0 then
      let (b1, s) := b.node "constantSource"
      let (b2, q) := b1.node "biquadFilter"
      let (b3, v) := b2.node "gain"
      let (b4, p) := b3.node "stereoPanner"
      b := ((b4.call q 0 "setValueAtTime" #[3200.0, st]).call q 0 "exponentialRampToValueAtTime" #[800.0, st + 0.03])
      b := (b.call v 0 "setValueAtTime" #[0.0, st]).call v 0 "linearRampToValueAtTime" #[0.02, st + 0.001]
      b := b.call v 0 "setTargetAtTime" #[0.0, st + 0.001, 0.006]
      b := (((((b.conn s q).conn q v).conn v p).conn p bus).start s st).stop s (st + 0.05)
  return b.msgs

/-- FNV-1a over the binary64 bits of the samples. -/
def sampleHash (h : UInt64) (f : FloatArray) : UInt64 := Id.run do
  let mut h := h
  for x in f do
    h := (h ^^^ x.toBits) * 1099511628211
  return h

/-- `f ()`, evaluated when this action runs. -/
@[noinline] def evalNow {α : Type} (f : Unit → α) : IO α := pure (f ())

/-- `quanta` quanta from `rs`, one at a time as `WebAudioRun.serve` renders them: the checksum of the
samples, the sum and the largest of the times (ns), and the state after. -/
def runQuanta (rs0 : RenderSide.State) (quanta : Nat) : IO (UInt64 × Nat × Nat × RenderSide.State) := do
  let mut rs := rs0
  let mut h : UInt64 := 14695981039346656037
  let mut most := 0
  let mut sum := 0
  for _ in [0:quanta] do
    let a ← IO.monoNanosNow
    let (rs', frames) ← evalNow fun _ => RenderSide.quantum rs
    let rs'' ← evalNow fun _ => (RenderSide.takeReport (RenderSide.noteEnded rs') 0 0 0).1
    rs := rs''
    let b ← IO.monoNanosNow
    sum := sum + (b - a)
    most := max most (b - a)
    h := sampleHash h frames
  return (h, sum, most, rs)

def main (args : List String) : IO UInt32 := do
  let mode := args.getD 0 "plain"
  let voices := (args.getD 1 "40").toNat!
  let quanta := (args.getD 2 "1125").toNat!
  let msgs := if mode == "ident" then ident voices else plain voices
  let some rs0 := RenderSide.ofOpen #[n 1, d 48000.0, n 2, n 1024, n 1]
    | IO.eprintln "open failed"; return 1
  let t0 ← IO.monoNanosNow
  let rs1 ← evalNow fun _ => RenderSide.applyBatch rs0 msgs
  let t1 ← IO.monoNanosNow
  -- the same messages one at a time, each in its own `evalNow`, as `WebAudioRun.serve` applies a
  -- batch (it checks its stop flag between two messages)
  let t2 ← IO.monoNanosNow
  let mut rsM := rs0
  for m in msgs do
    rsM ← evalNow fun _ => RenderSide.applyMessage false rsM m
  rsM ← evalNow fun _ => RenderSide.freshPlan rsM
  let t3 ← IO.monoNanosNow
  let (h, sum, most, rs) ← runQuanta rs1 quanta
  IO.println s!"mode {mode} voices {voices} messages {msgs.size} nodes {rs.c.state.nodes.size} divergence {rs.divergence}"
  IO.println s!"batch one message at a time: {(t3 - t2) / 1000} us (nodes {rsM.c.state.nodes.size})"
  IO.println s!"batch {(t1 - t0) / 1000} us; quanta {quanta}: mean {sum / (max 1 quanta) / 1000} us, max {most / 1000} us (real time: 2667 us)"
  IO.println s!"ended {rs.endedSent.size} checksum {h}"
  -- a fourth argument `once`: no second run (a profile of the first alone)
  if args.getD 3 "" == "once" then return 0
  -- the same quanta with every node computed (`Render.Plan.skipIdle` false): same samples
  let (h2, sum2, most2, _) ← runQuanta { rs1 with plan := { rs1.plan with skipIdle := false } } quanta
  IO.println s!"every node computed: mean {sum2 / (max 1 quanta) / 1000} us, max {most2 / 1000} us; checksum {h2} ({if h == h2 then "same" else "DIFFERENT"})"
  return (if h == h2 then 0 else 2)
