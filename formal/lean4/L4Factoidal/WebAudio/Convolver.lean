import L4Factoidal.WebAudio.FFT

/-!
# Web Audio API: the `ConvolverNode` kernel

Follows https://webaudio.github.io/web-audio-api/ , section 1.17 "The ConvolverNode Interface":
the `buffer` attribute (the impulse response, "IR"), the `normalize` attribute and the algorithm
`calculateNormalizationScale`, and "Channel Configurations for Input, Impulse Response and Output".
Stage F of https://github.com/danbri/factoidal-core/issues/1169 (audio in Foafnaut); plan:
`docs/designissues/2026-11-26-foafnaut-audio-plan.md`, section 6.

## Method

Partitioned convolution by overlap-save, with the radix-2 FFT of `FFT.lean`. First the uniform
scheme (what stage 0 does):

* The partition length is the render quantum size `n` (128 by default). The transform size `N` is
  the smallest power of two with `N ≥ 2 n` (256 for `n = 128`).
* When `buffer` is set (`Kernel.make`), each IR channel is cut into `P = ceil (length / n)`
  partitions of `n` frames. Each partition, multiplied by the normalization scale and padded with
  zeros to `N` values, is transformed once. Bins `0` to `N / 2` (`nb` complex values) are kept:
  the input is real, so the other bins are the complex conjugates.
* Each quantum, for each input lane: the last `N` input frames (`win`) are transformed and the
  bins are written to slot `head` of the frequency-domain delay line (`fdl`, `P` slots).
* The output spectrum of an output channel is the sum over `p < P` of slot `head - p` (modulo
  `P`) times partition `p` of the IR (`mac`). One inverse transform gives `N` values; the last `n`,
  divided by `N`, are the output. They are values of the linear convolution because the partition
  length `n` is at most `N - n + 1`.

Work per quantum: one forward transform per input lane, `P * nb` complex products per pair of
(input lane, IR channel), one inverse transform per output channel. The state has a fixed size,
made when `buffer` is set; a quantum allocates only arrays of size `N` and `2 nb`.

When the input has been silent for `P + 2` quanta, the window and every slot of the delay line
are zero, so the output is zero: the kernel then gives silence without computing (`quiet`). The
node has a tail ("Continues to output non-silent audio with zero input for the length of the
buffer"): every node of a graph is processed on every quantum (`Render.lean`), so the tail is
heard after the input stops.

## Channels

Two input lanes. A mono input is put in both lanes. Output channel `c` of the specification's
diagrams:

* IR of 1 channel: mono input gives one output channel, `in * IR0`; stereo input gives
  `L * IR0`, `R * IR0`.
* IR of 2 channels: `L * IR0`, `R * IR1` (mono input: `in * IR0`, `in * IR1`).
* IR of 4 channels ("true" stereo): `L * IR0 + R * IR2`, `L * IR1 + R * IR3` (mono input: both
  lanes are the input).
* No buffer (`null`): one channel of silence.

## Proved and tested

`process_shape`: the number of output blocks is 1. Statements about values are about `Float`:
they are `#guard`s against `directRef`, the convolution sum by its definition, at small sizes,
with every channel configuration, with an IR that is not a multiple of the partition length, and
for the tail after the input stops. The tolerance is `1e-9` absolute on values of magnitude below
about 10, far inside one binary32 unit in the last place of such values (`2^-20` near 8):
`Render.roundOut` rounds every node output to binary32 after this kernel.

## Not done

* A transform of half size for real input (`FFT.lean`, "Not done"); a partition size that grows
  along the IR (non-uniform partitions).
* The kernel is made on the thread that sets `buffer` (for a real-time context, again on the
  rendering side when the message arrives), not on a background thread.
-/

namespace L4Factoidal.WebAudio.Convolver

open L4Factoidal.WebAudio.Kernels (Block iter getF mkChan silence zeroF)

/-! ## Normalization -/

@[noinline] def gainCalibration : Float := 0.00125
@[noinline] def gainCalibrationSampleRate : Float := 44100.0
@[noinline] def minPower : Float := 0.000125

/-- Sum of the squares of the first `len` values of `a`. -/
def sumSquares (a : FloatArray) (len : Nat) : Float :=
  iter (fun j acc => let x := getF a j; acc + x * x) len 0 0.0

/-- `calculateNormalizationScale(buffer)` of the specification, line by line: the RMS power of
all channels, `MinPower` when it is not finite or below `MinPower`, `GainCalibration / power`,
times `GainCalibrationSampleRate / sampleRate`, and half for 4 channels. -/
def normalizationScale (data : Array FloatArray) (length : Nat) (sampleRate : Float) : Float :=
  let nch := data.size
  let power := data.foldl (fun acc ch => acc + sumSquares ch length) 0.0
  let power := Float.sqrt (power / (nch * length).toFloat)
  let power := if !power.isFinite || power.isNaN || power < minPower then minPower else power
  let scale := 1.0 / power
  let scale := scale * gainCalibration
  let scale := if sampleRate != 0.0 then scale * (gainCalibrationSampleRate / sampleRate) else scale
  if nch == 4 then scale * 0.5 else scale

/-! ## The prepared impulse response -/

/-- `count` zeros. -/
def zeros (count : Nat) : FloatArray := mkChan count fun _ => zeroF

/-- One stage of the partitioned convolution: blocks (and partitions) of `B` frames, `r = B / n`
render quanta per block, the stage's part of the IR starting at frame `D`, a transform of
`N = plan.size ≥ 2 B` values (`nb = N / 2 + 1` bins kept), `parts` partitions. `spec`: for each IR
channel, partition `p` (IR frames `D + p B` to `D + (p + 1) B - 1`, times the scale, padded to `N`)
in the frequency domain, at `2 nb p`, each bin as two values (real, imaginary). -/
structure Stage where
  B : Nat
  r : Nat
  D : Nat
  plan : FFT.Plan
  nb : Nat
  parts : Nat
  spec : Array FloatArray

/-- The bins `0` to `nb - 1` of the `n` frames of `ch` from `start`, times `scale`, padded with
zeros to `plan.size`, appended to `acc`. -/
def partSpectrum (plan : FFT.Plan) (nb n : Nat) (ch : FloatArray) (start : Nat) (scale : Float)
    (acc : FloatArray) : FloatArray :=
  let N := plan.size
  let re := mkChan N fun i => if i < n then getF ch (start + i) * scale else zeroF
  let (fr, fi) := FFT.forward plan re (zeros N)
  iter (fun k a => (a.push (getF fr k)).push (getF fi k)) nb 0 acc

def Stage.make (data : Array FloatArray) (scale : Float) (n B D parts : Nat) : Stage :=
  let plan := FFT.Plan.make (FFT.bitsFor (2 * B))
  let nb := plan.size / 2 + 1
  let spec := data.map fun ch =>
    iter (fun p a => partSpectrum plan nb B ch (D + p * B) scale a) parts 0
      (FloatArray.emptyWithCapacity (parts * nb * 2))
  { B, r := B / n, D, plan, nb, parts, spec }

/-- The stages for an IR of `len` frames, render quanta of `n` frames, at most `levels` doublings
of the block size (non-uniform partitions whose block size doubles, after Gardner 1995):
* stage 0: blocks of `n`; the IR from 0, 4 partitions when there is a next stage, else all of it;
* stage `s ≥ 1`: blocks `B = n 2^s` from IR frame `D = 2 B`, 2 partitions (`2 B` to `4 B`, where
  stage `s + 1` starts); the last stage (`s = levels`, or the IR ends before `4 B`) takes the rest.
The offset `D = 2 B` is what lets a stage spread its work over the `r` quanta of a block: the
output block `m` of the stage needs the input blocks up to `m - 2`, all known when block `m - 1`
starts. Each entry: `(B, D, parts)`. -/
def stageShapes (n len levels : Nat) : List (Nat × Nat × Nat) :=
  let ceilDiv (a b : Nat) := (a + b - 1) / b
  if levels = 0 || len ≤ 4 * n then [(n, 0, max 1 (ceilDiv len n))]
  else
    let rest := (iter (fun s (acc : List (Nat × Nat × Nat) × Bool) =>
        if acc.2 then acc
        else
          let B := n <<< (s + 1)
          let D := 2 * B
          if s + 1 = levels || len ≤ 4 * B then ((B, D, max 1 (ceilDiv (len - D) B)) :: acc.1, true)
          else ((B, D, 2) :: acc.1, false)) levels 0 ([], false)).1.reverse
    (n, 0, 4) :: rest

/-- The IR in the frequency domain, for render quanta of `n` frames. -/
structure Kernel where
  n : Nat
  chans : Nat
  len : Nat
  stages : Array Stage
  /-- Input frames each lane keeps: the largest transform size. -/
  histLen : Nat
  /-- Quanta of silent input after which the output is 0. -/
  quietMax : Nat

/-- Default `levels`: blocks of `n` and `2 n` (128 and 256 frames at the default quantum).
Measured choice (`webaudio-bench k`, 72,000-frame stereo IR, 1,500 quanta): levels 1 gives a mean
of 0.70 ms and a largest quantum of 2.5 ms; levels 3 gives 0.56 ms mean but 4.6 ms largest, over
the 2.67 ms budget of a quantum at 48 kHz; levels 0 (uniform) gives 1.25 ms mean, 9.6 ms largest. -/
def defaultLevels : Nat := 1

/-- The kernel of an IR (`data`: one array of `length` frames per channel) for render quanta of
`n` frames, multiplied by `scale`. -/
def Kernel.make (n : Nat) (data : Array FloatArray) (length : Nat) (scale : Float)
    (levels : Nat := defaultLevels) : Kernel :=
  let n := max n 1
  let stages := ((stageShapes n length levels).map fun (B, D, parts) =>
    Stage.make data scale n B D parts).toArray
  let histLen := stages.foldl (fun m s => max m s.plan.size) 0
  let maxB := stages.foldl (fun m s => max m s.B) n
  { n, chans := data.size, len := length, stages, histLen
    quietMax := (length + n - 1) / n + 3 * (maxB / n) + histLen / n + 2 }

/-! ## State -/

/-- The running state of one stage: its two delay lines (one per input lane, `parts` slots of
`2 nb` values), the slot of the newest spectrum, and, for a stage after the first, the output
spectra being summed (`acc0`, `acc1`, `2 nb` values) and the output block being played (`out0`,
`out1`, `B` frames). -/
structure StageState where
  fdl0 : FloatArray
  fdl1 : FloatArray
  head : Nat := 0
  acc0 : FloatArray
  acc1 : FloatArray
  out0 : FloatArray
  out1 : FloatArray

def StageState.init (st : Stage) : StageState :=
  let L := st.parts * st.nb * 2
  { fdl0 := zeros L, fdl1 := zeros L, acc0 := zeros (2 * st.nb), acc1 := zeros (2 * st.nb),
    out0 := zeros st.B, out1 := zeros st.B }

/-- A stage state with no arrays: what the stage table holds while a stage is being processed, so
that the arrays of the stage are not shared and are written in place. -/
def StageState.hole : StageState :=
  { fdl0 := ⟨#[]⟩, fdl1 := ⟨#[]⟩, acc0 := ⟨#[]⟩, acc1 := ⟨#[]⟩, out0 := ⟨#[]⟩, out1 := ⟨#[]⟩ }

/-- The state of a `ConvolverNode`: the kernel (`none`: `buffer` is null), the `normalize`
attribute, the last `histLen` input frames of the two lanes, the stages, the frames processed since
`buffer` was set, and the number of quanta of silent input (`quiet`). -/
structure State where
  kernel : Option Kernel := none
  normalize : Bool := true
  hist0 : FloatArray := ⟨#[]⟩
  hist1 : FloatArray := ⟨#[]⟩
  stages : Array StageState := #[]
  frame : Nat := 0
  quiet : Nat := 0

/-- The `buffer` setter, after the checks of the context: `none` for null; else the channels, the
length and the sample rate of the buffer. The kernel is made with the normalization that
`normalize` has now; the delay lines start empty. -/
def State.setBuffer (s : State) (n : Nat) (ir : Option (Array FloatArray × Nat × Float))
    (levels : Nat := defaultLevels) : State :=
  match ir with
  | none => { normalize := s.normalize }
  | some (data, len, sr) =>
    let scale := if s.normalize then normalizationScale data len sr else 1.0
    let k := Kernel.make n data len scale levels
    { kernel := some k, normalize := s.normalize, hist0 := zeros k.histLen, hist1 := zeros k.histLen
      stages := k.stages.map StageState.init, frame := 0, quiet := k.quietMax }

/-! ## One quantum -/

/-- Frames `0` to `n - 1` are 0. -/
def isSilent (c : FloatArray) (n : Nat) : Bool :=
  iter (fun i b => b && getF c i == zeroF) n 0 true

/-- The history moved by `n` frames: the last `L - n` values, then the `n` frames of `x`. In
place: value `i` is read before it is written. -/
def shiftIn (w x : FloatArray) (n L : Nat) : FloatArray :=
  iter (fun i a => a.set! i (if i + n < L then getF a (i + n) else getF x (i + n - L))) L 0 w

/-- The transform of the last `plan.size` frames of a history of `L` frames. -/
def windowSpectrum (plan : FFT.Plan) (hist : FloatArray) (L : Nat) : FloatArray × FloatArray :=
  let N := plan.size
  FFT.forward plan (mkChan N fun i => getF hist (L - N + i)) (zeros N)

/-- Bins `fr`, `fi` (`nb` of each) written at `base` of a delay line, interleaved. -/
def putSpec (fdl : FloatArray) (base : Nat) (fr fi : FloatArray) (nb : Nat) : FloatArray :=
  iter (fun k a => (a.set! (base + 2 * k) (getF fr k)).set! (base + 2 * k + 1) (getF fi k)) nb 0 fdl

/-- `acc[k] += x[fb + k] * h[hb + k]` for the `nb` complex values. `FloatArray.get!` reads 0 out
of bounds, as `getF` does, with one bounds check instead of two (this is the inner loop). -/
@[inline] def macPart (x h : FloatArray) (fb hb nb : Nat) (acc : FloatArray) : FloatArray :=
  iter (fun k a =>
    let i := k + k
    let xi := fb + i
    let hi := hb + i
    let ar := x.get! xi
    let ai := x.get! (xi + 1)
    let br := h.get! hi
    let bi := h.get! (hi + 1)
    let a := a.set! i (a.get! i + (ar * br - ai * bi))
    a.set! (i + 1) (a.get! (i + 1) + (ar * bi + ai * br))) nb 0 acc

/-- `acc + sum over p from lo to lo + cnt - 1 of slot (head - p) of fdl * partition p of h`. -/
def mac (st : Stage) (fdl h : FloatArray) (head lo cnt : Nat) (acc : FloatArray) : FloatArray :=
  let stride := 2 * st.nb
  iter (fun p a =>
    let slot := (head + st.parts - p % st.parts) % st.parts
    macPart fdl h (slot * stride) (p * stride) st.nb a) cnt lo acc

/-- The partitions `lo` to `lo + cnt - 1` of output channel `c` added to `acc`, by the channel
configurations of the specification (module header). -/
def macOut (chans c : Nat) (st : Stage) (fdl0 fdl1 : FloatArray) (head lo cnt : Nat)
    (acc : FloatArray) : FloatArray :=
  let H (j : Nat) : FloatArray := st.spec.getD j ⟨#[]⟩
  if c == 0 then
    if chans == 4 then mac st fdl1 (H 2) head lo cnt (mac st fdl0 (H 0) head lo cnt acc)
    else mac st fdl0 (H 0) head lo cnt acc
  else
    if chans == 1 then mac st fdl1 (H 0) head lo cnt acc
    else if chans == 2 then mac st fdl1 (H 1) head lo cnt acc
    else mac st fdl1 (H 3) head lo cnt (mac st fdl0 (H 1) head lo cnt acc)

/-- The last `B` values, divided by `N`, of the inverse transform of an output spectrum (bins `0`
to `N / 2`, the rest by conjugate symmetry). -/
def outBlock (plan : FFT.Plan) (acc : FloatArray) (B : Nat) : FloatArray :=
  let N := plan.size
  let half := N / 2
  let re := mkChan N fun j => if j ≤ half then getF acc (2 * j) else getF acc (2 * (N - j))
  let im := mkChan N fun j => if j ≤ half then getF acc (2 * j + 1) else -getF acc (2 * (N - j) + 1)
  let (yr, _) := FFT.inverse plan re im
  let inv := 1.0 / N.toFloat
  mkChan B fun i => getF yr (N - B + i) * inv

/-- `y[i] += src[off + i]` for `i < n`, in place. -/
def addInto (y src : FloatArray) (off n : Nat) : FloatArray :=
  iter (fun i a => a.set! i (a.get! i + src.get! (off + i))) n 0 y

/-- The spectra of the newest window of each lane written to slot `head` of the delay lines. A
mono input has one transform, written to both. -/
def pushSpectra (k : Kernel) (st : Stage) (monoIn : Bool) (hist0 hist1 fdl0 fdl1 : FloatArray)
    (head : Nat) : FloatArray × FloatArray :=
  let base := head * 2 * st.nb
  let (f0r, f0i) := windowSpectrum st.plan hist0 k.histLen
  let fdl0 := putSpec fdl0 base f0r f0i st.nb
  let fdl1 :=
    if monoIn then putSpec fdl1 base f0r f0i st.nb
    else
      let (f1r, f1i) := windowSpectrum st.plan hist1 k.histLen
      putSpec fdl1 base f1r f1i st.nb
  (fdl0, fdl1)

/-- Stage 0 for one quantum: the new spectra into the delay lines, then the whole sum and the
inverse transform; the output is added to `y0` (and `y1`). -/
def stage0 (k : Kernel) (st : Stage) (ss : StageState) (monoIn : Bool) (outCh : Nat)
    (hist0 hist1 : FloatArray) (y0 y1 : FloatArray) : StageState × FloatArray × FloatArray :=
  match ss with
  | { fdl0, fdl1, head, acc0, acc1, out0, out1 } =>
    let head := (head + 1) % st.parts
    let (fdl0, fdl1) := pushSpectra k st monoIn hist0 hist1 fdl0 fdl1 head
    let o0 := macOut k.chans 0 st fdl0 fdl1 head 0 st.parts (zeros (2 * st.nb))
    let y0 := addInto y0 (outBlock st.plan o0 st.B) 0 k.n
    let y1 := if outCh == 1 then y1 else
      let o1 := macOut k.chans 1 st fdl0 fdl1 head 0 st.parts (zeros (2 * st.nb))
      addInto y1 (outBlock st.plan o1 st.B) 0 k.n
    ({ fdl0, fdl1, head, acc0, acc1, out0, out1 }, y0, y1)

/-- A stage after the first, for the quantum at frame `frame` (phase `φ` of its block of `r`
quanta): add slice `φ` of the output block being played; sum partition chunk `φ` into the output
spectra; at the last quantum of the block, make the next output block from the spectra, then put
the spectra of the block just completed into the delay lines (after the sum, which uses the older
ones). -/
def stageN (k : Kernel) (st : Stage) (ss : StageState) (monoIn : Bool) (outCh : Nat)
    (hist0 hist1 : FloatArray) (frame : Nat) (y0 y1 : FloatArray) :
    StageState × FloatArray × FloatArray :=
  match ss with
  | { fdl0, fdl1, head, acc0, acc1, out0, out1 } =>
    let n := k.n
    let φ := (frame / n) % st.r
    let y0 := addInto y0 out0 (φ * n) n
    let y1 := if outCh == 1 then y1 else addInto y1 out1 (φ * n) n
    let lo := φ * st.parts / st.r
    let cnt := (φ + 1) * st.parts / st.r - lo
    let acc0 := macOut k.chans 0 st fdl0 fdl1 head lo cnt acc0
    let acc1 := if outCh == 1 then acc1 else macOut k.chans 1 st fdl0 fdl1 head lo cnt acc1
    if φ + 1 == st.r then
      let out0 := outBlock st.plan acc0 st.B
      let out1 := if outCh == 1 then out1 else outBlock st.plan acc1 st.B
      let head := (head + 1) % st.parts
      let (fdl0, fdl1) := pushSpectra k st monoIn hist0 hist1 fdl0 fdl1 head
      ({ fdl0, fdl1, head, acc0 := zeros (2 * st.nb), acc1 := zeros (2 * st.nb), out0, out1 }, y0, y1)
    else ({ fdl0, fdl1, head, acc0, acc1, out0, out1 }, y0, y1)

/-- Stage `i` of the kernel run on the stage table: the entry is taken out of the table (a hole in
its place) while it runs, so that its arrays are written in place. -/
def runStage (k : Kernel) (monoIn : Bool) (outCh : Nat) (hist0 hist1 : FloatArray) (frame : Nat)
    (i : Nat) (acc : Array StageState × FloatArray × FloatArray) :
    Array StageState × FloatArray × FloatArray :=
  match acc with
  | (sts, y0, y1) =>
    match k.stages[i]?, sts[i]? with
    | some st, some ss =>
      let sts := sts.set! i StageState.hole
      let (ss, y0, y1) :=
        if i == 0 then stage0 k st ss monoIn outCh hist0 hist1 y0 y1
        else stageN k st ss monoIn outCh hist0 hist1 frame y0 y1
      (sts.set! i ss, y0, y1)
    | _, _ => (sts, y0, y1)

/-- One render quantum of `n` frames on the input block `inp` (1 or 2 channels): the new state and
the output block. -/
def step (n : Nat) (s : State) (inp : Block) : State × Block :=
  match s with
  | { kernel := none, normalize, .. } => ({ normalize }, silence 1 n)
  | { kernel := some k, normalize, hist0, hist1, stages, frame, quiet } =>
    let monoIn := inp.size ≤ 1
    let outCh := if monoIn && k.chans == 1 then 1 else 2
    let x0 := inp.getD 0 ⟨#[]⟩
    let x1 := if monoIn then x0 else inp.getD 1 ⟨#[]⟩
    let silentIn := isSilent x0 n && (monoIn || isSilent x1 n)
    if (silentIn && quiet ≥ k.quietMax) || k.n != n then
      ({ kernel := some k, normalize, hist0, hist1, stages, frame := frame + n, quiet }, silence outCh n)
    else
      let hist0 := shiftIn hist0 x0 n k.histLen
      let hist1 := shiftIn hist1 x1 n k.histLen
      match iter (runStage k monoIn outCh hist0 hist1 frame) k.stages.size 0 (stages, zeros n, zeros n) with
      | (stages, y0, y1) =>
        ({ kernel := some k, normalize, hist0, hist1, stages, frame := frame + n
           quiet := if silentIn then quiet + 1 else 0 },
         if outCh == 1 then #[y0] else #[y0, y1])

/-- One render quantum of `n` frames. `inputs` is the one input, mixed to 1 or 2 channels by the
renderer (`channelCount` 2, `clamped-max`). Returns the new state and the one output block. -/
def process (n : Nat) (s : State) (inputs : Array Block) : State × Array Block :=
  let r := step n s (inputs.getD 0 #[])
  (r.1, #[r.2])

/-- Says: the convolver has exactly one output block. Does not say: its channel count or values. -/
theorem process_shape (n : Nat) (s : State) (inputs : Array Block) :
    (process n s inputs).2.size = 1 := rfl


/-! ## Reference: the convolution sum -/

/-- `y[t] = scale * sum_{j ≤ t} h[j] x[t - j]` for `t < len`: the linear convolution by its
definition, `O(len * h.size)`. -/
def directRef (x h : FloatArray) (scale : Float) (len : Nat) : FloatArray :=
  mkChan len fun t =>
    scale * iter (fun j acc => if j ≤ t then acc + getF h j * getF x (t - j) else acc) h.size 0 0.0

private def addC (a b : FloatArray) : FloatArray := mkChan (max a.size b.size) fun i => getF a i + getF b i

/-- The output channels of the specification's channel diagrams, by the convolution sum: `xs` the
input channels (1 or 2), `ir` the IR channels (1, 2 or 4). -/
def refOut (xs ir : Array FloatArray) (scale : Float) (len : Nat) : Array FloatArray :=
  let x0 := xs.getD 0 ⟨#[]⟩
  let x1 := if xs.size ≤ 1 then x0 else xs.getD 1 ⟨#[]⟩
  let c (x : FloatArray) (j : Nat) := directRef x (ir.getD j ⟨#[]⟩) scale len
  match ir.size with
  | 1 => if xs.size ≤ 1 then #[c x0 0] else #[c x0 0, c x1 0]
  | 2 => #[c x0 0, c x1 1]
  | _ => #[addC (c x0 0) (c x1 2), addC (c x0 1) (c x1 3)]

/-! ## Tests -/

section Tests

/-- Run `q` quanta of `n` frames of the input channels `xs` (frames past their end are 0) through a
convolver with IR `ir` (sample rate 44100), and join the output blocks per channel. -/
private def runConv (n q : Nat) (xs ir : Array FloatArray) (norm : Bool := false)
    (levels : Nat := defaultLevels) : Array FloatArray :=
  let len := (ir.getD 0 ⟨#[]⟩).size
  let s0 := ({ normalize := norm } : State).setBuffer n (some (ir, len, 44100.0)) levels
  let r := iter (fun t (acc : State × Array FloatArray) =>
      let blk : Block := xs.map fun x => mkChan n fun i => getF x (t * n + i)
      let (s', out) := process n acc.1 #[blk]
      let b := out.getD 0 #[]
      let joined := Array.ofFn (n := b.size) fun c =>
        iter (fun i (a : FloatArray) => a.push (getF b[c] i)) n 0 (acc.2.getD c.1 ⟨#[]⟩)
      (s', joined)) q 0 (s0, #[])
  r.2

private def maxErr (a b : Array FloatArray) : Float :=
  if a.size != b.size then 1.0e9 else
  (Array.zip a b).foldl (fun m (x, y) =>
    iter (fun i m => let d := (getF x i - getF y i).abs; if d > m then d else m)
      (max x.size y.size) 0 m) 0.0

private def sig (len : Nat) (f : Nat → Float) : FloatArray := mkChan len f
private def xa : FloatArray := sig 40 fun i => Float.sin (0.37 * i.toFloat) + 0.1 * (i % 5).toFloat
private def xb : FloatArray := sig 40 fun i => Float.cos (0.21 * i.toFloat * i.toFloat)
private def ha (len : Nat) : FloatArray := sig len fun j => Float.exp (-0.2 * j.toFloat) * Float.cos (1.3 * j.toFloat)
private def hb (len : Nat) : FloatArray := sig len fun j => 0.5 - 0.07 * j.toFloat
private def hc (len : Nat) : FloatArray := sig len fun j => if j % 3 == 0 then 1.0 else -0.25
private def hd (len : Nat) : FloatArray := sig len fun j => Float.sin (0.9 * j.toFloat)

/-- The kernel against `refOut` over `q * n` frames: the input is 40 frames, so with `q * n > 40`
the last frames are the tail. -/
private def check (n q : Nat) (xs ir : Array FloatArray) (levels : Nat := defaultLevels) : Bool :=
  let got := runConv n q xs ir false levels
  maxErr got (refOut xs ir 1.0 (n * q)) < 1e-9

-- The stages: quanta of 128 and an IR of 72,000 frames: blocks of 128 (4 partitions), 256 and 512
-- (2 each), 1024 (69 partitions, IR frames 2048 to 72,703, past the end of the IR).
#guard stageShapes 128 72000 3 == [(128, 0, 4), (256, 512, 2), (512, 1024, 2), (1024, 2048, 69)]
#guard stageShapes 128 72000 0 == [(128, 0, 563)]
#guard stageShapes 128 500 3 == [(128, 0, 4)]
#guard stageShapes 4 64 3 == [(4, 0, 4), (8, 16, 2), (16, 32, 2)]

-- One channel in, IR of 1 channel: one output channel; IR of 1, 5, 13 and 64 frames; quanta of 4
-- and 8 frames (a 13-frame IR is not a multiple of either).
#guard [1, 5, 13, 64].all fun L => check 4 20 #[xa] #[ha L] && check 8 12 #[xa] #[ha L]
-- Uniform partitions only (`levels` 0), and stages up to blocks of 4, 8 and 16 quanta, with IRs
-- that end inside a stage, at a stage boundary and past the last doubling.
#guard [5, 64, 100].all fun L => check 4 40 #[xa] #[ha L] 0
#guard [17, 32, 33, 64, 65, 100, 129, 300].all fun L => check 4 100 #[xa] #[ha L] 2 && check 4 100 #[xa] #[ha L] 4
#guard (runConv 4 3 #[xa] #[ha 5]).size == 1
-- Stereo in, mono IR; mono in, stereo IR; stereo in, stereo IR: two output channels.
#guard check 4 20 #[xa, xb] #[ha 13]
#guard check 4 20 #[xa] #[ha 13, hb 13]
#guard check 8 10 #[xa, xb] #[ha 21, hb 21]
#guard (runConv 4 3 #[xa] #[ha 5, hb 5]).size == 2
-- True stereo (IR of 4 channels), stereo and mono input.
#guard check 4 20 #[xa, xb] #[ha 9, hb 9, hc 9, hd 9]
#guard check 8 10 #[xa] #[ha 17, hb 17, hc 17, hd 17]
-- The same configurations with several stages (IR of 150 frames, quanta of 4, `levels` 3).
#guard check 4 60 #[xa, xb] #[ha 150]
#guard check 4 60 #[xa] #[ha 150, hb 150]
#guard check 4 60 #[xa, xb] #[ha 150, hb 150]
#guard check 4 60 #[xa, xb] #[ha 150, hb 150, hc 150, hd 150]
#guard check 4 60 #[xa] #[ha 150, hb 150, hc 150, hd 150]
-- The tail: an input of 40 frames (5 quanta of 8) and an IR of 64 frames: the output goes on to
-- frame 102 and is 0 after it. After `quietMax` silent quanta the kernel skips the computation
-- (`quiet`) and the output is exactly 0.
#guard check 8 16 #[xa] #[ha 64]
#guard (let o := (runConv 8 40 #[xa] #[ha 64]).getD 0 ⟨#[]⟩
  let k := Kernel.make 8 #[ha 64] 64 1.0
  let skipFrom := 8 * (5 + k.quietMax + 1)
  skipFrom < 320 &&
  (List.range (320 - 103)).all (fun i => (getF o (103 + i)).abs < 1e-12) &&
  (List.range (320 - skipFrom)).all fun i => getF o (skipFrom + i) == 0.0)
-- Partition length 1 and 128 (the default quantum).
#guard check 1 50 #[xa] #[ha 7]
#guard check 128 2 #[xa, xb] #[ha 200, hb 200]
-- No buffer: one channel of silence.
#guard (process 4 {} #[#[xa]]).2 == #[silence 1 4]

-- calculateNormalizationScale: one sample of 1 at 44100 Hz: power 1, scale 0.00125.
#guard (normalizationScale #[sig 1 fun _ => 1.0] 1 44100.0 - 0.00125).abs < 1e-15
-- at 22050 Hz: twice that; 4 channels: half.
#guard (normalizationScale #[sig 1 fun _ => 1.0] 1 22050.0 - 0.0025).abs < 1e-15
#guard (normalizationScale #[sig 1 fun _ => 1.0, sig 1 fun _ => 1.0, sig 1 fun _ => 1.0, sig 1 fun _ => 1.0]
  1 44100.0 - 0.000625).abs < 1e-15
-- silence: power is MinPower, scale 0.00125 / 0.000125 = 10.
#guard (normalizationScale #[sig 8 fun _ => 0.0] 8 44100.0 - 10.0).abs < 1e-12
-- RMS: channel 1 of [3, 4] and channel 2 of [0, 0]: power sqrt (25 / 4) = 2.5.
#guard (normalizationScale #[sig 2 fun i => if i == 0 then 3.0 else 4.0, sig 2 fun _ => 0.0] 2 44100.0
  - 0.00125 / 2.5).abs < 1e-15
-- With normalize, the output is the convolution times the scale.
#guard (let ir := #[ha 13]
  let sc := normalizationScale ir 13 44100.0
  maxErr (runConv 4 20 #[xa] ir true) (refOut #[xa] ir sc 80) < 1e-9)

end Tests

end L4Factoidal.WebAudio.Convolver
