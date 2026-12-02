import L4Factoidal.WebAudio.FFT

/-!
# Web Audio API: the `ConvolverNode` kernel

Follows https://webaudio.github.io/web-audio-api/ , section 1.17 "The ConvolverNode Interface":
the `buffer` attribute (the impulse response, "IR"), the `normalize` attribute and the algorithm
`calculateNormalizationScale`, and "Channel Configurations for Input, Impulse Response and Output".
Stage F of https://github.com/danbri/factoidal-core/issues/1169 (audio in Foafnaut); plan:
`docs/designissues/2026-11-26-foafnaut-audio-plan.md`, section 6.

## Method

Uniform partitioned convolution by overlap-save, with the radix-2 FFT of `FFT.lean`:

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

/-- The IR in the frequency domain: for each IR channel, `parts` partitions of `nb` bins, each bin
as two values (real, imaginary), partition `p` at `2 nb p`. -/
structure Kernel where
  /-- The partition length: the render quantum size. -/
  n : Nat
  plan : FFT.Plan
  /-- `N / 2 + 1`. -/
  nb : Nat
  parts : Nat
  chans : Nat
  spec : Array FloatArray

/-- `count` zeros. -/
def zeros (count : Nat) : FloatArray := mkChan count fun _ => zeroF

/-- The bins `0` to `nb - 1` of partition `start / n` of channel `ch`, times `scale`, appended to
`acc`. -/
def partSpectrum (plan : FFT.Plan) (nb n : Nat) (ch : FloatArray) (start : Nat) (scale : Float)
    (acc : FloatArray) : FloatArray :=
  let N := plan.size
  let re := mkChan N fun i => if i < n then getF ch (start + i) * scale else zeroF
  let (fr, fi) := FFT.forward plan re (zeros N)
  iter (fun k a => (a.push (getF fr k)).push (getF fi k)) nb 0 acc

/-- The kernel of an IR (`data`: one array of `length` frames per channel) for render quanta of
`n` frames, multiplied by `scale`. -/
def Kernel.make (n : Nat) (data : Array FloatArray) (length : Nat) (scale : Float) : Kernel :=
  let n := max n 1
  let plan := FFT.Plan.make (FFT.bitsFor (2 * n))
  let nb := plan.size / 2 + 1
  let parts := max 1 ((length + n - 1) / n)
  let spec := data.map fun ch =>
    iter (fun p a => partSpectrum plan nb n ch (p * n) scale a) parts 0
      (FloatArray.emptyWithCapacity (parts * nb * 2))
  { n, plan, nb, parts, chans := data.size, spec }

/-! ## State -/

/-- The state of a `ConvolverNode`: the kernel (`none`: `buffer` is null), the `normalize`
attribute, the windows of the last `N` input frames of the two lanes, the two delay lines, the
slot of the newest spectrum, and the number of quanta of silent input (`quiet`). -/
structure State where
  kernel : Option Kernel := none
  normalize : Bool := true
  win0 : FloatArray := ⟨#[]⟩
  win1 : FloatArray := ⟨#[]⟩
  fdl0 : FloatArray := ⟨#[]⟩
  fdl1 : FloatArray := ⟨#[]⟩
  head : Nat := 0
  quiet : Nat := 0

/-- The `buffer` setter, after the checks of the context: `none` for null; else the channels, the
length and the sample rate of the buffer. The kernel is made with the normalization that
`normalize` has now; the delay lines start empty. -/
def State.setBuffer (s : State) (n : Nat) (ir : Option (Array FloatArray × Nat × Float)) : State :=
  match ir with
  | none => { normalize := s.normalize }
  | some (data, len, sr) =>
    let scale := if s.normalize then normalizationScale data len sr else 1.0
    let k := Kernel.make n data len scale
    let N := k.plan.size
    let L := k.parts * k.nb * 2
    { kernel := some k, normalize := s.normalize, win0 := zeros N, win1 := zeros N,
      fdl0 := zeros L, fdl1 := zeros L, head := 0, quiet := k.parts + 2 }

/-! ## One quantum -/

/-- Frames `0` to `n - 1` are 0. -/
def isSilent (c : FloatArray) (n : Nat) : Bool :=
  iter (fun i b => b && getF c i == zeroF) n 0 true

/-- The window moved by `n` frames: the last `N - n` values, then the `n` frames of `x`. In place:
value `i` is read before it is written. -/
def shiftIn (w x : FloatArray) (n N : Nat) : FloatArray :=
  iter (fun i a => a.set! i (if i + n < N then getF a (i + n) else getF x (i + n - N))) N 0 w

/-- Bins `fr`, `fi` (`nb` of each) written at `base` of a delay line, interleaved. -/
def putSpec (fdl : FloatArray) (base : Nat) (fr fi : FloatArray) (nb : Nat) : FloatArray :=
  iter (fun k a => (a.set! (base + 2 * k) (getF fr k)).set! (base + 2 * k + 1) (getF fi k)) nb 0 fdl

/-- `acc[k] += x[fb + k] * h[hb + k]` for the `nb` complex values. -/
@[inline] def macPart (x h : FloatArray) (fb hb nb : Nat) (acc : FloatArray) : FloatArray :=
  iter (fun k a =>
    let i := 2 * k
    let ar := getF x (fb + i)
    let ai := getF x (fb + i + 1)
    let br := getF h (hb + i)
    let bi := getF h (hb + i + 1)
    let a := a.set! i (getF a i + (ar * br - ai * bi))
    a.set! (i + 1) (getF a (i + 1) + (ar * bi + ai * br))) nb 0 acc

/-- `acc + sum_p slot (head - p) of fdl * partition p of h`. -/
def mac (k : Kernel) (fdl h : FloatArray) (head : Nat) (acc : FloatArray) : FloatArray :=
  let stride := 2 * k.nb
  iter (fun p a =>
    let slot := (head + k.parts - p) % k.parts
    macPart fdl h (slot * stride) (p * stride) k.nb a) k.parts 0 acc

/-- The `n` output frames of an output spectrum (bins `0` to `N / 2`): the full spectrum by
conjugate symmetry, the inverse transform, the last `n` values divided by `N`. -/
def outBlock (k : Kernel) (acc : FloatArray) (n : Nat) : FloatArray :=
  let N := k.plan.size
  let half := N / 2
  let re := mkChan N fun j => if j ≤ half then getF acc (2 * j) else getF acc (2 * (N - j))
  let im := mkChan N fun j => if j ≤ half then getF acc (2 * j + 1) else -getF acc (2 * (N - j) + 1)
  let (yr, _) := FFT.inverse k.plan re im
  let inv := 1.0 / N.toFloat
  mkChan n fun i => getF yr (N - n + i) * inv

/-- One render quantum of `n` frames on the input block `inp` (1 or 2 channels): the new state and
the output block. -/
def step (n : Nat) (s : State) (inp : Block) : State × Block :=
  match s with
  | { kernel := none, normalize, .. } => ({ normalize }, silence 1 n)
  | { kernel := some k, normalize, win0, win1, fdl0, fdl1, head, quiet } =>
    let monoIn := inp.size ≤ 1
    let outCh := if monoIn && k.chans == 1 then 1 else 2
    let x0 := inp.getD 0 ⟨#[]⟩
    let x1 := if monoIn then x0 else inp.getD 1 ⟨#[]⟩
    let silentIn := isSilent x0 n && (monoIn || isSilent x1 n)
    if (silentIn && quiet ≥ k.parts + 2) || k.n != n then
      ({ kernel := some k, normalize, win0, win1, fdl0, fdl1, head, quiet }, silence outCh n)
    else
      let N := k.plan.size
      let stride := 2 * k.nb
      let head := (head + 1) % k.parts
      let base := head * stride
      let win0 := shiftIn win0 x0 n N
      let win1 := shiftIn win1 x1 n N
      let (f0r, f0i) := FFT.forward k.plan win0 (zeros N)
      let fdl0 := putSpec fdl0 base f0r f0i k.nb
      let fdl1 :=
        if monoIn then putSpec fdl1 base f0r f0i k.nb
        else
          let (f1r, f1i) := FFT.forward k.plan win1 (zeros N)
          putSpec fdl1 base f1r f1i k.nb
      let H (c : Nat) : FloatArray := k.spec.getD c ⟨#[]⟩
      let acc0 := zeros stride
      let o0 := if k.chans == 4 then mac k fdl1 (H 2) head (mac k fdl0 (H 0) head acc0)
        else mac k fdl0 (H 0) head acc0
      let out0 := outBlock k o0 n
      let st : State := { kernel := some k, normalize, win0, win1, fdl0, fdl1, head
                          quiet := if silentIn then quiet + 1 else 0 }
      if outCh == 1 then (st, #[out0])
      else
        let o1 :=
          if k.chans == 1 then mac k fdl1 (H 0) head acc0
          else if k.chans == 2 then mac k fdl1 (H 1) head acc0
          else mac k fdl1 (H 3) head (mac k fdl0 (H 1) head acc0)
        (st, #[out0, outBlock k o1 n])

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
private def runConv (n q : Nat) (xs ir : Array FloatArray) (norm : Bool := false) :
    Array FloatArray :=
  let len := (ir.getD 0 ⟨#[]⟩).size
  let s0 := ({ normalize := norm } : State).setBuffer n (some (ir, len, 44100.0))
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
private def check (n q : Nat) (xs ir : Array FloatArray) : Bool :=
  let got := runConv n q xs ir
  maxErr got (refOut xs ir 1.0 (n * q)) < 1e-9

-- One channel in, IR of 1 channel: one output channel; IR of 1, 5, 13 and 64 frames; quanta of 4
-- and 8 frames (a 13-frame IR is not a multiple of either).
#guard [1, 5, 13, 64].all fun L => check 4 20 #[xa] #[ha L] && check 8 12 #[xa] #[ha L]
#guard (runConv 4 3 #[xa] #[ha 5]).size == 1
-- Stereo in, mono IR; mono in, stereo IR; stereo in, stereo IR: two output channels.
#guard check 4 20 #[xa, xb] #[ha 13]
#guard check 4 20 #[xa] #[ha 13, hb 13]
#guard check 8 10 #[xa, xb] #[ha 21, hb 21]
#guard (runConv 4 3 #[xa] #[ha 5, hb 5]).size == 2
-- True stereo (IR of 4 channels), stereo and mono input.
#guard check 4 20 #[xa, xb] #[ha 9, hb 9, hc 9, hd 9]
#guard check 8 10 #[xa] #[ha 17, hb 17, hc 17, hd 17]
-- The tail: an input of 40 frames (5 quanta of 8) and an IR of 64 frames (8 partitions): the
-- output goes on to frame 102 and is 0 after it. From quantum 15 on (10 silent quanta, `P + 2`)
-- the kernel skips the computation (`quiet`) and the output is exactly 0.
#guard check 8 16 #[xa] #[ha 64]
#guard (let o := (runConv 8 30 #[xa] #[ha 64]).getD 0 ⟨#[]⟩
  (List.range (240 - 103)).all (fun i => (getF o (103 + i)).abs < 1e-12) &&
  (List.range (240 - 120)).all fun i => getF o (120 + i) == 0.0)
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
