/-
# Web Audio API: rendering one render quantum

Follows https://webaudio.github.io/web-audio-api/ , section "Rendering an Audio Graph" (the
algorithm "process a render quantum"), section 1.6.3 "Computation of Value" of `AudioParam`,
the `AudioNode` channel rules, and `AudioDestinationNode`.

Stage B of https://github.com/danbri/factoidal-core/issues/1169 (audio in Foafnaut); plan:
`docs/designissues/2026-11-26-foafnaut-audio-plan.md`, sections 4 and 9.

## What one quantum does (`renderQuantumWith`)

1. The ordered steps come from `Graph.order` (`Plan.of`): a `DelayNode` in a cycle is split into
   a `delayRead` step and a `delayWrite` step that share one `DelayState`; a muted node outputs
   silence and is not processed.
2. For each step, in order:
   * for each `AudioParam` of the node: the intrinsic values for the quantum (`Automation.fill`,
     a-rate: `n` values; k-rate: the value at the first frame), plus the sum of the connections
     to the parameter, each down-mixed to mono (`Mix.mixInput` with 1 channel, `speakers`;
     k-rate: the first frame of the sum); NaN is replaced by the default value; the result is
     clamped to the nominal range (`paramComputedValue`);
   * for each input: the connections are mixed to `computedNumberOfChannels` (`Mix.computedChannels`,
     `Mix.mixInput`); an input with no connection is silent;
   * the kernel of the node type runs (`runKernel`) and its outputs are stored.
3. The mixed input of the destination node is the output of the quantum (restricted to the
   channel count of the destination and to `n` frames).
4. The current frame advances by `n`.

## Split delay

The `delayRead` step runs the delay kernel on a silent input and keeps only its output. The
kernel reads, for a node in a cycle, at least one render quantum back (`minFrames = n`), so
the samples read are all from earlier quanta and do not depend on the input of this quantum. The
`delayWrite` step runs the kernel on the real input and keeps only the new state. The
`delayTime` parameter of a split delay is used by the `delayRead` step, and `Graph.order` puts
every source of `delayTime` before that step (`Graph.paramDstStep`), so the reader sees all of
them (a source that is on a cycle with the reader is muted and contributes silence). The
`delayWrite` step also computes the parameters; its kernel run does not use them for the new state.

## Node types with their own kernel file

`Oscillator.lean` (`oscProcess`, `OscState`), `Filters.lean` (`biquadProcess`, `BiquadState`) and
`Buffer.lean` (`Buffer.process`, `SourceConfig`, `SourceState`) and `Convolver.lean`
(`Convolver.process`, `Convolver.State`; no `AudioParam`, channel count 2, `clamped-max`) are called by `runKernel` without
change. Their `AudioParam`s are the rows of `paramSpecs`: OscillatorNode `frequency` (default 440,
-Nyquist to Nyquist) and `detune` (default 0, plus or minus 1200 log2 of the largest binary32
value), both a-rate; BiquadFilterNode `frequency` (350, 0 to Nyquist), `detune`, `Q` (1, plus or
minus the largest binary32), `gain` (0, up to 40 log10 of the largest binary32), all a-rate;
AudioBufferSourceNode `playbackRate` (1) and `detune` (0), both k-rate, both with the nominal range
of the largest binary32 value in each direction (Web Audio API 1.1; WPT `audioparam-nominal-range.html`).

## Proved

`renderQuantum_frame`, `renderQuantum_shape`, `renderQuantum_graph`, `renderQuantum_nodes_size`:
structural statements (counts, sizes, the graph is not changed). Every statement about a sample
value is a `#guard` here or in `Context.lean`.

## Not done

* Control messages are applied by `Context.lean` between quanta, not inside the quantum; for an
  `OfflineAudioContext` this is what the specification describes (the queue is empty while
  rendering).
* `automationRate` of a parameter is a field (`ParamSpec.aRate`) with no setter here.
* The mixing of stored delay samples when the input channel count changes (see `Kernels`).
* The `AudioListener` and `AudioWorklet` messages.
-/
import L4Factoidal.WebAudio.Mix
import L4Factoidal.WebAudio.Automation
import L4Factoidal.WebAudio.Kernels
import L4Factoidal.WebAudio.Graph
import L4Factoidal.WebAudio.Oscillator
import L4Factoidal.WebAudio.Filters
import L4Factoidal.WebAudio.Buffer
import L4Factoidal.WebAudio.Convolver

namespace L4Factoidal.WebAudio.Render

open L4Factoidal.WebAudio
open L4Factoidal.WebAudio.Kernels (Block mkChan silence getF)

/-! ## Node settings -/

/-- `channelCount`, `channelCountMode` and `channelInterpretation` of a node. -/
structure ChannelSettings where
  count : Nat
  mode : Mix.CountMode
  interp : Mix.Interpretation
  deriving Repr

/-- Default channel settings of each node type (the "Channel count", "ChannelCountMode" and
"ChannelInterpretation" lines of each interface). The destination's count is set by the context. -/
def chanDefaults (destChannels : Nat) : Graph.Kind → ChannelSettings
  | .destination => ⟨destChannels, .explicit, .speakers⟩
  | .stereoPanner => ⟨2, .clampedMax, .speakers⟩
  | .convolver => ⟨2, .clampedMax, .speakers⟩
  | .splitter n => ⟨n, .explicit, .discrete⟩
  | .merger _ => ⟨1, .explicit, .speakers⟩
  | _ => ⟨2, .max, .speakers⟩

/-- The largest finite binary32 value: `most-positive-single-float`, the nominal range of a
parameter that has no smaller one. -/
def floatMax : Float := 3.4028234663852886e38

/-- Default value, nominal range and rate of an `AudioParam`. -/
structure ParamSpec where
  defaultValue : Float
  minValue : Float
  maxValue : Float
  /-- `true`: a-rate; `false`: k-rate. -/
  aRate : Bool
  deriving Repr

/-- The state of an `AudioParam`: its constants and its automation event list. -/
structure ParamState where
  spec : ParamSpec
  timeline : Automation.Timeline := ⟨[]⟩

/-- Nominal range limit of `detune`: `1200 * log2 (most-positive-single-float)` (about 153600). -/
def detuneMax : Float := 1200.0 * Float.log2 floatMax

/-- Upper nominal bound of the `gain` of a `BiquadFilterNode`: `40 * log10 (most-positive-single-float)`
evaluated in single precision, as WPT `audioparam-nominal-range.html` states it
(`fround (40 * fround (log10 FLT_MAX))`): `log10 FLT_MAX` is rounded to binary32 first, then the
product is. The result is 1541.273681640625. -/
def biquadGainMax : Float :=
  (40.0 * (Float.log10 floatMax).toFloat32.toFloat).toFloat32.toFloat

#guard biquadGainMax == 1541.273681640625

/-- A parameter of a node type of `Kind.other` (no kernel here). -/
def placeholderParam (d : Float) : ParamSpec := ⟨d, -floatMax, floatMax, true⟩

/-- The normalized built-in sine wave, computed once, at its first use (the FFT of the
normalization; `Oscillator.builtinWaveCached`). -/
def sineWave (_ : Unit := ()) : Oscillator.PeriodicWave := Oscillator.builtinWaveCached .sine

/-- The `AudioParam`s of each node type, in the order of `Graph.Kind.numParams`: Gain `gain`;
ConstantSource `offset`; Delay `delayTime` (nominal range 0 to `maxDelayTime`); StereoPanner `pan`
(-1 to 1); Oscillator, BiquadFilter and AudioBufferSource as in the module comment; all a-rate
except the two of the AudioBufferSource. One table. `sampleRate` gives the Nyquist frequency. -/
def paramSpecs (k : Graph.Kind) (maxDelayTime sampleRate : Float) : Array ParamSpec :=
  match k with
  | .gain => #[⟨1.0, -floatMax, floatMax, true⟩]
  | .constantSource => #[⟨1.0, -floatMax, floatMax, true⟩]
  | .delay => #[⟨0.0, 0.0, maxDelayTime, true⟩]
  | .stereoPanner => #[⟨0.0, -1.0, 1.0, true⟩]
  | .oscillator =>
    #[⟨440.0, -(sampleRate / 2.0), sampleRate / 2.0, true⟩, ⟨0.0, -detuneMax, detuneMax, true⟩]
  | .bufferSource =>
    #[⟨1.0, -floatMax, floatMax, false⟩, ⟨0.0, -floatMax, floatMax, false⟩]
  | .biquad =>
    #[⟨350.0, 0.0, sampleRate / 2.0, true⟩, ⟨0.0, -detuneMax, detuneMax, true⟩,
      ⟨1.0, -floatMax, floatMax, true⟩, ⟨0.0, -floatMax, biquadGainMax, true⟩]
  | .other _ _ _ p => Array.replicate p (placeholderParam 0.0)
  | _ => #[]

/-- The state a node keeps between quanta, by node type. -/
inductive KState where
  /-- Gain, StereoPanner, Splitter, Merger, destination: no state. -/
  | none
  | const (s : Kernels.ConstState)
  /-- The delay line and `maxDelayTime` (the nominal range of `delayTime`). -/
  | delay (s : Kernels.DelayState) (maxDelayTime : Float)
  /-- OscillatorNode (`Oscillator.lean`). -/
  | osc (s : Oscillator.OscState)
  /-- BiquadFilterNode (`Filters.lean`). -/
  | biquad (s : Filters.BiquadState)
  /-- AudioBufferSourceNode (`Buffer.lean`): the attributes read on each block, the playback state,
  and whether `buffer` was set to a non-null value (a second non-null value is
  `InvalidStateError`). -/
  | buf (cfg : Buffer.SourceConfig) (s : Buffer.SourceState) (bufferSet : Bool)
  /-- ConvolverNode (`Convolver.lean`): the prepared impulse response and the delay lines. -/
  | conv (s : Convolver.State)

/-- One node: channel settings, `AudioParam`s, kernel state. -/
structure Node where
  chan : ChannelSettings
  params : Array ParamState
  ks : KState

/-- A new node of type `k`. `maxDelayTime` is used by a `delay` only. -/
def Node.new (k : Graph.Kind) (destChannels : Nat) (sampleRate : Float)
    (maxDelayTime : Float := 1.0) (quantum : Nat := 0) : Node :=
  { chan := chanDefaults destChannels k
    params := (paramSpecs k maxDelayTime sampleRate).map (fun s => { spec := s })
    ks := match k with
      | .constantSource => .const {}
      | .delay => .delay (Kernels.DelayState.init maxDelayTime sampleRate 1 0 quantum) maxDelayTime
      | .oscillator => .osc { sampleRate, type := .sine, wave := sineWave () }
      | .bufferSource => .buf {} { sampleRate } false
      | .biquad => .biquad { type := .lowpass, sampleRate }
      | .convolver => .conv {}
      | _ => .none }

/-! ## State of one context -/

/-- A context: the graph, one `Node` per `NodeId` of the graph, the sample rate, the current frame
(`[[current frame]]`), the render quantum size `n` (`[[render quantum size]]`), and the id of the
destination node. -/
structure State where
  graph : Graph.Graph
  nodes : Array Node
  sampleRate : Float
  frame : Nat
  quantum : Nat
  dest : Nat

/-- The context with only a destination node (id 0) of `destChannels` channels. -/
def State.init (sampleRate : Float) (destChannels : Nat) (quantum : Nat := 128) : State :=
  { graph := (Graph.Graph.empty.addNode .destination).1
    nodes := #[Node.new .destination destChannels sampleRate]
    sampleRate, frame := 0, quantum, dest := 0 }

/-- Add a node of type `k` to the graph and to the node table; returns the new id. -/
def State.addNode (st : State) (k : Graph.Kind) (maxDelayTime : Float := 1.0) : State × Nat :=
  let (g, id) := st.graph.addNode k
  let dc := (st.nodes[st.dest]?.map (·.chan.count)).getD 1
  ({ st with graph := g, nodes := st.nodes.push (Node.new k dc st.sampleRate maxDelayTime st.quantum) }, id)

/-- Number of channels of the destination (the channel count of the output of a quantum). -/
def destChannels (st : State) : Nat := (st.nodes[st.dest]?.map (·.chan.count)).getD 0

/-! ## The plan: the order of the steps, computed once per graph -/

/-- The ordered steps, the muted nodes, which nodes are delays in a cycle, and for each node the
connections to it (in the graph's order), so that a quantum does not search all the connections
of the graph for each node. -/
structure Plan where
  steps : List Graph.Step
  muted : List Nat
  cycleDelay : Array Bool
  /-- Entry `id`: the audio connections whose `dst` is `id` (`inEdgesOf`). -/
  inEdges : Array (List Graph.Edge) := #[]
  /-- Entry `id`: the parameter connections whose `dst` is `id` (`inParamEdgesOf`). -/
  inParamEdges : Array (List Graph.ParamEdge) := #[]
  /-- A node that is not actively processing is not computed (`idleOut`). False only to compare
  with the computation of every node (tests and `webaudio-voices`). -/
  skipIdle : Bool := true

/-- The elements of `es` whose `key` is `id`, for each `id` in `0 .. n - 1`, in the order of `es`:
one pass over `es` (`bucketBy_eq`), not one for each `id`
(https://github.com/danbri/factoidal-core/issues/1384). -/
def bucketBy {β : Type} (n : Nat) (key : β → Nat) (es : List β) : Array (List β) :=
  es.foldr (fun e acc => acc.modify (key e) (e :: ·)) (Array.replicate n [])

theorem bucketBy_size {β : Type} (n : Nat) (key : β → Nat) (es : List β) :
    (bucketBy n key es).size = n := by
  induction es with
  | nil => simp [bucketBy]
  | cons e es ih => simpa [bucketBy, List.foldr] using ih

/-- Says: `bucketBy` gives, for each `id`, the filter of `es` by `key e == id`. Does not say:
anything about the cost. -/
theorem bucketBy_eq {β : Type} (n : Nat) (key : β → Nat) (es : List β) :
    bucketBy n key es = (Array.range n).map fun id => es.filter (fun e => key e == id) := by
  apply Array.ext
  · simp [bucketBy_size]
  · intro i h1 h2
    simp only [Array.getElem_map, Array.getElem_range]
    induction es with
    | nil => simp [bucketBy]
    | cons e es ih =>
      have hs : i < (bucketBy n key es).size := by
        rw [bucketBy_size]; rw [bucketBy_size] at h1; exact h1
      have := ih hs (by simp only [Array.size_map, Array.size_range] at h2 ⊢; exact h2)
      simp only [bucketBy, List.foldr] at this ⊢
      rw [Array.getElem_modify, this]
      by_cases hk : key e = i
      · simp [hk]
      · simp [hk]

/-- The audio connections to each node `0 .. n - 1`, in the order of `es` (`inEdgesOf_eq`). -/
def inEdgesOf (n : Nat) (es : List Graph.Edge) : Array (List Graph.Edge) :=
  bucketBy n (·.dst) es

theorem inEdgesOf_eq (n : Nat) (es : List Graph.Edge) :
    inEdgesOf n es = (Array.range n).map fun id => es.filter (fun e => e.dst == id) :=
  bucketBy_eq n _ es

/-- The parameter connections to each node `0 .. n - 1`, in the order of `es`
(`inParamEdgesOf_eq`). -/
def inParamEdgesOf (n : Nat) (es : List Graph.ParamEdge) : Array (List Graph.ParamEdge) :=
  bucketBy n (·.dst) es

theorem inParamEdgesOf_eq (n : Nat) (es : List Graph.ParamEdge) :
    inParamEdgesOf n es = (Array.range n).map fun id => es.filter (fun e => e.dst == id) :=
  bucketBy_eq n _ es

/-- The plan of a graph (`Graph.order`, computed by `Graph.orderFast`, which gives the same
value: `Plan.of_order`). -/
def Plan.of (g : Graph.Graph) : Plan :=
  let o := Graph.orderFast g
  -- `Graph.isCycleDelay g`, with the cycle test made once (`Graph.cycleTest_eq`)
  let ocd := Graph.cycleTest (Graph.depEdges g)
  { steps := o.steps, muted := o.muted
    cycleDelay := (Array.range g.kinds.size).map (fun i =>
      decide (g.kinds[i]? = some Graph.Kind.delay) && ocd.test i)
    inEdges := inEdgesOf g.kinds.size g.edges
    inParamEdges := inParamEdgesOf g.kinds.size g.paramEdges }

/-- Says: the steps and the muted nodes of the plan are those of `Graph.order`. Does not say:
anything about the cost of computing them. -/
theorem Plan.of_order (g : Graph.Graph) :
    (Plan.of g).steps = (Graph.order g).steps ∧ (Plan.of g).muted = (Graph.order g).muted := by
  simp [Plan.of, Graph.orderFast_eq]

/-- Says: entry `i` of the plan's `cycleDelay` is `Graph.isCycleDelay g i`. Does not say: anything
about the cost. -/
theorem Plan.of_cycleDelay (g : Graph.Graph) :
    (Plan.of g).cycleDelay = (Array.range g.kinds.size).map (fun i => Graph.isCycleDelay g i) := by
  simp [Plan.of, Graph.cycleTest_eq, Graph.isCycleDelay]

/-! ## Values of one quantum -/

/-- `paramComputedValue`: NaN is replaced by the default value, then the value is clamped to the
nominal range. -/
def finalValue (s : ParamSpec) (x : Float) : Float :=
  let y := if x.isNaN then s.defaultValue else x
  let z := if y < s.minValue then s.minValue else if y > s.maxValue then s.maxValue else y
  -- the computed value of a parameter is a binary32 value (WPT k-rate-audiobuffersource-connections.html
  -- compares an automation with a connected signal exactly)
  z.toFloat32.toFloat

/-- The block of output `out` of node `src`, or one mono channel of silence when the node has not
produced it (a muted node, or a node that comes later in the order). -/
def srcBlock (outs : Array (Array Block)) (n src out : Nat) : Block :=
  (outs.getD src #[]).getD out (silence 1 n)

/-- The values of a parameter for one quantum, as the kernels read them: `n` values if a-rate, one
value if k-rate. `inputSum` is the sum of the parameter's connections mixed down to mono (empty
when nothing is connected). -/
def paramValues (n : Nat) (sampleRate : Float) (frame : Nat) (p : ParamState)
    (inputSum : FloatArray) : FloatArray :=
  let cnt := if p.spec.aRate then n else 1
  match (if inputSum.size == 0 then Automation.fillConst p.timeline p.spec.defaultValue frame sampleRate
         else none) with
  -- constant over the quantum and nothing connected: one value (every kernel reads a one-value
  -- array as constant over the block, `Kernels.paramAt`), not `cnt` equal ones
  | some v => ⟨#[finalValue p.spec (v + Kernels.zeroF)]⟩
  | none =>
    -- unboxed (`Automation.fillF`), and made in one pass (`mkChan_mapIdx`): the values of
    -- `⟨(Automation.fill ..).mapIdx fun i v => finalValue p.spec (v + getF inputSum i)⟩`
    let intr := Automation.fillF p.timeline p.spec.defaultValue frame cnt sampleRate
    mkChan intr.size fun i => finalValue p.spec (getF intr i + getF inputSum i)

/-- Says: a channel made from the values of `a` (`getF a i` at frame `i`) holds the values of
`a.data.mapIdx`. So `paramValues` gives the values of `Automation.fill` mapped by `finalValue`
(`Automation.fillF_data`). Does not say: anything about the values of `f`. -/
theorem mkChan_mapIdx (a : FloatArray) (f : Nat → Float → Float) :
    mkChan a.size (fun i => f i (getF a i)) = ⟨a.data.mapIdx f⟩ := by
  have hs : (mkChan a.size (fun i => f i (getF a i))).data.size = a.data.size := by
    have := Kernels.mkChan_size a.size (fun i => f i (getF a i))
    simpa [FloatArray.size] using this
  cases hm : mkChan a.size (fun i => f i (getF a i)) with
  | mk d =>
    congr 1
    rw [hm] at hs
    apply Array.ext
    · simpa using hs
    · intro i h1 h2
      have hg := Buffer.getF_mkChan a.size (fun i => f i (getF a i)) i
      rw [hm] at hg
      have hi : i < a.size := by simpa [FloatArray.size] using h2
      simp only [hi, if_true] at hg
      simp only [getF, FloatArray.size, show i < d.size from h1, if_true, show i < a.data.size from by simpa using h2] at hg
      simp only [Array.getElem_mapIdx]
      simpa [FloatArray.get!, FloatArray.get, Array.getD, h1, show i < a.data.size from by simpa using h2] using hg

/-! ## Counts of the kernels of a quantum

Counts by context time, not by wall time, so they do not depend on the load of the machine
(https://github.com/danbri/factoidal-core/issues/1384: the cost of one quantum grows with page
time). `renderQuantumCounts` gives them for one quantum; `RenderSide` sums them by second of
context time. -/

/-- The slot of a node type in `Counts.computed` and `Counts.idle` (`kindSlotNames`). -/
def kindSlot : Graph.Kind → Nat
  | .destination => 0
  | .gain => 1
  | .constantSource => 2
  | .oscillator => 3
  | .bufferSource => 4
  | .delay => 5
  | .biquad => 6
  | .stereoPanner => 7
  | .convolver => 8
  | .splitter _ => 9
  | .merger _ => 10
  | .other _ _ _ _ => 11

/-- The names of the slots of `kindSlot`, in order. -/
def kindSlotNames : Array String :=
  #["destination", "gain", "constantSource", "oscillator", "bufferSource", "delay", "biquad",
    "stereoPanner", "convolver", "splitter", "merger", "other"]

theorem kindSlot_lt (k : Graph.Kind) : kindSlot k < kindSlotNames.size := by
  cases k <;> simp [kindSlot, kindSlotNames]

/-- What the steps of one or more quanta did. -/
structure Counts where
  /-- Quanta counted. -/
  quanta : Nat := 0
  /-- Kernel runs (`runKernel`), by `kindSlot`. A delay in a cycle counts two (`delayRead` and
  `delayWrite`). -/
  computed : Array Nat := Array.replicate 12 0
  /-- Nodes left out by `idleOut` (not actively processing), by `kindSlot`. -/
  idle : Array Nat := Array.replicate 12 0
  /-- `AudioBufferSourceNode`s at the end of the quantum: not started, playing, ended
  (`SourceState.started`, `SourceState.finished`). -/
  bufNotStarted : Nat := 0
  bufPlaying : Nat := 0
  bufEnded : Nat := 0
  /-- `BiquadFilterNode`s computed with no input from a node that is actively processing (their
  output is only the tail of earlier input). -/
  biquadTail : Nat := 0
  /-- Events of the automation timelines of the parameters of the computed nodes: the length of
  each list that `paramValues` reads. -/
  paramEvents : Nat := 0
  /-- Quanta rendered with no walk of the plan (`renderSilent`: no node actively processing). -/
  skipped : Nat := 0
  deriving Inhabited

/-- The sum of two counts. -/
def Counts.add (a b : Counts) : Counts :=
  { quanta := a.quanta + b.quanta
    computed := (Array.range 12).map fun i => a.computed.getD i 0 + b.computed.getD i 0
    idle := (Array.range 12).map fun i => a.idle.getD i 0 + b.idle.getD i 0
    bufNotStarted := a.bufNotStarted + b.bufNotStarted
    bufPlaying := a.bufPlaying + b.bufPlaying
    bufEnded := a.bufEnded + b.bufEnded
    biquadTail := a.biquadTail + b.biquadTail
    paramEvents := a.paramEvents + b.paramEvents
    skipped := a.skipped + b.skipped }

/-- All kernel runs. -/
def Counts.computedAll (c : Counts) : Nat := c.computed.foldl (· + ·) 0

/-- All nodes left out. -/
def Counts.idleAll (c : Counts) : Nat := c.idle.foldl (· + ·) 0

/-- Count one kernel run of a node of type `k`. -/
@[inline] def Counts.ran (c : Counts) (k : Graph.Kind) (events : Nat) : Counts :=
  { c with computed := c.computed.modify (kindSlot k) (· + 1), paramEvents := c.paramEvents + events }

/-- Count one node of type `k` left out. -/
@[inline] def Counts.left (c : Counts) (k : Graph.Kind) : Counts :=
  { c with idle := c.idle.modify (kindSlot k) (· + 1) }

/-- Count the state of a buffer source after the quantum (other states: no change). -/
@[inline] def Counts.source (c : Counts) : KState → Counts
  | .buf _ s _ =>
    if !s.started then { c with bufNotStarted := c.bufNotStarted + 1 }
    else if s.finished then { c with bufEnded := c.bufEnded + 1 }
    else { c with bufPlaying := c.bufPlaying + 1 }
  | _ => c

/-- The automation events of the parameters of a node. -/
def paramEventCount (node : Node) : Nat :=
  node.params.foldl (fun a p => a + p.timeline.events.length) 0

/-- Accumulator over the steps of one quantum. `active`: entry `id` is false when node `id` is not
actively processing in this quantum (`idleOut`, or an `AudioBufferSourceNode` before its start), or
has not been processed yet; the output of such a node is one channel of silence (or no output, read
as that by `srcBlock`). `quiet`: that output, made once per quantum and shared by the nodes that
`idleOut` answers. -/
structure Acc where
  nodes : Array Node
  outs : Array (Array Block)
  destIn : Block
  active : Array Bool := #[]
  quiet : Array Block := #[]
  /-- What the steps did (`Counts`). -/
  counts : Counts := { quanta := 1 }

/-- The connections of `es` to input `j` of node `id` are those of the connections to `id` (`es`
filtered on `dst`) to input `j`: `nodeInputs` reads them from the plan. -/
theorem filter_dst_inp (es : List Graph.Edge) (id j : Nat) :
    (es.filter (fun e => e.dst == id)).filter (fun e => e.inp == j) =
      es.filter (fun e => e.dst == id && e.inp == j) := by
  rw [List.filter_filter]; congr 1; funext e; exact Bool.and_comm _ _

theorem filter_dst_param (es : List Graph.ParamEdge) (id j : Nat) :
    (es.filter (fun e => e.dst == id)).filter (fun e => e.param == j) =
      es.filter (fun e => e.dst == id && e.param == j) := by
  rw [List.filter_filter]; congr 1; funext e; exact Bool.and_comm _ _

/-- Says: for a node of the graph, the plan's connections to it are those of the graph. So
`nodeInputs` and `nodeParams` with the plan of `Plan.of` read the connections that a search of
the graph finds (`filter_dst_inp`, `filter_dst_param`). Does not say: anything for a plan of
another graph. -/
theorem Plan.of_inEdges (g : Graph.Graph) (id : Nat) (h : id < g.kinds.size) :
    (Plan.of g).inEdges.getD id [] = g.edges.filter (fun e => e.dst == id) ∧
    (Plan.of g).inParamEdges.getD id [] = g.paramEdges.filter (fun e => e.dst == id) := by
  simp [Plan.of, inEdgesOf_eq, inParamEdgesOf_eq, Array.getD, h]

/-- The values of the parameters of node `id` at this point of the quantum. -/
def nodeParams (st : State) (pl : Plan) (acc : Acc) (id : Nat) (node : Node) : Array FloatArray :=
  let n := st.quantum
  let toNode := pl.inParamEdges.getD id []
  node.params.mapIdx fun j p =>
    let conns := (toNode.filter (fun e => e.param == j)).map
      (fun e => srcBlock acc.outs n e.src e.out)
    let sum : FloatArray :=
      if conns.isEmpty then ⟨#[]⟩ else (Mix.mixInput .speakers 1 conns n).getD 0 ⟨#[]⟩
    paramValues n st.sampleRate st.frame p sum

/-- The mixed input blocks of node `id`: one block per input, each mixed to the node's
`computedNumberOfChannels`. -/
def nodeInputs (st : State) (pl : Plan) (acc : Acc) (id : Nat) (node : Node) (numInputs : Nat) :
    Array Block :=
  let n := st.quantum
  -- With `skipIdle`, a connection from a node that is not actively processing is left out: its
  -- output is one channel of silence (`Acc`), which adds no channel to `computedChannels` (its
  -- base is 1) and adds +0.0 or -0.0 to sums that start at +0.0 and so are never -0.0: the
  -- mixed blocks are the same, bit for bit. A bus of many voices mixes only the voices that sound.
  let toNode := if pl.skipIdle then (pl.inEdges.getD id []).filter (fun e => acc.active.getD e.src true)
    else pl.inEdges.getD id []
  Array.ofFn (n := numInputs) fun j =>
    let conns := (toNode.filter (fun e => e.inp == j.1)).map
      (fun e => srcBlock acc.outs n e.src e.out)
    let toCh := Mix.computedChannels node.chan.mode node.chan.count (conns.map (·.size))
    Mix.mixInput node.chan.interp toCh conns n

/-- `2^-126`, the smallest positive normal binary32 number: the level below which the Web Audio API
1.1 counts the output of a `DelayNode` in a cycle as no longer actively processing (section 1.5.3:
"A DelayNode in a cycle is actively processing only when the absolute value of any output sample for
the current render quantum is greater than or equal to 2^-126"). Used here for the tail of a
`BiquadFilterNode`, whose interface table says: "Since this is an IIR filter, the filter produces
non-zero input forever, but in practice, this can be limited after some finite time where the
output is sufficiently close to zero. The actual time depends on the filter coefficients." The
level is about 758 dB below full scale (1.0); the output is binary32, and a value of this size is a
subnormal number there. -/
@[noinline] def tailLevel : Float := 1.1754943508222875e-38

#guard tailLevel == Float.pow 2.0 (-126.0)

/-- A channel of a biquad's state whose past values are not all below `tailLevel` (`2^-126`, the
level of section 1.5.3 for a `DelayNode` in a cycle; see `tailLevel`). -/
def chanLive (c : Filters.BiquadChan) : Bool :=
  !(c.x1.abs < tailLevel && c.x2.abs < tailLevel && c.y1.abs < tailLevel && c.y2.abs < tailLevel)

/-- The input of a biquad, up-mixed (by the node's `channelInterpretation`) to the channel count of
its state while a channel beyond the input's count still has a tail. Web Audio API 1.1, section
4.3, "Implication of tail-time on input and output channel count": "When there is a decrease in
input channel count, the change in output channel count MUST happen when the input that was
received with greater channel count no longer affects the output." Before 2026-12-04 the kernel
dropped the state of the extra channels at once (issue 1384: with the tails of `BiquadFilterNode`s
cut, a bus could go from 2 channels to 1 while a voice still sounded, and the right channel lost
its past values). An increase is immediate (the same section), as before. -/
def biquadKeepChannels (interp : Mix.Interpretation) (n : Nat) (s : Filters.BiquadState)
    (inputs : Array Block) : Array Block :=
  let inp := inputs.getD 0 #[]
  if inp.size < s.chans.size && ((s.chans.extract inp.size s.chans.size).any chanLive) then
    #[Mix.mixInput interp s.chans.size [inp] n]
  else inputs

-- A stereo state with a tail in the right channel keeps 2 channels for a mono input (up-mixed:
-- both channels get the mono signal); with no tail there, the mono input is used as it is.
#guard
  let mono : Array Block := #[#[⟨#[0.5, 0.25]⟩]]
  let st (r : Float) : Filters.BiquadState := { type := .lowpass, sampleRate := 48000.0, chans := #[{ y1 := 0.1 }, { y1 := r }] }
  (biquadKeepChannels .speakers 2 (st 0.01) mono).map (·.map (·.data.toList)) == #[#[[0.5, 0.25], [0.5, 0.25]]] &&
  (biquadKeepChannels .speakers 2 (st 1e-39) mono).map (·.map (·.data.toList)) == #[#[[0.5, 0.25]]]

/-- Run the kernel of a node type. `cyc`: the node is a delay in a cycle, so its minimum delay is
one render quantum. Returns the new state and the output blocks (one per output). -/
def runKernel (n frame : Nat) (k : Graph.Kind) (cyc : Bool) (interp : Mix.Interpretation)
    (ks : KState)
    (inputs : Array Block) (params : Array FloatArray) : KState × Array Block :=
  match k, ks with
  | .gain, _ => (ks, (Kernels.gainProcess n () inputs params).2)
  | .constantSource, .const s =>
    let r := Kernels.constProcess n { s with frame := frame } inputs params
    (.const r.1, r.2)
  | .delay, .delay s md =>
    let r := Kernels.delayProcess n { s with minFrames := if cyc then n else 0, interp } inputs params
    (.delay r.1 md, r.2)
  | .stereoPanner, _ => (ks, (Kernels.panProcess n () inputs params).2)
  | .convolver, .conv s =>
    let r := Convolver.process n s inputs
    (.conv r.1, r.2)
  | .splitter m, _ => (ks, (Kernels.splitProcess n m inputs params).2)
  | .merger m, _ => (ks, (Kernels.mergeProcess n m inputs params).2)
  | .destination, _ => (ks, #[])
  | .oscillator, .osc s =>
    let r := Oscillator.oscProcess n { s with frame := frame } inputs params
    (.osc r.1, r.2)
  | .biquad, .biquad s =>
    let r := Filters.biquadProcess n s (biquadKeepChannels interp n s inputs) params
    (.biquad r.1, r.2)
  | .bufferSource, .buf cfg s set =>
    let r := Buffer.process n cfg { s with frame := frame } inputs params
    -- A node that has not played in this quantum is not actively processing: one channel of
    -- silence (Web Audio API 1.1, "actively processing"; WPT audiobuffersource-output-channel-count).
    (.buf cfg r.1 set, if r.1.started then r.2 else #[silence 1 n])
  -- A node type with no kernel (`Kind.other`): one mono channel of silence per output.
  | _, _ => (ks, Array.replicate k.numOutputs (silence 1 n))

/-- The output of a node is binary32 data: each sample is rounded to the nearest binary32 value, so
that an overflow is an infinity at the node that overflows (and `inf - inf` is NaN where two such
outputs meet), as in a single-precision engine. The kernels compute in binary64. Specification:
"AudioBuffer ... 32-bit floating-point"; WPT `nan-param.html` needs this. -/
def roundOut (bs : Array Block) : Array Block :=
  bs.map fun b => b.map fun c => mkChan c.size fun i => (getF c i).toFloat32.toFloat

/-- Whether some audio connection into node `id` comes from a node that is actively processing in
this quantum. The entries of `acc.active` start false (`renderQuantumWith`); in the step order every
source of a connection into a gain, panner or biquad is processed before it, except a node muted in
a cycle with no delay, whose output is silence (`Plan.muted`), and a delay in a cycle, whose
`delayRead` step comes first and sets its entry. -/
def inputsActive (pl : Plan) (acc : Acc) (id : Nat) : Bool :=
  (pl.inEdges.getD id []).any fun e => acc.active.getD e.src true

/-- The biquad's state holds no past input or output (every channel's `x1`, `x2`, `y1`, `y2` is 0). -/
def biquadQuiet (s : Filters.BiquadState) : Bool :=
  s.chans.all fun c => c.x1 == 0.0 && c.x2 == 0.0 && c.y1 == 0.0 && c.y2 == 0.0


/-- Every past value of the biquad's state is below `tailLevel` in magnitude (a NaN is not). -/
def biquadNegligible (s : Filters.BiquadState) : Bool :=
  s.chans.all fun c => !chanLive c

/-- The biquad's state with every past value set to exact zero (the channel count kept), so that a
later input starts from a clean filter and no subnormal number stays in the state. -/
def biquadZero (s : Filters.BiquadState) : Filters.BiquadState :=
  { s with chans := s.chans.map fun _ => {} }

-- A state set to zeros is quiet and negligible; values at the level are not negligible.
#guard let z := biquadZero { type := .lowpass, sampleRate := 48000.0, chans := #[{ y1 := 1.0 }, { x2 := -3.0 }] }
  biquadQuiet z && biquadNegligible z && z.chans.size == 2
#guard !biquadNegligible { type := .lowpass, sampleRate := 48000.0, chans := #[{ y2 := tailLevel }] } &&
  biquadNegligible { type := .lowpass, sampleRate := 48000.0, chans := #[{ y2 := -tailLevel / 2.0 }] }

/-- One channel of `n` frames of silence: `acc.quiet` when it is that (made once per quantum by
`renderQuantumWith`), else a new one. -/
def quietOf (acc : Acc) (n : Nat) : Array Block :=
  match acc.quiet[0]? with
  | some b => if acc.quiet.size == 1 && b.size == 1 && (b[0]?.map (·.size)) == some n then acc.quiet
    else #[silence 1 n]
  | none => #[silence 1 n]

/-- An `AudioBufferSourceNode` that is not actively processing in the quantum of `n` frames from
`frame`: Web Audio API 1.1, section 1.5.3: "An AudioScheduledSourceNode is actively processing if
and only if it is playing for at least part of the current rendering quantum", and section 1.7
(`AudioScheduledSourceNode`):
"An AudioScheduledSourceNode is said to be playing when its associated BaseAudioContext's
currentTime is greater or equal to the time the AudioScheduledSourceNode is set to start, and less
than the time it's set to stop." Two cases, each one where the kernel (`Buffer.process`) changes
nothing but the frame counter and outputs only zeros:
* playback has ended (`SourceState.finished`: the stop time, the `duration`, or the end of a buffer
  that does not loop was reached in an earlier quantum; `bufIdle_finished`);
* it has a buffer, has not played a frame, and the quantum ends at or before its start frame (or
  `start` was not called), with no stop frame inside the quantum (a stop there sets `finished`,
  the condition of the `ended` event, so that quantum is computed).
The quantum in which playback ends is computed, so `finished` and the `ended` event come at the
same frame as when every node is computed. -/
def bufIdle (cfg : Buffer.SourceConfig) (s : Buffer.SourceState) (frame n : Nat) : Bool :=
  s.finished ||
    (cfg.buffer.isSome && !s.started &&
      (match s.startFrame with
       | none => true
       | some sf => decide (frame + n ≤ sf)) &&
      (match s.stopFrame with
       | none => true
       | some e => decide (frame + n < e)))

/-- Says: the kernel of a source whose playback has ended changes only its frame counter, and
outputs one block of one channel of zeros, the output that `idleOut` gives (a buffer has at least
one channel: `createBuffer` refuses 0). Does not say: anything about a source that has not ended
(that case of `bufIdle` is checked by the `#guard`s below and by the replay of the app page). -/
theorem bufIdle_finished (n : Nat) (cfg : Buffer.SourceConfig) (s : Buffer.SourceState)
    (inputs : Array Block) (params : Array FloatArray) (hf : s.finished = true)
    (hc : ∀ b, cfg.buffer = some b → 0 < b.numberOfChannels) :
    Buffer.process n cfg s inputs params = ({ s with frame := s.frame + n }, #[silence 1 n]) := by
  unfold Buffer.process
  cases hb : cfg.buffer with
  | none =>
    simp only []
    cases s; simp_all
  | some b =>
    simp only [hf, if_true, Buffer.outChannels, hb]
    have := hc b hb
    by_cases h1 : 1 < b.numberOfChannels
    · simp [h1]
    · have : b.numberOfChannels = 1 := by omega
      simp [this]

/-- A node that is not actively processing in this quantum: its new state and output, with nothing
computed; `none` for a node that is computed. Web Audio API 1.1, section 1.5 (the `AudioNode`
interface, "actively processing"), and step 4 of "Rendering an Audio Graph": "if this AudioNode is
not actively processing ... output a single channel of silence".
* An `OscillatorNode` or a `ConstantSourceNode` that plays at no frame of the quantum
  (`Kernels.activeIn`): the state and output that its kernel gives then (frame counter moved by
  `n`, phase unchanged, one channel of zeros; `Kernels.active_of_activeIn`).
* An `AudioBufferSourceNode` that does not play in the quantum (`bufIdle`): its frame counter
  moved by `n`, one channel of silence. Before 2026-12-04 a buffer source that had started stayed
  computed (and counted as actively processing) to the end of the page, and with it every node
  after it (issue https://github.com/danbri/factoidal-core/issues/1384: 99 buffer sources, 77
  biquads, 80 gains and 65 panners computed in each quantum at rest on the app page).
* A `GainNode` or a `StereoPannerNode` with no input from a node that is actively processing: one
  channel of silence, the state unchanged.
* A `BiquadFilterNode` with no such input and every past value of its state below `tailLevel`
  (`biquadNegligible`): one channel of silence, and its past values set to exact zero
  (`biquadZero`). Its tail is cut there: the output it would still give is the decay of values below
  `2^-126` (bounded in the `#guard`s below). Before 2026-12-04 the test was exact zero
  (`biquadQuiet`), which the past values of an IIR filter fed by silence do not reach in practice:
  on the app page 76 biquads stayed computed for ever (issue 1384).
The gain and panner rule is the specification's: computed, such a node would give zeros (or NaN for
a non-finite gain) in as many channels as its input mixing gives (2 for a panner).
Every other node is computed. Cost: a quantum of a graph of many scheduled notes computes only the
notes that sound, and the nodes they feed. -/
def idleOut (pl : Plan) (acc : Acc) (n frame id : Nat) (k : Graph.Kind) (ks : KState) :
    Option (KState × Array Block) :=
  if !pl.skipIdle then none else
  match k, ks with
  | .oscillator, .osc s =>
    if Kernels.activeIn s.startFrame s.stopFrame frame n then none
    else some (.osc { s with frame := frame + n }, quietOf acc n)
  | .constantSource, .const s =>
    if Kernels.activeIn s.startFrame s.stopFrame frame n then none
    else some (.const { s with frame := frame + n }, quietOf acc n)
  | .gain, _ => if inputsActive pl acc id then none else some (ks, quietOf acc n)
  | .stereoPanner, _ => if inputsActive pl acc id then none else some (ks, quietOf acc n)
  | .biquad, .biquad s =>
    if inputsActive pl acc id || !biquadNegligible s then none else some (.biquad (biquadZero s), quietOf acc n)
  | .bufferSource, .buf cfg s set =>
    if bufIdle cfg s frame n then some (.buf cfg { s with frame := frame + n } set, quietOf acc n) else none
  | _, _ => none

/-- Whether a computed node is actively processing after its kernel ran: an
`AudioBufferSourceNode` once it has started (before, it gives one channel of silence); every other
computed node. -/
def activeAfter : KState → Bool
  | .buf _ s _ => s.started
  | _ => true

/-- Process one step of the ordered list. -/
def runStep (st : State) (pl : Plan) (acc : Acc) : Graph.Step → Acc
  | .node id =>
    match acc.nodes[id]?, st.graph.kinds[id]? with
    | some node, some k =>
      match idleOut pl acc st.quantum st.frame id k node.ks with
      | some (ks, outs) =>
        { acc with nodes := acc.nodes.set! id { node with ks }, outs := acc.outs.set! id outs
                   counts := (acc.counts.left k).source ks }
      | none =>
        let inputs := nodeInputs st pl acc id node k.numInputs
        let params := nodeParams st pl acc id node
        let cyc := pl.cycleDelay.getD id false
        let r := runKernel st.quantum st.frame k cyc node.chan.interp node.ks inputs params
        let acc' := if id == st.dest then { acc with destIn := inputs.getD 0 #[] } else acc
        let tail := match node.ks with
          | .biquad s => !biquadNegligible s && !inputsActive pl acc id
          | _ => false
        let c := (acc'.counts.ran k (paramEventCount node)).source r.1
        { acc' with nodes := acc'.nodes.set! id { node with ks := r.1 }
                    outs := acc'.outs.set! id (roundOut r.2)
                    active := acc'.active.set! id (activeAfter r.1)
                    counts := if tail then { c with biquadTail := c.biquadTail + 1 } else c }
    | _, _ => acc
  | .delayRead id =>
    match acc.nodes[id]?, st.graph.kinds[id]? with
    | some node, some k =>
      match node.ks with
      | .delay s _ =>
        let silent : Array Block := #[silence s.bufs.size st.quantum]
        let r := runKernel st.quantum st.frame k true node.chan.interp node.ks silent (nodeParams st pl acc id node)
        { acc with outs := acc.outs.set! id (roundOut r.2), active := acc.active.set! id true
                   counts := acc.counts.ran k (paramEventCount node) }
      | _ => acc
    | _, _ => acc
  | .delayWrite id =>
    match acc.nodes[id]?, st.graph.kinds[id]? with
    | some node, some k =>
      let inputs := nodeInputs st pl acc id node k.numInputs
      let r := runKernel st.quantum st.frame k true node.chan.interp node.ks inputs (nodeParams st pl acc id node)
      { acc with nodes := acc.nodes.set! id { node with ks := r.1 }, counts := acc.counts.ran k (paramEventCount node) }
    | _, _ => acc

/-- A block of exactly `channels` channels of `n` frames: channel `c` frame `i` is the source's
value, or 0 where the source has none. -/
def normalize (channels n : Nat) (b : Block) : Block :=
  Array.ofFn (n := channels) fun c => mkChan n (fun i => getF (b.getD c.1 ⟨#[]⟩) i)

/-- The steps of one quantum, folded from the start accumulator. -/
def renderAcc (st : State) (pl : Plan) : Acc :=
  let outs0 : Array (Array Block) := (Array.range st.graph.kinds.size).map fun i =>
    if pl.muted.contains i then
      Array.replicate (st.graph.kinds.getD i .destination).numOutputs (silence 1 st.quantum)
    else #[]
  pl.steps.foldl (runStep st pl)
    { nodes := st.nodes, outs := outs0, destIn := #[], active := Array.replicate st.graph.kinds.size false,
      quiet := #[silence 1 st.quantum] }

/-- One render quantum with a given plan: returns the new state and the output of the
destination (`destChannels` channels of `n` frames). -/
def renderQuantumWith (st : State) (pl : Plan) : State × Block :=
  let acc := renderAcc st pl
  ({ st with nodes := acc.nodes, frame := st.frame + st.quantum },
   normalize (destChannels st) st.quantum acc.destIn)

/-- `renderQuantumWith` and the counts of its steps (`Counts`). -/
def renderQuantumCounts (st : State) (pl : Plan) : State × Block × Counts :=
  let acc := renderAcc st pl
  ({ st with nodes := acc.nodes, frame := st.frame + st.quantum },
   normalize (destChannels st) st.quantum acc.destIn, acc.counts)

/-- Says: the state and the output of `renderQuantumCounts` are those of `renderQuantumWith`. -/
theorem renderQuantumCounts_eq (st : State) (pl : Plan) :
    ((renderQuantumCounts st pl).1, (renderQuantumCounts st pl).2.1) = renderQuantumWith st pl := rfl

/-! ## Quanta with no node actively processing

When a quantum computed no kernel but the destination's (every other node was left out by
`idleOut`), the next quanta are the same until a scheduled source can start to play, or a message
changes the graph or a node. `quietLimit` gives, for each node, a frame `L` such that a quantum
`[f, f + n)` with `f + n ≤ L` leaves it out; `renderSilent` renders such a quantum with no walk of
the plan: the frame counter moves by `n` and the output is the destination's channels of zeros,
what the walk gives then (the destination's input has no connection from a node that is actively
processing, so it is mixed from no connection: zeros). The frame counters of the scheduled sources
are not moved; `catchUp` sets them to the current frame before a message is applied (an op such as
`stop()` with no time reads it). -/

/-- The frame up to which node state `ks` stays left out, given that it was left out in the quantum
that ended at `cur` and no message comes: `none` for no limit. -/
def quietLimit (cur : Nat) : KState → Option Nat
  | .osc s => schedLimit cur s.startFrame s.stopFrame
  | .const s => schedLimit cur s.startFrame s.stopFrame
  | .buf cfg s _ =>
    if s.finished then none
    else if cfg.buffer.isNone then some 0
    else
      match s.startFrame, s.stopFrame.map (· - 1) with
      | some x, some y => some (min x y)
      | some x, none => some x
      | none, y => y
  | .none | .biquad _ => none
  | _ => some 0
where
  /-- An `OscillatorNode` or `ConstantSourceNode` left out is silent in a quantum that ends at or
  before its start frame (`Kernels.activeIn`); one whose stop frame has passed stays silent. -/
  schedLimit (cur : Nat) (start stop : Option Nat) : Option Nat :=
    match stop with
    | some e => if e ≤ cur then none else start
    | none => start

/-- The smaller of two limits (`none`: no limit). -/
def minLimit : Option Nat → Option Nat → Option Nat
  | some a, some b => some (min a b)
  | some a, none => some a
  | none, b => b

/-- The frame up to which every node of the state stays left out (`quietLimit`); `none` for ever. -/
def quietUntil (st : State) : Option Nat :=
  st.nodes.foldl (fun acc nd => minLimit acc (quietLimit st.frame nd.ks)) none

/-- A quantum with no walk of the plan (see the section comment). -/
def renderSilent (st : State) : State × Block :=
  ({ st with frame := st.frame + st.quantum }, normalize (destChannels st) st.quantum #[])

/-- Says: a quantum with no walk advances the current frame by the render quantum size, and
changes no node. Does not say: when it may be used (the replay of the app page and the `#guard`s of
`RenderSide` compare it with the walk). -/
theorem renderSilent_frame (st : State) :
    (renderSilent st).1.frame = st.frame + st.quantum ∧ (renderSilent st).1.nodes = st.nodes := ⟨rfl, rfl⟩

/-- The frame counters of the scheduled sources set to the current frame, as the quanta with no walk
would have set them (`idleOut`: `frame + n` in each quantum). -/
def catchUp (st : State) : State :=
  { st with nodes := st.nodes.map fun nd => match nd.ks with
      | .osc s => { nd with ks := .osc { s with frame := st.frame } }
      | .const s => { nd with ks := .const { s with frame := st.frame } }
      | .buf cfg s set => { nd with ks := .buf cfg { s with frame := st.frame } set }
      | _ => nd }

/-- One render quantum of "Rendering an Audio Graph". -/
def renderQuantum (st : State) : State × Block := renderQuantumWith st (Plan.of st.graph)

/-! ## Theorems -/

/-- Says: rendering one quantum advances the current frame by the render quantum size.
Does not say: anything about the samples. -/
theorem renderQuantum_frame (st : State) :
    (renderQuantum st).1.frame = st.frame + st.quantum := rfl

/-- Says: the output of a quantum has exactly the destination's channel count, and each channel
has exactly `n` frames. Does not say: which values the frames hold. -/
theorem renderQuantum_shape (st : State) :
    (renderQuantum st).2.size = destChannels st ∧
    ∀ c ∈ (renderQuantum st).2, c.size = st.quantum := by
  unfold renderQuantum renderQuantumWith normalize
  constructor
  · simp
  · intro c hc
    simp only [Array.mem_ofFn] at hc
    obtain ⟨j, rfl⟩ := hc
    exact Kernels.mkChan_size _ _

/-- Says: rendering does not change the graph, the sample rate, the quantum size or the
destination id. Does not say: that the node states are unchanged (the kernels change them). -/
theorem renderQuantum_graph (st : State) :
    (renderQuantum st).1.graph = st.graph ∧ (renderQuantum st).1.sampleRate = st.sampleRate ∧
    (renderQuantum st).1.quantum = st.quantum ∧ (renderQuantum st).1.dest = st.dest :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem runStep_nodes_size (st : State) (pl : Plan) (acc : Acc) (s : Graph.Step) :
    (runStep st pl acc s).nodes.size = acc.nodes.size := by
  cases s with
  | node id =>
    simp only [runStep]
    split
    · split
      · simp [Array.set!]
      · simp only []
        split <;> simp [Array.set!]
    · rfl
  | delayRead id =>
    simp only [runStep]
    split
    · split <;> rfl
    · rfl
  | delayWrite id =>
    simp only [runStep]
    split
    · simp [Array.set!]
    · rfl

theorem foldl_runStep_nodes_size (st : State) (pl : Plan) (steps : List Graph.Step) (acc : Acc) :
    (steps.foldl (runStep st pl) acc).nodes.size = acc.nodes.size := by
  induction steps generalizing acc with
  | nil => rfl
  | cons s rest ih => simp only [List.foldl_cons]; rw [ih, runStep_nodes_size]

/-- Says: rendering keeps the number of node records. Does not say: that the table agrees with
the graph (that is the invariant of the functions that add nodes). -/
theorem renderQuantum_nodes_size (st : State) :
    (renderQuantum st).1.nodes.size = st.nodes.size := by
  unfold renderQuantum renderQuantumWith renderAcc
  exact foldl_runStep_nodes_size _ _ _ _

/-! ## Tests -/

section Tests

private def L (a : FloatArray) : List Float := a.data.toList
private def near (x y : Float) : Bool := (x - y).abs < 1e-9
private def approxL (xs ys : List Float) : Bool :=
  xs.length == ys.length && (List.zip xs ys).all fun (x, y) => near x y
private def approxB (b : Block) (cs : List (List Float)) : Bool :=
  b.size == cs.length && (List.zip b.toList cs).all fun (x, y) => approxL (L x) y

/-- Connect a node and add timeline events directly (the checked versions are in `Context.lean`). -/
private def conn (st : State) (a o b i : Nat) : State :=
  match Graph.connect st.graph a o b i with
  | Except.ok g => { st with graph := g }
  | Except.error _ => st

-- A ConstantSource (offset 1) started at frame 0, into the destination of 1 channel, quantum 4.
private def cs1 : State :=
  let st := State.init 8.0 1 4
  let (st, c) := st.addNode .constantSource
  let st := conn st c 0 0 0
  { st with nodes := st.nodes.modify c fun nd => { nd with ks := .const { startFrame := some 0 } } }

#guard approxB (renderQuantum cs1).2 [[1, 1, 1, 1]]
#guard (renderQuantum cs1).1.frame == 4
#guard approxB (renderQuantum (renderQuantum cs1).1).2 [[1, 1, 1, 1]]
-- Not started: silence.
#guard approxB (renderQuantum { cs1 with nodes := cs1.nodes.modify 1 fun nd => { nd with ks := .const {} } }).2
  [[0, 0, 0, 0]]

-- `idleOut`: an oscillator that plays from frame 8 to frame 16, through a gain, a panner and a
-- low-pass biquad, and a constant source that never starts through a gain, into a stereo
-- destination; quantum 4. The 12 quanta computed with and without `idleOut` are equal (before the
-- start, while it plays, and in the biquad's tail after it stops).
private def idleSt : State :=
  let st := State.init 48000.0 2 4
  let (st, o) := st.addNode .oscillator
  let (st, g) := st.addNode .gain
  let (st, p) := st.addNode .stereoPanner
  let (st, b) := st.addNode .biquad
  let (st, c) := st.addNode .constantSource
  let (st, g2) := st.addNode .gain
  let st := conn (conn (conn (conn (conn (conn st o 0 g 0) g 0 p 0) p 0 b 0) b 0 0 0) c 0 g2 0) g2 0 0 0
  { st with nodes := st.nodes.modify o fun nd => match nd.ks with
      | .osc s => { nd with ks := .osc { s with startFrame := some 8, stopFrame := some 16 } }
      | _ => nd }

private def runQ (skip : Bool) : Nat → State → List Block → List Block
  | 0, _, acc => acc.reverse
  | k + 1, st, acc =>
    let (st', out) := renderQuantumWith st { Plan.of st.graph with skipIdle := skip }
    runQ skip k st' (out :: acc)

#guard
  let a := runQ true 12 idleSt []
  let b := runQ false 12 idleSt []
  a.length == 12 && (List.zip a b).all (fun (x, y) => x.size == y.size &&
    (List.zip x.toList y.toList).all fun (c, d) => L c == L d) &&
  -- sound while it plays and in the tail; silence before the start
  (a.getD 0 #[]).all (fun c => (L c).all (· == 0.0)) &&
  (a.getD 3 #[]).any (fun c => (L c).any (· != 0.0)) && (a.getD 5 #[]).any (fun c => (L c).any (· != 0.0))

-- `bufIdle`: buffer sources through a biquad, a gain and a panner into a stereo destination,
-- quantum 4: one that starts at frame 8 and plays a buffer of 6 frames (it ends inside quantum 3,
-- then is left out); one that loops from frame 20 and is stopped at frame 30; one stopped at frame
-- 13 before its start at frame 16 (it never plays; `finished` is set in the quantum of the stop);
-- one never started; a stereo buffer that ends. The 16 quanta with and without `idleOut` are equal,
-- bit for bit, and so is `finished` of each source (the condition of the `ended` event).
private def bufCfg (ch len : Nat) (loop : Bool := false) : Buffer.SourceConfig :=
  { buffer := some { numberOfChannels := ch, length := len, sampleRate := 48000.0
                     data := Array.replicate ch ⟨(Array.range len).map fun i => 0.1 * (i.toFloat + 1.0)⟩ }
    loop }

private def bufSt : State :=
  let st := State.init 48000.0 2 4
  let srcs : List (Buffer.SourceConfig × Option Nat × Option Nat) :=
    [(bufCfg 1 6, some 8, none), (bufCfg 1 5 true, some 20, some 30), (bufCfg 1 6, some 16, some 13),
     (bufCfg 1 6, none, none), (bufCfg 2 3, some 4, none)]
  srcs.foldl (fun st (cfg, a, b) =>
    let (st, x) := st.addNode .bufferSource
    let (st, q) := st.addNode .biquad
    let (st, g) := st.addNode .gain
    let (st, p) := st.addNode .stereoPanner
    let st := conn (conn (conn (conn st x 0 q 0) q 0 g 0) g 0 p 0) p 0 0 0
    { st with nodes := st.nodes.modify x fun nd => match nd.ks with
        | .buf _ s set => { nd with ks := .buf cfg { s with startFrame := a, stopFrame := b } set }
        | _ => nd }) st

private def runQS (skip : Bool) : Nat → State → List Block → State × List Block
  | 0, st, acc => (st, acc.reverse)
  | k + 1, st, acc =>
    let (st', out) := renderQuantumWith st { Plan.of st.graph with skipIdle := skip }
    runQS skip k st' (out :: acc)

private def finishedOf (st : State) : List Bool :=
  st.nodes.toList.filterMap fun nd => match nd.ks with
    | .buf _ s _ => some s.finished
    | _ => none

#guard
  let (sa, a) := runQS true 16 bufSt []
  let (sb, b) := runQS false 16 bufSt []
  a.length == 16 && (List.zip a b).all (fun (x, y) => x.size == y.size &&
    (List.zip x.toList y.toList).all fun (c, d) => (L c).map Float.toBits == (L d).map Float.toBits) &&
  finishedOf sa == finishedOf sb && finishedOf sa == [true, true, true, false, true] &&
  -- sound from quantum 5 (the low-pass filter's default 350 Hz smooths the start)
  (a.getD 5 #[]).any (fun c => (L c).any (· != 0.0)) && (a.getD 15 #[]).any (fun c => (L c).any (· != 0.0))

-- At frame 64 every source is left out (none is computed) and the frame counters still move.
#guard
  let (st, _) := runQS true 16 bufSt []
  let c := (renderQuantumCounts st { Plan.of st.graph with skipIdle := true }).2.2
  c.computed.getD (kindSlot .bufferSource) 0 == 0 && c.idle.getD (kindSlot .bufferSource) 0 == 5 &&
  (renderQuantumCounts st (Plan.of st.graph)).1.nodes.toList.all (fun nd => match nd.ks with
    | .buf _ s _ => s.frame == 68
    | _ => true)

-- `tailLevel`: the tail that a cut leaves out. Filters of the app page's score (`hiss`: band-pass
-- Q 8 at 240 Hz, Q 7 at 3400 Hz, low-pass Q 0.8 at 420 Hz, high-pass Q 0.7 at 5000 Hz; the
-- `muffle` low-pass Q 0.7 at 650 Hz), each with every past value at `tailLevel` (just above the cut)
-- and silent input: the largest output over the next second (375 quanta) is below `2^-120`, so the
-- cut changes no output sample by more than that (about 722 dB below full scale).
private def tailMax (t : Filters.BiquadType) (f q : Float) : Float := Id.run do
  let v := tailLevel
  let mut s : Filters.BiquadState := { type := t, sampleRate := 48000.0, chans := #[{ x1 := v, x2 := -v, y1 := v, y2 := -v }] }
  let mut m : Float := 0.0
  let params : Array FloatArray := #[⟨#[f]⟩, ⟨#[0.0]⟩, ⟨#[q]⟩, ⟨#[0.0]⟩]
  for _ in [0:375] do
    let r := Filters.biquadProcess 128 s #[#[⟨Array.replicate 128 0.0⟩]] params
    s := r.1
    for c in (r.2.getD 0 #[]) do
      for x in c.data do
        if x.abs > m then m := x.abs
  return m

#guard [tailMax .bandpass 240.0 8.0, tailMax .bandpass 3400.0 7.0, tailMax .lowpass 420.0 0.8,
  tailMax .highpass 5000.0 0.7, tailMax .lowpass 650.0 0.7].all (· < Float.pow 2.0 (-120.0))

end Tests

end L4Factoidal.WebAudio.Render
