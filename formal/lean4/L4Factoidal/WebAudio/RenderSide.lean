/-
L4Factoidal.WebAudio.RenderSide: the rendering side of one real-time `AudioContext`, as pure
functions (step D3 of docs/designissues/2026-11-26-foafnaut-audio-plan.md, section 13; issue
https://github.com/danbri/factoidal-core/issues/1169).

The engine's task (`labs/demos/foafnaut/WebAudioRun.lean`, one dedicated Lean task per context)
holds one `State`. It applies the control messages with `applyBatch`, renders with `fill`, writes
the frames to the audio sink (`WebAudio.Sink`) and publishes `takeReport`. This file has no IO.

- `ofOpen`: the state from the first message of the context's outbox, `(190, [ID, RATE, CHANNELS,
  TARGET, STATE])` (`Api.addRealtime`). The graph state is `Api.rtContext` of the rate, as on the
  control side (`Api.newAudioContextOp_context`).
- `applyBatch`: the messages in order (plan 13.2). Ops 176 to 185 go through `Api.op`, the
  function the control side used, on a state that holds only this context under its id and no
  `Realtime` record, so that nothing is added to an outbox. Node ids are given in op order, so
  both copies give the same ids. A message that fails here is counted (`divergence`): it is not
  expected. Ops 176, 177 and 178 change the graph: the processing order is made again
  (`Render.Plan.of`). A control call (191) sets the state and is confirmed; it is refused on a
  closed context (`control_closed`). Message 0 (from the engine, never from a page) ends a context
  whose page is gone: closed, with no event (Web Audio API, `close()`: "If this control message
  is being run in a reaction to the document being unloaded, abort this algorithm").
- `quantum`: one render quantum (`Render.renderQuantumWith`), the destination's block mixed to the
  output's channel count by the speaker rule (`Mix.matrix .speakers`) when they differ, then
  interleaved (frame after frame, channel after channel). `fill k`: `k` quanta in a row, appended
  in order (`fill_frames`); the current frame advances by `k` quanta (`fill_frame`); the frames
  are `k * channels * quantum` values (`fill_size`). The task writes the frames of one `fill` in
  one all-or-nothing write (`Ring.write`) and keeps the state after it only when the sink took
  them, so a refused write loses no quantum and repeats none.
- `noteEnded`: the scheduled sources that ended since the last call (`Api.endedIds`), each once.
- `takeReport`: the events since the last report and the counters; `mergeReport` joins two reports
  that the engine has not taken yet (counters: the larger; events: appended in order).

## Not done

- The decode jobs of ops 194 and 195 (stage C).
- An `AudioWorklet`, `MediaElementAudioSourceNode` or any node without a kernel here.
-/
import L4Factoidal.WebAudio.Api

namespace L4Factoidal.WebAudio.RenderSide

open L4Factoidal.WebAudio

/-- The rendering side of one real-time context (plan 13.1). -/
structure State where
  /-- The context's id (the same as on the control side). -/
  ctx : Nat
  /-- The rendering side's own copy of the graph state. -/
  c : Context.OfflineContext
  /-- The processing order of `c`'s graph (`Render.Plan.of`), made again at the end of a batch
  (`applyBatch`) that changed the graph. -/
  plan : Render.Plan
  /-- `plan` is not the plan of `c`'s graph: an op of the batch being applied changed the graph. -/
  planStale : Bool := false
  /-- The `[[rendering thread state]]`. -/
  state : Api.RtState
  rate : Float
  /-- The output's channel count (the device's). -/
  channels : Nat
  /-- Frames to keep ahead of the output (plan 13.4). -/
  target : Nat
  /-- Messages that failed here although the control side's op succeeded (plan 13.2). -/
  divergence : Nat := 0
  /-- The sources whose `ended` was reported. -/
  endedSent : Array Nat := #[]
  /-- The events since the last report. -/
  pending : Api.Report := {}
  /-- The counts of the last quantum (`Render.Counts`). -/
  lastCounts : Render.Counts := {}
  /-- The counts of the quanta of the current second of context time (the second of the first
  frame of each quantum), and of each earlier second, from second 0 (at most `secondsKept`). -/
  secCounts : Render.Counts := {}
  bySecond : Array Render.Counts := #[]
  /-- After a quantum in which no node but the destination was computed: the frame up to which the
  quanta need no walk of the plan (`Render.quietUntil`; `some none`: for ever). `none`: walk. A
  message clears it (`applyOp`). -/
  quiet : Option (Option Nat) := none

/-- The state of a state code (`Api.RtState.code`). -/
def stateOfCode : Nat → Option Api.RtState
  | 0 => some .suspended
  | 1 => some .running
  | 2 => some .closed
  | _ => none

/-- The fields of the first message of a context's outbox, `[ID, RATE (binary64), CHANNELS,
TARGET, STATE]` (`Api.addRealtime`), checked: 1 to 32 channels, a target above 0, a state code. -/
def openFields (fs : Array ByteArray) : Option (Nat × Float × Nat × Nat × Api.RtState) := do
  let ctx ← (Api.natArg fs 0).toOption
  let rate ← (Api.f64Arg fs 1).toOption
  let channels ← (Api.natArg fs 2).toOption
  let target ← (Api.natArg fs 3).toOption
  let state ← stateOfCode (← (Api.natArg fs 4).toOption)
  if channels == 0 || channels > 32 || target == 0 then none
  pure (ctx, rate, channels, target, state)

/-- The rendering side of the context opened by `fs` (`openFields`); `none` for fields that are not
those, or a rate `Api.rtContext` refuses. -/
def ofOpen (fs : Array ByteArray) : Option State := do
  let (ctx, rate, channels, target, state) ← openFields fs
  let c ← (Api.rtContext rate).toOption
  -- A context that starts running reports it in its first report: the control side answered
  -- `suspended` (Web Audio API, the constructor), and the page's `statechange` comes from this.
  pure { ctx, c, plan := Render.Plan.of c.state.graph, state, rate, channels, target,
         pending := { stateChanges := if state == .running then #[.running] else #[] } }

/-- Says: the graph state of an opened rendering side is `Api.rtContext` of the rate it read, the
function op 190 used on the control side (`Api.newAudioContextOp_context`). Does not say: that
the control side's context has not changed since (its later ops are messages too). -/
theorem ofOpen_context (fs : Array ByteArray) (rs : State) (h : ofOpen fs = some rs) :
    Api.rtContext rs.rate = .ok rs.c := by
  unfold ofOpen at h
  cases ho : openFields fs with
  | none => simp [ho] at h
  | some v =>
    obtain ⟨ctx, rate, channels, target, state⟩ := v
    cases hc : Api.rtContext rate with
    | error e => simp [ho, hc, Except.toOption] at h
    | ok c =>
      simp only [ho, hc, Except.toOption, Option.bind_some, Option.pure_def, Option.some.injEq,
        bind, pure] at h
      subst h
      exact hc

/-! ## Messages -/

/-- A state with only this context, under its id, and no `Realtime` record. -/
def apiOf (rs : State) : Api.State :=
  { contexts := ({} : Std.HashMap Nat Context.OfflineContext).insert rs.ctx rs.c, next := rs.ctx + 1 }

/-- An op 176 to 185, applied with `Api.op` as the control side applied it. -/
def applyOp (rs0 : State) (code : Nat) (fs : Array ByteArray) : State :=
  -- after quanta with no walk, the sources' frame counters are brought to the current frame first
  -- (`Render.catchUp`), and the next quantum walks the plan
  let rs := match rs0.quiet with
    | some _ => { rs0 with c := { rs0.c with state := Render.catchUp rs0.c.state }, quiet := none }
    | none => rs0
  match Api.op (apiOf rs) code fs with
  | (api, .ok _) =>
    match api.contexts[rs.ctx]? with
    | some c =>
      { rs with c, planStale := rs.planStale || code == 176 || code == 177 || code == 178 }
    | none => { rs with divergence := rs.divergence + 1 }
  | (_, .error _) => { rs with divergence := rs.divergence + 1 }

/-- The state a control verb asks for. -/
def verbState : String → Option Api.RtState
  | "resume" => some .running
  | "suspend" => some .suspended
  | "close" => some .closed
  | _ => none

/-- A control call, fields `[ctx, verb, callId]` (`Api.controlOp`). The state follows the verb and
the call is confirmed; a change of state is reported (Web Audio API, `resume()`, `suspend()` and
`close()`: the promise is resolved, then the `state` attribute is set when it differs). A call on a
closed context, a verb that is not one of the three, and a `resume` when the output can not play
(`noOutput`: the sink did not open) are refused. -/
def control (noOutput : Bool) (rs : State) (fs : Array ByteArray) : State :=
  let call := ((Api.natArg fs 2).toOption).getD 0
  let p := rs.pending
  match verbState (Api.strArg fs 1) with
  | some to =>
    if rs.state == .closed || (noOutput && to == .running) then
      { rs with pending := { p with rejected := p.rejected.push call } }
    else
      let changes := if rs.state == to then p.stateChanges else p.stateChanges.push to
      { rs with state := to, pending := { p with confirmed := p.confirmed.push call, stateChanges := changes } }
  | none => { rs with pending := { p with rejected := p.rejected.push call } }

/-- Says: a control call on a closed context is refused and changes neither the state nor the
graph. Does not say: anything about a context that is not closed. -/
theorem control_closed (noOutput : Bool) (rs : State) (fs : Array ByteArray) (h : rs.state = .closed) :
    (control noOutput rs fs).state = .closed ∧ (control noOutput rs fs).c = rs.c ∧
    (control noOutput rs fs).pending.rejected = rs.pending.rejected.push (((Api.natArg fs 2).toOption).getD 0) := by
  unfold control
  split <;> simp [h]

/-- One message (plan 13.2): 0 ends a context whose page is gone; 191 is a control call; 176 to
185 are ops; anything else, and any op after the context closed, is ignored. -/
def applyMessage (noOutput : Bool) (rs : State) (m : Nat × Array ByteArray) : State :=
  if m.1 == 0 then { rs with state := .closed }
  else if m.1 == 191 then control noOutput rs m.2
  else if Api.outboxCode m.1 && rs.state != .closed then applyOp rs m.1 m.2
  else rs

/-- The plan of the graph, made again when an op changed the graph. -/
def freshPlan (rs : State) : State :=
  if rs.planStale then { rs with plan := Render.Plan.of rs.c.state.graph, planStale := false } else rs

/-- The messages of one batch, in order; then the plan, once, if an op of the batch changed the
graph (`Render.Plan.of` costs more than an op: once for each op, the messages of a page turn that
made 40 voices took seconds). No quantum is rendered inside a batch, so the plan is used only
after it. -/
def applyBatch (rs : State) (msgs : Array (Nat × Array ByteArray)) (noOutput : Bool := false) : State :=
  freshPlan (msgs.foldl (applyMessage noOutput) rs)

/-- Says: after a batch the plan is not marked stale, so the quanta rendered after it use a plan
made after the last op that changed the graph. Does not say: that the plan is right (that is
`Render.Plan.of` of the graph, made by `freshPlan`). -/
theorem applyBatch_plan (rs : State) (msgs : Array (Nat × Array ByteArray)) (noOutput : Bool) :
    (applyBatch rs msgs noOutput).planStale = false := by
  unfold applyBatch freshPlan
  split <;> simp_all

/-- Says: once a batch has closed the context, it stays closed through the rest of the batch.
Does not say: when a batch closes it. -/
theorem applyMessage_closed (noOutput : Bool) (rs : State) (m : Nat × Array ByteArray)
    (h : rs.state = .closed) : (applyMessage noOutput rs m).state = .closed := by
  unfold applyMessage
  split
  · rfl
  · split
    · exact (control_closed noOutput rs m.2 h).1
    · split
      · rename_i hc; simp [h] at hc
      · exact h

/-- Says: making the plan does not change the context's state. -/
theorem freshPlan_state (rs : State) : (freshPlan rs).state = rs.state := by
  unfold freshPlan; split <;> rfl

theorem applyBatch_closed (noOutput : Bool) (msgs : List (Nat × Array ByteArray)) :
    ∀ rs : State, rs.state = .closed → (msgs.foldl (applyMessage noOutput) rs).state = .closed := by
  induction msgs with
  | nil => intro rs h; exact h
  | cons m ms ih => intro rs h; exact ih _ (applyMessage_closed noOutput rs m h)

/-! ## Rendering -/

/-- Element `i` of the result is frame `i / channels` of channel `i % channels` of `b` (0 where `b`
has no such frame). -/
def interleave (b : Kernels.Block) (channels n : Nat) : FloatArray :=
  Kernels.mkChan (channels * n) fun i => Kernels.getF (b.getD (i % channels) ⟨#[]⟩) (i / channels)

/-- Says: `interleave b channels n` has `channels * n` values. Does not say: which. -/
theorem interleave_size (b : Kernels.Block) (channels n : Nat) :
    (interleave b channels n).size = channels * n := Kernels.mkChan_size _ _

/-- `a`, then the values of `b`. A tail call on the count. -/
def appendF (a b : FloatArray) : FloatArray :=
  Kernels.iter (fun j (x : FloatArray) => x.push (Kernels.getF b j)) b.size 0 a

theorem appendF_size (a b : FloatArray) : (appendF a b).size = a.size + b.size :=
  Kernels.iter_push_size _ _ _ _

/-- The destination's block as `channels` channels: the speaker rule of section 4 when the counts
differ. -/
def toOutput (b : Kernels.Block) (channels n : Nat) : Kernels.Block :=
  if b.size == channels then b else Mix.apply (Mix.matrix .speakers b.size channels) b n

/-- The most seconds of counts that `State.bySecond` keeps (ten minutes). -/
def secondsKept : Nat := 600

/-- The counts of a quantum added to the counts by second: `cs` are the counts of the quantum
that starts at frame `frame`; a quantum in a later second than the last one closes the current
second (and the seconds with no quantum, as empty counts). -/
def noteCounts (rs : State) (frame : Nat) (cs : Render.Counts) : State :=
  let fps := rs.rate.toUInt64.toNat
  let sec := if fps == 0 then 0 else frame / fps
  let p : Render.Counts × Array Render.Counts :=
    if sec ≤ rs.bySecond.size then (rs.secCounts.add cs, rs.bySecond)
    else
      let closed := if rs.bySecond.size < secondsKept then rs.bySecond.push rs.secCounts else rs.bySecond
      -- seconds with no quantum (the context was suspended)
      let closed := Kernels.iter (fun _ (a : Array Render.Counts) =>
        if a.size < min sec secondsKept then a.push {} else a) (sec - closed.size) 0 closed
      (({} : Render.Counts).add cs, closed)
  { rs with lastCounts := cs, secCounts := p.1, bySecond := p.2 }

/-- Says: counting changes no field but the counts. -/
theorem noteCounts_fields (rs : State) (frame : Nat) (cs : Render.Counts) :
    (noteCounts rs frame cs).channels = rs.channels ∧ (noteCounts rs frame cs).c = rs.c :=
  ⟨rfl, rfl⟩

/-- One render quantum: the state after it, and its frames as the output takes them. -/
def quantum (rs : State) : State × FloatArray :=
  let q := rs.c.state.quantum
  let f := rs.c.state.frame
  let fast := match rs.quiet with
    | some none => true
    | some (some u) => decide (f + q ≤ u)
    | none => false
  if fast then
    -- Rule d (issue 1384): no node is actively processing in this quantum (`Render.renderSilent`)
    let r := Render.renderSilent rs.c.state
    let rs' := noteCounts rs f { quanta := 1, skipped := 1 }
    ({ rs' with c := { rs.c with state := r.1 } }, interleave (toOutput r.2 rs.channels q) rs.channels q)
  else
    let r := Render.renderQuantumCounts rs.c.state rs.plan
    let rs' := noteCounts rs f r.2.2
    let cs := r.2.2
    -- only the destination was computed: the next quanta need no walk until `quietUntil`
    let quiet := if rs.plan.skipIdle && cs.computedAll == cs.computed.getD (Render.kindSlot .destination) 0
      then some (Render.quietUntil r.1) else none
    ({ rs' with c := { rs.c with state := r.1 }, quiet }, interleave (toOutput r.2.1 rs.channels q) rs.channels q)

theorem quantum_frame (rs : State) :
    (quantum rs).1.c.state.frame = rs.c.state.frame + rs.c.state.quantum := by
  unfold quantum; dsimp only; split <;> (try split) <;> rfl

theorem quantum_quantum (rs : State) : (quantum rs).1.c.state.quantum = rs.c.state.quantum := by
  unfold quantum; dsimp only; split <;> (try split) <;> rfl

theorem quantum_channels (rs : State) : (quantum rs).1.channels = rs.channels := by
  unfold quantum; dsimp only; split <;> (try split) <;> rfl

theorem quantum_size (rs : State) : (quantum rs).2.size = rs.channels * rs.c.state.quantum := by
  unfold quantum; dsimp only; split <;> (try split) <;> exact interleave_size _ _ _

/-- `k` render quanta in a row, their frames appended to `acc` quantum after quantum. A tail call
on `k`. -/
def fill : Nat → State → FloatArray → State × FloatArray
  | 0, rs, acc => (rs, acc)
  | k + 1, rs, acc =>
    let r := quantum rs
    fill k r.1 (appendF acc r.2)

/-- The frames of `k` quanta from `rs`, one entry a quantum, in order. -/
def quanta : Nat → State → List FloatArray
  | 0, _ => []
  | k + 1, rs => (quantum rs).2 :: quanta k (quantum rs).1

/-- Says: the frames of `fill k` are the frames of the `k` quanta from `rs`, appended in the order
they were rendered, after `acc`. So the frames written to the sink are the rendered quanta in
order. Does not say: what a quantum's values are (`Render`). -/
theorem fill_frames (k : Nat) : ∀ (rs : State) (acc : FloatArray),
    (fill k rs acc).2 = (quanta k rs).foldl appendF acc := by
  induction k with
  | zero => intro rs acc; rfl
  | succ k ih => intro rs acc; simp only [fill, quanta, List.foldl_cons]; exact ih _ _

/-- Says: after `fill k` the rendering side's current frame has advanced by `k` render quanta, and
the quantum size and channel count are unchanged. Does not say: how long it took. -/
theorem fill_frame (k : Nat) : ∀ (rs : State) (acc : FloatArray),
    (fill k rs acc).1.c.state.frame = rs.c.state.frame + k * rs.c.state.quantum ∧
    (fill k rs acc).1.c.state.quantum = rs.c.state.quantum ∧
    (fill k rs acc).1.channels = rs.channels := by
  induction k with
  | zero => intro rs acc; simp [fill]
  | succ k ih =>
    intro rs acc
    obtain ⟨h1, h2, h3⟩ := ih (quantum rs).1 (appendF acc (quantum rs).2)
    simp only [fill]
    refine ⟨?_, ?_, ?_⟩
    · rw [h1, quantum_frame, quantum_quantum, Nat.succ_mul]; omega
    · rw [h2, quantum_quantum]
    · rw [h3, quantum_channels]

/-- Says: `fill k` appends `k * channels * quantum` values to `acc`. Does not say: which. -/
theorem fill_size (k : Nat) : ∀ (rs : State) (acc : FloatArray),
    (fill k rs acc).2.size = acc.size + k * (rs.channels * rs.c.state.quantum) := by
  induction k with
  | zero => intro rs acc; simp [fill]
  | succ k ih =>
    intro rs acc
    simp only [fill]
    rw [ih, appendF_size, quantum_size, quantum_channels, quantum_quantum, Nat.succ_mul]
    omega

/-- The quanta that bring `ahead` frames to at least `target`: `ceil ((target - ahead) / q)`. -/
def quantaFor (target ahead q : Nat) : Nat :=
  if q == 0 then 0 else (target - ahead + q - 1) / q

/-- Says: rendering `quantaFor target ahead q` quanta of `q` frames brings the frames ahead to at
least `target`, and to less than `target + q` when they were below it. Does not say: that the
output takes them. -/
theorem quantaFor_bounds (target ahead q : Nat) (hq : 0 < q) :
    target ≤ ahead + quantaFor target ahead q * q ∧
    (ahead < target → ahead + quantaFor target ahead q * q < target + q) := by
  unfold quantaFor
  have hq' : (q == 0) = false := by simp; omega
  simp only [hq', Bool.false_eq_true, if_false]
  constructor
  · have := Nat.div_add_mod (target - ahead + q - 1) q
    have := Nat.mod_lt (target - ahead + q - 1) hq
    rw [Nat.mul_comm]
    omega
  · intro h
    have := Nat.div_mul_le_self (target - ahead + q - 1) q
    omega

/-- The frames the rendering task keeps ahead of the output: the context's `target`, but at least
two of the output's reads (`ask`, the most frames one read of the output has asked for; 0 before
the first read), and at most the ring's `capacity` less one quantum `q` (so a write is never
refused). Reason (https://github.com/danbri/factoidal-core/issues/1384): on iOS the output reads
1,024 frames at a time (IOBufferDuration 0.0213 s at 48 kHz), the same as the `interactive`
target; with the target alone the ring held less than one read after each read, and every delay of
the task (a batch of messages, its sleep, a slow quantum) gave an under-run.

`extra`: the frames that the output's device buffer holds (the AAudio buffer size on Android, 0 for
the other outputs; issue https://github.com/danbri/factoidal-core/issues/1528). After a late
callback AAudio reads several bursts in a row to fill its buffer again, so the ring keeps the
device buffer ahead as well as two reads. -/
def effectiveTarget (target ask extra capacity q : Nat) : Nat :=
  min (capacity - q) (max target (2 * ask + extra))

/-- Says: the effective target is at least two reads of the output and at least the context's
target, when the ring has room for them and one quantum more. Does not say: that the task renders
them in time. -/
theorem effectiveTarget_ge (target ask extra capacity q : Nat)
    (h : max target (2 * ask + extra) + q ≤ capacity) :
    target ≤ effectiveTarget target ask extra capacity q ∧
      2 * ask + extra ≤ effectiveTarget target ask extra capacity q := by
  unfold effectiveTarget
  omega

/-- Says: with no device buffer (`extra` 0) the rule is the one before issue 1528. -/
theorem effectiveTarget_no_extra (target ask capacity q : Nat) :
    effectiveTarget target ask 0 capacity q = min (capacity - q) (max target (2 * ask)) := rfl

/-- Says: the effective target and one quantum fit in the ring. -/
theorem effectiveTarget_fits (target ask extra capacity q : Nat) (h : q ≤ capacity) :
    effectiveTarget target ask extra capacity q + q ≤ capacity := by
  unfold effectiveTarget
  omega

/-- The frames added to the target after reads of the output found the ring short (issue
https://github.com/danbri/factoidal-core/issues/1528, "a bit crunchy" on the moto g06): one read of
the output more (at least one quantum `q`) each time the ring's under-run count rose since the last
look (`seen < now`), never above `limit`. The same rule as Android's guidance for the AAudio
buffer ("Tuning the buffer size"), here for the ring that the rendering task fills. Measured on
Linux with the render task on one CPU (tools/ios/test_audio_slow_render.py): with the fixed target
of 1,024 frames, 21 under-runs in 10 s; see the record of issue 1528 for the result with this rule.
It adds latency only after an under-run. -/
def growAhead (grow seen now ask q limit : Nat) : Nat :=
  if seen < now then min limit (grow + max ask q) else grow

/-- Says: when the added frames start at or below the limit, they stay at or below it and do not
go down. Does not say: that the output then has no under-run. -/
theorem growAhead_bounds (grow seen now ask q limit : Nat) (h : grow ≤ limit) :
    grow ≤ growAhead grow seen now ask q limit ∧ growAhead grow seen now ask q limit ≤ limit := by
  unfold growAhead
  split <;> omega

/-- Says: with no new under-run the added frames do not change. -/
theorem growAhead_still (grow seen now ask q limit : Nat) (h : now ≤ seen) :
    growAhead grow seen now ask q limit = grow := by
  unfold growAhead
  split <;> omega

#guard growAhead 0 0 0 256 128 8192 == 0 && growAhead 0 0 1 256 128 8192 == 256 &&
  growAhead 7936 3 9 256 128 8192 == 8192 && growAhead 512 5 5 256 128 8192 == 512 &&
  growAhead 0 0 1 0 128 8192 == 128

/-! ## Events and reports -/

/-- The scheduled sources that ended since the last call, added to the next report once each, in
node order. -/
def noteEnded (rs : State) : State :=
  let fresh := (Api.endedIds rs.c).filter fun i => !rs.endedSent.contains i
  if fresh.isEmpty then rs
  else { rs with endedSent := rs.endedSent ++ fresh.toArray,
                 pending := { rs.pending with ended := rs.pending.ended ++ fresh.toArray } }

/-- The report of the events since the last one, with the counters given (frames rendered: the
rendering side's current frame); the events are then cleared. -/
def takeReport (rs : State) (played underruns latency : Nat) : State × Api.Report :=
  ({ rs with pending := {} },
   { rs.pending with framesRendered := rs.c.state.frame, framesPlayed := played,
                     underruns, latencyFrames := latency })

/-- Two reports the engine has not taken, as one: the counters are the larger (the newer's latency
and time), the events of `a` then those of `b`. -/
def mergeReport (a b : Api.Report) : Api.Report :=
  { framesRendered := max a.framesRendered b.framesRendered
    framesPlayed := max a.framesPlayed b.framesPlayed
    underruns := max a.underruns b.underruns
    latencyFrames := b.latencyFrames
    timeMs := b.timeMs
    ended := a.ended ++ b.ended
    stateChanges := a.stateChanges ++ b.stateChanges
    confirmed := a.confirmed ++ b.confirmed
    rejected := a.rejected ++ b.rejected }

/-- Says: a merged report keeps every event of both, in order, and frames rendered and played do not
decrease. Does not say: that the merge is applied as two reports would be (the page reads one
batch of events either way). -/
theorem mergeReport_events (a b : Api.Report) :
    (mergeReport a b).ended = a.ended ++ b.ended ∧
    (mergeReport a b).stateChanges = a.stateChanges ++ b.stateChanges ∧
    (mergeReport a b).confirmed = a.confirmed ++ b.confirmed ∧
    (mergeReport a b).rejected = a.rejected ++ b.rejected ∧
    a.framesRendered ≤ (mergeReport a b).framesRendered ∧ b.framesRendered ≤ (mergeReport a b).framesRendered ∧
    a.framesPlayed ≤ (mergeReport a b).framesPlayed ∧ b.framesPlayed ≤ (mergeReport a b).framesPlayed :=
  ⟨rfl, rfl, rfl, rfl, Nat.le_max_left _ _, Nat.le_max_right _ _, Nat.le_max_left _ _, Nat.le_max_right _ _⟩

/-! ## Tests -/

namespace Tests

private def d (x : Float) : ByteArray := Api.f64le x
private def n (k : Nat) : ByteArray := Api.ofStr (toString k)
private def t (x : String) : ByteArray := Api.ofStr x

private def open1 : Array ByteArray := #[n 1, d 48000.0, n 2, n 1024, n 1]
/-- `f` of the rendering side opened by `open1` after the messages `ms`. -/
private def with1 {α : Type} (ms : Array (Nat × Array ByteArray)) (f : State → α) (noOutput := false) : Option α :=
  (ofOpen open1).map fun rs => f (applyBatch rs ms noOutput)

#guard (ofOpen open1).map (fun rs => (rs.ctx, rs.rate, rs.channels, rs.target, rs.state == .running, rs.c.length)) ==
  some (1, 48000.0, 2, 1024, true, 0)
#guard (ofOpen #[n 1, d 48000.0, n 2, n 1024]).isNone
#guard (ofOpen #[n 1, d 48000.0, n 0, n 1024, n 1]).isNone
#guard (ofOpen #[n 1, d 100.0, n 2, n 1024, n 1]).isNone
#guard (ofOpen #[n 1, d 48000.0, n 2, n 1024, n 7]).isNone

-- An oscillator into the destination, started at 0 and stopped at 128 frames (2.666 ms).
private def oscMsgs : Array (Nat × Array ByteArray) :=
  #[(176, #[n 1, t "oscillator"]), (177, #[n 1, n 1, n 0, n 0, n 0, n 0]),
    (181, #[n 1, n 1, d 0.0]), (182, #[n 1, n 1, d (128.0 / 48000.0)])]
#guard with1 oscMsgs (fun rs => rs.divergence == 0 && rs.c.state.nodes.size == 2 && rs.plan.steps.length == 2) == some true
-- A failed op is counted: a node that does not exist.
#guard with1 #[(181, #[n 1, n 9, d 0.0])] (·.divergence) == some 1
-- The frames of two quanta: 2 * 128 frames of 2 channels; the current frame advances.
#guard with1 oscMsgs (fun rs => ((fill 2 rs ⟨#[]⟩).2.size, (fill 2 rs ⟨#[]⟩).1.c.state.frame)) == some (512, 256)
-- Frame 1 of both channels is sin(2 pi 440 / 48000); the two channels are equal (a mono source
-- up-mixed); after the stop, silence.
#guard with1 oscMsgs (fun rs => let f := (fill 2 rs ⟨#[]⟩).2
  (decide ((f.get! 2 - Float.sin (2.0 * 3.141592653589793 * 440.0 / 48000.0)).abs < 1e-6),
   f.get! 2 == f.get! 3, (List.range 256).all fun i => f.get! (256 + i) == 0.0)) == some (true, true, true)
-- The same values as an offline context rendering the same graph (binary64 here; the sink and
-- the offline render both round to binary32).
private def offline : Option (Array FloatArray) := do
  let c ← (Context.OfflineContext.new 2 256 48000.0).toOption
  let (c, _) ← c.createOscillator.toOption
  let c ← (c.connect 1 0 0 0).toOption
  let c ← (c.start 1 0.0).toOption
  let c ← (c.stop 1 (128.0 / 48000.0)).toOption
  let (_, chans) ← c.startRendering.toOption
  pure chans
#guard (offline.bind fun chans => with1 oscMsgs fun rs => let f := (fill 2 rs ⟨#[]⟩).2
  (List.range 256).all fun i =>
    (f.get! (2 * i)).toFloat32.toFloat == chans[0]!.get! i && (f.get! (2 * i + 1)).toFloat32.toFloat == chans[1]!.get! i) ==
  some true
-- The source ended once: reported in the next report, not in the one after.
#guard with1 oscMsgs (fun rs => (noteEnded (fill 2 rs ⟨#[]⟩).1).pending.ended.toList) == some [1]
#guard with1 oscMsgs (fun rs =>
  (noteEnded (takeReport (noteEnded (fill 2 rs ⟨#[]⟩).1) 0 0 0).1).pending.ended.toList) == some []
#guard with1 oscMsgs (fun rs => (takeReport (noteEnded (fill 2 rs ⟨#[]⟩).1) 100 0 0).2.framesRendered) == some 256

-- Control calls: resume on a running context is confirmed with no state change; suspend changes
-- the state; close confirms and closes; a call after the close is refused, and an op after it
-- changes nothing. The first report starts with the state `running` of the context's start.
#guard with1 #[(191, #[n 1, t "resume", n 4]), (191, #[n 1, t "suspend", n 5]),
               (191, #[n 1, t "close", n 6]), (191, #[n 1, t "resume", n 7]), (176, #[n 1, t "gain"])]
  (fun rs => (rs.state == .closed, rs.pending.confirmed.toList, rs.pending.rejected.toList, rs.c.state.nodes.size,
              rs.pending.stateChanges.toList.map Api.RtState.code)) ==
  some (true, [4, 5, 6], [7], 1, [1, 0, 2])
#guard with1 #[(191, #[n 1, t "play", n 3])] (·.pending.rejected.toList) == some [3]
-- With no output, a resume is refused and a suspend is confirmed.
#guard with1 #[(191, #[n 1, t "resume", n 3]), (191, #[n 1, t "suspend", n 4])]
  (fun rs => (rs.pending.rejected.toList, rs.pending.confirmed.toList)) (noOutput := true) == some ([3], [4])
-- The page is gone: closed, with no event after the start's `running`.
#guard with1 #[(0, #[])] (fun rs => (rs.state == .closed, rs.pending.stateChanges.toList.map Api.RtState.code)) == some (true, [1])

-- A device of 6 channels: the stereo destination up-mixed by the speaker rule (L and R to the first
-- two; the others silent).
#guard ((ofOpen #[n 1, d 48000.0, n 6, n 1024, n 1]).map fun rs =>
  let rs := applyBatch rs #[(176, #[n 1, t "constantSource"]), (177, #[n 1, n 1, n 0, n 0, n 0, n 0]), (181, #[n 1, n 1, d 0.0])]
  let f := (fill 1 rs ⟨#[]⟩).2
  (f.size, (List.range 6).map fun ch => f.get! (6 * 5 + ch))) == some (768, [1.0, 1.0, 0.0, 0.0, 0.0, 0.0])

-- Rule d: an oscillator plays quantum 0, a second one is started at quantum 20 and plays 2 quanta,
-- through a gain, a panner and a biquad. With `skipIdle` the quanta between (and after) are rendered
-- with no walk of the plan once the biquad's tail is cut; the frames equal those of a walk of every
-- node to within `2^-120` (the cut tail, rule b; bit for bit elsewhere), also after a batch that
-- starts a third oscillator during the quiet quanta.
private def quietMsgs : Array (Nat × Array ByteArray) :=
  #[(176, #[n 1, t "oscillator"]), (176, #[n 1, t "oscillator"]), (176, #[n 1, t "gain"]),
    (176, #[n 1, t "stereoPanner"]), (176, #[n 1, t "biquadFilter"]),
    (177, #[n 1, n 1, n 0, n 3, n 0, n 0]), (177, #[n 1, n 2, n 0, n 3, n 0, n 0]),
    (177, #[n 1, n 3, n 0, n 4, n 0, n 0]), (177, #[n 1, n 4, n 0, n 5, n 0, n 0]),
    (177, #[n 1, n 5, n 0, n 0, n 0, n 0]),
    (181, #[n 1, n 1, d 0.0]), (182, #[n 1, n 1, d (128.0 / 48000.0)]),
    (181, #[n 1, n 2, d (20.0 * 128.0 / 48000.0)]), (182, #[n 1, n 2, d (22.0 * 128.0 / 48000.0)])]
private def later : Array (Nat × Array ByteArray) :=
  #[(176, #[n 1, t "oscillator"]), (177, #[n 1, n 6, n 0, n 3, n 0, n 0]),
    (181, #[n 1, n 6, d (300.0 * 128.0 / 48000.0)]), (182, #[n 1, n 6, d (301.0 * 128.0 / 48000.0)])]
private def runQuiet (skip : Bool) : Option (List (List Float) × Nat) :=
  (ofOpen open1).map fun rs0 =>
    let sk := fun (r : State) => { r with plan := { r.plan with skipIdle := skip } }
    let rs := sk (applyBatch rs0 quietMsgs)
    let (rs, a) := (List.range 250).foldl (fun (p : State × List (List Float)) _ =>
      let r := quantum p.1; (r.1, r.2.data.toList :: p.2)) (rs, [])
    let rs := sk (applyBatch rs later)
    let (rs, a) := (List.range 150).foldl (fun (p : State × List (List Float)) _ =>
      let r := quantum p.1; (r.1, r.2.data.toList :: p.2)) (rs, a)
    (a.reverse, (rs.bySecond.foldl Render.Counts.add rs.secCounts).skipped)
#guard match runQuiet true, runQuiet false with
  | some (a, sk), some (b, sk0) =>
    a.length == 400 && b.length == 400 && sk0 == 0 && sk > 300 &&
    (List.zip a b).all (fun (x, y) => x.length == y.length &&
      (List.zip x y).all fun (u, v) => (u - v).abs < Float.pow 2.0 (-120.0)) &&
    -- the three notes sound
    [0, 21, 300].all fun i => (a.getD i []).any (· != 0)
  | _, _ => false

-- The quanta needed for the target.
#guard quantaFor 1024 0 128 == 8 && quantaFor 1024 1000 128 == 1 && quantaFor 1024 1024 128 == 0 &&
  quantaFor 1024 2000 128 == 0 && quantaFor 1000 0 128 == 8

-- The effective target: iOS (reads of 1,024 frames, target 1,024, ring 8,192) keeps 2,048; before
-- the first read, the target; a large read is held within the ring.
#guard effectiveTarget 1024 1024 0 8192 128 == 2048 && effectiveTarget 1024 0 0 8192 128 == 1024 &&
  effectiveTarget 4096 256 0 16384 128 == 4096 && effectiveTarget 1024 8192 0 8192 128 == 8064
-- An AAudio output with bursts of 192 frames and a buffer of 960 (issue 1528): two reads and the
-- buffer, 1,344 frames, above a target of 1,024.
#guard effectiveTarget 1024 192 960 8192 128 == 1344

-- Merging reports.
#guard (mergeReport { framesRendered := 10, ended := #[1] } { framesRendered := 5, ended := #[2], confirmed := #[3] }).framesRendered == 10
#guard (mergeReport { framesRendered := 10, ended := #[1] } { framesRendered := 5, ended := #[2], confirmed := #[3] }).ended.toList == [1, 2]

end Tests

end L4Factoidal.WebAudio.RenderSide
