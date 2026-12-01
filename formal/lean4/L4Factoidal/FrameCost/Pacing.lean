/-! Animation pacing from Foafnaut 0.38's `gpu_pacing.ts`.
The device supplies elapsed GPU time in microseconds. The guard limits only work driven by the page's
animation clock. Drawing in response to input remains immediately eligible. -/
namespace L4Factoidal.FrameCost

structure AnimationPacing where
  slowed : Bool := false
  heavyFrames : Nat := 0
  lightFrames : Nat := 0
  lastUs : Nat := 0
  deriving Repr

def AnimationPacing.record (state : AnimationPacing) (elapsedUs : Nat) : AnimationPacing :=
  let heavy := if elapsedUs > 250000 then min 3 (state.heavyFrames + 1) else 0
  let light := if elapsedUs < 125000 then min 3 (state.lightFrames + 1) else 0
  let slowed := if state.slowed then light < 3 else heavy == 3
  ⟨slowed, heavy, light, elapsedUs⟩

/-- Zero means the draw may proceed immediately. -/
def AnimationPacing.delay (state : AnimationPacing) (input : Bool) : Nat :=
  if input || !state.slowed then 0 else min 5000000 (max 500000 (3 * state.lastUs))

theorem AnimationPacing.input_delay (state : AnimationPacing) : state.delay true = 0 := rfl

theorem AnimationPacing.delay_le (state : AnimationPacing) (input : Bool) :
    state.delay input ≤ 5000000 := by
  unfold AnimationPacing.delay
  split
  · decide
  · exact Nat.min_le_left _ _

theorem AnimationPacing.record_counts (state : AnimationPacing) (us : Nat) :
    (state.record us).heavyFrames ≤ 3 ∧ (state.record us).lightFrames ≤ 3 := by
  constructor
  · change (if us > 250000 then min 3 (state.heavyFrames + 1) else 0) ≤ 3
    split <;> first | exact Nat.min_le_left _ _ | decide
  · change (if us < 125000 then min 3 (state.lightFrames + 1) else 0) ≤ 3
    split <;> first | exact Nat.min_le_left _ _ | decide

private def replay (samples : List Nat) : AnimationPacing :=
  samples.foldl (fun state ms => state.record (1000 * ms)) {}

#guard (replay [400, 400]).delay false == 0
#guard (replay [400, 400, 400]).delay false == 1200000
#guard (replay [400, 400, 400, 20, 20]).delay false == 500000
#guard (replay [400, 400, 400, 20, 20, 20]).delay false == 0
#guard (replay [300, 300, 300, 200, 200, 200]).delay false == 600000
#guard (replay [4000, 4000, 4000]).delay false == 5000000
#guard (replay [250, 250, 250]).delay false == 0
#guard (replay [251, 251, 251, 125, 125, 125]).delay false == 500000

#print axioms AnimationPacing.input_delay
#print axioms AnimationPacing.delay_le
#print axioms AnimationPacing.record_counts

end L4Factoidal.FrameCost
