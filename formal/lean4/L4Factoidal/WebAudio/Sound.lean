/-
# The sound setting: "Sound: on" or "Sound: off"

Issue https://github.com/danbri/factoidal-core/issues/1528. Owner, 2026-12-08, verbatim: "also
how can we turn audio back on? It feels maybe compiled out, whereas a simple SETTING for muted
would have worked better and been easier to reverse on all platforms". Owner, 2026-12-09:
"Subagent to enable audio otherwise".

One value, the same on every platform (CLAUDE.md, "Cross-platform behaviour is written in Lean"):

* The Settings page shows it with a state label (`label`: "Sound: on", "Sound: off"; owner,
  2026-12-03: "when a state write \"sound: on\" (or off)") and a link that changes it
  (`foafnaut://sound/off`). The profile keeps it (`WebState.Settings.sound`).
* A launch option sets it for measured runs: the environment variable `FOAFNAUT_SOUND` (`on` or
  `off`), which a host sets from its own launch argument (iOS `-BubblePopSound off`, Android
  `--es sound off`; on the desktop the variable itself is the option). The launch option wins over the saved value
  (`effective`), so a measured run does not depend on the profile of the device.
* The engine applies it at the sink boundary (`WebAudioRun`): every block of frames that a
  rendering task writes to the audio sink goes through `gate`. With "Sound: off" the block is
  silence of the same size, so the output's clock, the context's `currentTime` and the
  all-or-nothing write rule (`Ring.write`) do not change; no sample value that a page made reaches
  the output.

This file has no IO. Hosts only pass the saved value and the launch option; they decide nothing.
-/
namespace L4Factoidal.WebAudio

/-- The sound setting. `on` is the default. -/
inductive Sound where
  | on
  | off
  deriving BEq, DecidableEq, Repr, Inhabited

namespace Sound

/-- The state label of Settings and of records (form `name: value`). -/
def label : Sound → String
  | .on => "Sound: on"
  | .off => "Sound: off"

/-- The word of the value, in requests, records and `foafnaut://sound/WORD`. -/
def word : Sound → String
  | .on => "on"
  | .off => "off"

/-- The value of a word: `on` or `off`, nothing else (a launch option with another value is
ignored, not read as off). -/
def ofWord? : String → Option Sound
  | "on" => some .on
  | "off" => some .off
  | _ => none

/-- The value of a saved Bool (`WebState.Settings.sound`). -/
def ofBool (b : Bool) : Sound := if b then .on else .off

def toBool : Sound → Bool
  | .on => true
  | .off => false

/-- The value that applies: the launch option, else the saved value, else on. -/
def effective (launch saved : Option Sound) : Sound :=
  match launch with
  | some s => s
  | none => saved.getD .on

/-- The new value for a command argument: `on`, `off`, or `toggle` (also empty). -/
def choose (current : Sound) (argument : String) : Option Sound :=
  if argument == "toggle" || argument.isEmpty then
    some (if current == .on then .off else .on)
  else ofWord? argument

/-- The frames that go to the audio sink: unchanged with `on`; with `off`, silence (0.0) of the
same size. -/
def gate (s : Sound) (frames : FloatArray) : FloatArray :=
  match s with
  | .on => frames
  | .off => ⟨Array.replicate frames.size 0.0⟩

/-- Says: the gate keeps the number of values, so the all-or-nothing write takes the same number
of frames with either value and the output's clock does not change. -/
theorem gate_size (s : Sound) (frames : FloatArray) : (gate s frames).size = frames.size := by
  cases s <;> simp [gate, FloatArray.size]

/-- Says: with "Sound: on" the frames reach the sink unchanged. -/
theorem gate_on (frames : FloatArray) : gate .on frames = frames := rfl

/-- Says: with "Sound: off" every value given to the sink is 0.0 (silence), whatever the page
rendered. Does not say: anything about a sound that the host plays by other means (none exists in
the engine's hosts), or about the device volume. -/
theorem gate_off_silent (frames : FloatArray) (i : Nat) (h : i < (gate .off frames).size) :
    (gate .off frames)[i] = 0.0 := by
  show FloatArray.get _ i h = _
  simp only [gate, FloatArray.get]
  exact Array.getElem_replicate ..

/-- Says: the launch option, when given, is the value that applies, whatever is saved. -/
theorem effective_launch (s : Sound) (saved : Option Sound) : effective (some s) saved = s := rfl

/-- Says: with no launch option and nothing saved, sound is on. -/
theorem effective_default : effective none none = .on := rfl

/-- Says: a word read back from `word` is the same value. -/
theorem ofWord_word (s : Sound) : ofWord? s.word = some s := by cases s <;> rfl

theorem ofBool_toBool (s : Sound) : ofBool s.toBool = s := by cases s <;> rfl

#print axioms gate_off_silent

#guard Sound.label .on == "Sound: on" && Sound.label .off == "Sound: off"
#guard ofWord? "off" == some .off && ofWord? "on" == some .on && ofWord? "0" == none && ofWord? "OFF" == none
#guard effective none (some .off) == .off && effective (some .on) (some .off) == .on
#guard choose .on "toggle" == some .off && choose .off "" == some .on && choose .on "off" == some .off
#guard choose .on "loud" == none
#guard (gate .off ⟨#[0.5, -1.0, 0.25]⟩).data == #[0.0, 0.0, 0.0]
#guard (gate .on ⟨#[0.5, -1.0]⟩).data == #[0.5, -1.0]
#guard (gate .off ⟨#[]⟩).size == 0

end Sound

end L4Factoidal.WebAudio
