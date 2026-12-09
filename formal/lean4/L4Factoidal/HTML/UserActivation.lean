/-
L4Factoidal.HTML.UserActivation — user activation of a page (HTML §6.4.3 "Tracking user
activation") and the steps of `showPicker()` for `input` (HTML §4.10.5.4) and `select`
(HTML §4.10.7). Issue: https://github.com/danbri/factoidal-core/issues/1533.

## User activation

HTML §6.4.3: "Each Window W has a last activation timestamp, which is initially positive
infinity." A window has *sticky activation* when the timestamp is not positive infinity, and
*transient activation* when "the current high resolution time is greater than or equal to the
last activation timestamp in W, and the current high resolution time is less than the last
activation timestamp in W plus the transient activation duration". "Consume user activation":
"If W's last activation timestamp is not positive infinity, then set it to negative infinity."

`State` holds the timestamp in two fields: `sticky` is false exactly when the timestamp is
positive infinity, and `last` is `none` when it is negative infinity (or positive infinity).
Only `notify` sets `last` to a time. The engine calls it from trusted input only
(`labs/demos/foafnaut/WebScripts.lean`, `activateLean`, on `WebDriver.Input.activates`); the
op that page script calls (`op`) can only read the state or consume it (`op_no_gain`).

The transient activation duration is "implementation-defined"; `duration` is 5000 ms, the
value of Chrome and Firefox (`dom.user_activation.transient.timeout`).

Commands (`web_api` op 207, `Hosts.Page`): field 0 is `q` (query) or `c` (consume if active).
The answer of `q` is two characters, `1` or `0` each: sticky, transient. The answer of `c` is
`1` when the window had transient activation (and the activation is now consumed), else `0`.
Field 0 `i` or `s` runs the steps of `showPicker()` (below) and answers an exception name, or
`` (no exception: the picker is shown, if applicable, and the activation consumed).

## `showPicker()`

The facts are the engine's (`prelude.js` asks Lean's node queries for them): whether the
control is disabled (`DOM.Forms`, node query 11), whether the `readonly` attribute is present,
the type state, whether the document's origin is not same origin with the top-level origin
(a frame in a session of its own), and whether a `select` is being rendered (it has a layout
box). The order of the checks is the specification's.

What this module does not do: show a picker. The engine has no host picker for any input type
or for `select` yet; "show the picker, if applicable" here only consumes the activation. Issue
https://github.com/danbri/factoidal-core/issues/1533.
-/
namespace L4Factoidal.HTML.UserActivation

/-- HTML §6.4.3: "transient activation duration", in ms (implementation-defined). -/
def duration : Nat := 5000

/-- The last activation timestamp of a window. `sticky = false`: positive infinity (never
activated). `sticky = true, last = none`: negative infinity (consumed). `last = some t`: time
`t` (ms, the event loop's clock). -/
structure State where
  sticky : Bool := false
  last : Option Nat := none
  deriving Inhabited, Repr, DecidableEq

/-- HTML §6.4.3, "activation notification" step 3: set the last activation timestamp to the
current high resolution time. Called for trusted input only. -/
def notify (_s : State) (now : Nat) : State := { sticky := true, last := some now }

/-- HTML §6.4.3, "sticky activation": the timestamp is not positive infinity. -/
def hasBeenActive (s : State) : Bool := s.sticky

/-- HTML §6.4.3, "transient activation". -/
def isActive (s : State) (now : Nat) : Bool :=
  match s.last with
  | some t => s.sticky && t ≤ now && now < t + duration
  | none => false

/-- HTML §6.4.3, "consume user activation": negative infinity, when not positive infinity. -/
def consume (s : State) : State := { s with last := none }

/-! ## `showPicker()` -/

/-- The input types whose `readonly` attribute applies (HTML §4.10.5.3.3, the summary table of
§4.10.5: Text, Search, Telephone, URL, Email, Password, Date, Month, Week, Time, Local Date and
Time, Number). For the others the attribute does not make the control immutable. -/
def readonlyApplies (type : String) : Bool :=
  ["text", "search", "tel", "url", "email", "password", "date", "month", "week", "time",
    "datetime-local", "number"].contains type

/-- The facts of a `showPicker()` call. `type` is the input's type state ("" for a `select`). -/
structure Facts where
  disabled : Bool
  readonly : Bool
  type : String
  /-- The relevant settings object's origin is not same origin with its top-level origin. -/
  crossOriginTop : Bool
  /-- A `select` is being rendered (has a layout box). Not read for `input`. -/
  rendered : Bool := true
  deriving Repr

/-- The result of the steps: an exception to throw, or "show the picker, if applicable". -/
inductive Outcome where
  | invalidState | security | notAllowed | notSupported | show
  deriving Repr, DecidableEq

def Outcome.name : Outcome → String
  | .invalidState => "InvalidStateError" | .security => "SecurityError"
  | .notAllowed => "NotAllowedError" | .notSupported => "NotSupportedError" | .show => ""

/-- An input is mutable (HTML §4.10.5): not disabled, and no `readonly` attribute where the
attribute applies. -/
def inputMutable (f : Facts) : Bool := !f.disabled && !(f.readonly && readonlyApplies f.type)

/-- HTML §4.10.5.4, "The showPicker() method steps are":
1. If this is not mutable, then throw an "InvalidStateError" DOMException.
2. If this's relevant settings object's origin is not same origin with the relevant settings
   object's top-level origin, and this's type attribute is not in the File Upload state or
   Color state, then throw a "SecurityError" DOMException.
3. If this's relevant global object does not have transient activation, then throw a
   "NotAllowedError" DOMException.
4. Show the picker, if applicable, for this. -/
def inputOutcome (f : Facts) (active : Bool) : Outcome :=
  if !inputMutable f then .invalidState
  else if f.crossOriginTop && f.type != "file" && f.type != "color" then .security
  else if !active then .notAllowed
  else .show

/-- HTML §4.10.7, `select`'s "showPicker() method steps":
1. If this is not mutable, then throw an "InvalidStateError" DOMException.
2. If this's relevant settings object's origin is not same origin with the relevant settings
   object's top-level origin, then throw a "SecurityError" DOMException.
3. If this's relevant global object does not have transient activation, then throw a
   "NotAllowedError" DOMException.
4. If this is not being rendered, then throw a "NotSupportedError" DOMException.
5. Show the picker, if applicable, for this.
A `select` is mutable when it is not disabled (`readonly` does not apply to it). -/
def selectOutcome (f : Facts) (active : Bool) : Outcome :=
  if f.disabled then .invalidState
  else if f.crossOriginTop then .security
  else if !active then .notAllowed
  else if !f.rendered then .notSupported
  else .show

/-- "Show the picker, if applicable" (HTML §4.10.5.4) step 3, "Consume user activation given
element's relevant global object", after its steps 1 and 2 (transient activation, mutable),
which the outcome `show` already holds. The activation is consumed only on `show`. -/
def run (s : State) (now : Nat) (select : Bool) (f : Facts) : State × Outcome :=
  let o := if select then selectOutcome f (isActive s now) else inputOutcome f (isActive s now)
  (if o == .show then consume s else s, o)

/-- The facts in the fields of op 207 `i` or `s`: disabled, readonly, cross-origin and
rendered as `1` or `0`, then the type. -/
def factsOf (fs : List String) : Facts :=
  let b := fun (i : Nat) => fs[i]? == some "1"
  { disabled := b 0, readonly := b 1, crossOriginTop := b 2, rendered := b 3,
    type := fs[4]?.getD "" }

/-- Op 207 (`web_api`, served by `Hosts.Page` with the event loop's clock): see the module
doc. Answers `none` for a malformed command. -/
def op (s : State) (now : Nat) : List String → State × Option String
  | ["q"] => (s, some ((if hasBeenActive s then "1" else "0") ++ (if isActive s now then "1" else "0")))
  | ["c"] => if isActive s now then (consume s, some "1") else (s, some "0")
  | cmd :: rest =>
    if cmd == "i" || cmd == "s" then
      let r := run s now (cmd == "s") (factsOf rest)
      (r.1, some r.2.name)
    else (s, none)
  | [] => (s, none)

/-! ## Theorems -/

theorem consume_inactive (s : State) (now : Nat) : isActive (consume s) now = false := by
  simp [isActive, consume]

/-- Kind: property. Says: the steps of `showPicker()` leave the activation as it was, or
consume it; nothing else. -/
theorem run_state (s : State) (now : Nat) (sel : Bool) (f : Facts) :
    (run s now sel f).1 = s ∨ (run s now sel f).1 = consume s := by
  unfold run
  by_cases h : ((if sel = true then selectOutcome f (isActive s now) else inputOutcome f (isActive s now)) == .show) = true
  · exact Or.inr (by simp only [h, if_true])
  · exact Or.inl (by simp only [h]; rfl)

/-- Kind: safety property (page script cannot make activation).
Says: no command of op 207, which is all that page script can call, gives the window
transient activation it did not have, or sticky activation it did not have.
Does not say: that the engine calls `notify` only for trusted input; that is the code of
`WebScripts.activateLean` and `Hosts.LeanJS.Session.run_trusted`. -/
theorem op_no_gain (s : State) (now : Nat) (cmd : List String) :
    (isActive (op s now cmd).1 now = true → isActive s now = true) ∧
    ((op s now cmd).1.sticky = s.sticky) := by
  unfold op
  split
  · exact ⟨id, rfl⟩
  · split
    · exact ⟨fun h => (by rw [consume_inactive] at h; cases h), rfl⟩
    · exact ⟨id, rfl⟩
  · split
    · rcases run_state s now (_ == "s") (factsOf _) with h | h
      · exact ⟨fun ha => (by rw [h] at ha; exact ha), (by rw [h])⟩
      · exact ⟨fun ha => (by rw [h, consume_inactive] at ha; cases ha), (by rw [h]; rfl)⟩
    · exact ⟨id, rfl⟩
  · exact ⟨id, rfl⟩

/-- Kind: property (HTML §4.10.5.4 step 3, §4.10.7 step 3).
Says: a picker is shown only with transient activation, and showing it consumes the activation.
Does not say: anything about what the picker looks like (there is none yet). -/
theorem run_show (s : State) (now : Nat) (sel : Bool) (f : Facts)
    (h : (run s now sel f).2 = .show) : isActive s now = true ∧ (run s now sel f).1 = consume s := by
  unfold run at *
  simp only at h ⊢
  refine ⟨?_, by rw [h]; rfl⟩
  cases sel <;> simp [inputOutcome, selectOutcome] at h <;> (repeat' split at h) <;> simp_all

/-- Kind: property. Says: a step that throws leaves the activation as it was ("readonly
showPicker() does not consume user activation"). -/
theorem run_throw (s : State) (now : Nat) (sel : Bool) (f : Facts)
    (h : (run s now sel f).2 ≠ .show) : (run s now sel f).1 = s := by
  unfold run at *
  simp only at h ⊢
  have h' : ((if sel = true then selectOutcome f (isActive s now) else inputOutcome f (isActive s now)) == .show) = false := by
    cases hx : ((if sel = true then selectOutcome f (isActive s now) else inputOutcome f (isActive s now)) == .show)
    · rfl
    · exact absurd (eq_of_beq hx) h
  simp only [h']; rfl

/-- Kind: property. Says: a disabled control always throws InvalidStateError, whatever else
holds (HTML §4.10.5.4 step 1, §4.10.7 step 1). -/
theorem run_disabled (s : State) (now : Nat) (sel : Bool) (f : Facts) (h : f.disabled = true) :
    (run s now sel f).2 = .invalidState := by
  cases sel <;> simp [run, inputOutcome, selectOutcome, inputMutable, h]

#guard isActive (notify {} 100) 100 && isActive (notify {} 100) 5099 && !isActive (notify {} 100) 5100
#guard !isActive (notify {} 100) 99
/-! ## One state for each window

HTML §6.4.3: "Each Window W has a last activation timestamp". A window that `window.open`
makes (an auxiliary navigable, HTML §7.3.1.7) has a Window of its own, so its timestamp starts
at positive infinity: the opener's activation does not reach it. "Activation notification"
(HTML §6.4.3 steps 4 and 5) reaches the ancestors of the document and its same-origin
descendants, never another top-level traversable. The engine keys each window by its
top-level traversable: 0 for the page, the element id of the navigable for an auxiliary one
(`Hosts.Dom.traversableOf`). A same-origin frame shares the state of its top-level traversable
here; a separate state for a cross-origin frame is
https://github.com/danbri/factoidal-core/issues/1556. -/

/-- The states of the auxiliary windows, by key (never 0). -/
abbrev Others := List (Nat × State)

/-- The state of window `key` (a key with no entry: never activated). -/
def lookup (others : Others) (key : Nat) : State :=
  ((others.find? (·.1 == key)).map (·.2)).getD {}

/-- Window `key` now has state `st`. -/
def store (others : Others) (key : Nat) (st : State) : Others :=
  (key, st) :: others.filter (·.1 != key)

theorem lookup_store (o : Others) (k : Nat) (st : State) : lookup (store o k st) k = st := by
  simp [lookup, store]

theorem find_filter_other (xs : Others) (k j : Nat) (h : j ≠ k) :
    (xs.filter (·.1 != k)).find? (·.1 == j) = xs.find? (·.1 == j) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x.1 = k
    · have hj : x.1 ≠ j := fun e => h (e ▸ hx)
      rw [List.filter_cons_of_neg (by simp [hx]), ih, List.find?_cons_of_neg (by simp [hj])]
    · rw [List.filter_cons_of_pos (by simp [hx]), List.find?_cons, List.find?_cons, ih]

theorem lookup_store_other (o : Others) (k j : Nat) (st : State) (h : j ≠ k) :
    lookup (store o k st) j = lookup o j := by
  have hk : k ≠ j := Ne.symm h
  simp only [lookup, store]
  rw [List.find?_cons_of_neg (by simp [hk]), find_filter_other o k j h]

/-- A new window has no activation. -/
theorem lookup_new (k : Nat) : hasBeenActive (lookup [] k) = false := rfl

#guard hasBeenActive (lookup (store [] 5 (notify {} 1)) 5) && !hasBeenActive (lookup (store [] 5 (notify {} 1)) 6)

#guard !isActive {} 0 && !hasBeenActive {} && hasBeenActive (consume (notify {} 3))
#guard (op (notify {} 10) 20 ["q"]).2 == some "11"
#guard (op {} 20 ["q"]).2 == some "00"
#guard (op (notify {} 10) 20 ["c"]).2 == some "1" && (op (op (notify {} 10) 20 ["c"]).1 20 ["q"]).2 == some "10"
#guard (op {} 20 ["c"]).2 == some "0"
-- input: disabled first, then cross-origin (not file or color), then activation
#guard (op (notify {} 0) 1 ["i", "1", "0", "1", "1", "date"]).2 == some "InvalidStateError"
#guard (op (notify {} 0) 1 ["i", "0", "1", "0", "1", "text"]).2 == some "InvalidStateError"
#guard (op (notify {} 0) 1 ["i", "0", "1", "0", "1", "checkbox"]).2 == some ""
#guard (op (notify {} 0) 1 ["i", "0", "0", "1", "1", "text"]).2 == some "SecurityError"
#guard (op {} 1 ["i", "0", "0", "1", "1", "color"]).2 == some "NotAllowedError"
#guard (op {} 1 ["i", "0", "0", "1", "1", "file"]).2 == some "NotAllowedError"
#guard (op {} 1 ["i", "0", "0", "0", "1", "date"]).2 == some "NotAllowedError"
-- readonly: the activation stays; a shown picker consumes it
#guard (op (op (notify {} 0) 1 ["i", "0", "1", "0", "1", "date"]).1 1 ["q"]).2 == some "11"
#guard (op (op (notify {} 0) 1 ["i", "0", "0", "0", "1", "date"]).1 1 ["q"]).2 == some "10"
-- select: rendered is checked after activation
#guard (op (notify {} 0) 1 ["s", "0", "0", "0", "0", ""]).2 == some "NotSupportedError"
#guard (op {} 1 ["s", "0", "0", "0", "0", ""]).2 == some "NotAllowedError"
#guard (op (notify {} 0) 1 ["s", "0", "0", "1", "1", ""]).2 == some "SecurityError"
#guard (op (notify {} 0) 1 ["s", "1", "0", "0", "1", ""]).2 == some "InvalidStateError"
#guard (op (notify {} 0) 1 ["s", "0", "0", "0", "1", ""]).2 == some ""
#guard (op {} 1 ["x"]).2 == none

end L4Factoidal.HTML.UserActivation

#print axioms L4Factoidal.HTML.UserActivation.op_no_gain
#print axioms L4Factoidal.HTML.UserActivation.run_show
