-- `rubberReturn` converts to `Float` in each frame of a return: no decimal parse per call.
import L4Factoidal.Prim.FloatOfNat
/-! Session history and the key table of the browser. The host keeps the value
between calls and loads the URL that Lean returns. It makes no history decision. -/
namespace WebHistory

def maxEntries : Nat := 100

structure History where
  entries : Array String := #[]
  index : Nat := 0
  deriving BEq, Repr

def History.current (h : History) : Option String := h.entries[h.index]?
def History.canBack (h : History) : Bool := h.index > 0
def History.canForward (h : History) : Bool := h.index+1 < h.entries.size

/-- A new page removes the forward entries. The same URL again changes nothing,
and over the limit the oldest entry goes. -/
def History.push (h : History) (url : String) : History :=
  if h.current == some url then h else
  let kept := (h.entries.extract 0 (h.index+1)).push url
  let kept := kept.extract (kept.size-maxEntries) kept.size
  {entries:=kept,index:=kept.size-1}

def History.back (h : History) : History := if h.canBack then {h with index:=h.index-1} else h
def History.forward (h : History) : History := if h.canForward then {h with index:=h.index+1} else h

/-- Command numbers of the window. Menus and keys both send them. -/
def backCommand : Nat := 6
def forwardCommand : Nat := 7
def reloadCommand : Nat := 8

/-- The history after a command, and the URL to load. A command at the end of the
list loads nothing. Reload keeps the index. -/
def apply (command : Nat) (h : History) : History × Option String :=
  if command == backCommand then (h.back,if h.canBack then h.back.current else none)
  else if command == forwardCommand then (h.forward,if h.canForward then h.forward.current else none)
  else if command == reloadCommand then (h,h.current)
  else (h,none)

/-- Command numbers of the tab, find, scroll and stop commands (issue 1268). -/
def newTabCommand : Nat := 10
def closeTabCommand : Nat := 11
def reopenTabCommand : Nat := 20
/-- Tab 1 to 8 is 21 to 28; 29 is the last tab, as Command-9 in the common browsers. -/
def selectTabCommand (n : Nat) : Nat := 20+n
def lastTabCommand : Nat := 29
def nextTabCommand : Nat := 30
def previousTabCommand : Nat := 31
def findCommand : Nat := 32
def pageDownCommand : Nat := 33
def pageUpCommand : Nat := 34
def topCommand : Nat := 35
def bottomCommand : Nat := 36
def lineDownCommand : Nat := 37
def lineUpCommand : Nat := 38
def stopCommand : Nat := 39
/-- The console tab (`foafnaut://console`): Option-Command-J, as Safari and Chrome on macOS;
Control-Alt-J elsewhere (Control-Shift-J belongs to the host browser on the Hub). -/
def consoleCommand : Nat := 40
/-- About Foafnaut (the app menu): `about:foafnaut` in a new tab (issue 416). -/
def aboutCommand : Nat := 41
/-- Find Next and Find Previous: Command-G and Shift-Command-G, as the common browsers. -/
def findNextCommand : Nat := 42
def findPreviousCommand : Nat := 43
/-- File > Open File… (Command-O) and Save Page As… (Command-S), on a host with files. -/
def openFileCommand : Nat := 44
def savePageCommand : Nat := 45

/-- The View Source menu item opens an inert source view in a new tab. -/
def viewSourceCommand : Nat := 13

/-- Keys that the common desktop browsers (Safari, Chrome, Firefox, Edge) share, for
one platform: `primary` is Command on macOS and Control elsewhere. -/
private def shared (p primary : String) : List (String × String × String × Nat) :=
  [(p,primary,"=",1),(p,primary,"+",1),(p,primary,"-",2),(p,primary,"_",2),(p,"shift+"++primary,"+",1),(p,"shift+"++primary,"_",2),
   (p,primary,"0",3),(p,primary,"c",4),(p,primary,"a",5),(p,primary,"r",reloadCommand),
   (p,"shift+"++primary,"r",reloadCommand),
   (p,primary,"x",15),(p,primary,"v",14),(p,primary,"z",16),(p,"shift+"++primary,"z",17),
   (p,primary,"p",18),(p,primary,"u",viewSourceCommand),(p,primary,"l",9),(p,primary,"t",newTabCommand),(p,primary,"w",closeTabCommand),
   (p,"shift+"++primary,"t",reopenTabCommand),(p,primary,"f",findCommand),
   (p,primary,"g",findNextCommand),(p,"shift+"++primary,"g",findPreviousCommand)] ++
  ((List.range 8).map fun i => (p,primary,toString (i+1),selectTabCommand (i+1))) ++
  [(p,primary,"9",lastTabCommand),
   (p,"control","Tab",nextTabCommand),(p,"shift+control","Tab",previousTabCommand),
   (p,"","Space",pageDownCommand),(p,"shift","Space",pageUpCommand),
   (p,"","PageDown",pageDownCommand),(p,"","PageUp",pageUpCommand),
   (p,"","Home",topCommand),(p,"","End",bottomCommand),
   (p,"","ArrowDown",lineDownCommand),(p,"","ArrowUp",lineUpCommand),
   (p,"","Escape",stopCommand)]

/-- Platform, modifier, key, command. Key names are those of `KeyboardEvent.key`
(UI Events KeyboardEvent key Values), with "Space" for " ". A modifier is "" or the
names "shift", "control", "alt", "command" joined by "+" in that order
(`modifierName`). On macOS AppKit matches the keys with Command through the menu, and
sends the others (`pageKey`) to this table. A host with no menu reads it all. -/
def keyTable : List (String × String × String × Nat) :=
  [("mac","command","ArrowLeft",backCommand),("mac","command","ArrowRight",forwardCommand),
   ("mac","command","[",backCommand),("mac","command","]",forwardCommand),
   -- Safari and Chrome: Shift-Command-[ and ] change tab; Command-Up and Down go to the ends.
   ("mac","shift+command","{",previousTabCommand),("mac","shift+command","}",nextTabCommand),
   ("mac","command","ArrowUp",topCommand),("mac","command","ArrowDown",bottomCommand),
   ("mac","command",".",stopCommand),("mac","alt+command","j",consoleCommand),
   ("mac","command","o",openFileCommand),("mac","command","s",savePageCommand)] ++ shared "mac" "command" ++
  [("other","alt","ArrowLeft",backCommand),("other","alt","ArrowRight",forwardCommand),
   ("other","control","y",17),("other","","F5",reloadCommand),("other","control","F5",reloadCommand),
   ("other","control","PageDown",nextTabCommand),("other","control","PageUp",previousTabCommand),
   ("other","control","Home",topCommand),("other","control","End",bottomCommand),
   ("other","control+alt","j",consoleCommand)] ++ shared "other" "control"

/-- The modifier name of `keyTable` for the bits that the window library sends:
1 Shift, 2 Command, 4 Option (alt), 8 Control. -/
def modifierName (bits : Nat) : String :=
  "+".intercalate ((if bits % 2 == 1 then ["shift"] else []) ++ (if bits / 8 % 2 == 1 then ["control"] else []) ++
    (if bits / 4 % 2 == 1 then ["alt"] else []) ++ (if bits / 2 % 2 == 1 then ["command"] else []))

/-- `KeyboardEvent.key` names of the macOS virtual key codes that the table uses. -/
def macKeyName : Nat → Option String
  | 49 => some "Space" | 116 => some "PageUp" | 121 => some "PageDown" | 115 => some "Home"
  | 119 => some "End" | 125 => some "ArrowDown" | 126 => some "ArrowUp" | 123 => some "ArrowLeft"
  | 124 => some "ArrowRight" | 53 => some "Escape" | 48 => some "Tab" | 96 => some "F5"
  | _ => none

/-- The tab that a tab command shows, of `count` tabs with `active` shown. Command-1 to
8 past the last tab do nothing; Command-9 is the last tab; next and previous wrap. -/
def tabTarget (command active count : Nat) : Option Nat :=
  if count == 0 then none
  else if command == lastTabCommand then some (count-1)
  else if command > reopenTabCommand && command < lastTabCommand then
    if command-reopenTabCommand-1 < count then some (command-reopenTabCommand-1) else none
  else if command == nextTabCommand then some ((active+1) % count)
  else if command == previousTabCommand then some ((active+count-1) % count)
  else none

/-- The maximum number of tab slots in a window. -/
def tabLimit : Nat := 32
def closedTabLimit : Nat := 25

inductive TabChange where
  | openTab (active : Nat)
  | reopen (closed active : Nat)
  | select (active : Nat)
  | close (index active : Nat)
  | closeWindow
  deriving BEq, Repr

/-- A full strip cannot request a new session. An inactive insert preserves the selection. -/
def openTab (active count : Nat) (foreground : Bool) : Option TabChange :=
  if active < count ∧ count < tabLimit then
    some (.openTab (if foreground then count else active))
  else none

/-- Close the selected or inactive tab. If the tab to its right exists it takes the vacated
index. Removing an earlier tab shifts the active index by one. The last tab closes the window. -/
def closeTab (active count index : Nat) : Option TabChange :=
  if active < count ∧ index < count then
    if count = 1 then some .closeWindow
    else some (.close index (min (if index < active then active-1 else active) (count-2)))
  else none

def selectTab (active count index : Nat) : Option TabChange :=
  if index < count ∧ index ≠ active then some (.select index) else none

/-- A closed tab takes the same foreground position as a new tab, within the same limit. -/
def reopenClosedTab (active count closed : Nat) : Option TabChange :=
  if closed == 0 then none else
  (openTab active count true).bind fun
    | .openTab next => some (.reopen (closed-1) next)
    | _ => none

def commandTabChange (command active count : Nat) (closed : Nat := 0) : Option TabChange :=
  if command == newTabCommand then openTab active count true
  else if command == reopenTabCommand then reopenClosedTab active count closed
  else if command == closeTabCommand then closeTab active count active
  else (tabTarget command active count).bind (selectTab active count)

def controlTabChange (control : String) (active count : Nat) : Option TabChange :=
  match control.splitOn ":" with
  | ["newTab"] => openTab active count true
  | ["tabs"] => commandTabChange nextTabCommand active count
  | ["tab",raw] => raw.toNat?.bind (selectTab active count)
  | ["close",raw] => raw.toNat?.bind (closeTab active count)
  | _ => none

theorem openTab_atLimit (active count : Nat) (h : tabLimit ≤ count) (foreground : Bool) :
    openTab active count foreground = none := by
  simp [openTab, Nat.not_lt.mpr h]

theorem openTab_active_bound (active count next : Nat) (foreground : Bool)
    (h : openTab active count foreground = some (.openTab next)) : next < count+1 := by
  unfold openTab at h
  split at h
  · rename_i valid
    have ha : active < count := valid.1
    cases foreground <;> simp_all <;> omega
  · simp at h

theorem reopenClosedTab_bounds (active count closed index next : Nat)
    (h : reopenClosedTab active count closed = some (.reopen index next)) :
    index < closed ∧ next < count+1 := by
  unfold reopenClosedTab at h
  split at h
  · simp at h
  · rename_i available
    cases opened : openTab active count true with
    | none => simp [opened] at h
    | some change =>
      cases change <;> simp [opened] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simp at available; omega, openTab_active_bound _ _ _ _ opened⟩

theorem closeTab_active_bound (active count index removed next : Nat)
    (h : closeTab active count index = some (.close removed next)) : removed < count ∧ next < count-1 := by
  unfold closeTab at h
  split at h
  · rename_i valid
    have hi : index < count := valid.2
    split at h
    · simp at h
    · rename_i multiple
      have hm : count ≠ 1 := multiple
      simp only [Option.some.injEq, TabChange.close.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨hi, Nat.lt_of_le_of_lt (Nat.min_le_right _ _) ?_⟩
      omega
  · simp at h

theorem selectTab_in_range (active count index next : Nat)
    (h : selectTab active count index = some (.select next)) : next < count := by
  unfold selectTab at h
  split at h
  · rename_i valid
    have hi : index < count := valid.1
    simp only [Option.some.injEq, TabChange.select.injEq] at h
    simpa [← h] using hi
  · simp at h

#print axioms openTab_atLimit
#print axioms openTab_active_bound
#print axioms reopenClosedTab_bounds
#print axioms closeTab_active_bound
#print axioms selectTab_in_range

#guard openTab 0 1 false == some (.openTab 0)
#guard openTab 0 1 true == some (.openTab 1)
#guard commandTabChange reopenTabCommand 0 2 3 == some (.reopen 2 2)
#guard commandTabChange reopenTabCommand 0 2 == none
#guard commandTabChange reopenTabCommand 0 tabLimit 3 == none
#guard closeTab 0 1 0 == some .closeWindow
#guard closeTab 1 3 0 == some (.close 0 0)
#guard closeTab 1 3 1 == some (.close 1 1)
#guard closeTab 2 3 2 == some (.close 2 1)
#guard controlTabChange "tabs" 2 3 == some (.select 0)
#guard controlTabChange "tab:9" 0 3 == none

/-- The scroll after a scroll command, in backing pixels: a page is four fifths of the
view, a line is `line`, and the result is between 0 and `limit`. -/
def scrollTarget (command scroll view limit line : Nat) : Option Nat :=
  let page := view*4/5
  let scroll := min scroll limit
  if command == pageDownCommand then some (min limit (scroll+page))
  else if command == pageUpCommand then some (scroll-min scroll page)
  else if command == topCommand then some 0
  else if command == bottomCommand then some limit
  else if command == lineDownCommand then some (min limit (scroll+line))
  else if command == lineUpCommand then some (scroll-min scroll line)
  else none

theorem scrollTarget_le_limit (command scroll view limit line position : Nat)
    (h : scrollTarget command scroll view limit line = some position) : position ≤ limit := by
  unfold scrollTarget at h
  have left : min scroll limit ≤ limit := Nat.min_le_right _ _
  split at h
  · simp only [Option.some.injEq] at h
    rw [← h]
    exact Nat.min_le_left _ _
  split at h
  · simp only [Option.some.injEq] at h
    omega
  split at h
  · simp_all <;> omega
  split at h
  · simp_all
  split at h
  · simp only [Option.some.injEq] at h
    rw [← h]
    exact Nat.min_le_left _ _
  split at h
  · simp only [Option.some.injEq] at h
    omega
  · contradiction

#print axioms scrollTarget_le_limit

/-- Native wheel motion is signed content movement in backing pixels. Up is
positive, so moving the content up subtracts from the page offset. -/
def wheelScroll (scroll limit : Nat) (motion : Int) : Nat :=
  min limit ((Int.ofNat (min scroll limit))-motion).toNat

theorem wheelScroll_le_limit (scroll limit : Nat) (motion : Int) :
    wheelScroll scroll limit motion ≤ limit := by
  exact Nat.min_le_left _ _

theorem wheelScroll_short_page (scroll : Nat) (motion : Int) :
    wheelScroll scroll 0 motion = 0 := by
  simp [wheelScroll]

/-- For a fixed layout, combining wheel motion in one direction preserves the
final clamped offset. The two directions may not be combined across a turn. -/
theorem wheelScroll_same_direction (scroll limit : Nat) (a b : Int)
    (same : (0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0)) :
    wheelScroll (wheelScroll scroll limit a) limit b = wheelScroll scroll limit (a+b) := by
  have cast_min (x y : Nat) : Int.ofNat (min x y) = min (Int.ofNat x) (Int.ofNat y) := by
    simp only [Nat.min_def, Int.min_def, Int.ofNat_eq_natCast, Int.ofNat_le]
    split <;> rfl
  have cast_toNat (x : Int) : Int.ofNat x.toNat = max x 0 := Int.toNat_eq_max x
  rw [wheelScroll, Nat.min_eq_left (wheelScroll_le_limit scroll limit a)]
  apply Int.ofNat_inj.mp
  change Int.ofNat (min limit (Int.ofNat (wheelScroll scroll limit a) - b).toNat) =
    Int.ofNat (wheelScroll scroll limit (a+b))
  simp only [wheelScroll, cast_min, cast_toNat]
  simp only [Int.ofNat_eq_natCast]
  rcases same with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega

#print axioms wheelScroll_same_direction

/-- The rubber band of UIScrollView (boring mode, record section 3a of the iOS foundation record):
the rows shown for a pull of `pull` rows past an edge of a view of `extent` rows,
`c · pull · extent / (c · pull + extent)` with `c = 0.55`, rounded down. Apple documents the
behaviour, not the formula; this is the widely used reconstruction of it. -/
def rubberBand (pull extent : Nat) : Nat := 55 * pull * extent / (55 * pull + 100 * extent)

/-- Kind: bound. Says: the band shows at most the pull. -/
theorem rubberBand_le_pull (pull extent : Nat) : rubberBand pull extent ≤ pull := by
  unfold rubberBand
  apply Nat.div_le_of_le_mul
  have h := Nat.mul_le_mul_right (pull * extent) (show 55 ≤ 100 by omega)
  rw [Nat.add_mul]
  have e1 : 55 * pull * extent = 55 * (pull * extent) := Nat.mul_assoc _ _ _
  have e2 : 100 * extent * pull = 100 * (pull * extent) := by
    rw [Nat.mul_assoc, Nat.mul_comm extent]
  rw [e1, e2]
  omega

/-- Kind: bound. Says: the band shows less than the view. -/
theorem rubberBand_lt_extent (pull extent : Nat) (h : 0 < extent) : rubberBand pull extent < extent := by
  unfold rubberBand
  apply Nat.div_lt_of_lt_mul
  have : 55 * pull * extent < (55 * pull + 100 * extent) * extent := by
    rw [Nat.add_mul]
    have : 0 < 100 * extent * extent := by
      apply Nat.mul_pos <;> omega
    omega
  rw [Nat.mul_comm] at this
  rw [Nat.mul_comm (55 * pull + 100 * extent)] at this
  simpa [Nat.mul_comm] using this

/-- One wheel or pan step with a pull past an edge (`pull`: rows past the top when positive,
past the bottom when negative; `pull` is not 0 only at that edge). The page is a line on which
the position less the pull is where the finger has put it: motion toward the content first takes
back the pull, the rest scrolls, and with `elastic` (a finger or a fling moves the page) the
motion past an edge becomes the new pull. Without `elastic` the position is clamped and the pull
is 0. Answers the position and the new pull. -/
def wheelScrollElastic (scroll limit : Nat) (pull motion : Int) (elastic : Bool) : Nat × Int :=
  let v : Int := ((min scroll limit : Nat) : Int) - pull - motion
  let s := min limit v.toNat
  (s, if elastic then (s : Int) - v else 0)

/-- Kind: equality. Says: with no pull the position is that of `wheelScroll`. -/
theorem wheelScrollElastic_zero (scroll limit : Nat) (motion : Int) (elastic : Bool) :
    (wheelScrollElastic scroll limit 0 motion elastic).1 = wheelScroll scroll limit motion := by
  simp [wheelScrollElastic, wheelScroll]

#guard wheelScrollElastic 0 1000 0 50 true == (0, 50)
#guard wheelScrollElastic 0 1000 50 (-80) true == (30, 0)
#guard wheelScrollElastic 1000 1000 0 (-40) true == (1000, -40)
#guard wheelScrollElastic 500 1000 0 (-40) true == (540, 0)
#guard wheelScrollElastic 0 1000 0 50 false == (0, 0)
#guard rubberBand 0 2000 == 0
#guard rubberBand 100 2000 == 53
#guard rubberBand 10000 2000 == 1466

/-- The rows of a pull shown `ms` after the finger lifts (`shown` at the lift): a critically
damped return to the edge, `shown · (1 + t/τ) · e^(−t/τ)` with τ = 60 ms, and 0 below one row.
UIScrollView bounces back with a spring; Apple documents no constant, so τ is ours (the band is
under one row of 100 at 400 ms). -/
def rubberReturn (shown ms : Nat) : Nat :=
  let t := Float.ofNat ms / 60
  let v := (Float.ofNat shown * (1 + t) * Float.exp (-t)).floor
  if v < 1 then 0 else min shown v.toUInt64.toNat

/-- Kind: bound. Says: the return never shows more than the band at the lift. -/
theorem rubberReturn_le (shown ms : Nat) : rubberReturn shown ms ≤ shown := by
  simp only [rubberReturn]
  split
  · exact Nat.zero_le _
  · exact Nat.min_le_left _ _

#guard rubberReturn 100 0 == 100
#guard rubberReturn 100 400 == 0
#guard rubberReturn 100 60 == 73

#print axioms rubberBand_le_pull
#print axioms rubberBand_lt_extent
#print axioms wheelScrollElastic_zero
#print axioms rubberReturn_le
#print axioms wheelScroll_le_limit
#print axioms wheelScroll_short_page

/-! ## The fling after a pan (UIScrollView deceleration, boring mode)

Section 3a of `docs/designissues/2026-12-03-foafnaut-ios-browser-foundation.md` (issue
https://github.com/danbri/factoidal-core/issues/1473). The host gives the speed of the finger at
the release and, on each display tick, the time at which the frame is shown
(`CADisplayLink.targetTimestamp`); Lean answers the content movement up to that time and whether
the fling has ended. Units: speed in millionths of a UIKit point per ms, time in µs.

The speed falls to 0.998 of itself in each ms (`UIScrollView.DecelerationRate.normal`); the
movement in ms `i` is the speed after `i` ms of decay, the sum of WWDC 2018 session 803
(`v · d / (1 − d)`). Inside a ms the movement is linear. A gap between two ticks counts at most
100 ms. A fling ends below 0.02 points per ms (ours; Apple gives no value). When the page is
pulled past an edge during a fling, the rest of the fling goes on into the rubber band with a
speed that falls to 0.98 of itself in each ms (ours; Apple gives no value), so the bounce follows
the speed at the edge. -/

/-- One ms of decay at `UIScrollView.DecelerationRate.normal` (0.998), rounded down. -/
def flingDecay (s : Nat) : Nat := s * 499 / 500

/-- One ms of decay past an edge (0.98, ours), rounded down. -/
def flingEdgeDecay (s : Nat) : Nat := s * 49 / 50

/-- A fling ends below this speed (0.02 points per ms; ours). -/
def flingStopSpeed : Nat := 20000

/-- The largest speed at a release (50 points per ms): a faster value is taken as this one. -/
def flingMaxSpeed : Nat := 50000000

/-- The longest gap between two steps that counts (100 ms). -/
def flingGapUs : Nat := 100000

/-- `n` ms of decay from speed `v` with `d` travelled: the speed after them and the travel. -/
def flingWalk (decay : Nat → Nat) : Nat → Nat → Nat → Nat × Nat
  | v, d, 0 => (v, d)
  | v, d, n+1 => flingWalk decay (decay v) (d + decay v) n

/-- The travel `e` µs after the start of a fling of speed `s`: whole ms by `flingWalk`, then the
part of the next ms at the speed of that ms. -/
def flingOffset (decay : Nat → Nat) (s e : Nat) : Nat :=
  let p := flingWalk decay s 0 (e / 1000)
  p.2 + decay p.1 * (e % 1000) / 1000

/-- The speed `e` µs after the start of a fling of speed `s` (after the whole ms). -/
def flingSpeedAt (decay : Nat → Nat) (s e : Nat) : Nat := (flingWalk decay s 0 (e / 1000)).1

/-- The state of a fling between ticks. `speed`: at the start of the segment; `down`: the content
moves down (the scroll goes up); `elapsedUs`: the time counted in the segment; `lastUs`: the time
of the last step; `edge`: the segment past an edge; `base`: travel before the segment. -/
structure Fling where
  speed : Nat
  down : Bool
  elapsedUs : Nat
  lastUs : Nat
  edge : Bool := false
  base : Nat := 0
  deriving BEq, Repr

def Fling.decay (f : Fling) : Nat → Nat := if f.edge then flingEdgeDecay else flingDecay

/-- The travel of the fling up to its counted time. -/
def Fling.travel (f : Fling) : Nat := f.base + flingOffset f.decay f.speed f.elapsedUs

/-- The speed of the fling now. -/
def Fling.speedNow (f : Fling) : Nat := flingSpeedAt f.decay f.speed f.elapsedUs

/-- The travel still to come at the speed of now (the sum of WWDC 2018 session 803:
`v · d / (1 − d)`, 499 v at 0.998, 49 v at 0.98). -/
def Fling.remaining (f : Fling) : Nat := f.speedNow * (if f.edge then 49 else 499)

/-- A fling from the release: `velocity` the finger's speed (signed, positive when the content
moves down), `nowUs` the time of the last tick. None when the speed is below the stop speed or
the page is pulled past an edge (UIScrollView: a release while pulled returns the page). -/
def flingStart (velocity : Int) (nowUs : Nat) (pulled : Bool) : Option Fling :=
  if pulled || velocity.natAbs < flingStopSpeed then none
  else some { speed := min velocity.natAbs flingMaxSpeed, down := velocity > 0,
              elapsedUs := 0, lastUs := nowUs }

/-- The time that a step counts: the gap from the last step, at most `flingGapUs`. -/
def flingGap (lastUs targetUs : Nat) : Nat := min (targetUs - lastUs) flingGapUs

/-- The answer of one step: the next state, the movement in this step (signed: positive when the
content moves down), and whether the fling has ended. -/
structure FlingStep where
  fling : Fling
  motion : Int
  ended : Bool
  deriving Repr

/-- At an edge (`pulled`) the rest of a fling becomes a segment past the edge, from the speed of
now; a segment past the edge stays one. -/
def Fling.atEdge (f : Fling) (pulled : Bool) : Fling :=
  if pulled && !f.edge then
    { f with base := f.travel, speed := f.speedNow, elapsedUs := 0, edge := true }
  else f

/-- One step of a fling up to `targetUs`, the time at which the frame is shown. -/
def flingStep (f0 : Fling) (targetUs : Nat) (pulled : Bool) : FlingStep :=
  let f := f0.atEdge pulled
  let g := { f with elapsedUs := f.elapsedUs + flingGap f.lastUs targetUs,
                    lastUs := max targetUs f.lastUs }
  let moved := g.travel - f.travel
  { fling := g, motion := if g.down then (moved : Int) else -(moved : Int),
    ended := g.speedNow < flingStopSpeed }

theorem flingWalk_succ (decay : Nat → Nat) (n : Nat) : ∀ v d,
    flingWalk decay v d (n+1) =
      ((decay (flingWalk decay v d n).1), (flingWalk decay v d n).2 + decay (flingWalk decay v d n).1) := by
  induction n with
  | zero => intro v d; rfl
  | succ n ih => intro v d; simp only [flingWalk] at *; exact ih _ _

theorem flingWalk_travel_mono (decay : Nat → Nat) (v d : Nat) :
    ∀ k n, (flingWalk decay v d n).2 ≤ (flingWalk decay v d (n+k)).2 := by
  intro k
  induction k with
  | zero => intro n; exact Nat.le_refl _
  | succ k ih =>
    intro n
    rw [← Nat.add_assoc, flingWalk_succ]
    exact Nat.le_trans (ih n) (Nat.le_add_right _ _)

/-- Kind: order. Says: the travel of a fling does not go down as time goes on, for any decay
(so the scroll moves in one direction during a fling). -/
theorem flingOffset_mono (decay : Nat → Nat) (s e e' : Nat) (h : e ≤ e') :
    flingOffset decay s e ≤ flingOffset decay s e' := by
  unfold flingOffset
  simp only
  have hn : e / 1000 ≤ e' / 1000 := Nat.div_le_div_right h
  rcases Nat.lt_or_eq_of_le hn with hlt | heq
  · -- the next whole ms is reached: the part of a ms is at most the travel of that ms
    have part : ∀ x r, r < 1000 → x * r / 1000 ≤ x := by
      intro x r hr
      apply Nat.div_le_of_le_mul
      have := Nat.mul_le_mul_left x (Nat.le_of_lt hr)
      rw [Nat.mul_comm 1000 x]; exact this
    have h1 := part (decay (flingWalk decay s 0 (e / 1000)).1) (e % 1000) (Nat.mod_lt _ (by decide))
    have h2 := flingWalk_travel_mono decay s 0 (e' / 1000 - (e / 1000 + 1)) (e / 1000 + 1)
    rw [flingWalk_succ] at h2
    have h3 : e / 1000 + 1 + (e' / 1000 - (e / 1000 + 1)) = e' / 1000 := by omega
    rw [h3] at h2
    simp only at h2
    omega
  · rw [← heq]
    have hr : e % 1000 ≤ e' % 1000 := by
      have := Nat.div_add_mod e 1000
      have := Nat.div_add_mod e' 1000
      omega
    have := Nat.div_le_div_right (c := 1000)
      (Nat.mul_le_mul_left (decay (flingWalk decay s 0 (e / 1000)).1) hr)
    omega

theorem flingDecay_le (x : Nat) : flingDecay x ≤ x - 1 := by unfold flingDecay; omega
theorem flingEdgeDecay_le (x : Nat) : flingEdgeDecay x ≤ x - 1 := by unfold flingEdgeDecay; omega

theorem flingWalk_speed_le (decay : Nat → Nat) (hd : ∀ x, decay x ≤ x - 1) (s : Nat) :
    ∀ n, (flingWalk decay s 0 n).1 ≤ s - n := by
  intro n
  induction n with
  | zero => simp [flingWalk]
  | succ n ih =>
    rw [flingWalk_succ]
    have := hd (flingWalk decay s 0 n).1
    simp only
    omega

/-- Kind: progress. Says: a fling ends: `1000 · s` µs after its start the speed is below the
stop speed (0 in fact), at either rate. Does not say how soon; the measured end of a fling at 3
points per ms is in the checks below. -/
theorem fling_ends (f : Fling) (h : 1000 * f.speed ≤ f.elapsedUs) : f.speedNow < flingStopSpeed := by
  unfold Fling.speedNow flingSpeedAt
  have hd : ∀ x, f.decay x ≤ x - 1 := by
    intro x; unfold Fling.decay; split
    · exact flingEdgeDecay_le x
    · exact flingDecay_le x
  have := flingWalk_speed_le f.decay hd f.speed (f.elapsedUs / 1000)
  have : f.speed ≤ f.elapsedUs / 1000 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  unfold flingStopSpeed
  omega

/-- Kind: bound. Says: a step counts at most 100 ms, and a tick later than 100 ms after the last
step counts exactly 100 ms. -/
theorem flingGap_le (l t : Nat) : flingGap l t ≤ flingGapUs := Nat.min_le_right _ _

theorem flingGap_late (l t : Nat) (h : l + flingGapUs ≤ t) : flingGap l t = flingGapUs := by
  unfold flingGap; omega

/-- Kind: equality. Says: a step to a tick more than 100 ms after the last step moves the page as
far as a step to exactly 100 ms after it, and ends the fling the same way. -/
theorem flingStep_late (f : Fling) (t : Nat) (p : Bool) (h : f.lastUs + flingGapUs ≤ t) :
    (flingStep f t p).motion = (flingStep f (f.lastUs + flingGapUs) p).motion ∧
    (flingStep f t p).ended = (flingStep f (f.lastUs + flingGapUs) p).ended := by
  have hl : (f.atEdge p).lastUs = f.lastUs := by unfold Fling.atEdge; split <;> rfl
  have g1 : flingGap (f.atEdge p).lastUs t = flingGapUs := by rw [hl]; exact flingGap_late _ _ h
  have g2 : flingGap (f.atEdge p).lastUs (f.lastUs + flingGapUs) = flingGapUs := by
    rw [hl]; exact flingGap_late _ _ (Nat.le_refl _)
  simp [flingStep, g1, g2, Fling.travel, Fling.speedNow, Fling.decay]

/-- Kind: order. Says: the movement of a step is in the direction of the fling. -/
theorem flingStep_direction (f : Fling) (t : Nat) (p : Bool) :
    ((flingStep f t p).fling.down → 0 ≤ (flingStep f t p).motion) ∧
    (!(flingStep f t p).fling.down → (flingStep f t p).motion ≤ 0) := by
  simp only [flingStep]
  constructor
  · intro hd; simp only [hd, ite_true]; exact Int.natCast_nonneg _
  · intro hd
    have : (f.atEdge p).down = false := by simpa using hd
    simp only [this, Bool.false_eq_true, ite_false]
    exact Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)

#print axioms flingOffset_mono
#print axioms fling_ends
#print axioms flingStep_late
#print axioms flingStep_direction

-- 3 points per ms: the projection of WWDC 2018 (0.998 / 0.002 · 3 = 1,497 points), here 1,495.
#guard flingOffset flingDecay 3000000 100000000 / 1000000 == 1495
-- it ends after about 2.5 s (3 / 0.02 = 150; ln 150 / 0.002 = 2,505 ms)
#guard flingSpeedAt flingDecay 3000000 2490000 ≥ flingStopSpeed &&
  flingSpeedAt flingDecay 3000000 2500000 < flingStopSpeed
-- 16 ms at 3 points per ms: 47.2 points
#guard flingOffset flingDecay 3000000 16000 == 47192031
-- half a ms moves half the speed of that ms
#guard flingOffset flingDecay 3000000 500 == 1497000
-- no fling below the stop speed or while pulled
#guard (flingStart 19999 0 false).isNone && (flingStart 3000000 0 true).isNone
#guard (flingStart (-3000000) 7 false) == some { speed := 3000000, down := false, elapsedUs := 0, lastUs := 7 }
-- a step: 16,667 µs, content moves up (scroll down)
#guard (flingStep { speed := 3000000, down := false, elapsedUs := 0, lastUs := 0 } 16667 false).motion == -49126068
-- a late tick counts 100 ms
#guard (flingStep { speed := 3000000, down := true, elapsedUs := 0, lastUs := 0 } 500000 false).fling.elapsedUs == 100000
-- an edge: the rest goes on at 0.98 a ms from the speed of now
#guard (flingStep { speed := 3000000, down := true, elapsedUs := 16000, lastUs := 16000 } 16000 true).fling.edge
#guard (flingStep { speed := 3000000, down := true, elapsedUs := 16000, lastUs := 16000 } 16000 true).motion == 0
-- past an edge the fling ends after about 250 ms (ln 150 / 0.0202 = 248 ms)
#guard flingSpeedAt flingEdgeDecay 3000000 240000 ≥ flingStopSpeed &&
  flingSpeedAt flingEdgeDecay 3000000 250000 < flingStopSpeed


#guard wheelScroll 64 400 (-16) == 80
#guard wheelScroll 80 400 16 == 64
#guard wheelScroll 4 400 16 == 0
#guard wheelScroll 396 400 (-16) == 400
#guard wheelScroll 450 400 0 == 400
#guard wheelScroll 0 400 (-1) == 1

/-- Command numbers of the edit and print commands (issue 1268). -/
def copyCommand : Nat := 4
def selectAllCommand : Nat := 5
def pasteCommand : Nat := 14
def cutCommand : Nat := 15
def undoCommand : Nat := 16
def redoCommand : Nat := 17
def printCommand : Nat := 18

/-- iOS and iPadOS with a hardware keyboard take the macOS keys (Safari on iPad: Command-C,
Command-V, Command-L...; Apple, "Keyboard shortcuts in Safari on iPad"). -/
def keyCommand (platform modifier key : String) : Option Nat :=
  let platform := if platform == "ios" then "mac" else platform
  (keyTable.find? (fun (p,m,k,_) => p == platform && m == modifier && k == key)).map (·.2.2.2)

/-- A key that the macOS menu did not take: the key code and modifier bits of the window library. -/
def pageKey (code bits : Nat) : Option Nat :=
  (macKeyName code).bind (keyCommand "mac" (modifierName bits))

private def three : History := ((({} : History).push "a").push "b").push "c"
#guard three.entries == #["a","b","c"] && three.index == 2
#guard three.current == some "c" && three.canBack && !three.canForward
#guard (apply backCommand three).2 == some "b" && (apply backCommand three).1.index == 1
#guard ((apply backCommand three).1.canForward)
#guard (apply forwardCommand three).2 == none && (apply forwardCommand three).1 == three
-- A new page after going back removes the forward entries.
#guard (three.back.back.push "d").entries == #["a","d"]
#guard !(three.back.push "d").canForward
-- Reload keeps the place in the list, and loads the entry there.
#guard (apply reloadCommand three.back).1 == three.back && (apply reloadCommand three.back).2 == some "b"
#guard three.push "c" == three
#guard (apply backCommand ({} : History)).2 == none && (apply reloadCommand ({} : History)).2 == none
#guard ((List.range 150).foldl (fun h i => h.push (toString i)) ({} : History)).entries.size == maxEntries
#guard ((List.range 150).foldl (fun h i => h.push (toString i)) ({} : History)).current == some "149"
-- The graph page is an entry like any other: back from it loads the page before it,
-- forward loads it again (issue 1268).
private def toGraph : History := (({} : History).push "file:///pages/index.html").push "foafnaut://graph"
#guard toGraph.canBack && (apply backCommand toGraph).2 == some "file:///pages/index.html"
#guard (apply forwardCommand (apply backCommand toGraph).1).2 == some "foafnaut://graph"
#guard keyCommand "mac" "command" "ArrowLeft" == some 6 && keyCommand "mac" "command" "]" == some 7
-- The iPad keyboard: Command-V and the other edit keys are the macOS ones (issue 1473).
#guard keyCommand "ios" "command" "v" == some 14 && keyCommand "ios" "command" "c" == some 4
#guard keyCommand "mac" "command" "x" == some cutCommand && keyCommand "mac" "shift+command" "z" == some redoCommand
#guard keyCommand "other" "control" "p" == some printCommand && keyCommand "other" "control" "y" == some redoCommand
#guard keyCommand "other" "alt" "ArrowRight" == some 7 && keyCommand "other" "command" "ArrowLeft" == none
-- The cross-browser keys (issue 1268): reload, tabs, find, scrolling and stop.
#guard keyCommand "mac" "command" "r" == some reloadCommand && keyCommand "mac" "shift+command" "r" == some reloadCommand
#guard keyCommand "other" "" "F5" == some reloadCommand && keyCommand "mac" "" "F5" == none
#guard keyCommand "mac" "shift+command" "t" == some reopenTabCommand && keyCommand "other" "shift+control" "t" == some reopenTabCommand
#guard (List.range 8).all fun i => keyCommand "mac" "command" (toString (i+1)) == some (21+i) && keyCommand "other" "control" (toString (i+1)) == some (21+i)
#guard keyCommand "mac" "command" "9" == some lastTabCommand
#guard keyCommand "mac" "control" "Tab" == some nextTabCommand && keyCommand "other" "shift+control" "Tab" == some previousTabCommand
#guard keyCommand "mac" "shift+command" "}" == some nextTabCommand && keyCommand "other" "control" "PageUp" == some previousTabCommand
#guard keyCommand "mac" "command" "f" == some findCommand && keyCommand "other" "control" "f" == some findCommand
#guard keyCommand "mac" "command" "g" == some findNextCommand && keyCommand "mac" "shift+command" "g" == some findPreviousCommand
#guard keyCommand "other" "control" "u" == some viewSourceCommand
#guard keyCommand "mac" "command" "o" == some openFileCommand && keyCommand "other" "control" "o" == none
#guard keyCommand "mac" "" "Space" == some pageDownCommand && keyCommand "other" "shift" "Space" == some pageUpCommand
#guard keyCommand "mac" "" "Home" == some topCommand && keyCommand "mac" "command" "ArrowDown" == some bottomCommand
#guard keyCommand "other" "" "Escape" == some stopCommand && keyCommand "mac" "command" "." == some stopCommand
-- One command for each platform, modifier and key: the first match is the only match.
#guard (keyTable.map fun (p,m,k,_) => (p,m,k)).eraseDups.length == keyTable.length
#guard keyCommand "mac" "alt+command" "j" == some consoleCommand && keyCommand "other" "control+alt" "j" == some consoleCommand
#guard modifierName 0 == "" && modifierName 1 == "shift" && modifierName 3 == "shift+command" && modifierName 9 == "shift+control"
#guard pageKey 49 0 == some pageDownCommand && pageKey 49 1 == some pageUpCommand && pageKey 126 2 == some topCommand
#guard pageKey 53 0 == some stopCommand && pageKey 48 8 == some nextTabCommand && pageKey 0 0 == none
#guard tabTarget lastTabCommand 0 5 == some 4 && tabTarget (selectTabCommand 2) 0 5 == some 1
#guard tabTarget (selectTabCommand 6) 0 5 == none && tabTarget nextTabCommand 4 5 == some 0
#guard tabTarget previousTabCommand 0 5 == some 4 && tabTarget nextTabCommand 0 0 == none && tabTarget 5 0 3 == none
#guard scrollTarget pageDownCommand 0 1000 500 80 == some 500 && scrollTarget pageDownCommand 0 1000 5000 80 == some 800
#guard scrollTarget pageUpCommand 300 1000 5000 80 == some 0 && scrollTarget bottomCommand 10 1000 5000 80 == some 5000
#guard scrollTarget topCommand 900 1000 5000 80 == some 0 && scrollTarget lineUpCommand 900 1000 5000 80 == some 820
#guard scrollTarget lineDownCommand 4990 1000 5000 80 == some 5000 && scrollTarget stopCommand 0 1 1 1 == none

end WebHistory
