/-
L4Factoidal.WasmVM.Hosts.Page: the page scripts of one document, run by Lean.
Record: docs/designissues/2026-11-08-page-scripts.md.

Three parts that existed apart are joined here:

- QuickJS-NG compiled to WebAssembly (`tools/wasmvm/quickjs/`), run by the WasmVM engine
  of this library. No host JavaScript engine runs a page script.
- The DOM host (`Hosts.Dom`): each DOM read or change of a script is one import that Lean
  serves on the page's arena (`DOM.Arena`); each change is a typed `Hosts.Dom.Command`.
- The HTML event loop model (`L4Factoidal.EventLoop`): timers, tasks and animation
  frames are its state, and its `step` decides which callback runs next. Listener order
  of each dispatch is `EventLoop.Dispatch.plan`, computed here from the arena's parents.

A `Session` is a pure value: the WasmVM store (the QuickJS heap), the DOM host's state
and the event loop's state. Each action (`start`, `click`, `advance`, `settle`) is a
function from a session to a session. The WASI clock of the module is the event loop's
virtual clock (`Date.now()` and `performance.now()` read it); nothing else of WASI is
granted.

Microtasks are QuickJS's promise jobs (one queue, first in first out, as HTML's microtask
queue). Lean decides when a microtask checkpoint runs: after each task, frame callback
and script (HTML "clean up after running script"), with `runJobs`. In page mode the
module runs no checkpoint of its own.
-/
import L4Factoidal.WasmVM.Api
import L4Factoidal.WasmVM.Wasi
import L4Factoidal.WasmVM.Hosts.Dom
import L4Factoidal.WasmVM.Hosts.WebApi
import L4Factoidal.WasmVM.Hosts.PageWasm
import L4Factoidal.WasmVM.Hosts.DomOps
import L4Factoidal.Rendering.MediaQuery
import L4Factoidal.EventLoop.Model
import L4Factoidal.EventLoop.Dispatch
import L4Factoidal.HTML.FrameSessions
import L4Factoidal.JSON.Serialize
import L4Factoidal.WebDriver.Input
import L4Factoidal.WebDriver.Touch
import L4Factoidal.WebDriver.Capture
import L4Factoidal.DOM.DragDrop
import L4Factoidal.HTML.DataTransfer
import L4Factoidal.HTML.Download
import L4Factoidal.Rendering.Animation.Api
import L4Factoidal.Rendering.Animation.Computed

namespace L4Factoidal.WasmVM.Hosts.Page
open L4Factoidal.WasmVM

abbrev DomHost := L4Factoidal.WasmVM.Hosts.Dom.State
abbrev Arena := L4Factoidal.DOM.Dom
abbrev Loop := L4Factoidal.EventLoop.State

/-- The target number of the window (no arena node has it). -/
def windowId : Nat := 0x0FFFFFFF

/-- A registered event listener: the target (a node, the window, or another
EventTarget's number), the type, the capture flag and the callback number. -/
structure Listener where
  target : Nat
  type : String
  capture : Bool
  callback : Nat
  deriving BEq, Repr, Inhabited

def maxListeners : Nat := 65536

/-! ### The script clock

The event loop's clock is virtual and moves only by rule, so tests replay. A script's
own time is the instructions it ran, at `instructionsPerMs` (a stated rate, not a
measurement of this run): script time is the clock at the mark plus the instructions run
since the mark, in whole milliseconds. `performance.now()` and `Date.now()` read the
later of the loop's clock and script time; the loop's clock moves up to script time before
a timer or an animation frame is requested and after each run of the module, so a timer
set after a long script is due its delay after the script time it was set at. The host
moving the clock past script time moves the mark. A reading is never less than the
reading before it (`ScriptClock.read_monotone`, `ScriptClock.read_read`), and the loop's
clock never goes back (`ScriptClock.sync_ge`). -/

structure ScriptClock where
  /-- Instructions for one millisecond of script time: about the rate of QuickJS on the
  native and Wasm engines (100 million instructions a second). -/
  instructionsPerMs : Nat := 100000
  /-- The mark: a time (ms) and the instructions run in the session then. -/
  markClock : Nat := 0
  markSteps : Nat := 0
  /-- Instructions run in the session up to now. -/
  steps : Nat := 0
  /-- The last reading, in ns. -/
  last : Nat := 0
  deriving Inhabited, Repr

/-- Script time in ms: the mark, plus the whole milliseconds of instructions since it. -/
def ScriptClock.ms (c : ScriptClock) : Nat :=
  c.markClock + (c.steps - c.markSteps) / max 1 c.instructionsPerMs

/-- The time in ns with the loop's clock at `clock`: the later of the two, and never less
than the last reading. -/
def ScriptClock.reading (c : ScriptClock) (clock : Nat) : Nat :=
  max c.last (max clock c.ms * 1000000)

/-- A reading, kept as the last. -/
def ScriptClock.read (c : ScriptClock) (clock : Nat) : Nat × ScriptClock :=
  let t := c.reading clock
  (t, { c with last := t })

/-- Each reading is at least the one before, and is the next reading's floor. -/
theorem ScriptClock.read_monotone (c : ScriptClock) (clock : Nat) :
    c.last ≤ (c.read clock).1 ∧ (c.read clock).2.last = (c.read clock).1 :=
  ⟨Nat.le_max_left _ _, rfl⟩

/-- Two readings with any change between them that keeps the last reading (instructions
run, the mark moved, the loop's clock moved): the second is not less. -/
theorem ScriptClock.read_read (c : ScriptClock) (clock clock' : Nat) (f : ScriptClock → ScriptClock)
    (keeps : ∀ d, (f d).last = d.last) :
    (c.read clock).1 ≤ ((f (c.read clock).2).read clock').1 := by
  have h := (ScriptClock.read_monotone (f (c.read clock).2) clock').1
  rw [keeps, (ScriptClock.read_monotone c clock).2] at h
  exact h

/-- At a run of the module with `steps` instructions run so far: when the loop's clock is
past script time (the host moved it), the mark moves to it. -/
def ScriptClock.atRun (c : ScriptClock) (clock steps : Nat) : ScriptClock :=
  let c := { c with steps }
  if c.ms < clock then { c with markClock := clock, markSteps := steps } else c

/-- The loop's clock moved up to script time. -/
def ScriptClock.sync (c : ScriptClock) (clock : Nat) : Nat := max clock c.ms

theorem ScriptClock.sync_ge (c : ScriptClock) (clock : Nat) : clock ≤ c.sync clock := Nat.le_max_left _ _

/-- With no instructions run past the mark, script time is the mark: a page whose scripts
run fewer than `instructionsPerMs` instructions between moves of the clock sees the
clock alone. -/
theorem ScriptClock.ms_mark (c : ScriptClock) (h : c.steps - c.markSteps < max 1 c.instructionsPerMs) :
    c.ms = c.markClock := by
  simp [ScriptClock.ms, Nat.div_eq_of_lt h]

/-- Kind: cost (a bound on a loop that waits for the clock). Says: `k` milliseconds' worth
of instructions (`k · instructionsPerMs`) run past any point after the mark move script
time by exactly `k` ms. So a script that runs until the clock reads a deadline `d` ms
ahead (a time-sliced loop, `while (performance.now() < end)`) stops within
`(d + 1) · instructionsPerMs` instructions of its first reading; the rate decides how
much work that is. Does not say: how long an instruction takes on a machine. -/
theorem ScriptClock.ms_after (c : ScriptClock) (k : Nat) (h : c.markSteps ≤ c.steps) :
    ({ c with steps := c.steps + k * max 1 c.instructionsPerMs } : ScriptClock).ms = c.ms + k := by
  simp only [ScriptClock.ms]
  have hr : 0 < max 1 c.instructionsPerMs := Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _)
  rw [show c.steps + k * max 1 c.instructionsPerMs - c.markSteps
      = (c.steps - c.markSteps) + k * max 1 c.instructionsPerMs by omega,
    Nat.add_mul_div_right _ _ hr]
  omega

/-- Kind: cost. Says: a reading after `k · instructionsPerMs` more instructions is at least
`k` ms past script time before them, whatever the loop's clock and the last reading:
a clock-waiting loop sees its deadline. -/
theorem ScriptClock.reading_after (c : ScriptClock) (clock k : Nat) (h : c.markSteps ≤ c.steps) :
    (c.ms + k) * 1000000 ≤
      ({ c with steps := c.steps + k * max 1 c.instructionsPerMs } : ScriptClock).reading clock := by
  rw [ScriptClock.reading, ScriptClock.ms_after c k h]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)) (Nat.le_max_right _ _)

/-! ### Pointer input and layout reads -/

/-- Result of the dispatched click. The optional link came from the live
activation element after its listeners ran. -/
structure ClickDefault where
  allowed : Bool
  href : Option String := none
  deriving Inhabited, Repr

/-- A press, a pointer move waiting for its frame, and the event being dispatched. -/
structure PointerState where
  /-- The target of the press not yet released, and whether its `pointerdown` was
  canceled (then no compatibility mouse events, Pointer Events 3 §11.1). -/
  pressed : Option Nat := none
  canceled : Bool := false
  /-- The frame (the clock in 16 ms steps) of the last `pointermove` dispatched, and a
  move that waits for the next frame: at most one move is dispatched in a frame. -/
  moveFrame : Option Nat := none
  pending : Option (Nat × String) := none
  /-- The element the pointer is over (the target of its last event): what the boundary
  events (over, out, enter, leave) of the next event compare with. -/
  over : Option Nat := none
  /-- The last press, for the click count (`WebDriver.Input.clickCount`). -/
  last : Option L4Factoidal.WebDriver.Input.LastPress := none
  /-- The default action of the last `keydown` for the host, until the host reads it:
  `true` when the page leaves the key available for host scrolling. -/
  keyDefault : Option Bool := none
  /-- Whether the page left a dispatched click's default action available.
  No click gives no result. The host receives it once. -/
  clickDefault : Option ClickDefault := none
  /-- A focused disclosure summary that will activate when its Space press is released. -/
  spaceSummary : Option Nat := none
  /-- The touch points on the surface (`WebDriver.Touch`), from the touch pointers. -/
  touches : L4Factoidal.WebDriver.Touch.Surface := {}
  /-- Pointer capture (`WebDriver.Capture`), and the pointers other than the mouse that are
  down (the mouse, pointer 1, is always active). -/
  capture : L4Factoidal.WebDriver.Capture.State := {}
  active : List Nat := []
  /-- The scroll position (CSS px, x then y) of the frame that the host shows, for a host that
  scrolls the page itself (`nativeScroll`: the phone hosts): the `scroll` of its `actions`
  request. A viewport point of that input is this far from the page point (`hitAt`). (0, 0) for
  every input with no `scroll`. -/
  shownScroll : Nat × Nat := (0, 0)
  /-- The drag of the mouse (`DOM.DragDrop`, HTML §6.11.5): a press that may start one, or the
  drag in progress. -/
  drag : L4Factoidal.DOM.DragDrop.Phase := .idle
  /-- The prelude's answer after the last drag event (`dragEchoOp`): `DragDrop.Echo.parse`. -/
  dragEcho : String := ""
  deriving Inhabited, Repr

/-- The answers of one layout: node, op and the op's text (empty for most ops). -/
abbrev Answers := Nat → Nat → String → Option String

/-- What the cascade of one measure leaves for the next measure of the page: the rules
in their buckets, the element state (with no animated value) and the style of every
node. Only a page with no shadow tree, at text scale 1 has one (`CSS.restyleWith`; until
2026-11-24 also only one whose rules do not read the `style` attribute, which left every
Wikipedia page with none, issue 871). -/
structure Carry where
  index : L4Factoidal.Rendering.CSS.RuleIndex
  rules : List L4Factoidal.Rendering.CSS.Rule
  state : L4Factoidal.Rendering.CSS.ElementState
  styles : Array L4Factoidal.Rendering.CSS.Computed
  /-- No rule has `:has()` (`CSS.attributesReachParentOnly`): a write of an element's
  `class` then changes styles in the subtree of its parent alone. -/
  parentOnly : Bool := false
  /-- A rule reads the `style` attribute (`CSS.readsStyleAttribute`; MediaWiki's night-mode
  rules have `[style]`): a write of an element's `style` then changes which rules match in
  the subtree of its parent, as a write of its `class` does (`Host.measureNow`). -/
  readsStyle : Bool := false
  /-- With `:has()` in the rules: what their arguments read (`CSS.hasArgumentReads`). An
  attribute write that changes none of it (`CSS.HasReads.unaffected`) changes styles in the
  subtree of the element's parent alone, as with `parentOnly` (`Reads.hasSafe`). -/
  hasReads : Option L4Factoidal.Rendering.CSS.HasReads := none
  /-- A rule reads a state that the value of a form control decides (`CSS.readsValueState`:
  `:invalid`, `:placeholder-shown`, ...). When none does, a write of a control's value is
  neutral for the styles (`nodeQueryWrote`). The default is the safe answer. -/
  readsValue : Bool := true

/-- The layout reads of scripts: the engine's layout of an arena at a viewport (CSS
pixels) with the values of the page's animations, as answers. The engine gives the
function; it lays out when a read first asks.

The last argument is what an earlier measure left with the nodes to style again: the
caller says by it that the arena, the viewport and the animated values are those of that
measure except for the `style` attribute and the animated values of those nodes, and
for the `class` of their children when the measure's rules have no `:has()`
(`Carry.parentOnly`); their subtrees are styled again, the rest is taken as it was. With none the cascade is of the
whole document. The second answer is what this measure leaves (none when the page is not
one a `Carry` is for); asking for it makes the cascade. -/
abbrev Measure := Arena → Nat → Nat → List L4Factoidal.Rendering.Animation.Override → Option (Carry × List Nat) →
  Answers × Thunk (Option Carry)

/-- What a page with animations keeps of its last measure: the styles with no animated
value and with them, the animated values, the elements that declare an animation or a
transition, and the timeline time and the count of script changes of animations it was
made at. -/
structure StyleKept where
  width : Nat
  height : Nat
  base : Option Carry
  final : Option Carry
  overrides : List L4Factoidal.Rendering.Animation.Override
  candidates : List Nat
  now : Int
  epoch : Nat

/-- The `style` and `link` elements of a document in tree order: for each, its parent, its
local name, its attributes, and for a `style` element its text. Two documents with equal
signatures have the same style sheets in the same order (a `link` with the same attributes
names the same resource), so the rules of one are the rules of the other (`Carry.rules`). -/
abbrev SheetSignature := Array (Option Nat × String × Array L4Factoidal.DOM.Attr × String)

def sheetSignature (dom : L4Factoidal.DOM.Dom) : SheetSignature :=
  if dom.size == 0 then #[] else
  (dom.treeOrder 0).filterMap fun n =>
    let x := dom.get n
    if x.type == .element && (x.lname == "style" || x.lname == "link") then
      some (x.parent, x.lname, x.attrs, if x.lname == "style" then dom.descendantTextContent n else "")
    else none

structure Reads where
  measure : Option Measure := none
  width : Nat := 800
  height : Nat := 600
  /-- DOM writes served so far: a layout is of one version. -/
  version : Nat := 0
  /-- The answers of the layout of `version` at the viewport, once a read asked. -/
  kept : Option (Nat × Answers) := none
  /-- The timeline time of the kept answers: a page with animations is laid out again
  when the time moved (`Host.measured`). -/
  keptNow : Int := 0
  /-- Layouts made for reads. -/
  layouts : Nat := 0
  /-- Of those, the measures that styled the whole document, and those that styled again only
the subtrees written since the last (`Host.measureNow`): the cost of script reads after
writes (issue https://github.com/danbri/factoidal-core/issues/871). -/
  wholeStyles : Nat := 0
  partStyles : Nat := 0
  /-- Why each of `wholeStyles` styled the whole document, counted by reason (`Host.measureNow`):
  `first`, `viewport`, `version`, `has`, `big`, or `write:<import>` with the last write that
  forgot the noted elements (`forgetBy`). A diagnostic of issue 871; at most 64 reasons. -/
  wholeWhy : Array (String × Nat) := #[]
  /-- Why each layout (`layouts`) was made, counted by reason (`Host.measureNow`, `Host.layoutWhy`):
  a diagnostic of issue https://github.com/danbri/factoidal-core/issues/1381 (a turn that changes
  nothing should make no layout); at most 64 reasons. -/
  layoutWhy : Array (String × Nat) := #[]
  /-- The import of the last write that was neither of a `style` or `class` attribute nor
  neutral (with `set_attribute`: the attribute's name). -/
  forgetBy : String := ""
  /-- Layout and style reads served (`pageQuery`), and how many of each op (op, count): the
  profile of a script turn at the boundary of scripts and the document (`WebScripts` reports
  each turn's part). A list: a page asks a few kinds of read. -/
  queries : Nat := 0
  queryOps : Array (Nat × Nat) := #[]
  /-- The last measure of the page (`Host.measureNow`): with no animation since 2026-11-24 too. -/
  styleKept : Option StyleKept := none
  /-- The elements to style again: those whose `style` attribute was written since the
  last measure and the parents of those whose `class` was, when nothing else of the
  document was written since; none after any other write. -/
  styleWrites : Option (List Nat) := none
  /-- One of `styleWrites` is there for a `class` written under it: the rules that match
  in its subtree may differ, not only the declarations of the element itself. -/
  styleSubtrees : Bool := false
  /-- Every write noted since the last measure was of an attribute that the `:has()`
  arguments of the kept rules do not read (`Carry.hasReads`, `CSS.HasReads.unaffected`):
  with `:has()` in the rules, the subtrees of the noted elements may then be styled alone. -/
  hasSafe : Bool := true
  /-- The style sheets of the document before the first write since the last measure that
  added, removed or moved a `style` or `link` element (`sheetSignature`): the next measure
  keeps the rules of the last one only when the sheets are again these (issue 871). -/
  sheetsBefore : Option SheetSignature := none
  /-- The version that the last write which may change a style made (`Reads.wrote`, not
  neutral): a layout of that version or a later one has the styles of the document as it
  is (`Host.frameStyles`). -/
  styleWriteAt : Nat := 0
  /-- The version `styleWrites` is exact for: `Reads.wrote` keeps it at `version`. A write
  that raises `version` by any other way leaves it behind, and the next measure is then
  of the whole document (`Host.measureNow`): a new write path that does not go through
  `Reads.wrote` costs a cascade, never a stale style. -/
  styleVersion : Nat := 0
  /-- Changes of animations by scripts (`animOp`). -/
  animEpoch : Nat := 0
  /-- A script listens for an animation or a transition event (`animationEventTypes`):
  the styles of the page are then brought up to date in its frames (`Host.frameStyles`),
  as a rendering update does, so that an animation or a transition starts, and its
  events come, with no layout read by a script. -/
  animEvents : Bool := false
  /-- The elements whose `style` attribute a script wrote since the kept layout (`kept`) with
  only their `transform` and `opacity` declarations changed (`paintOnlyStyle`), with the version
  of that layout: a geometry read of a node that is neither in nor above the subtree of one of
  them takes the kept layout's answer (`Host.paintKept`). Exact while `paintVersion` is
  `version` (`Reads.notePaint`); any other write leaves `paintVersion` behind
  (`Reads.wrote_paint`). -/
  paintWrites : Option (Nat × List Nat) := none
  paintVersion : Nat := 0
  /-- The fonts, SVG path parser and images Canvas 2D draws with (the engine's). -/
  canvasEnv : L4Factoidal.PageCanvas.Env := {}
  deriving Inhabited

/-- The reads after a write of the document: a new version. `style` is the element
whose `style` attribute alone the write set, or, with `subtree`, the parent of the
element whose `class` alone it set; `neutral` a write that changes nothing a style reads
(a timer, a listener). Any other write forgets the noted elements, and so does a long
list of them. -/
def Reads.wrote (r : Reads) (style : Option Nat := none) (neutral : Bool := false) (subtree : Bool := false) : Reads :=
  -- the noted elements, when they are exact for the version before this write
  let noted := if r.styleVersion == r.version then r.styleWrites else none
  { r with
    version := r.version + 1
    styleVersion := r.version + 1
    styleWrites :=
      if neutral then noted
      else match style, noted with
        | some n, some ns => if ns.contains n then some ns else if ns.length ≥ 32 then none else some (n :: ns)
        | _, _ => none
    styleSubtrees := if neutral then r.styleSubtrees else r.styleSubtrees || subtree
    styleWriteAt := if neutral then r.styleWriteAt else r.version + 1 }

/-- Kind: safety of the partial restyle. Says: after a write that is neither of a `style`
attribute nor neutral, no element is noted: the next measure styles the whole document.
Does not say: that every write of the engine calls `wrote` (a write that only raises
`version` leaves `styleVersion` behind, which `Host.measureNow` reads the same way). -/
theorem Reads.wrote_other (r : Reads) (subtree : Bool) : (r.wrote none false subtree).styleWrites = none := by
  simp [Reads.wrote]

/-- Kind: safety of the partial restyle. Says: a write noted for a subtree (a `class`
write) leaves the mark that a subtree is to be read again, and no later write takes the
mark away: only a measure does (`Host.measureNow`). Does not say: that the mark is exact
(it may stay after the noted elements are forgotten, which costs nothing). -/
theorem Reads.wrote_subtree (r : Reads) (n : Nat) :
    (r.wrote (some n) false true).styleSubtrees = true := by
  simp [Reads.wrote]

/-- Kind: cost. Says: a neutral write (a timer, a listener, a change of an animation by a
script) does not move the version of the last style write: a frame after it alone makes
no style change (`Host.frameStyles`). -/
theorem Reads.wrote_neutral (r : Reads) (style : Option Nat) (subtree : Bool) :
    (r.wrote style true subtree).styleWriteAt = r.styleWriteAt := by
  simp [Reads.wrote]

/-- Kind: liveness. Says: a write that is not neutral is the last style write of the new
version, so a layout kept from before it is behind it. -/
theorem Reads.wrote_style (r : Reads) (style : Option Nat) (subtree : Bool) :
    (r.wrote style false subtree).styleWriteAt = (r.wrote style false subtree).version := by
  simp [Reads.wrote]

theorem Reads.wrote_keeps_subtree (r : Reads) (style : Option Nat) (neutral subtree : Bool)
    (h : r.styleSubtrees = true) : (r.wrote style neutral subtree).styleSubtrees = true := by
  cases neutral <;> simp [Reads.wrote, h]

/-- Kind: bookkeeping. Says: every `wrote` leaves the noted elements exact for the new
version, and the version one higher. -/
theorem Reads.wrote_version (r : Reads) (style : Option Nat) (neutral subtree : Bool) :
    (r.wrote style neutral subtree).styleVersion = (r.wrote style neutral subtree).version ∧
    (r.wrote style neutral subtree).version = r.version + 1 := by
  simp [Reads.wrote]

/-- Kind: safety of the paint-only reads. Says: a write leaves the paint-only writes and their
version as they were and raises `version` by one: after a write that `Reads.notePaint` does not
note, `paintVersion` is behind `version` (it is never ahead: it is only ever set to a version),
and no read takes the kept layout (`Host.paintKept_inexact`). Does not say: that every write of
the engine goes through `wrote` (one that only raised `version` would leave `paintVersion`
behind in the same way). -/
theorem Reads.wrote_paint (r : Reads) (style : Option Nat) (neutral subtree : Bool) :
    (r.wrote style neutral subtree).paintWrites = r.paintWrites ∧
    (r.wrote style neutral subtree).paintVersion = r.paintVersion ∧
    (r.wrote style neutral subtree).version = r.version + 1 := by
  simp [Reads.wrote]

/-- A compositor snapshot (`Animation.Compositor.snapshot`) made by a measure, with what it
was made of: the document version, the count of script changes of animations and what of
the animations a frame can change (`Compositor.key`). It is made only when a render or a
later measure asks for it (a thunk), and kept while those three stay the same. `eligible`:
the page's animations were eligible for the compositor at that measure. -/
structure CompositorKept where
  version : Nat
  epoch : Nat
  key : Array (Option Int × Option Int × Int × Bool × Nat)
  eligible : Bool
  snap : Thunk L4Factoidal.Rendering.Animation.Compositor.Snapshot

/-- The kept snapshot, when it is of `version`, `epoch` and the animations of `anim`. -/
def CompositorKept.validFor (c : CompositorKept) (version epoch : Nat)
    (anim : L4Factoidal.Rendering.Animation.State) : Bool :=
  c.version == version && c.epoch == epoch && c.key == L4Factoidal.Rendering.Animation.Compositor.key anim

/-- Everything the imports change, except the store. -/
structure Host where
  dom : DomHost
  loop : Loop := {}
  listeners : Array Listener := #[]
  time : ScriptClock := {}
  pointer : PointerState := {}
  /-- The init of the event of the user agent being dispatched, as JSON (`node_query`
  op 16); empty when none. -/
  event : String := ""
  reads : Reads := {}
  /-- The web APIs over Lean (`Hosts.WebApi`): streaming decoders and the generator. -/
  web : Hosts.WebApi.State := {}
  /-- The page's WebAssembly (`Hosts.PageWasm`): its own WasmVM store, empty until a
  script uses the JavaScript API. -/
  wasm : Hosts.PageWasm.State := {}
  /-- The slots of the shadow trees with their assigned nodes when `node_query` op 33 last
  answered (`DOM.Dom.slotAssignments`): what "signal a slot change" compares with. -/
  slots : Array (Nat × Array Nat) := #[]
  /-- Messages this session posted to a frame's session or to its parent's
  (`HTML.FrameSessions`), which the host has not taken. -/
  outbox : Array L4Factoidal.HTML.FrameSessions.Message := #[]
  /-- The rules of the page's style sheets for the editing commands (`Hosts.Dom.editOp`),
  with the sheet text they were parsed from: parsed again only when the text changes. -/
  editIndex : Option (String × L4Factoidal.Rendering.CSS.RuleIndex) := none
  /-- The page's animations (`Rendering.Animation.Engine`): empty, and never read by a
  layout, on a page that animates nothing. -/
  anim : L4Factoidal.Rendering.Animation.State := {}
  /-- The compositor snapshot of the last measure of a page with animations (`eligible`
  when they were eligible then: `Animation.compositorEligible`; `Host.compositorSnapshot`). -/
  compositor : Option CompositorKept := none
  /-- The host computes the animated values of each frame from the timeline time
  (`WebDocument`, render field `timelineMs`; script session request field `compositor`).
  False: the page's animations get a frame each display frame, as before. -/
  compositorHost : Bool := false
  /-- The CSS animations and transitions that a script object stands for: op 66
  (`getAnimations()`) gave them to a script (`Host.holdAnims`). The others have no script
  object, so their acts are for nobody (`Host.settleUnheld`). -/
  heldAnims : List Nat := []
  deriving Inhabited

/-- Budgets of one session. -/
structure Limits where
  /-- Instructions for one script, task or event. -/
  fuel : Nat := 4000000000
  /-- Host calls in one run of an export. -/
  hostCalls : Nat := 50000000
  /-- Promise jobs in one microtask checkpoint. -/
  jobs : Nat := 100000
  /-- Memory pages of 64 KiB: 2048 is 128 MiB (QuickJS's own heap limit is 64 MiB). -/
  pages : Nat := 2048
  /-- Commands a page may make (`Hosts.Dom.State.commandLimit`). -/
  commands : Nat := Hosts.Dom.maxCommands
  /-- The page number of this session's GPU objects (`L4Factoidal.PageGpu.Gid.page`). -/
  gpuPage : Nat := 0
  /-- The embedder replays the page's GPU commands on a GPU (`PageGpu.State.replay`). -/
  gpuReplay : Bool := false
  /-- Console lines a page may write (`Hosts.Dom.State.logLimit`). -/
  logs : Nat := 1024
  /-- Nested browsing contexts for `iframe` elements (`Hosts.Dom.State.framing`). -/
  frames : Bool := false
  /-- The embedder loads frames' URLs (`Hosts.Dom.State.hostLoads`). -/
  hostLoads : Bool := false
  /-- Entropy from the embedder's own generator, which seeds the page's
  `crypto.getRandomValues` (`Hosts.WebApi`); empty leaves it off. -/
  entropy : ByteArray := ByteArray.empty
  /-- The encoding the host decoded the page with (`document.characterSet`); "" if unknown. -/
  encoding : String := ""
  /-- The embedder performs the page's requests (`Net.Xhr`): `network:true` of `start`. -/
  network : Bool := false
  /-- The browser that runs the Hub enforces CORS (`Net.PageFetch.Page.hostCors`). -/
  hostCors : Bool := false
  /-- The address the embedder loaded the page from, when it knows it: a special-purpose one
  makes the page local (`Net.PageFetch.Page.ofUrl`). -/
  pageAddress : String := ""
  /-- Tor mode: the page's requests go through the host's Tor client (`tor:true` of `start`,
  `Net.PageFetch.Page.tor`). -/
  tor : Bool := false
  /-- The `Referrer-Policy` field of the page's response, when the embedder gave it (several
  fields joined with commas); "" for none: the default policy (`Net.Xhr.policyOfHeader`). -/
  referrerPolicy : String := ""
  /-- The page's Content Security Policy as the embedder delivered it: the
  `Content-Security-Policy` fields of its response (joined with commas), the
  `Content-Security-Policy-Report-Only` fields, and the contents of its `meta` elements
  (`HTML.CspSource.metaText`); the session's policy is `Net.Xhr.cspOf` of the three. -/
  csp : String := ""
  cspReportOnly : String := ""
  cspMeta : String := ""
  /-- Violations found before the session began (the scripts the policy did not let run,
  `HTML.CspSource.filterScripts`): reported with the first of the session's own. -/
  cspViolations : Array String := #[]
  /-- Sync requests: the run is redone with these answers (`Net.Xhr.syncAnswers`). -/
  syncAnswers : Array L4Factoidal.Net.PageFetch.Answer := #[]
  /-- The simple dialogs of the page (`HTML.UserPrompts`): a WebDriver session's start sets
  them managed, with the answers of the dialogs that this load opened before (a reload after
  Accept Alert or Dismiss Alert, `WebScripts.webdriverPrompted`). -/
  prompts : L4Factoidal.HTML.UserPrompts.State := {}
  /-- The embedder can undo and redo a run (not the AOT path). -/
  syncOk : Bool := false
  /-- The page's scripts may make a sync request in a later action (`Net.Xhr.State.mayBlock`). -/
  mayBlock : Bool := false
  /-- The engine's audio output for Web Audio's real-time contexts: the device's sample rate and
  channel count, or none (then `new AudioContext()` answers `NotSupportedError`). Set by the
  engine (`labs/demos/foafnaut/WebAudioRun.lean`), never by a page (`WebAudio.Api.State.device`). -/
  audioDevice : Option (Float × Nat) := none
  /-- Present: a real-time context may start with no user activation
  (`WebAudio.Api.State.autoplay`, `Risk.audioWithoutActivation`). Made only from the engine's
  start request (`labs/demos/foafnaut/WebScripts.lean`, `audioLimits`), never by a page. -/
  autoplay : Option (Risk.Accepted .audioWithoutActivation) := none
  /-- The popup blocker (`HTML.WindowOpen.newAllowed`, `Hosts.Dom.State.popupBlocker`): on unless
  the engine's start request has `allowPopups: true` (the WPT runner's setting, as browsers' WPT
  configurations turn their blockers off). Never set by a page. -/
  popupBlocker : Bool := true
  /-- The document is a page of the browser itself at the top level of a tab
  (`WebApi.browserPage`): its session gets `WebApi.State.privileged`, and the page global
  `foafnaut` (op 230). False for every frame (`WebScripts.frameLimits`). Never set by a page. -/
  privileged : Bool := false
  deriving Inhabited

/-- The exports of the module, by function address. -/
structure Exports where
  alloc : Nat
  free : Nat
  eval : Nat
  call : Nat
  dispatch : Nat
  runJob : Nat
  page : Nat
  release : Nat
  deriving Inhabited

structure Session where
  store : Store
  inst : Nat
  mem : Nat
  bindings : Array Wasi.Binding
  host : Host
  fx : Exports
  limits : Limits
  /-- Instructions run in total. -/
  steps : Nat := 0
  /-- Promise jobs run in total. -/
  jobs : Nat := 0
  /-- Tasks, frame callbacks and events run in total. -/
  tasks : Nat := 0
  /-- Exceptions that reached the session (each also logged by the page as "Uncaught"). -/
  errors : Array String := #[]
  /-- The time of the last animation frame, if any. -/
  lastFrame : Option Nat := none
  deriving Inhabited

/-! ## The host: WASI with the virtual clock, `foafnaut_dom`, and the event loop imports -/

/-- WASI: the script clock (realtime and monotonic), in nanoseconds (`ScriptClock`).
Nothing else. -/
def caps : Wasi.Caps (StateM Host) :=
  { clock := fun id => if id ≤ 1 then some (do
      let h ← get
      let (t, time) := h.time.read h.loop.clock
      set { h with time }
      return t.toUInt64) else none,
    clockRes := fun id => if id ≤ 1 then some 1000 else none }

/-- The imports served here rather than by `Hosts.Dom`. -/
def loopImports : List (String × Nat) :=
  [("listen", 5), ("unlisten", 1), ("dispatch_plan", 6), ("set_timer", 3), ("clear_timer", 1),
   ("request_frame", 1), ("cancel_frame", 1), ("web_api", 6), ("wasm_call", 8)]

def accepts (mo nm : String) : Bool :=
  (mo == Hosts.Dom.moduleName && (Hosts.Dom.accepts mo nm || loopImports.any (·.1 == nm))) ||
  (mo == "env" && nm == "emscripten_notify_memory_growth")

/-- The event path of DOM §2.9, target first: the node and its ancestors, then the window
when the root is the document. Any other target is a path of one. -/
def path (d : Arena) (target : Nat) : List Nat := Id.run do
  if target ≥ d.size then return [target]
  let mut out := [target]
  let mut k := target
  for _ in [0:d.size] do
    match (d.get k).parent with
    | some p => out := p :: out; k := p
    | none => break
  let atDocument := (d.get k).type == .document
  return (if atDocument then windowId :: out else out).reverse

/-- The event path through shadow trees (`DOM.Dom.eventPath`, DOM §2.9), target first, then
the window when the last node is a document. Any target that is not a node is a path of
one. -/
def shadowPath (d : Arena) (target : Nat) (composed : Bool) : List Nat :=
  if target ≥ d.size then [target] else
  let p := d.eventPath target composed
  match p.getLast? with
  | some k => if (d.get k).type == .document then p ++ [windowId] else p
  | none => p

/-- The target a listener at `node` sees (DOM §2.5 "retarget"): the window sees the
target retargeted against its document; -1 when none. -/
def targetFor (d : Arena) (path : List Nat) (target node : Nat) : Int :=
  if target ≥ d.size then target else
  let at_ := if node == windowId then (path.reverse.find? (· < d.size)).getD 0 else node
  if at_ ≥ d.size then target else
  match d.retarget target at_ with
  | some t => t
  | none => -1

def phaseCode : L4Factoidal.EventLoop.Dispatch.Phase → Nat
  | .capturing => 1 | .atTarget => 2 | .bubbling => 3

/-- `dispatch_plan`: `[path length, path (target first)..., then for each listener call
of `Dispatch.plan`: callback, node, phase + 8 × capture, depth]`. Flags: 1 the event bubbles,
2 it is composed, 4 the path goes through shadow trees (`shadowPath`, `Dispatch.planAt`)
and each listener call has a fifth number, the target it sees (`targetFor`, DOM §2.5;
-1 for none). Without 4, the answer is the first form on the tree's parents alone. -/
def planList (h : Host) (target : Nat) (type : String) (flags : Nat) : Array Int :=
  let bubbles := flags % 2 == 1
  let ls := (h.listeners.toList.filter (·.type == type)).map fun l =>
    ({ node := l.target, capture := l.capture, callback := l.callback } : L4Factoidal.EventLoop.Dispatch.Listener)
  if flags / 4 % 2 == 0 then
    let p := path h.dom.dom target
    let visits := L4Factoidal.EventLoop.Dispatch.plan p.reverse ls bubbles
    (#[p.length] ++ p.toArray ++ (visits.toArray.flatMap fun v =>
      #[v.callback, v.node, phaseCode v.phase + (if v.capture then 8 else 0), v.depth])).map Int.ofNat
  else
    let d := h.dom.dom
    let p := shadowPath d target (flags / 2 % 2 == 1)
    let rootFirst := p.reverse
    -- A path through no shadow root stays in the target's tree: every listener sees the
    -- target, and only the target is at the target (the plan of `Dispatch.plan`), so the
    -- retargeting walks are skipped.
    let crossing := p.any (fun k => k < d.size && d.isShadowRoot k)
    let targetFor := fun (d : Arena) (p : List Nat) (target node : Nat) =>
      if crossing then targetFor d p target node else (target : Int)
    let atTarget := fun (k : Nat) => if crossing then (let node := rootFirst.getD k 0; targetFor d p target node == node)
      else k + 1 == rootFirst.length
    let visits := L4Factoidal.EventLoop.Dispatch.planAt rootFirst atTarget ls bubbles
    #[(p.length : Int)] ++ (p.toArray.map Int.ofNat) ++ (visits.toArray.flatMap fun v =>
      #[(v.callback : Int), v.node, phaseCode v.phase + (if v.capture then 8 else 0), v.depth, targetFor d p target v.node])

section
variable {M : Type} [LinearMemory M]

/-- The imports of `foafnaut_dom` that change nothing a layout reads. -/
def readOnlyImports : List String :=
  ["get_element_by_id", "document_element", "tag_name", "text_content_get", "get_attribute", "node_info",
   "node_string", "node_children", "node_query", "console_log", "gpu_command"]

/-- The imports that write nothing a style reads: a layout is made again after them as
after any write, with the styles it had. -/
def styleNeutralImports : List String := ["add_event_listener", "set_timer", "clear_timer"]

/-- The operations of `tree_op` (`Hosts.Dom.treeOp`, third argument) that write nothing a
style reads: 1 `isEqualNode`, 7 the checkedness of an input, 8 the checked radio button of a
group and 31 the element states are reads; 4 and 5 `importNode` make a copy that is in no
document's tree, as `clone_node` does. The other operations (normalize, adopt, set
checkedness, reset a form, set element states, shadow roots and slots) change the tree or a
state that selectors read. Until 2026-11-25 every `tree_op` call styled the whole document at
the next read (zh.wikipedia: 66 times; issue 871). -/
def treeOpNeutral (nm : String) (which : Nat) : Bool :=
  nm == "tree_op" && [1, 4, 5, 7, 8, 31].contains which

#guard treeOpNeutral "tree_op" 1 && treeOpNeutral "tree_op" 5 && treeOpNeutral "tree_op" 31
#guard !treeOpNeutral "tree_op" 2 && !treeOpNeutral "tree_op" 3 && !treeOpNeutral "tree_op" 6 &&
  !treeOpNeutral "tree_op" 30 && !treeOpNeutral "append_child" 1

/-- A write of `foafnaut_dom` that changes nothing in a document's tree: a new node, a
clone, or a change of a node that is in no document's tree and stays in none (an
insertion there of a node that is itself in none). The styles and the layout of every
document are as they were. `a` gives the import's i32 arguments: the node, or the parent
then the node. -/
def detachedWrite (dom : Arena) (nm : String) (a : Nat → Nat) : Bool :=
  let off := fun (n : Nat) => n < dom.size && !dom.connected n
  if nm == "create_element" || nm == "clone_node" then true
  -- kind 15 of `create_node` is a write of a frame
  else if nm == "create_node" then a 0 % 16 != 15
  else if nm == "set_attribute" || nm == "remove_attribute" || nm == "text_content_set" || nm == "remove_child" then
    off (a 0)
  else if nm == "append_child" || nm == "insert_before" || nm == "replace_child" then off (a 0) && off (a 1)
  else false

/-- Kind: safety of the partial restyle. Says: a write whose first node (the node written,
or the parent written into) is in a document's tree is never taken as changing nothing
there, whatever the import, except the three that only make a node. Does not say: that
`Hosts.Dom.serve` changes only what the import's name says. -/
theorem detachedWrite_connected (dom : Arena) (nm : String) (a : Nat → Nat)
    (h : dom.connected (a 0) = true) (h1 : nm ≠ "create_element") (h2 : nm ≠ "clone_node")
    (h3 : nm ≠ "create_node") : detachedWrite dom nm a = false := by
  have e1 : (nm == "create_element") = false := beq_eq_false_iff_ne.mpr h1
  have e2 : (nm == "clone_node") = false := beq_eq_false_iff_ne.mpr h2
  have e3 : (nm == "create_node") = false := beq_eq_false_iff_ne.mpr h3
  simp only [detachedWrite, e1, e2, e3, h]
  simp

/-- The name and value pairs of a `getComputedStyle` answer (measure op 20). -/
def stylePairs (text : Option String) : List (String × String) :=
  match text with
  | some t => L4Factoidal.Rendering.Animation.Css.ofCascadedText t
  | none => []

/-- What the animation engine reads of the page at a style change: `base` is the layout
with no animated value, `prev` the answers of the style change before (the before-change
style of CSS Transitions 1 §3). Measure ops: 20 the computed style, 24 an element's
cascaded animation and transition longhands, 25 the text of the sheets, 27 the computed
value of "property U+0000 value" on an element, 28 the elements that declare an
animation or a transition, 29 the computed value of the longhand named, 26 the
declarations of the element's rules and `style` attribute as one text, with "names"
the longhands they declare (U+0000 between them), with "rules" the rules' part of the
text, with "style" the longhands of the `style` attribute and their values. -/
def animationAccess (dom : Arena) (base : Answers) (prev : Option Answers) (candidates : Option (List Nat) := none) :
    L4Factoidal.Rendering.Animation.Access :=
  { connected := fun n => n < dom.size && dom.connected n
    base := fun n p => base n 29 p
    prev := fun n p => prev.bind fun f => f n 29 p
    changed := fun n => match prev with
      | some f =>
        -- the layout profile's properties that differ (op 20 lists them in one order), and
        -- the properties declared for the element then or now (op 26) that differ
        -- (the two texts are read apart only when they differ: on most style changes an
        -- element's computed style is as it was)
        let now := base n 20 ""
        let before := f n 20 ""
        let profile := if now == before then [] else
          ((stylePairs now).zip (stylePairs before)).filterMap fun ((k, v), (k', v')) =>
            if k == k' && v != v' then some k else none
        -- (only when the declarations the element's cascade reads changed: op 26 with no text)
        if base n 26 "" == f n 26 "" then profile else
        -- with the same rules and a font, colour and flow that stayed: the longhands that
        -- the two `style` attributes declare differently, and no other
        let narrowed := L4Factoidal.Rendering.Animation.Computed.styleAttributeDiff
          ((f n 26 "style").getD "") ((base n 26 "style").getD "")
        let narrow := base n 26 "rules" == f n 26 "rules" &&
          !(profile ++ narrowed).any L4Factoidal.Rendering.Animation.Computed.reachesOthers
        let declared := if narrow then narrowed
          else ((((base n 26 "names").getD "").splitOn "\x00") ++ (((f n 26 "names").getD "").splitOn "\x00")).eraseDups
        (profile ++ declared.filter fun p => p != "" && base n 29 p != f n 29 p).eraseDups
      | none => []
    compute := fun n p v => base n 27 (p ++ "\x00" ++ v)
    decls := fun n => L4Factoidal.Rendering.Animation.Css.ofCascadedText ((base n 24 "").getD "")
    candidates := match candidates with
      | some cs => cs
      | none => (((base 0 28 "").getD "").splitOn " ").filterMap String.toNat?
    sheet := fun _ => (base 0 25 "").getD ""
    longhands := L4Factoidal.Rendering.Animation.Css.longhandsOf }

/-- The user activation of window `key` (HTML §6.4.3, one state per Window): 0 is the page,
another key the auxiliary navigable of `window.open` (`Hosts.Dom.traversableOf`). -/
def Host.activationOf (h : Host) (key : Nat) : L4Factoidal.HTML.UserActivation.State :=
  if key == 0 then h.web.activation else L4Factoidal.HTML.UserActivation.lookup h.web.auxActivation key

/-- Window `key` now has user activation state `st`. -/
def Host.setActivation (h : Host) (key : Nat) (st : L4Factoidal.HTML.UserActivation.State) : Host :=
  if key == 0 then { h with web := { h.web with activation := st } }
  else { h with web := { h.web with auxActivation := L4Factoidal.HTML.UserActivation.store h.web.auxActivation key st } }

theorem Host.activationOf_set (h : Host) (k : Nat) (st : L4Factoidal.HTML.UserActivation.State) :
    (h.setActivation k st).activationOf k = st := by
  unfold Host.setActivation Host.activationOf
  by_cases hk : k = 0 <;> simp [hk, L4Factoidal.HTML.UserActivation.lookup_store]

/-- A change of one window's activation leaves the page's unchanged. -/
theorem Host.setActivation_page (h : Host) (k : Nat) (st : L4Factoidal.HTML.UserActivation.State) (hk : k ≠ 0) :
    (h.setActivation k st).activationOf 0 = h.activationOf 0 := by
  unfold Host.setActivation Host.activationOf
  simp [hk]

/-- What keeps the render from compositing the page's animations, apart from the
animations themselves: a script listens for their events, or the host does not composite. -/
def Host.compositorBlock (h : Host) : Bool := h.reads.animEvents || !h.compositorHost

/-- The animations as the compositor checks see them: on a page whose host composites
(`compositorHost`) and where no script listens for one of `animationEventTypes`
(`Reads.animEvents`), without the events of CSS animations and transitions that wait to be
sent (`Animation.State.events`). Sent, those events reach no listener (event handler
attributes for these events are not supported: docs/designissues/2026-12-03-css-compositor.md,
"What it does not do"), so they need no animation frame and do not stop the render from
compositing (`Animation.compositorEligible` asks for no waiting event). The catch-up, which is
the page's "update animations and send events" step, drops them (`Host.catchUp`). Elsewhere they
are kept: a script that adds a listener before that step asks a frame (`Host.afterWrite`), and the
frame sends them.

Until 2026-12-03 each iteration of an infinite CSS animation queued an `animationiteration` event,
the page was then not eligible, and two turns made a layout each (the catch-up's presentation, then
the frame that sent the event to no listener): about 6 times a second on the ident page, 150 ms of
CPU for each such turn on Linux (record, "A turn that changes nothing"). -/
def Host.unheard (h : Host) (anim : L4Factoidal.Rendering.Animation.State) :
    L4Factoidal.Rendering.Animation.State :=
  if h.compositorBlock then anim else { anim with events := #[] }

/-- Kind: property (behaviour unchanged where it does not apply). Says: on a page with a listener
for an animation or transition event, or whose host does not composite, the animations are as
they are. Does not say: anything of a page without such a listener. -/
theorem Host.unheard_block (h : Host) (anim : L4Factoidal.Rendering.Animation.State)
    (hb : h.compositorBlock = true) : h.unheard anim = anim := by
  simp [Host.unheard, hb]

/-- Kind: property. Says: on a page whose host composites and where no script listens for an
animation or transition event, no event is left. Does not say: that the other parts of the
animations are changed (they are not: only `events` is set). -/
theorem Host.unheard_events (h : Host) (anim : L4Factoidal.Rendering.Animation.State)
    (hb : h.compositorBlock = false) : (h.unheard anim).events = #[] := by
  simp [Host.unheard, hb]

/-- Whether a script holds the object of a CSS animation or transition that is still to settle a
promise or to send a playback event: one of `heldAnims` (op 66 gave it to a script) that a play or
pause task waits for, or that runs towards an end (Web Animations 1 §4.4.14: its finished promise
resolves, and its `finish` event is sent, in the frame of that end). Such a page is not composited
(`Host.compositorOn`): its frames run, as on a page that the render does not composite.

Until 2026-12-03 a held animation did not stop the render from compositing: no frame ran on the
page, and the finished promise resolved at the page's next task. In the fixture
`tools/ios/fixtures/css-held-animation-finished.html` an animation ends at 300 ms and its promise
resolved at 714 ms (a timer's task); before the compositor, at 340 ms. -/
def Host.heldWaits (h : Host) (anim : L4Factoidal.Rendering.Animation.State) : Bool :=
  h.heldAnims.any fun i =>
    match anim.anims[i]? with
    | some a =>
      !a.dead && (a.player.pending != .none ||
        (a.player.playState (anim.tl a) (anim.effEnd a) == .running &&
          (match anim.effEnd a with
           | .fin _ => true
           | .inf => a.player.rate < 0)))
    | none => false

/-- The render composites the page's animations (`Animation.compositorEligible`): every one is a
CSS animation or transition of `transform` or `opacity`, no script listens for their events (an
event that waits for no listener does not count: `Host.unheard`), and no script holds one that is
still to settle a promise (`Host.heldWaits`). -/
def Host.compositorOn (h : Host) : Bool :=
  L4Factoidal.Rendering.Animation.compositorEligible (h.unheard h.anim) h.compositorBlock && !h.heldWaits h.anim

/-- Kind: property. Says: a page where a script holds an animation that is still to settle a
promise is not composited, so its animation frames run (`Host.wantsFrameOf`). Does not say: that
the promise resolves in the frame of the end (the frame's `Animation.tick` does that). -/
theorem Host.compositorOn_held (h : Host) (hw : h.heldWaits h.anim = true) : h.compositorOn = false := by
  simp [Host.compositorOn, hw]

/-- Whether the page needs an animation frame for `anim`: `Animation.wantsFrame` (none for a page
the render composites), where a page with a held animation that is still to settle a promise
(`Host.heldWaits`) is not composited. -/
def Host.wantsFrameOf (h : Host) (anim : L4Factoidal.Rendering.Animation.State) : Bool :=
  L4Factoidal.Rendering.Animation.needsFrame (h.unheard anim) &&
    !(L4Factoidal.Rendering.Animation.compositorEligible (h.unheard anim) h.compositorBlock && !h.heldWaits anim)

/-- Kind: property (behaviour unchanged where no script holds a waiting animation). Says: then
`wantsFrameOf` is `Animation.wantsFrame` of the animations without the events that no script
hears. Does not say: anything of a page where a script holds one. -/
theorem Host.wantsFrameOf_free (h : Host) (anim : L4Factoidal.Rendering.Animation.State)
    (hw : h.heldWaits anim = false) :
    h.wantsFrameOf anim = L4Factoidal.Rendering.Animation.wantsFrame (h.unheard anim) h.compositorBlock := by
  simp [Host.wantsFrameOf, L4Factoidal.Rendering.Animation.wantsFrame, hw]

/-- An animation that no script object stands for, after its acts: the finish notification steps
(Web Animations 1 §4.4.14) run if they are queued, and the acts are dropped. The acts are for a
script object (a promise to settle, a playback event of the `Animation` object), and there is
none. A script that gets the animation later gets the acts of its state then (`adoptActs`). -/
def settled (anim : L4Factoidal.Rendering.Animation.State) (a : L4Factoidal.Rendering.Animation.AnimRec) :
    L4Factoidal.Rendering.Animation.AnimRec :=
  let p := if a.player.notifyQueued then a.player.finishNotify (anim.tl a) (anim.effEnd a) else a.player
  { a with player := { p with out := [] } }

/-- Kind: property (the compositor key does not change). Says: `settled` keeps the start time, the
hold time, the rate, the pending task and the pending rate of the player: with the effect, the
timeline, the removal and the replace state (which `settled` does not touch), the parts that
`Compositor.keyOf` reads. Does not say: anything of its promises (`finishedResolved` can change). -/
theorem settled_key (anim : L4Factoidal.Rendering.Animation.State) (a : L4Factoidal.Rendering.Animation.AnimRec) :
    ((settled anim a).player.startTime, (settled anim a).player.holdTime, (settled anim a).player.rate,
      (settled anim a).player.pending, (settled anim a).player.pendingRate) =
    (a.player.startTime, a.player.holdTime, a.player.rate, a.player.pending, a.player.pendingRate) := by
  unfold settled
  dsimp only
  split
  · simp only [L4Factoidal.Rendering.Animation.Player.finishNotify]
    split <;> simp [L4Factoidal.Rendering.Animation.Player.emit]
  · rfl

/-- At a catch-up of a page where no script listens for an animation or transition event
(`compositorBlock` false), each CSS animation or transition that no script holds (`heldAnims`) and
that has acts or queued finish steps is `settled`. Until 2026-12-03 their acts waited for a frame:
the page was then not eligible (`Animation.compositorEligible` asks for no act), a frame ran, the
prelude took the acts with op 65 and dropped them, and the end of each animation made two turns
with a layout on the ident page (docs/designissues/2026-12-03-css-compositor.md, "A turn that
changes nothing"). -/
def Host.settleUnheld (h : Host) (anim : L4Factoidal.Rendering.Animation.State) :
    L4Factoidal.Rendering.Animation.State :=
  if h.compositorBlock then anim else
  { anim with anims := anim.anims.mapIdx fun i a =>
      if a.origin != .script && (!a.player.out.isEmpty || a.player.notifyQueued) && !h.heldAnims.contains i
      then settled anim a else a }

/-- Kind: property. Says: settling changes no event of CSS animations and transitions. Does not
say: anything of the players. -/
theorem Host.settleUnheld_events (h : Host) (anim : L4Factoidal.Rendering.Animation.State) :
    (h.settleUnheld anim).events = anim.events := by
  unfold Host.settleUnheld
  split <;> rfl

/-- Kind: property (behaviour unchanged where it does not apply). Says: on a page with a listener
for an animation or transition event, or whose host does not composite, settling changes nothing.
Does not say: anything of other pages. -/
theorem Host.settleUnheld_block (h : Host) (anim : L4Factoidal.Rendering.Animation.State)
    (hb : h.compositorBlock = true) : h.settleUnheld anim = anim := by
  simp [Host.settleUnheld, hb]

/-- Kind: cost (a settled end changes no snapshot). Says: settling leaves `Compositor.key` as it
was, so the compositor snapshot of the last measure stays valid (`CompositorKept.validFor`) and the
presentation needs no layout for it. Does not say: that the key did not change in the `tick`
before it (an end hold is not in the key, `Compositor.keyPlayer`; other changes are). -/
theorem Host.settleUnheld_key (h : Host) (anim : L4Factoidal.Rendering.Animation.State) :
    L4Factoidal.Rendering.Animation.Compositor.key (h.settleUnheld anim) =
      L4Factoidal.Rendering.Animation.Compositor.key anim := by
  unfold Host.settleUnheld
  split
  · rfl
  · simp only [L4Factoidal.Rendering.Animation.Compositor.key]
    apply Array.ext
    · simp
    · intro i h1 h2
      simp only [Array.getElem_map, Array.getElem_mapIdx]
      split
      · exact L4Factoidal.Rendering.Animation.Compositor.keyOf_congr _ _ _ _ rfl rfl rfl
          (congrArg (fun p => p.1) (settled_key anim _)) (congrArg (fun p => p.2.1) (settled_key anim _))
          (congrArg (fun p => p.2.2.1) (settled_key anim _)) (congrArg (fun p => p.2.2.2.1) (settled_key anim _))
          (congrArg (fun p => p.2.2.2.2) (settled_key anim _)) rfl rfl
      · exact L4Factoidal.Rendering.Animation.Compositor.keyOf_congr _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- The acts that a new script object of an animation needs, from the animation's state. The object
starts with a resolved ready promise and a pending finished promise (tools/wasmvm/quickjs/prelude.js,
`animOf`), so a pending ready promise, a resolved finished promise and queued finish notification
steps are given as acts. -/
def adoptActs (p : L4Factoidal.Rendering.Animation.Player) : List L4Factoidal.Rendering.Animation.Act :=
  (if p.readyPending then [L4Factoidal.Rendering.Animation.Act.readyNew] else []) ++
  (if p.finishedResolved then [L4Factoidal.Rendering.Animation.Act.finishedResolve] else []) ++
  (if p.notifyQueued then [L4Factoidal.Rendering.Animation.Act.notify] else [])

/-- The numbers of a JSON array of numbers (the answer of op 66). -/
def idsOf (r : String) : List Nat :=
  ((String.ofList (r.toList.filter fun c => c.isDigit || c == ',')).splitOn ",").filterMap String.toNat?

#guard idsOf "[3,12,7]" == [3, 12, 7]
#guard idsOf "[]" == []

/-- The CSS animations and transitions of `ids` (op 66 gave them to a script) are held from now on
(`heldAnims`). One that was not held gets the acts of its state (`adoptActs`) in place of those it
had, which were for no object. Animations that a script made keep their acts. -/
def Host.holdAnims (h : Host) (ids : List Nat) : Host :=
  let fresh := ids.filter fun i => !h.heldAnims.contains i && (h.anim.anims[i]?).any (·.origin != .script)
  if fresh.isEmpty then h else
  { h with heldAnims := h.heldAnims ++ fresh,
           anim := { h.anim with anims := fresh.foldl (fun as i => as.modify i fun a =>
             { a with player := { a.player with out := adoptActs a.player } }) h.anim.anims } }

/-- A reason, or `other` when it is empty. -/
def orOther (r : String) : String := if r == "" then "other" else r

theorem orOther_ne (r : String) : (orOther r == "") = false := by
  unfold orOther
  split <;> simp_all

/-- Why one CSS animation or transition keeps the render from compositing, or none, in the order
of the conditions of `Animation.compositorEligible`: `removedEvents` (removed, its events not yet
looked for), `scriptAnimation`, `pending` (a play or pause task waits), `other`, or
`nonCompositorValue:<property>` (it animates a property that is neither `transform` nor
`opacity`). -/
def animWhy (s : L4Factoidal.Rendering.Animation.State) (a : L4Factoidal.Rendering.Animation.AnimRec) : Option String :=
  let bad := fun (p : String) => L4Factoidal.Rendering.Animation.animatable p &&
    !L4Factoidal.Rendering.Animation.compositorProperties.contains p
  if a.dead then (if a.phase == .idle then none else some "removedEvents")
  else if a.origin == .script then some "scriptAnimation"
  else if a.player.pending != .none then some "pending"
  else if a.phase == .idle && (a.player.currentTime (s.tl a)).isSome then some "other"
  else
    let own : Option String := match a.origin with
      | .cssTransition p => if bad p then some p else none
      | _ => none
    let keyed : Option String := match s.effectOf a with
      | some eff => (L4Factoidal.Rendering.Animation.Effect.properties eff.keyframes).find? bad
      | none => none
    (own.orElse fun _ => keyed).map ("nonCompositorValue:" ++ ·)

/-- The reason of `Host.compositorWhy`, without the check that the page is composited. -/
def Host.offWhy (h : Host) : String :=
  let s := h.unheard h.anim
  if !h.compositorHost then "notCompositorHost"
  else if h.reads.animEvents then "listens"
  else if !s.events.isEmpty then "eventWaiting"
  else if s.anims.any (fun a => !a.player.out.isEmpty) then "actWaiting"
  else match s.anims.toList.findSome? (animWhy s) with
    | some w => w
    | none => if h.heldWaits h.anim then "heldAnimation" else "other"

/-- Why the render does not composite the page's animations now, from a closed list; empty when it
does (`Host.compositorOn`): `notCompositorHost`, `listens` (a script listens for an animation or
transition event), `eventWaiting`, `actWaiting` (an animation has acts for a script object),
`heldAnimation` (`Host.heldWaits`), the reasons of `animWhy`, and `other`. -/
def Host.compositorWhy (h : Host) : String :=
  if h.compositorOn then "" else orOther h.offWhy

/-- Kind: definition check. Says: `compositorWhy` is empty exactly when the render composites the
page. Does not say: that the reason it names is the only one. -/
theorem Host.compositorWhy_empty (h : Host) : (h.compositorWhy == "") = h.compositorOn := by
  unfold Host.compositorWhy
  cases h.compositorOn <;> simp [orOther_ne]

/-- The first part of `Compositor.key` that differs between two keys: `keyAnimations` (an
animation more or fewer), `keyStartTime`, `keyHoldTime`, `keyRate`, `keyRemoved`, `keyReplaced`;
empty when the keys are equal. -/
def keyWhy (a b : Array (Option Int × Option Int × Int × Bool × Nat)) : String :=
  if a.size != b.size then "keyAnimations" else
  match (List.range a.size).find? (fun i => a[i]? != b[i]?) with
  | some i =>
    match a[i]?, b[i]? with
    | some (s1, h1, r1, d1, _), some (s2, h2, r2, d2, _) =>
      if s1 != s2 then "keyStartTime" else if h1 != h2 then "keyHoldTime" else if r1 != r2 then "keyRate"
      else if d1 != d2 then "keyRemoved" else "keyReplaced"
    | _, _ => "keyAnimations"
  | none => ""

#guard keyWhy #[(some 0, none, 1, false, 0)] #[(some 0, some 300, 1, false, 0)] == "keyHoldTime"
#guard keyWhy #[(some 0, none, 1, false, 0)] #[(some 0, none, 1, false, 0), (none, none, 1, false, 0)] == "keyAnimations"
#guard keyWhy #[(some 0, none, 1, false, 0)] #[(some 0, none, 1, false, 0)] == ""

/-- Why the kept compositor snapshot is not of the page as it is, from a closed list; empty when it
is (`CompositorKept.validFor`): `firstFrame` (none kept), `documentChanged` (a write since it),
`scriptAnimationChange` (a script changed an animation: `Reads.animEpoch`), or the part of
`Compositor.key` that changed (`keyWhy`). -/
def Host.snapshotWhy (h : Host) : String :=
  match h.compositor with
  | none => "firstFrame"
  | some c =>
    if c.validFor h.reads.version h.reads.animEpoch h.anim then "" else
    orOther (if c.version != h.reads.version then "documentChanged"
      else if c.epoch != h.reads.animEpoch then "scriptAnimationChange"
      else keyWhy c.key (L4Factoidal.Rendering.Animation.Compositor.key h.anim))

/-- Kind: definition check. Says: `snapshotWhy` is empty exactly when a snapshot is kept and it is
of the page as it is. Does not say: that the page is composited (`Host.compositorOn`). -/
theorem Host.snapshotWhy_empty (h : Host) :
    (h.snapshotWhy == "") = h.compositor.any (·.validFor h.reads.version h.reads.animEpoch h.anim) := by
  unfold Host.snapshotWhy
  cases h.compositor with
  | none => simp
  | some c =>
    cases hv : c.validFor h.reads.version h.reads.animEpoch h.anim <;> simp [hv, orOther_ne]

/-- Why a layout is made now (`Host.measureNow` counts it in `Reads.layoutWhy`), from a closed list:
`firstFrame` (no layout kept), `documentChanged` (a write since the kept layout), `other` (no
animation runs), the reason the render does not composite (`Host.compositorWhy`), the reason the
compositor snapshot is not of the page (`Host.snapshotWhy`), or `scriptRead` (the page is
composited and its snapshot is of it: a script read the layout at a new time). -/
def Host.layoutWhy (h : Host) : String :=
  match h.reads.kept with
  | none => "firstFrame"
  | some (v, _) =>
    if v != h.reads.version then "documentChanged"
    else if h.anim.idle then "other"
    else if !h.compositorOn then h.compositorWhy
    else
      let s := h.snapshotWhy
      if s == "" then "scriptRead" else s

/-- Ask for an animation frame for the page's animations, once (`Animation.frameHandle`:
the page's script objects answer it with op 67). It is the first callback of its frame:
"update animations and send events" comes before the animation frame callbacks of the
page (HTML §8.1.7.3 "update the rendering"), so a callback of the page reads the
animations as that frame's time has them. -/
def Host.askAnimationFrame (h : Host) : Host :=
  if h.anim.frameAsked then h else
  let (loop, id) := { h.loop with clock := h.time.sync h.loop.clock }.requestFrame L4Factoidal.Rendering.Animation.frameHandle
  let loop := { loop with frames := loop.frames.filter (·.id == id) ++ loop.frames.filter (·.id != id) }
  { h with loop, anim := { h.anim with frameAsked := true } }

/-- The nodes of the subtrees on `stack`, at most `fuel` of them: none when there are
more. -/
def subtreesGo (dom : Arena) : Nat → List Nat → List Nat → Option (List Nat)
  | _, [], out => some out
  | 0, _ :: _, _ => none
  | fuel + 1, n :: rest, out => subtreesGo dom fuel ((dom.children n).toList ++ rest) (n :: out)

/-- The most nodes that a write of a `class` styles again on its own: with more under
the parent, the styles are made whole (`Host.measureNow`). -/
def subtreeLimit : Nat := 512

/-- The nodes of the subtrees of `roots`, when they are at most `subtreeLimit`. -/
def subtreesWithin (dom : Arena) (roots : List Nat) : Option (List Nat) :=
  subtreesGo dom subtreeLimit roots []

theorem subtreesGo_length (dom : Arena) (fuel : Nat) (stack out ns : List Nat)
    (h : subtreesGo dom fuel stack out = some ns) : ns.length ≤ out.length + fuel := by
  induction fuel generalizing stack out with
  | zero =>
    cases stack with
    | nil => simp [subtreesGo] at h; subst h; simp
    | cons a t => simp [subtreesGo] at h
  | succ k ih =>
    cases stack with
    | nil => simp [subtreesGo] at h; subst h; omega
    | cons a t =>
      simp only [subtreesGo] at h
      have := ih _ _ h
      simp at this
      omega

/-- Kind: resource bound. Says: the nodes that the partial path reads for `class` writes
are at most `subtreeLimit`, whatever the document (with more, there is no such list and
the measure is of the whole document). Does not say: a bound for `style` attribute
writes, whose elements' subtrees are styled again whatever their size, or for the whole
cascade. -/
theorem subtreesWithin_length (dom : Arena) (roots ns : List Nat)
    (h : subtreesWithin dom roots = some ns) : ns.length ≤ subtreeLimit := by
  have := subtreesGo_length dom subtreeLimit roots [] ns h
  simpa using this

/-- Node `n` is one of `roots` or has one as an ancestor. -/
def underAny (dom : Arena) (roots : List Nat) (n : Nat) : Bool := Id.run do
  if roots.isEmpty then return false
  let mut cur := some n
  for _ in [0:dom.size + 1] do
    match cur with
    | none => return false
    | some c => if roots.contains c then return true else cur := (dom.get c).parent
  return false

/-- A node that can carry rules: a `style` element, or a `link` element whose `rel` has the
keyword `stylesheet` (HTML §4.6.7; the engine reads no other `link` as a sheet,
`WebDocument.stylesheet`). A `link` of another type (`preload`, `icon`, MediaWiki's
`mw-deduplicated-inline-style`) carries none. -/
def carriesRules (x : L4Factoidal.DOM.Node) : Bool :=
  x.lname == "style" ||
  (x.lname == "link" &&
    match x.attrs.find? (fun a => a.ns.isNone && a.lname == "rel") with
    | none => false
    | some a => (a.value.toLower.split (fun c => c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0c')).any
        (fun t => t.toString == "stylesheet"))

/-- A node of the subtrees of `roots` carries rules (`carriesRules`): a write that adds or
removes one changes the page's rules, and a partial restyle keeps the rules of the last
measure (`Carry.rules`), so such a write styles the whole document. Past `subtreeLimit`
nodes the answer is yes. Until 2026-11-24 every `link` element counted: zh.wikipedia
inserts 59 `<link rel="mw-deduplicated-inline-style">`, and each insert styled the whole
document (issue 871). -/
def touchesSheets (dom : Arena) (roots : List Nat) : Bool :=
  match subtreesWithin dom (roots.filter (· < dom.size)) with
  | none => true
  | some ns => ns.any fun n => carriesRules (dom.get n)

/-- Whether `n` is a `style` or `link` element (or not a node): a child written under it may change the rules. -/
def sheetParent (dom : Arena) (n : Nat) : Bool :=
  n >= dom.size || (let x := dom.get n; x.lname == "style" || x.lname == "link")

/-- Why a child write (parent `parent`, nodes added or removed `nodes`) is not one that a
partial restyle can take, for `Reads.wholeWhy` (issue 871): `sheet-parent` (the parent is a
`style` or `link` element), `large` (a subtree past `subtreeLimit`), `sheet` (a `style` or
`link` element is added or removed), `root` (the parent has no parent), else `other`. -/
def childWriteWhy (dom : Arena) (parent : Nat) (nodes : List Nat) : String :=
  if sheetParent dom parent then "sheet-parent" else
  match subtreesWithin dom (nodes.filter (· < dom.size)) with
  | none => "large"
  | some ns =>
    if ns.any (fun n => carriesRules (dom.get n)) then "sheet"
    else if (dom.get parent).parent.isNone then "root" else "other"

/-- A child write `nm` with arguments `a` (DOM host imports): the parent, and the nodes of the
subtrees added or removed (`subtreesWithin`; for `text_content_set` the element and its
children). None for another import, a node outside the arena, or past `subtreeLimit`. -/
def childWrite (dom : Arena) (nm : String) (a : Nat → Nat) : Option (Nat × List Nat) :=
  let roots :=
    if nm == "append_child" || nm == "remove_child" || nm == "insert_before" then some (a 0, [a 1])
    else if nm == "replace_child" then some (a 0, [a 1, a 2])
    else if nm == "text_content_set" then some (a 0, [a 0])
    else none
  match roots with
  | none => none
  | some (parent, ns) =>
    if parent >= dom.size || ns.any (· >= dom.size) then none
    else (subtreesWithin dom ns).map fun under => (parent, under)

/-- The attribute that op 167 of `node_query` (a reflected attribute's setter,
`Hosts.Dom.domOp`) writes on element `n` with argument `q`: its name, and its value before and
after (`none`: absent). None when the op would refuse. -/
def reflectedWrite (dom : Arena) (n : Nat) (q : String) : Option (String × Option String × Option String) :=
  if n >= dom.size || (dom.get n).type != .element then none else
  match q.splitOn "\x00" with
  | row :: rest =>
    match row.toNat?.bind (L4Factoidal.DOM.Reflect.table[·]?) with
    | some r => match L4Factoidal.DOM.Reflect.set r ("\x00".intercalate rest) with
      | .ok v =>
        let old := L4Factoidal.DOM.Reflect.attr dom n r.content
        some (r.content, old, if v == "r" then none else if v == "" then old else some (v.drop 1).toString)
      | .error _ => none
    | none => none
  | [] => none

/-- The reads after a write by `node_query` op `op` on node `n` (`Hosts.Dom.treeOps`, or an
input's value). A reflected attribute's setter (167) is noted as `set_attribute` is: nothing
when the value does not change or the element is in no document's tree, else the subtree of
its parent (its own for `style`; the whole document for a `style` or `link` element), with
`:has()` rules only when their arguments do not read the attribute. Any other op styles the
whole document at the next read, with `node_query:<op>` in `forgetBy`. Until 2026-11-25 a
reflected attribute's setter (`el.className = ...`) styled the whole document (issue 871). -/
def nodeQueryWrote (r : Reads) (dom : Arena) (n op : Nat) (q : String) : Reads :=
  match (if op == 167 then reflectedWrite dom n q else none) with
  | some (name, old, new) =>
    if old == new || !dom.connected n then r.wrote none true
    else
      let x := dom.get n
      let styleOf : Option (Nat × Bool) :=
        if name.toLower == "style" then some (n, false)
        else if x.lname == "style" || x.lname == "link" then none
        else x.parent.map fun p => (p, true)
      let r' := r.wrote (styleOf.map (·.1)) false (styleOf.any (·.2))
      let hasOk := match ((r.styleKept.bind (·.base)).bind (·.hasReads)) with
        | some hr => hr.unaffected name (old.getD "") (new.getD "")
        | none => false
      { r' with hasSafe := r'.hasSafe && hasOk,
                forgetBy := if styleOf.isNone then s!"node_query:167={name}" else r'.forgetBy }
  | none =>
    -- an input's value (op 169, `Hosts.Dom.valueOp`): when no kept rule reads a state that the
    -- value decides (`Carry.readsValue`), the write changes no computed style, only the layout
    -- of the control's text: neutral, so the next read lays out with the kept styles. Until
    -- 2026-12-08 each typed character styled the whole document (Settings on the moto g06:
    -- about 70 ms of engine time for each key, https://github.com/danbri/factoidal-core/issues/1518).
    if op == Hosts.Dom.valueOp && ((r.styleKept.bind (·.base)).map (·.readsValue)) == some false then
      r.wrote none true
    else { r.wrote with forgetBy := s!"node_query:{op}" }

/-- `why` counted once more in `ws` (a new reason is added while there are fewer than 64). -/
def countWhy (ws : Array (String × Nat)) (why : String) : Array (String × Nat) :=
  match ws.findIdx? (·.1 == why) with
  | some i => ws.modify i fun (k, n) => (k, n + 1)
  | none => if ws.size < 64 then ws.push (why, 1) else ws

/-- The list of animated properties (`Animation.State.lastAnimated`) at the current time, for
the style change of a measure: CSS Transitions 1 §3 takes the before-change style with the
animations "updated to the current time", and a property that an animation gives a value then
starts no transition. A measure notes the list (`Animation.noteAnimated`), so on a page with
an animation frame for each display frame the list is at most one frame old. On a page that
the render composites no frame measures, and the list was that of the last measure, many
seconds before: an animation that began to give a value after its delay was not on it, and a
script write of that property started a transition (fixture
`tools/ios/fixtures/css-delayed-animation-write.html`: 2 animations, 1 is correct). Here the
list is taken again from the last measure's snapshot at the current time
(`Compositor.overridesAt`), when that measure found the page eligible (the render forces the
same snapshot; on another page the frames measure, and the snapshot is not made only for
this) and the animations are still those of that snapshot: no script
changed one (`animEpoch`) and the same start times, hold times, rates and removals
(`Compositor.key`). Otherwise the list stays as it is (a change of the key asks the next
presentation for a measure: `presentationKeeps` in WebScripts.lean). -/
def Host.noteNow (h : Host) : Host :=
  match h.compositor with
  | some c =>
    if c.eligible && c.epoch == h.reads.animEpoch && c.key == L4Factoidal.Rendering.Animation.Compositor.key h.anim then
      let ovs := L4Factoidal.Rendering.Animation.Compositor.overridesAt c.snap.get h.anim.now
      { h with anim := L4Factoidal.Rendering.Animation.noteAnimated h.anim ovs }
    else h
  | none => h

/-- Kind: bookkeeping. Says: `Host.noteNow` changes only the animations' list of animated
properties: the layout reads, the players and the compositor snapshot are as they were. Does
not say: that the list equals the one `Animation.overrides` gives at that time (a test, not
a proof: `laterSame` in `Animation.Engine`). -/
theorem Host.noteNow_reads (h : Host) :
    h.noteNow.reads = h.reads ∧ h.noteNow.compositor = h.compositor ∧
      h.noteNow.anim.anims = h.anim.anims := by
  unfold Host.noteNow
  split
  · split <;> simp [L4Factoidal.Rendering.Animation.noteAnimated]
  · simp

/-- A layout of the current arena and viewport for reads, counted. A page with an
animation, or with an animation or transition declaration (measure op 28), has a style
change first (`Animation.styleChange`), and its layout takes the animated values
(`Animation.overrides`); any other page takes neither step.

Every page keeps its styles (`StyleKept`; until 2026-11-24 only a page with animations did, and every read after a write of any other page styled the whole document, issue 871). When only `style` attributes and `class`
attributes were written since its last measure (`Reads.styleWrites`), the cascade is of
the subtrees of those elements, and of the parents of the elements whose `class` was
written when no rule has `:has()` and those subtrees are small (`subtreesWithin`;
`Measure`'s last argument), and so is the style change
(`Animation.styleChangeOn`: of the written elements, at any time); when no time passed
and no script changed an animation, so are the effect stacks (`Animation.overridesWhere`):
the animated values of the other elements are those of the last measure. When nothing
was written (the time moved in a frame of a page whose animations run, or a script
changed an animation), there is no style change: the effect stacks at the new time, and
the animated elements styled again. A script that writes one element's style and reads a computed value, again
and again, then pays for that element each time and not for the document. -/
def Host.measureNow (h : Host) : Host × Option Answers :=
  match h.reads.measure with
  | none => (h, none)
  | some m =>
    -- (why this layout is made, before the style change: `Reads.layoutWhy`)
    let lwhy := h.layoutWhy
    let dom := h.dom.dom
    let w := h.reads.width
    let ht := h.reads.height
    -- the last measure, when it is one to go on from: with the elements written since
    -- (with a `class` written: the nodes under the noted elements, when the rules and their
    -- count allow the partial path)
    let last : Option (StyleKept × List Nat × List Nat) :=
      match h.reads.styleKept, h.reads.styleWrites with
      | some k, some nodes =>
        if k.width == w && k.height == ht && k.base.isSome && h.reads.styleVersion == h.reads.version &&
            h.reads.sheetsBefore.all (· == sheetSignature dom) then
          -- with rules that read `style`, a written element's later siblings may match others:
          -- the subtrees of the parents (a parent noted for a `class` write goes one up, more
          -- than it needs)
          let readsStyle := (k.base.map (·.readsStyle)) == some true
          if !h.reads.styleSubtrees && !readsStyle then some (k, nodes, nodes)
          else if (k.base.map (·.parentOnly)) == some true ||
              (h.reads.hasSafe && ((k.base.bind (·.hasReads)).isSome)) then
            let roots := if readsStyle then (nodes.map fun n => (dom.get n).parent.getD n).eraseDups else nodes
            (subtreesWithin dom roots).map fun under => (k, roots, under)
          else none
        else none
      | _, _ => none
    let why : String :=
      match h.reads.styleKept, h.reads.styleWrites with
      | none, _ => "first"
      | some _, none => "write:" ++ h.reads.forgetBy
      | some k, some nodes =>
        if !(k.width == w && k.height == ht) then "viewport"
        else if k.base.isNone then "nobase"
        else if h.reads.styleVersion != h.reads.version then "version"
        else if !h.reads.sheetsBefore.all (· == sheetSignature dom) then "sheets"
        else if (k.base.map (·.parentOnly)) != some true &&
            !(h.reads.hasSafe && ((k.base.bind (·.hasReads)).isSome)) then "has"
        else if (subtreesWithin dom (if (k.base.map (·.readsStyle)) == some true
            then (nodes.map fun n => (dom.get n).parent.getD n).eraseDups else nodes)).isNone then "big" else "other"
    let reads := h.reads
    let reads := if last.isNone then { reads with wholeStyles := reads.wholeStyles + 1, wholeWhy := countWhy reads.wholeWhy why }
      else { reads with partStyles := reads.partStyles + 1 }
    let reads := { reads with layoutWhy := countWhy reads.layoutWhy lwhy }
    -- (the list of animated properties at the current time, for the style change: `noteNow`)
    let h := ({ h with reads := reads } : Host).noteNow
    let (base, baseLeft) := m dom w ht [] (last.bind fun (k, nodes, _) => k.base.map fun c => (c, nodes))
    let keep := fun (h : Host) (f : Answers) (kept : Option StyleKept) =>
      ({ h with reads := { h.reads with
          kept := some (h.reads.version, f), keptNow := h.anim.now, layouts := h.reads.layouts + 1,
          styleKept := kept, styleWrites := kept.map fun _ => [], styleSubtrees := false, hasSafe := true, sheetsBefore := none,
          styleVersion := h.reads.version } }, some f)
    -- with the style change made and the animated values known: the layout with them
    let finish := fun (h : Host) (anim : L4Factoidal.Rendering.Animation.State) (ac : L4Factoidal.Rendering.Animation.Access)
        (ovs : List L4Factoidal.Rendering.Animation.Override) (candidates : List Nat) (fromFinal : Option (Carry × List Nat))
        (reuse : Option (Thunk L4Factoidal.Rendering.Animation.Compositor.Snapshot)) =>
      -- the events and the pending tasks of what the style change started need a frame; a
      -- page the render composites needs none for its animations (`Animation.wantsFrame`)
      -- (events that no script can hear neither stop it nor ask a frame: `Host.unheard`)
      -- (nor does a page where a script holds an animation that is still to settle a promise:
      -- `Host.heldWaits`)
      let eligible := L4Factoidal.Rendering.Animation.compositorEligible (h.unheard anim) h.compositorBlock &&
        !h.heldWaits anim
      -- (the snapshot that gave `ovs`, when one did: `reuse`; that of the last measure when it
      -- is still of the page, or a new one)
      let snap : Thunk L4Factoidal.Rendering.Animation.Compositor.Snapshot := reuse.getD
        (Thunk.mk fun _ => L4Factoidal.Rendering.Animation.Compositor.snapshot anim ac)
      let kept : CompositorKept :=
        ⟨h.reads.version, h.reads.animEpoch, L4Factoidal.Rendering.Animation.Compositor.key anim, eligible, snap⟩
      let h : Host := { h with anim := L4Factoidal.Rendering.Animation.noteAnimated anim ovs, compositor := some kept }
      let h := if h.wantsFrameOf anim then h.askAnimationFrame else h
      let baseCarry := baseLeft.get
      let (final, finalLeft) :=
        if ovs.isEmpty then (base, baseLeft)
        else m dom w ht ovs (match fromFinal with
          | some c => some c
          -- from the styles with no animated value: the animated elements again
          | none => baseCarry.map fun c => (c, (ovs.map (·.node)).eraseDups))
      keep h final (some { width := w, height := ht, base := baseCarry, final := finalLeft.get, overrides := ovs,
                           candidates, now := h.anim.now, epoch := h.reads.animEpoch })
    match last with
    | none =>
      let candidates := (((base 0 28 "").getD "").splitOn " ").filterMap String.toNat?
      -- a page with no animation keeps its styles too, so the reads after `style` and
      -- `class` writes style only what was written (issue 871)
      if h.anim.idle && candidates.isEmpty then
        let h : Host := { h with compositor := none }
        keep h base (some { width := w, height := ht, base := baseLeft.get, final := baseLeft.get, overrides := [],
                            candidates := [], now := h.anim.now, epoch := h.reads.animEpoch })
      else
        let ac := animationAccess dom base (h.reads.kept.map (·.2)) (some candidates)
        -- nothing a style reads was written since the last measure of this viewport: no
        -- declaration changed, so the style change starts and cancels nothing (below)
        let same := match h.reads.kept, h.reads.styleKept with
          | some (v, _), some k => h.reads.styleWriteAt ≤ v && k.width == w && k.height == ht
          | _, _ => false
        let anim := if same then h.anim else L4Factoidal.Rendering.Animation.styleChange h.anim ac
        -- (the values from the snapshot that the measure keeps: below)
        let snap := Thunk.mk fun _ => L4Factoidal.Rendering.Animation.Compositor.snapshot anim ac
        finish h anim ac (L4Factoidal.Rendering.Animation.Compositor.overridesAt snap.get anim.now) candidates none (some snap)
    | some (k, nodes, under) =>
      let ac := animationAccess dom base (h.reads.kept.map (·.2)) (some k.candidates)
      -- of the elements whose declarations may differ (the written ones; with a `class`
      -- written, all under the noted ones), those that declare an animation or a transition now
      let declare := (under.filter fun n => n < dom.size && dom.connected n && !(ac.decls n).isEmpty).eraseDups
      let candidates := k.candidates.filter (fun c => !under.contains c) ++ declare
      let ac := { ac with candidates }
      -- The style change is of the written elements alone. The declarations of the others
      -- are as they were, and CSS Transitions 1 §3 takes the before-change style with the
      -- animations at the current time: for them the two styles are equal, whatever time
      -- passed and whatever a script did to an animation, so nothing starts and nothing is
      -- cancelled (a transition a script cancelled does not start again; an element whose
      -- value follows an ancestor's running animation starts no transition of its own).
      let dirty := underAny dom nodes
      let anim := if nodes.isEmpty then h.anim
        else L4Factoidal.Rendering.Animation.styleChangeOn h.anim ac dirty (candidates.filter dirty)
      if anim.idle && candidates.isEmpty then
        -- the page's last animation ended in this style change: the state with it cancelled is
        -- the page's state (it was dropped here, and the animation went on as if still declared:
        -- no cancel event, no rejected promise), its acts and events wait for a frame, and
        -- the page keeps its styles for the next measure
        let h : Host := { h with anim := L4Factoidal.Rendering.Animation.noteAnimated anim [], compositor := none }
        let h := if L4Factoidal.Rendering.Animation.needsFrame anim then h.askAnimationFrame else h
        keep h base (some { width := w, height := ht, base := baseLeft.get, final := baseLeft.get, overrides := [],
                            candidates := [], now := h.anim.now, epoch := h.reads.animEpoch })
      else if k.now == h.anim.now && k.epoch == h.reads.animEpoch then
        -- the same time and the same animations: the effect stacks of the written elements
        let ovs := k.overrides.filter (fun o => !dirty o.node) ++
          L4Factoidal.Rendering.Animation.overridesWhere anim ac dirty
        finish h anim ac ovs candidates (k.final.map fun c => (c, nodes)) none
      else
        -- the time moved or a script changed an animation: the effect stacks of every element.
        -- With nothing written and the animations as at the last measure (`Compositor.key`),
        -- from that measure's snapshot: the keyframes are not read again (a test, not a
        -- proof, that the values are those of `overrides`: `laterSame` in `Animation.Engine`).
        -- Otherwise from a new snapshot, which the measure keeps: a render that composites
        -- takes the same snapshot, with the keyframes that these values computed
        -- (`sameAt` in `Animation.Engine`: a test, not a proof, that the values are those of
        -- `overrides`). Until 2026-12-04 these values came from `overrides`, and the render
        -- computed the same keyframes again in its snapshot: on the ident page in the first 2 s,
        -- 841 calls of `Effect.propertyKeyframes` from each, 1.69 G instructions each
        -- (callgrind of every engine call, library of commit 97991c718).
        let reuse : Option (Thunk L4Factoidal.Rendering.Animation.Compositor.Snapshot) :=
          if !nodes.isEmpty then none else h.compositor.bind fun c =>
            if c.validFor h.reads.version h.reads.animEpoch anim then some c.snap else none
        let snap := reuse.getD (Thunk.mk fun _ => L4Factoidal.Rendering.Animation.Compositor.snapshot anim ac)
        finish h anim ac (L4Factoidal.Rendering.Animation.Compositor.overridesAt snap.get anim.now) candidates none (some snap)

/-- The answers of the layout of the current arena and viewport: kept until a write or a
new viewport, so reads after no write share one layout, and a read after writes makes
one (as a browser's forced layout). With animations the answers are also of one timeline
time. -/
def Host.measured (h : Host) : Host × Option Answers :=
  match h.reads.kept with
  | some (v, f) =>
    if v == h.reads.version && (h.anim.idle || h.reads.keptNow == h.anim.now) then (h, some f) else h.measureNow
  | none => h.measureNow

/-- Kind: cost (a forced layout is made once). Says: a layout read when the kept layout is of
the arena's current version (nothing was written since it was made) and of the current time
(or no animation runs) makes no layout: the host is as it was (so `reads.layouts` too) and
the answers are the kept ones. -/
theorem Host.measured_kept (h : Host) (f : Answers) (hk : h.reads.kept = some (h.reads.version, f))
    (ht : h.anim.idle = true ∨ h.reads.keptNow = h.anim.now) : h.measured = (h, some f) := by
  unfold Host.measured
  rw [hk]
  rcases ht with ht | ht <;> simp [ht]


/-- The event types of CSS Animations 1 §5 and CSS Transitions 1 §6, with the prefixed
types of Compatibility §3.3. -/
def animationEventTypes : List String :=
  ["animationstart", "animationend", "animationiteration", "animationcancel",
   "transitionrun", "transitionstart", "transitionend", "transitioncancel",
   "webkitAnimationStart", "webkitAnimationEnd", "webkitAnimationIteration", "webkitTransitionEnd"]

/-- The last measure kept a snapshot of animations that were eligible for the compositor. -/
def Host.compositing (h : Host) : Bool := h.compositor.any (·.eligible)

/-- After a write of a page: `listens` says the write is a new listener for one of
`animationEventTypes`, `neutral` that it changes nothing a style reads. A page with such
a listener gets an animation frame after each write that may change a style (and after
the listener itself): the frame makes the style change (`Host.frameStyles`). HTML §8.1.7.3
"update the rendering" does that in every frame of every page; here only where a script
can see the difference without reading a style or a layout, which is by these events. -/
def Host.afterWrite (h : Host) (listens neutral : Bool) : Host :=
  let h := if listens then { h with reads := { h.reads with animEvents := true } } else h
  -- (a page whose animations the render composites asks no frame for them: a write that may
  -- change a style asks one, so that the host comes back and the next measure makes the
  -- snapshot again)
  if (h.reads.animEvents && (listens || !neutral)) || (!neutral && h.compositing) then h.askAnimationFrame else h

theorem Host.askAnimationFrame_reads (h : Host) : h.askAnimationFrame.reads = h.reads := by
  unfold Host.askAnimationFrame
  split <;> rfl

/-- Kind: cost (a page that does not use the feature pays nothing). Says: on a page with
no listener for an animation or transition event, a write that adds none leaves the host
as it is: no frame is asked for, nothing is measured. Does not say: what such a page pays
when a script reads a layout (`Host.measureNow`). -/
theorem Host.afterWrite_quiet (h : Host) (neutral : Bool) (hq : h.reads.animEvents = false)
    (hc : h.compositing = false) :
    h.afterWrite false neutral = h := by
  simp [Host.afterWrite, hq, hc]

/-- Kind: liveness of the events. Says: after a new listener for one of the event types
the page is marked, whatever it was. -/
theorem Host.afterWrite_listens (h : Host) (neutral : Bool) :
    (h.afterWrite true neutral).reads.animEvents = true := by
  simp [Host.afterWrite, Host.askAnimationFrame_reads]

/-- The style part of a frame's rendering update, for a page whose script listens for an
animation or transition event: when something was written since the last measure, the
styles are made again, which starts and cancels the animations and transitions of the
written elements (`Host.measureNow`). A frame in which nothing that a style reads was
written since the last measure (`Reads.styleWriteAt`) measures nothing here: the time
alone, a timer, a listener or a script's change of an animation asks for no style change. -/
def Host.frameStyles (h : Host) : Host :=
  if !h.reads.animEvents then h else
  match h.reads.kept with
  | some (v, _) => if h.reads.styleWriteAt ≤ v then h else h.measureNow.1
  | none => h.measureNow.1

/-- Kind: cost. Says: when the kept layout is of the last style write or later, a frame
measures nothing, whatever the page listens for. -/
theorem Host.frameStyles_fresh (h : Host) (v : Nat) (f : Answers) (hk : h.reads.kept = some (v, f))
    (hv : h.reads.styleWriteAt ≤ v) : h.frameStyles = h := by
  unfold Host.frameStyles
  split
  · rfl
  · simp [hk, hv]

/-- Kind: cost. Says: a frame of a page with no such listener makes no style change and
no measure of its own. -/
theorem Host.frameStyles_quiet (h : Host) (hq : h.reads.animEvents = false) : h.frameStyles = h := by
  simp [Host.frameStyles, hq]

/-- The document timeline's time is the event loop's clock when a task or a frame
starts: it does not move while a script runs (Web Animations 1 §4.3: the timeline time is
that of the last "update animations and send events"). -/
def Host.tickTimeline (h : Host) : Host :=
  let t := L4Factoidal.Rendering.Animation.Fix.ofInt (Int.ofNat h.loop.clock)
  if h.anim.now == t then h else { h with anim := { h.anim with now := t } }

/-- The timeline's catch-up on a page whose animations the render composites: no animation
frame runs there, so a task (or a presentation) moves the timeline to the clock and makes
the frame's update of the animations (`Animation.tick`: pending tasks, finished states,
events). The events are sent to no listener there, that is, dropped (`Host.unheard`), and the
animations that no script holds are settled (`Host.settleUnheld`: their acts are for nobody). When
that leaves something for a frame (an act of a held animation), a frame is asked for, as on any
page. -/
def Host.catchUp (h : Host) : Host :=
  let t := L4Factoidal.Rendering.Animation.Fix.ofInt (Int.ofNat h.loop.clock)
  if h.anim.now == t then h else
  let dom := h.dom.dom
  let anim := h.settleUnheld
    (h.unheard (L4Factoidal.Rendering.Animation.tick { h.anim with now := t } (fun n => n < dom.size && dom.connected n)))
  let h : Host := { h with anim }
  if h.wantsFrameOf anim then h.askAnimationFrame else h

/-- Kind: property. Says: on a page whose host composites and where no script listens for an
animation or transition event, a catch-up that moves the timeline leaves no event to send (so
none stops the compositor or asks a frame). Does not say: what the catch-up does to the
animations' players (`Animation.tick`). -/
theorem Host.catchUp_events (h : Host) (hb : h.compositorBlock = false) :
    h.catchUp = h ∨ h.catchUp.anim.events = #[] := by
  unfold Host.catchUp
  dsimp only
  split
  · exact .inl rfl
  · refine .inr ?_
    split
    · simp only [Host.askAnimationFrame]
      split <;> simp [Host.settleUnheld_events, Host.unheard_events h _ hb]
    · simp [Host.settleUnheld_events, Host.unheard_events h _ hb]

/-- The render may take the values of a frame from the compositor snapshot: the page is
composited (`Host.compositorOn`), or each animation that keeps it from compositing is a CSS
animation or transition of `transform` or `opacity` that no script holds (`heldAnims`) and that
waits for its next frame only for script objects and events: its acts, a play or pause task, the
first look for its events. No script listens for animation or transition events
(`compositorBlock`), and no held animation is still to settle a promise (`Host.heldWaits`). No
script sees what such an animation waits for, and a part whose play task waits is held at its hold
time, which the snapshot reads (`Part.progressAt`, `Part.beforeStart`). The page still asks its
frame (`Host.wantsFrameOf`), and that frame resolves the task.

Until 2026-12-04 such frames took their values from the request. Those have no rest value of a
part before its start (`Compositor.stackAt`), so the first composited frame after a style change
that started animations laid the page out again (`valueStart:transform`; the ident page,
`tools/ios/test_turn_full.py` ticks 4 and 8). -/
def Host.rendersComposited (h : Host) : Bool :=
  h.compositorOn ||
  (!h.compositorBlock && !h.heldWaits h.anim &&
    (List.range h.anim.anims.size).all fun i =>
      match h.anim.anims[i]? with
      | some a =>
        a.dead || (a.origin != .script && !h.heldAnims.contains i &&
          (match a.origin with
            | .cssTransition p => !L4Factoidal.Rendering.Animation.animatable p ||
                L4Factoidal.Rendering.Animation.compositorProperties.contains p
            | _ => true) &&
          (match h.anim.effectOf a with
            | some eff => (L4Factoidal.Rendering.Animation.Effect.properties eff.keyframes).all fun p =>
                !L4Factoidal.Rendering.Animation.animatable p ||
                  L4Factoidal.Rendering.Animation.compositorProperties.contains p
            | none => true))
      | none => true)

/-- Kind: property. Says: the render takes the snapshot's values on every page that is composited.
Does not say: on which other pages it does. -/
theorem Host.compositorOn_renders (h : Host) (hc : h.compositorOn = true) : h.rendersComposited = true := by
  simp [Host.rendersComposited, hc]

/-- The compositor snapshot for a render, when it is of the page as it is: made by a
measure of the current document version, with the same script changes of animations and
the same start times, hold times, rates and removals (`Compositor.key`: a task's catch-up
changes none of them on a running animation), on a page whose frames the render may take from it
(`Host.rendersComposited`). None otherwise (the render then takes the values its request gives). -/
def Host.compositorSnapshot (h : Host) : Option L4Factoidal.Rendering.Animation.Compositor.Snapshot :=
  match h.compositor with
  | some c =>
    if h.rendersComposited && c.validFor h.reads.version h.reads.animEpoch h.anim then some c.snap.get else none
  | none => none

/-- Why the render has no compositor snapshot for the page now (`Host.compositorSnapshot`), from the
closed lists of `Host.compositorWhy` and `Host.snapshotWhy`; empty when it has one. The render
names it when it lays out (`WebDocument.renderWhy`). -/
def Host.frameWhy (h : Host) : String :=
  if h.rendersComposited then h.snapshotWhy else h.compositorWhy

/-- Kind: definition check. Says: `frameWhy` is empty exactly when the render has a compositor
snapshot of the page. Does not say: that a render with the snapshot makes no layout (a value that is
not a paint slot changes the layout key: `WebDocument.renderWhy`). -/
theorem Host.frameWhy_empty (h : Host) : (h.frameWhy == "") = h.compositorSnapshot.isSome := by
  have hc := Host.compositorWhy_empty h
  have hs := Host.snapshotWhy_empty h
  unfold Host.frameWhy Host.compositorSnapshot
  cases hr : h.rendersComposited
  · have hon : h.compositorOn = false := by
      cases hon : h.compositorOn
      · rfl
      · have := Host.compositorOn_renders h hon
        rw [hr] at this
        exact absurd this (by decide)
    simp only [hon] at hc
    cases h.compositor <;> simp [hc]
  · simp only [if_true]
    rw [hs]
    cases h.compositor with
    | none => simp
    | some c => cases hv : c.validFor h.reads.version h.reads.animEpoch h.anim <;> simp [hv]

/-- The timeline when a task starts: it moves with the clock only while no animation or
transition runs. While one runs, the page has an animation frame asked for at each frame
(`Animation.needsFrame`), and the timeline moves at those frames ("update animations and
send events", Web Animations 1 §4.3), so every task between two frames sees one time.
With the script clock at BubblePopJS's own rate (`LeanJS.stepsPerMs`) the clock moves
during a long start; moved at each task, it made each layout read of an animated page a
new layout (a news page laid itself out again for each of its timer tasks). -/
def Host.tickTask (h : Host) : Host :=
  if h.anim.idle then h.tickTimeline else if h.compositorOn then h.catchUp else h

/-- Kind: cost (a layout read between frames is kept). Says: while an animation runs on a
page that the render does not composite, a task leaves the timeline time, so a layout kept
at that time still answers (`Host.measured_kept`). Does not say: anything of a composited
page, whose timeline moves at each task (`Host.catchUp`). -/
theorem Host.tickTask_running (h : Host) (hr : h.anim.idle = false) (hc : h.compositorOn = false) :
    h.tickTask = h := by
  simp [Host.tickTask, hr, hc]

/-- `node_query` ops 60 to 69, the Web Animations interfaces (`Rendering.Animation.Api`;
requests and answers are JSON): 60 a new effect on element `node` (a node that is not an
element: no target); 61 a change of effect `node`; 62 a read of effect `node`; 63 a
new animation; 64 a method or setter of animation `node`; 65 the state of animation
`node` with its acts (with `q` "commit": the values `commitStyles()` writes, or its
error); 66 the animations of element `node` (`q` "subtree": and of its
descendants; node 0 with "subtree": of the document), after a style change; 67 the
frame's part ("update animations": the events of CSS animations and transitions, and
whether another frame is needed; with `q` "ask": ask for a frame); 68 the timeline time in
ms; 69 which names of a keyframe object are animatable properties. A change of an
animation is a change of what a layout reads. -/
def animOp (h : Host) (node op : Nat) (q : String) : Host × Except Int String :=
  let supports := L4Factoidal.Rendering.CSS.supportsDeclaration
  let dom := h.dom.dom
  let bump := fun (h : Host) (anim : L4Factoidal.Rendering.Animation.State) =>
    -- a change of what a layout reads that writes nothing of the document (`Reads.wrote`, neutral)
    let h : Host := { h with anim, reads := { (h.reads.wrote none true) with animEpoch := h.reads.animEpoch + 1 } }
    -- a change that leaves an animation to remove (Web Animations 1 §5.5: a finished one
    -- that others cover) needs the frame that removes it and sends its `remove` event
    if (L4Factoidal.Rendering.Animation.replaced anim (fun n => n < dom.size && dom.connected n)).isEmpty then h
    else h.askAnimationFrame
  let api := L4Factoidal.Rendering.Animation.Api.createEffect
  match op with
  | 60 =>
    let target := if node < dom.size && (dom.get node).type == .element then some node else none
    let (anim, r) := api supports h.anim target q
    (bump h anim, .ok r)
  | 61 =>
    let (anim, r) := L4Factoidal.Rendering.Animation.Api.setEffect supports h.anim node q
    (bump h anim, .ok r)
  | 62 => (h, .ok (L4Factoidal.Rendering.Animation.Api.getEffect h.anim node q))
  | 63 =>
    let (anim, r) := L4Factoidal.Rendering.Animation.Api.createAnim h.anim q
    (bump h anim, .ok r)
  | 64 =>
    let (anim, r) := L4Factoidal.Rendering.Animation.Api.callAnim h.anim node q
    (bump h anim, .ok r)
  | 65 =>
    if q == "commit" then
      -- `commitStyles()` (§6.4.9): the values to write in the target's `style` attribute, or
      -- the error. A target that has no `style` attribute (a pseudo-element, an element that
      -- is neither HTML, SVG nor MathML) first; then, with the styles of the document as it
      -- is, a target that is not rendered (not in the document, or `display: none` on it or
      -- on an ancestor).
      let err := L4Factoidal.Rendering.Animation.Api.err
      match (h.anim.anims[node]?).bind (fun a => h.anim.effectOf a) with
      | none => (h, .ok "[]")
      | some e =>
        match e.target with
        | none => (h, .ok "[]")
        | some t =>
          let n := dom.get t
          let styled := n.type == .element &&
            (n.ns == some L4Factoidal.DOM.htmlNS || n.ns == some L4Factoidal.DOM.svgNS || n.ns == some L4Factoidal.DOM.mathmlNS)
          if e.pseudo != "" || !styled then
            (h, .ok (err "NoModificationAllowedError" "The target has no style attribute."))
          else
            let (h, _) := h.measured
            match h.reads.measure with
            | none => (h, .ok "[]")
            | some m =>
              let dom := h.dom.dom
              -- the styles with no animated value: those kept by the measure just made, or the cascade
              let carry := (h.reads.styleKept.bind (·.base)).map fun c => (c, ([] : List Nat))
              let (base, _) := m dom h.reads.width h.reads.height [] carry
              let hidden := !(t < dom.size && dom.connected t) || Id.run do
                let mut k := t
                for _ in [0:dom.size + 1] do
                  if base k 29 "display" == some "none" then return true
                  match (dom.get k).parent with
                  | some p => k := p
                  | none => return false
                return false
              if hidden then (h, .ok (err "InvalidStateError" "The target is not rendered."))
              else
                let ac := animationAccess dom base none (some [])
                (h, .ok (L4Factoidal.Rendering.Animation.Api.commitAnswer
                  (L4Factoidal.Rendering.Animation.commitValues h.anim ac node)))
    else
    let (anim, r) := L4Factoidal.Rendering.Animation.Api.snapshot h.anim node
    ({ h with anim }, .ok r)
  | 66 =>
    -- the style change first: CSS animations and transitions exist after it
    let (h, _) := h.measured
    let dom := h.dom.dom
    let subtree := q == "subtree"
    let under := fun (t : Nat) => Id.run do
      -- `node` is `t` or an ancestor of it
      let mut cur := some t
      for _ in [0:dom.size + 1] do
        match cur with
        | none => return false
        | some c => if c == node then return true else cur := (dom.get c).parent
      return false
    let wanted := fun (t : Nat) =>
      t < dom.size && dom.connected t && (if subtree then node == 0 || under t else t == node)
    let r := L4Factoidal.Rendering.Animation.Api.listAnimations h.anim wanted
    -- (the animations given are held from now on: `Host.holdAnims`)
    (h.holdAnims (idsOf r), .ok r)
  | 67 =>
    if q == "ask" then (h.askAnimationFrame, .ok "{}")
    else
      -- the styles of the writes since the last measure first (only on a page that listens
      -- for the events of animations): what they start is ticked in this frame
      let h := h.frameStyles
      let ticked := L4Factoidal.Rendering.Animation.tick h.anim (fun n => n < dom.size && dom.connected n)
      -- a layout is of the animations' state: a frame that changed none keeps it
      let same := (List.range ticked.anims.size).all fun i =>
        (ticked.anims[i]?).map (·.player) == (h.anim.anims[i]?).map (·.player)
      let (anim, r) := L4Factoidal.Rendering.Animation.Api.frameAnswer ticked
      let h := if same then { h with anim } else bump h anim
      let h := if h.wantsFrameOf anim then h.askAnimationFrame else h
      (h, .ok r)
  | 68 => (h, .ok (L4Factoidal.Rendering.Animation.Fix.format h.anim.now))
  | 69 => (h, .ok (L4Factoidal.Rendering.Animation.Api.animatableNames supports q))
  | _ => (h, .error (-2))

/-- The `node_query` ops that `Hosts.Dom.serve` answers: below 16, and 30 to 32 (slots, the
composed path, the postMessage origin check). Ops 100 to 199 are `Hosts.Dom.domOp`'s; the
others (16 to 29, 33, 34, 41, 42, 200 and up) are this module's (`pageQuery`, `postToFrame`,
`mediaAnswer`, `captureOp`). -/
def domQueryOps (op : Nat) : Bool := op < 16 || (op ≥ 30 && op ≤ 32) || op == 50

/-- The `node_query` ops that `Hosts.Dom.domOp` answers: 100 to 199. -/
def domOpRange (op : Nat) : Bool := op ≥ 100 && op < 200

/-- The `node_query` op of a document's referrer source (`HTML.ReferrerSource`, `DomOps`). -/
def referrerSourceOp : Nat := 173

/-- Kind: correctness theorem. Says: no op of `getComputedStyle` (200 + k, the k-th computed
property; 100200 + k, the computed value; 200 + 1000000 × (i + 1) + k, a pseudo-element's) is
routed to `Hosts.Dom.domOp`: the two ranges are disjoint. -/
theorem domOpRange_computed (k : Nat) : domOpRange (200 + k) = false := by
  simp only [domOpRange, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega

/-- Kind: correctness theorem. Says: the referrer source op is routed to `Hosts.Dom.domOp` and
is not a `getComputedStyle` op. -/
theorem referrerSourceOp_route : domOpRange referrerSourceOp = true ∧ ∀ k, referrerSourceOp ≠ 200 + k := by
  refine ⟨by decide, fun k => ?_⟩
  simp only [referrerSourceOp]; omega

/-- The `node_query` op of pointer capture (`captureOp`). It was 220, the number of the
twentieth computed property (`border-right-width`): `getComputedStyle(el).borderRightWidth`
answered `NotFoundError` on every page. -/
def pointerCaptureOp : Nat := 42

/-- The `node_query` op by which the prelude answers a drag event (`PointerState.dragEcho`):
`effectAllowed`, `dropEffect` and whether the drag data store has a "text/plain" item. -/
def dragEchoOp : Nat := 43

/-- The `node_query` op of the prelude's `DataTransfer` objects: every operation is
`HTML.DataTransfer.serve` (JSON text in, JSON text out; the host keeps nothing). -/
def dataTransferOp : Nat := 44


/-- The `node_query` ops of `getComputedStyle` and of the resolved grid values: 200 and up
(200 + k, the k-th computed property; 100200 + k, the computed value; 200 + 1000000 × (i + 1)
+ k, a pseudo-element's). No other op may take a number here. -/
def computedRange (op : Nat) : Bool := op ≥ 200

/-- Kind: correctness theorem. Says: the pointer capture op is not a `getComputedStyle` op (no
200 + k), and is none of the ops that `Hosts.Dom.serve`, `animOp` (60 to 69) or
`Hosts.Dom.domOp` answer, so `serveExtra` routes it to `captureOp` alone. -/
theorem pointerCaptureOp_route :
    computedRange pointerCaptureOp = false ∧ (∀ k, pointerCaptureOp ≠ 200 + k) ∧
    domQueryOps pointerCaptureOp = false ∧ domOpRange pointerCaptureOp = false ∧
    ¬ (pointerCaptureOp ≥ 60 ∧ pointerCaptureOp < 70) := by
  refine ⟨by decide, fun k => ?_, by decide, by decide, by decide⟩
  simp only [pointerCaptureOp]; omega

/-- Kind: correctness theorem. Says: the drag answer op is routed to no other server. -/
theorem dragEchoOp_route :
    computedRange dragEchoOp = false ∧ domQueryOps dragEchoOp = false ∧ domOpRange dragEchoOp = false ∧
    dragEchoOp ≠ pointerCaptureOp ∧ ¬ (dragEchoOp ≥ 60 ∧ dragEchoOp < 70) := by
  decide

/-- Kind: correctness theorem. Says: the `DataTransfer` op is routed to no other server. -/
theorem dataTransferOp_route :
    computedRange dataTransferOp = false ∧ domQueryOps dataTransferOp = false ∧ domOpRange dataTransferOp = false ∧
    dataTransferOp ≠ pointerCaptureOp ∧ dataTransferOp ≠ dragEchoOp ∧ ¬ (dataTransferOp ≥ 60 ∧ dataTransferOp < 70) := by
  decide

/-- Kind: correctness theorem. Says: every op that `Hosts.Dom.serve` or `Hosts.Dom.domOp`
answers, and the referrer source and pointer capture ops, are below the computed range: an
op of `getComputedStyle` reaches the layout reads and nothing else. -/
theorem computedRange_others (op : Nat)
    (h : domQueryOps op = true ∨ domOpRange op = true ∨ op = referrerSourceOp ∨ op = pointerCaptureOp) :
    computedRange op = false := by
  simp only [domQueryOps, domOpRange, referrerSourceOp, pointerCaptureOp, computedRange,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq] at *
  omega

/-- The most messages a session may have waiting for the host. -/
def maxOutbox : Nat := 4096

/-- `node_query` op 34: `postMessage` to the window of a frame with a session of its own
(`node` its `iframe` element) or, in a frame's session, to its parent (`node` the window);
`q` is "targetOrigin U+0000 data" (the data serialized). The origin check is
`HTML.Frames.postMessageDelivers`: "1" queued in the outbox, "0" not delivered, -12 a
target origin that is not a URL, -2 no such frame. -/
def postToFrame (h : Host) (node : Nat) (q : String) : Host × Except Int String :=
  match q.splitOn "\x00" with
  | targetOrigin :: rest =>
    let data := "\x00".intercalate rest
    let d := h.dom
    let src := Hosts.Dom.pageOrigin d
    let target : Option (Nat × Bool × L4Factoidal.HTML.Frames.Origin) :=
      if node == windowId then d.parentOrigin.map fun o => (0, true, o)
      else if node < d.dom.size && Hosts.Dom.frameOwner (d.dom.get node) then
        some (node, false, (Hosts.Dom.elementFrame d node).origin)
      else none
    match target with
    | none => (h, .error (-2))
    | some (el, up, o) =>
      match L4Factoidal.HTML.Frames.postMessageDelivers src o targetOrigin with
      | none => (h, .error (-12))
      | some false => (h, .ok "0")
      | some true =>
        if h.outbox.size ≥ maxOutbox then (h, .error (-5)) else
        ({ h with outbox := h.outbox.push { frame := el, toParent := up, data, origin := src.serialize } }, .ok "1")
  | [] => (h, .error (-2))

/-- The inline style `new` differs from `old` only in its `transform` and `opacity`
declarations: the other declarations, in order, with their values and priorities, are the same
(`CSS.declarations`). Neither property changes the layout of a box: a transform moves the
element's own boxes and those of its subtree (CSS Transforms 1 §1, "transforms do not affect
the CSS box model"), and `opacity` moves nothing (CSS Color 4 §15.1). -/
def paintOnlyStyle (old new : String) : Bool :=
  let rest := fun (s : String) => match L4Factoidal.Rendering.CSS.declarations s with
    | .ok ds => some ((ds.filter fun (d : L4Factoidal.Rendering.CSS.Declaration) =>
          d.property != "transform" && d.property != "opacity").map
        fun (d : L4Factoidal.Rendering.CSS.Declaration) => (d.property, d.value, d.important))
    | .error _ => none
  match rest old, rest new with
  | some a, some b => a == b
  | _, _ => false

#guard paintOnlyStyle "" "transform: translate(1px,2px)"
#guard paintOnlyStyle "left: 3px; transform: none" "left: 3px; transform: rotate(4deg); opacity: 0.5"
#guard !paintOnlyStyle "left: 3px" "left: 4px; transform: none"
#guard !paintOnlyStyle "transform: none" "transform: none; width: 2px"

/-- The layout reads that a paint-only write leaves as they were for a node that is neither in
nor above a written subtree: 17 (the border and client boxes, `getBoundingClientRect`), 18 (an
SVG element's bounding box), 21 (the used content size) and 38 (the scroll size). The hit test
(35) and the style reads are not among them. -/
def paintKeptOps : List Nat := [17, 18, 21, 38]

/-- The inclusive ancestors of node `n` by parents, and whether the climb stopped where the
parents do not tell the tree: at a shadow root (its host is not its parent), at a node outside
the arena, or at the end of its steps (the arena's size). -/
def inclusiveAncestors (dom : Arena) (n : Nat) : List Nat × Bool := Id.run do
  let mut out : List Nat := []
  let mut cur := some n
  for _ in [0:dom.size + 1] do
    match cur with
    | none => return (out, false)
    | some c =>
      if c >= dom.size || dom.isShadowRoot c then return (out, true)
      out := c :: out
      cur := (dom.get c).parent
  return (out, true)

/-- Whether a paint-only write of one of `ws` may change a layout read of node `n`: `n` is one
of them or under one (its boxes move with the transform), or one of them is under `n` (an SVG
element's box holds its descendants', an element's scroll size the boxes inside it). A climb
that stops where the parents do not tell the tree (`inclusiveAncestors`) says it may. -/
def paintRelated (dom : Arena) (ws : List Nat) (n : Nat) : Bool :=
  let (an, sn) := inclusiveAncestors dom n
  sn || ws.any (an.contains ·) || ws.any fun w =>
    let (aw, sw) := inclusiveAncestors dom w
    sw || aw.contains n

/-- The reads after a write (`after`, which `Reads.wrote` made from `before`) with the write's
paint-only element (`paint`: an element whose `style` the write set with only `transform` and
`opacity` changed, `paintOnlyStyle`): the element joins the paint-only writes over the kept
layout when those were exact before the write, or when the kept layout was of the version before
it. With `none`, or past 32 elements, the reads are those of `Reads.wrote`, whose
`paintVersion` is behind. -/
def Reads.notePaint (before after : Reads) (paint : Option Nat) : Reads :=
  match paint, before.kept with
  | some n, some (v, _) =>
    let ws : Option (List Nat) :=
      match before.paintWrites with
      | some (b, ws) => if b == v && before.paintVersion == before.version then some ws
                        else if v == before.version then some [] else none
      | none => if v == before.version then some [] else none
    match ws with
    | some ws =>
      if ws.length ≥ 32 then after
      else { after with paintWrites := some (v, if ws.contains n then ws else n :: ws), paintVersion := after.version }
    | none => after
  | _, _ => after

/-- Kind: safety of the paint-only reads. Says: a write that is not paint-only leaves the reads
of `Reads.wrote` as they are. -/
theorem Reads.notePaint_none (before after : Reads) : Reads.notePaint before after none = after := by
  simp [Reads.notePaint]

/-- Kind: bookkeeping. Says: noting a paint-only write changes no version of the document. -/
theorem Reads.notePaint_version (before after : Reads) (paint : Option Nat) :
    (Reads.notePaint before after paint).version = after.version := by
  unfold Reads.notePaint
  split
  · dsimp only
    split
    · split <;> rfl
    · rfl
  · rfl

/-- The kept layout's answers for a read of op `op` on node `node` after paint-only writes
(`Reads.paintWrites`): when those writes are exact (`paintVersion` is `version`), are over the
kept layout, the layout is of the timeline's time now (or no animation runs), `op` is one of
`paintKeptOps` and `node` is neither in nor above a written subtree (`paintRelated`). None
otherwise: the read makes a layout (`Host.measured`). A page that moves its elements' inline
transforms, each after reading its box (the eyes of the Foafnaut ident page, `gaze()`), made a
layout for each element: 8 for each pointer move on the iPhone, 1.6 to 2.0 s, on 2026-12-03. -/
def Host.paintKept (h : Host) (node op : Nat) : Option Answers :=
  if h.reads.paintVersion != h.reads.version || !paintKeptOps.contains op then none else
  match h.reads.kept, h.reads.paintWrites with
  | some (v, f), some (b, ws) =>
    if b == v && (h.anim.idle || h.reads.keptNow == h.anim.now) && !paintRelated h.dom.dom ws node then some f else none
  | _, _ => none

/-- Kind: safety of the paint-only reads. Says: when a write since the paint-only writes was
not noted as one (`paintVersion` is not `version`, `Reads.wrote_paint`), no read takes the kept
layout. Does not say: that the kept answers equal a new layout's (that rests on
`paintOnlyStyle` and on CSS Transforms 1; the engine's layout is not proved to follow it, and
`tools/ios/fixtures/paint-write-reads.html` compares the answers with those of a new layout). -/
theorem Host.paintKept_inexact (h : Host) (node op : Nat) (hv : h.reads.paintVersion ≠ h.reads.version) :
    h.paintKept node op = none := by
  simp [Host.paintKept, hv]

/-- Kind: safety of the paint-only reads. Says: a read of a node in or above a written subtree
(`paintRelated`) never takes the kept layout. Does not say: that `paintRelated` finds every node
a transform moves (it follows parents; a shadow root, whose host is not its parent, makes it
say yes). -/
theorem Host.paintKept_related (h : Host) (node op b : Nat) (ws : List Nat)
    (hp : h.reads.paintWrites = some (b, ws)) (hr : paintRelated h.dom.dom ws node = true) :
    h.paintKept node op = none := by
  unfold Host.paintKept
  split
  · rfl
  · rw [hp]
    split
    · rename_i heq
      simp only [Option.some.injEq, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      simp [hr]
    · rfl

/-- Kind: safety of the paint-only reads. Says: a read of an op outside `paintKeptOps` (the hit
test, a style read) never takes the kept layout after a write. -/
theorem Host.paintKept_op (h : Host) (node op : Nat) (ho : paintKeptOps.contains op = false) :
    h.paintKept node op = none := by
  simp only [Host.paintKept, ho, Bool.not_false, Bool.or_true, ↓reduceIte]

/-- One read of op `op` counted (`Reads.queries`, `Reads.queryOps`). The ops from 200 up (one
for each property, `pageQuery`) are counted as 200: the table has at most 201 rows, whatever
a page asks. -/
def countOp (op : Nat) (a : Array (Nat × Nat)) : Array (Nat × Nat) :=
  let op := min op 200
  match a.findIdx? (·.1 == op) with
  | some i => a.modify i fun (o, n) => (o, n + 1)
  | none => a.push (op, 1)

def Host.noteQuery (h : Host) (op : Nat) : Host :=
  { h with reads := { h.reads with queries := h.reads.queries + 1, queryOps := countOp op h.reads.queryOps } }

/-- Kind: equivalence. Counting a read changes nothing a read answers: only the two counts. -/
theorem Host.noteQuery_same (h : Host) (op : Nat) :
    { (h.noteQuery op) with reads := { (h.noteQuery op).reads with queries := h.reads.queries, queryOps := h.reads.queryOps } } = h := by
  rfl

/-- `node_query` ops served here: 16 the init of the event being dispatched; 17 a node's
layout, "x y w h left top width height" (border box in the page, then the client box);
18 an SVG element's bounding box in its user space, "x y w h"; 19 the viewport, "w h";
22 the device pixel ratio (`devicePixelRatio`), which the measure answers from its layout
request with no layout, so it is not counted as one (dprfix);
33 the slots whose assigned nodes changed since the last op 33 (DOM §4.2.2.5 "signal a
slot change"), as decimal node numbers separated by spaces. -/
def pageQuery (h : Host) (node op : Nat) (q : String := "") : Host × Except Int String :=
  match op with
  | 16 => (h, if h.event.isEmpty then .error (-1) else .ok h.event)
  | 19 => (h, .ok s!"{h.reads.width} {h.reads.height}")
  | 22 => (h, match h.reads.measure with
      | some m => match (m h.dom.dom h.reads.width h.reads.height [] none).1 node 22 "" with
        | some r => .ok r
        | none => .error (-1)
      | none => .error (-2))
  | 34 => (h, .error (-2))
  | 33 =>
    let d := h.dom.dom
    let roots := ((List.range d.size).filter (d.isShadowRoot ·)).toArray
    let now := d.slotAssignments roots
    ({ h with slots := now }, .ok (" ".intercalate ((L4Factoidal.DOM.Dom.slotChanges h.slots now).toList.map toString)))
  | _ =>
    -- a geometry read after paint-only writes, of a node that they do not move: the kept
    -- layout (`Host.paintKept`)
    match h.paintKept node op with
    | some f => (h, match f node op q with | some r => .ok r | none => .error (-1))
    | none =>
      let (h, f) := h.measured
      match f with
      -- `q` reaches the measure (getComputedStyle in a frame's document brings its container's
      -- margins in it: `WebDocument.measure`)
      | some f => (h, match f node op q with | some r => .ok r | none => .error (-1))
      | none => (h, .error (-2))

/-- The rules of the page's style sheets for an editing command: the text of the sheets
comes from the layout reads (measure op 40, no layout); the index of the last text is kept. -/
def Host.editRules (h : Host) : Host × L4Factoidal.Rendering.CSS.RuleIndex :=
  let (h, f) := h.measured
  let sheet := match f with
    | some f => (f 0 40 "").getD ""
    | none => ""
  match h.editIndex with
  | some (text, ix) =>
    if text == sheet then (h, ix)
    else let ix := Hosts.Dom.editIndex sheet; ({ h with editIndex := some (sheet, ix) }, ix)
  | none => let ix := Hosts.Dom.editIndex sheet; ({ h with editIndex := some (sheet, ix) }, ix)

/-- The media environment of a layout (`MediaQuery.Env`): the media type, and the viewport
in CSS px, `width` by `rows` device pixels at the text scale `percent` (a text scale of 200%
on a 1600 px wide window is an 800 px wide viewport, as a page zoom of 200% is). Pages are
drawn in light colours: `prefers-color-scheme: dark` does not hold. The one maker of the
environment: the layout's sheets (`WebDocument.mediaEnv`) and `matchMedia` both take it. -/
def mediaEnvOf (medium : String) (width rows percent : Nat) : L4Factoidal.Rendering.MediaQuery.Env :=
  let css := fun (n : Nat) => n.toFloat * 100 / (max 1 percent).toFloat
  {medium, width := some (css width), height := some (css rows), dark := some false}

/-- `matchMedia` (CSSOM View §4.2, `node_query` op 41): whether the media query list `q`
holds in the media environment of the page's layout. The layout request says the
environment's inputs (measure op 41: the media type, the viewport in CSS pixels and the
zoom, with no layout), `mediaEnvOf` makes the environment as the layout does, and
`MediaQuery.holds` is the evaluator of the sheets. "1" or "0"; "" for a list that can not
be read. A session with no layout request answers -2. -/
def mediaAnswer (h : Host) (q : String) : Except Int String :=
  match h.reads.measure with
  | none => .error (-2)
  | some m =>
    match (m h.dom.dom h.reads.width h.reads.height [] none).1 0 41 "" with
    | none => .error (-1)
    | some text =>
      match text.splitOn " " with
      | [medium, w, r, p] =>
        match w.toNat?, r.toNat?, p.toNat? with
        | some w, some r, some p =>
          .ok (match L4Factoidal.Rendering.MediaQuery.holds (mediaEnvOf medium w r p) q with
            | some true => "1"
            | some false => "0"
            | none => "")
        | _, _, _ => .error (-1)
      | _ => .error (-1)

/-- A placeholder for the DOM state while an import holds it. -/
def emptyDomHost : DomHost := { dom := {} }

/-- `setPointerCapture`, `releasePointerCapture` and `hasPointerCapture` (node_query op 42,
`pointerCaptureOp`)
on element `node`: "" when done, "NotFoundError" for a pointer that is not active,
"InvalidStateError" for an element that is not connected; `hasPointerCapture` answers "1" or
"0". A pointer that is not in the active buttons state is not captured (§10.1). -/
def captureOp (h : Host) (node : Nat) (q : String) : Host × String :=
  let p := h.pointer
  match q.splitOn " " with
  | [verb, n] =>
    match n.toNat? with
    | none => (h, "NotFoundError")
    | some id =>
      let active := id == 1 || p.active.contains id
      if verb == "h" then (h, if p.capture.has id node then "1" else "0")
      else if !active then (h, "NotFoundError")
      else if verb == "s" then
        if !(L4Factoidal.DOM.Dom.connected h.dom.dom node) then (h, "InvalidStateError")
        else if (if id == 1 then p.pressed.isSome else true) then
          ({ h with pointer := { p with capture := p.capture.set id node } }, "")
        else (h, "")
      else if verb == "r" then ({ h with pointer := { p with capture := p.capture.release id node } }, "")
      else (h, "NotFoundError")
  | _ => (h, "NotFoundError")

/-- What Canvas 2D draws with, for this realm: the engine's fonts and images, and which
images are origin-clean, by the origin of the realm's page (a worker's is its owner's) as the
engine knows it, never as the page says (origin isolation, C2 of issue 518). -/
def canvasEnvOf (h : Host) : L4Factoidal.PageCanvas.Env :=
  let env := h.reads.canvasEnv
  -- an image the host holds, else one an image element of the page fetched (`Net.Xhr.keep`,
  -- `keptImageIn`): a script's `new Image()` draws once it has loaded (HTML §4.12.5.1.14); it is
  -- origin-clean when it is of the page's origin or its answer passed CORS (`keptImageCorsClean`)
  { env with imageClean := fun key => h.web.net.page.imageClean key || L4Factoidal.Net.Xhr.keptImageCorsClean h.web.net.xhrs key,
             image := fun key => (env.image key).orElse fun _ => (L4Factoidal.Net.Xhr.keptImageIn h.web.net.xhrs key).bind env.decode }

/-- Serve one `foafnaut_dom` import, or `env.emscripten_notify_memory_growth`. -/
def serveExtra (mem : Nat) (mo nm : String) (args : Array Value) (h : Host) (st : StoreOf M) :
    Host × StoreOf M × HostResult :=
  if mo != Hosts.Dom.moduleName then (h, st, .values #[]) else
  -- origin isolation (issue 518, check C1): a node argument of a document this realm may not
  -- reach (another origin's frame) is no node; one test of an empty array without frames
  if !Hosts.Dom.argsReachable h.dom nm (Hosts.Dom.arg args) then (h, st, Hosts.Dom.ret (-2)) else
  let a := Hosts.Dom.arg args
  match nm with
  | "gpu_command" =>
    -- Canvas 2D (L4Factoidal.PageCanvas; docs/designissues/2026-11-08-canvas-2d.md): a batch
    -- of drawing commands, or a query; WebGPU and WebGL ops are below 200.
    if a 0 < L4Factoidal.PageCanvas.Wire.batchOp then
      let (dom, st, r) := Hosts.Dom.serve mem nm args h.dom st
      ({ h with dom }, st, r)
    else if a 3 > L4Factoidal.PageGpu.maxBuffer + 65536 then (h, st, Hosts.Dom.ret (-5)) else
    match st.readMem mem (a 2) (a 3) with
    | .error _ => (h, st, Hosts.Dom.codeOrTrap (-8))
    | .ok b =>
      if a 0 == L4Factoidal.PageCanvas.Wire.wordsOp then
        -- Pixels as bytes (the `gpuBytes` native, an ArrayBuffer): the answer counts bytes.
        match L4Factoidal.PageCanvas.Wire.callWords h.dom.canvas (a 0) b with
        -- a canvas that is not origin-clean (issue 524): the prelude throws a SecurityError
        | .error "SecurityError" => (h, st, Hosts.Dom.ret (-32))
        | .error _ => (h, st, Hosts.Dom.ret (-1))
        | .ok bytes =>
          let (st, r) := Hosts.Dom.putOut mem st (a 4) (a 5) bytes
          (h, st, r)
      else
      -- The store is taken out of the host first, so it has one reference and each canvas
      -- bitmap is drawn in place (issue 1098: a shared store copied the bitmap at its first
      -- pixel write, 6.4 MB for a 1600 x 1000 canvas, at every batch).
      let env := canvasEnvOf h
      let store := h.dom.canvas
      let h := { h with dom := { h.dom with canvas := {} } }
      let (canvas, answer) := L4Factoidal.PageCanvas.Wire.call store env (a 0) b
      let (st, r) := Hosts.Dom.answerStr mem st (a 4) (a 5) (.ok answer)
      ({ h with dom := { h.dom with canvas } }, st, r)
  | "node_query" =>
    if domQueryOps (a 1) then
      let (dom, st, r) := Hosts.Dom.serve mem nm args h.dom st
      ({ h with dom }, st, r)
    else if a 1 ≥ 60 && a 1 < 70 then
      -- the Web Animations interfaces (`animOp`)
      match Hosts.Dom.readStr mem st (a 2) (a 3) Hosts.Dom.maxString with
      | .error e => (h, st, Hosts.Dom.codeOrTrap e)
      | .ok q =>
        let (h, answer) := animOp h (a 0) (a 1) q
        let (st, r) := Hosts.Dom.answerStr mem st (a 4) (a 5) answer
        (h, st, r)
    else if domOpRange (a 1) then
      -- ranges, selection, traversal, CharacterData, a document's referrer source (173; it
      -- was 210, the number of the tenth computed property: ops 200 and up are
      -- `getComputedStyle`'s, one a property)
      -- (`Hosts.Dom.domOp`)
      match Hosts.Dom.readStr mem st (a 2) (a 3) Hosts.Dom.maxString with
      | .error e => (h, st, Hosts.Dom.codeOrTrap e)
      | .ok q =>
        if Hosts.Dom.editOps.contains (a 1) then
          -- editing (`Hosts.Dom.editOp`): the algorithms read styles, so they get the rules of
          -- the page's style sheets (`Host.editRules`, no layout); 175 changes the tree
          let (h, ix) := if a 1 ≥ 177 then (h, Hosts.Dom.editIndex "") else h.editRules
          let ds := h.dom
          let h := { h with dom := emptyDomHost }
          let (dom, answer) := Hosts.Dom.editOp ds ix (a 0) (a 1) q
          let reads := if a 1 == 175 then h.reads.wrote else h.reads
          let (st, r) := Hosts.Dom.answerStr mem st (a 4) (a 5) answer
          ({ h with dom, reads }, st, r)
        else
        -- ops 170 (a form's `_blank`) and 163 (`window.open`) read the window's transient
        -- activation (`HTML.UserActivation`, which page script cannot set) and may consume it
        -- (`HTML.WindowOpen`; HTML §7.3.1.7 step 8)
        let now := h.time.sync h.loop.clock
        -- the window is the one of the asking document (`a 0`, 0 for the page)
        let key := Hosts.Dom.traversableOf h.dom (Hosts.Dom.nodeDoc h.dom.dom (a 0))
        let ds := if a 1 == 170 || a 1 == 163 || a 1 == 158 then
          { h.dom with transientActive := L4Factoidal.HTML.UserActivation.isActive (h.activationOf key) now, consumeActivation := false }
          else h.dom
        let h := { h with dom := emptyDomHost }
        let (dom, answer) := Hosts.Dom.domOp ds (a 0) (a 1) q
        let h := if dom.consumeActivation then
          h.setActivation key (L4Factoidal.HTML.UserActivation.consume (h.activationOf key)) else h
        let dom := { dom with consumeActivation := false, transientActive := false }
        -- 169 writes an input's value or `value` attribute, except when it reads ("v")
        let writes := Hosts.Dom.treeOps.contains (a 1) || (a 1 == Hosts.Dom.valueOp && !q.startsWith "v")
        let reads := if writes then nodeQueryWrote h.reads ds.dom (a 0) (a 1) q else h.reads
        let (st, r) := Hosts.Dom.answerStr mem st (a 4) (a 5) answer
        ({ h with dom, reads }, st, r)
    else
      if a 1 == pointerCaptureOp then
        -- pointer capture (Pointer Events 3 §10.1): `q` is "s ID", "r ID" or "h ID"
        (match Hosts.Dom.readStr mem st (a 2) (a 3) Hosts.Dom.maxString with
        | .error e => (h, st, Hosts.Dom.codeOrTrap e)
        | .ok q =>
          let (h, answer) := captureOp h (a 0) q
          let (st, r) := Hosts.Dom.answerStr mem st (a 4) (a 5) (.ok answer)
          (h, st, r))
      else if a 1 == dataTransferOp then
        (match Hosts.Dom.readStr mem st (a 2) (a 3) Hosts.Dom.maxString with
        | .error e => (h, st, Hosts.Dom.codeOrTrap e)
        | .ok q =>
          let (st, r) := Hosts.Dom.answerStr mem st (a 4) (a 5) (.ok (L4Factoidal.HTML.DataTransfer.serve q))
          (h, st, r))
      else if a 1 == dragEchoOp then
        -- the prelude's answer after a drag event (`PageEvents.Engine.dragEvent`)
        (match Hosts.Dom.readStr mem st (a 2) (a 3) Hosts.Dom.maxString with
        | .error e => (h, st, Hosts.Dom.codeOrTrap e)
        | .ok q =>
          let h := { h with pointer := { h.pointer with dragEcho := q } }
          let (st, r) := Hosts.Dom.answerStr mem st (a 4) (a 5) (.ok "")
          (h, st, r))
      else if a 1 == 34 then
        (match Hosts.Dom.readStr mem st (a 2) (a 3) Hosts.Dom.maxString with
        | .error e => (h, st, Hosts.Dom.codeOrTrap e)
        | .ok q =>
          let (h, answer) := postToFrame h (a 0) q
          let (st, r) := Hosts.Dom.answerStr mem st (a 4) (a 5) answer
          (h, st, r))
      else if a 1 == 41 then
        -- matchMedia: the query text against the layout's media environment (`mediaAnswer`)
        (match Hosts.Dom.readStr mem st (a 2) (a 3) Hosts.Dom.maxString with
        | .error e => (h, st, Hosts.Dom.codeOrTrap e)
        | .ok q =>
          let (st, r) := Hosts.Dom.answerStr mem st (a 4) (a 5) (mediaAnswer h q)
          (h, st, r))
      else
        match Hosts.Dom.readStr mem st (a 2) (a 3) Hosts.Dom.maxString with
        | .error e => (h, st, Hosts.Dom.codeOrTrap e)
        | .ok q =>
          let (h, answer) := pageQuery (h.noteQuery (a 1)) (a 0) (a 1) q
          let (st, r) := Hosts.Dom.answerStr mem st (a 4) (a 5) answer
          (h, st, r)
  | "listen" =>
    match Hosts.Dom.readStr mem st (a 1) (a 2) Hosts.Dom.maxAttrName with
    | .error e => (h, st, Hosts.Dom.codeOrTrap e)
    | .ok type =>
      if h.listeners.size ≥ maxListeners then (h, st, Hosts.Dom.ret (-5))
      else
        let h := { h with listeners := h.listeners.push { target := a 0, type, capture := a 4 != 0, callback := a 3 } }
        -- a listener for an animation or transition event: the page's styles are from now
        -- brought up to date in its frames (`Host.afterWrite`); any other listener changes
        -- nothing of that
        ((if animationEventTypes.contains type then h.afterWrite true true else h), st, Hosts.Dom.ret 0)
  | "unlisten" => ({ h with listeners := h.listeners.filter (·.callback != a 0) }, st, Hosts.Dom.ret 0)
  | "dispatch_plan" =>
    match Hosts.Dom.readStr mem st (a 1) (a 2) Hosts.Dom.maxAttrName with
    | .error e => (h, st, Hosts.Dom.codeOrTrap e)
    | .ok type =>
      let (st, r) := Hosts.Dom.answerList mem st (a 4) (a 5) (.ok ((planList h (a 0) type (a 3)).map fun x => (x % 4294967296).toNat))
      (h, st, r)
  | "set_timer" =>
    let (loop, id) := { h.loop with clock := h.time.sync h.loop.clock }.setTimer (a 0) (a 1) (a 2 != 0)
    ({ h with loop }, st, Hosts.Dom.ret id)
  | "clear_timer" => ({ h with loop := h.loop.clearTimer (a 0) }, st, Hosts.Dom.ret 0)
  | "request_frame" =>
    let (loop, id) := { h.loop with clock := h.time.sync h.loop.clock }.requestFrame (a 0)
    ({ h with loop }, st, Hosts.Dom.ret id)
  | "cancel_frame" => ({ h with loop := h.loop.cancelFrame (a 0) }, st, Hosts.Dom.ret 0)
  | "web_api" =>
    if a 0 == 140 then
      -- WebNN (`WebNN.GpuRun`): the page's GPU state is lent for the call, so a graph on the GPU
      -- path makes its objects in the page's own table, under the page's quotas; the host
      -- commands it makes join the page's (`Hosts.Dom.maxGpuOut` bounds them as a page's own).
      let nn := { h.web.nn with page := h.dom.gpu, out := #[], room := Hosts.Dom.maxGpuOut - h.dom.gpuOut.size }
      let dom := { h.dom with gpu := {} }
      let (web, st, r) := Hosts.WebApi.serve mem args { h.web with nn } st dom.dom
      let nn := web.nn
      ({ h with web := { web with nn := { nn with page := {}, out := #[] } },
                dom := { dom with gpu := nn.page, gpuOut := dom.gpuOut ++ nn.out } }, st, r)
    else
    -- The clock is for user activation (op 207, `HTML.UserActivation`): the time of the
    -- script's run, as timers read it.
    if a 0 == 207 then
      -- User activation is the state of the window whose script asks (flags: its document,
      -- 0 for the page; `Hosts.Dom.traversableOf`), lent to the call as the page's.
      let key := Hosts.Dom.traversableOf h.dom (Hosts.Dom.nodeDoc h.dom.dom (a 1))
      let (web, st, r) := Hosts.WebApi.serve mem args { h.web with activation := h.activationOf key } st h.dom.dom (h.time.sync h.loop.clock)
      ({ h with web := { web with activation := h.web.activation } }.setActivation key web.activation, st, r)
    else
    let (web, st, r) := Hosts.WebApi.serve mem args h.web st h.dom.dom (h.time.sync h.loop.clock)
    ({ h with web }, st, r)
  | "wasm_call" =>
    -- The page's WebAssembly: its store is taken out of the host while it runs, so the
    -- runs change it in place.
    let w := h.wasm
    let h := { h with wasm := {} }
    let (w, st, r) := Hosts.PageWasm.serve mem args w st
    ({ h with wasm := w }, st, r)
  | _ =>
    -- a write of an element's `style` attribute is noted as that (`Reads.styleWrites`), and
    -- a write of its `class` as one under its parent; a write that changes nothing in a
    -- document's tree (`detachedWrite`) changes no style
    let d := h.dom.dom
    let styleOf : Option (Nat × Bool) :=
      if nm == "set_attribute" || nm == "remove_attribute" then
        match Hosts.Dom.readStr mem st (a 1) (a 2) 64 with
        | .ok name =>
          if name == "style" then some (a 0, false)
          -- any other attribute (`class`, `aria-*`, `data-*`, `hidden`, ...) is seen by
          -- attribute selectors of the element, of its descendants and of its later siblings:
          -- as for `class`, the subtree of its parent; but an attribute of a `style` or
          -- `link` element (`media`, `href`, `disabled`) may change the rules. Before
          -- 2026-11-24 only `class` was noted, and Wikipedia's `aria-haspopup` writes styled
          -- the whole document (issue 871).
          -- Only the written element itself: an attribute of an element that holds a `style`
          -- or `link` element changes no rules. Until 2026-11-24 its whole subtree was
          -- checked, and a class write on a large container styled the whole document.
          else if a 0 >= d.size || (let x := d.get (a 0); x.lname == "style" || x.lname == "link") then none
          else (d.get (a 0)).parent.map fun p => (p, true)
        | .error _ => none
      -- a child added, removed or replaced, or the text of an element set: the selectors that
      -- can see it (`:empty`, `:nth-child`, sibling combinators, the element's own later
      -- siblings) are of its parent `a 0` and of that parent's siblings, so the subtree under
      -- the parent's parent is styled again, as for a `class` write (with `:has()` in the
      -- rules, or a large subtree, the whole document is; `Host.measureNow`). Before
      -- 2026-11-24 such a write made the next read style the whole document (issue 871).
      -- A `style` or `link` element added, removed or replaced, or the text of a `style`
      -- element set, changes the rules: the whole document (`touchesSheets`).
      -- Only the nodes added or removed (`a 1`; for a replace also `a 2`) and the parent itself
      -- can carry rules; the parent's other descendants and an insert's reference child cannot.
      -- Until 2026-11-24 the parent's whole subtree was checked, and an insert into a large
      -- container styled the whole document (zh.wikipedia: 66 times; issue 871).
      -- From 2026-11-24 a write that adds, removes or moves a `style` or `link` element is
      -- noted too, with the sheets before it (`Reads.sheetsBefore`): the next measure styles
      -- the whole document only when the sheets changed (zh.wikipedia moves subtrees with
      -- TemplateStyles `<style>` elements 66 times and adds no sheet).
      else match childWrite d nm a with
        | some (parent, _) => if sheetParent d parent then none else (d.get parent).parent.map fun p => (p, true)
        | none => none
    let neutral := styleNeutralImports.contains nm || detachedWrite h.dom.dom nm a || treeOpNeutral nm (a 2)
    -- with `:has()` in the kept rules: whether this write changes nothing their arguments
    -- read (`Carry.hasReads`); a child or text write always may
    let hasOk : Bool :=
      match (h.reads.styleKept.bind (·.base)).bind (·.hasReads) with
      | none => false
      | some hr =>
        if nm == "set_attribute" || nm == "remove_attribute" then
          match Hosts.Dom.readStr mem st (a 1) (a 2) 64 with
          | .ok name =>
            if name.toLower == "class" then
              let old := (((d.get (a 0)).attrs.find? fun x => x.ns.isNone && x.lname == "class").map (·.value)).getD ""
              let new? : Option String := if nm == "remove_attribute" then some ""
                else match Hosts.Dom.readStr mem st (a 3) (a 4) 4096 with
                  | .ok v => some v
                  | .error _ => none
              match new? with
              | some new => hr.unaffected name old new
              | none => false
            else hr.unaffected name "" ""
          | .error _ => false
        else match childWrite d nm a with
          | some (_, nodes) => nodes.all fun n => hr.childWriteOk ((d.get n).attrs.map fun x => (x.lname, x.value))
          | none => false
    let reads := if readOnlyImports.contains nm then h.reads
      else h.reads.wrote (styleOf.map (·.1)) neutral (styleOf.any (·.2))
    -- a `style` write that changes only `transform` and `opacity` (`paintOnlyStyle`): a later
    -- geometry read of a node outside the element's subtree, and not above it, takes the kept
    -- layout (`Reads.notePaint`, `Host.paintKept`)
    let paint : Option Nat :=
      if nm != "set_attribute" || a 0 >= d.size then none else
      match styleOf with
      | some (n, false) =>
        match Hosts.Dom.readStr mem st (a 3) (a 4) 4096 with
        | .ok new =>
          let old := (((d.get n).attrs.find? fun x => x.ns.isNone && x.lname == "style").map (·.value)).getD ""
          if paintOnlyStyle old new then some n else none
        | .error _ => none
      | _ => none
    let reads := if readOnlyImports.contains nm then reads else Reads.notePaint h.reads reads paint
    let reads := if readOnlyImports.contains nm || neutral then reads
      else { reads with hasSafe := reads.hasSafe && hasOk }
    let reads := if readOnlyImports.contains nm || neutral || reads.sheetsBefore.isSome then reads
      else match childWrite d nm a with
        | some (_, nodes) => if nodes.any fun n => carriesRules (d.get n) then { reads with sheetsBefore := some (sheetSignature d) } else reads
        | none => reads
    -- the write that forgot the noted elements, for `Reads.wholeWhy`
    let reads := if readOnlyImports.contains nm || neutral || styleOf.isSome then reads
      else { reads with forgetBy :=
        if nm == "set_attribute" || nm == "remove_attribute" then
          match Hosts.Dom.readStr mem st (a 1) (a 2) 32 with
          | .ok name => nm ++ "=" ++ name
          | .error _ => nm
        else if nm == "append_child" || nm == "remove_child" || nm == "insert_before" then
          nm ++ ":" ++ childWriteWhy d (a 0) [a 1]
        else if nm == "replace_child" then nm ++ ":" ++ childWriteWhy d (a 0) [a 1, a 2]
        else if nm == "tree_op" then nm ++ ":" ++ toString (a 2)
        else nm }
    -- a listener through the first build's import (page scripts use `listen`, above)
    let listens := nm == "add_event_listener" &&
      (match Hosts.Dom.readStr mem st (a 1) (a 2) 24 with
        | .ok name => animationEventTypes.contains name
        | .error _ => false)
    -- the DOM state leaves the host for the call, so that a change of the arena is in place
    -- (`Hosts.Dom.change`)
    let ds := h.dom
    let h := { h with dom := emptyDomHost }
    let (dom, st, r) := Hosts.Dom.serve mem nm args ds st
    let h := { h with dom, reads }
    ((if readOnlyImports.contains nm then h else h.afterWrite listens neutral), st, r)

/-- Kind: security theorem (origin isolation, issue 518, check C1; lemma L14, first cut).
Says: a `foafnaut_dom` import, from any script engine and with any arguments, that names a
node of a document this realm may not reach (`Hosts.Dom.argsReachable`: the node arguments
`Hosts.Dom.nodeArgs` lists) changes neither the host state nor the guest's memory and answers
-2. Does not say: that `nodeArgs` lists every argument that names a node (by reading of the
imports; `node_query` ops 100 to 199 check theirs in `DomOps.nodeArg`), nor anything of
`web_api` operations or of the node numbers an import answers. -/
theorem serveExtra_confined (mem : Nat) (nm : String) (args : Array Value) (h : Host) (st : StoreOf M)
    (hr : Hosts.Dom.argsReachable h.dom nm (Hosts.Dom.arg args) = false) :
    serveExtra mem Hosts.Dom.moduleName nm args h st = (h, st, Hosts.Dom.ret (-2)) := by
  unfold serveExtra
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hr, Bool.not_false]

/-- Host id `id` (an import index) with its binding. -/
def serve (mem : Nat) (bs : Array Wasi.Binding) (id : Nat) (args : Array Value) (h : Host) (st : StoreOf M) :
    Host × StoreOf M × HostResult :=
  match bs[id]? with
  | some (.wasi f) => let ((st, r), h) := (Wasi.call caps mem f args st).run h; (h, st, r)
  | some (.extra mo nm) => serveExtra mem mo nm args h st
  | none => (h, st, .trap s!"no host function {id}")

end

/-! ## The machine that runs the guest

The session code below is written once, as a `Prog`: pure Lean that stops with an `Ask`
where it needs the guest, and goes on with the `Reply`. Two machines answer the asks:

- the interpreter (`Prog.runLocal`): `Session.run` on the session's own store, the path
  of every embedding so far;
- the host's WebAssembly engine, running the guest that `WasmVM.Aot` translated
  (`labs/demos/foafnaut/WebScripts.lean` on the Hub): the engine hands each ask to the
  host and continues the program with the host's reply
  (docs/designissues/2026-11-08-wasmvm-aot.md, section 5).

So the order of scripts, tasks, microtask checkpoints and frames, and every DOM command,
is decided by the same Lean code on both. -/

/-- Run function `fa` with the interpreter: host calls are served until the run ends, and the fuel is shared
by the whole run. The answer has the instructions run. The script clock counts them
(`ScriptClock`), and the loop's clock moves up to script time at the end. -/
def Session.run (s : Session) (fa : Nat) (args : Array Value) : Session × Outcome := Id.run do
  let ⟨st, inst, mem, bs, h, fx, lim, steps, jobs, tasks, errors, lastFrame⟩ := s
  let budget : Budget := { fuel := lim.fuel }
  let (st0, o0, n0) := invokeSteps st fa args budget
  let mut st := st0
  let mut o := o0
  let mut n := n0
  let mut h := { h with time := h.time.atRun h.loop.clock steps }
  -- The page's WebAssembly runs in this run's host calls: its instructions are script time
  -- too, from the call that ran them on.
  let wasm0 := h.wasm.steps
  for _ in [0:lim.hostCalls] do
    match o with
    | .hostCall id vs k =>
      let (h', st', r) := serve mem bs id vs { h with time := h.time.atRun h.loop.clock (steps + n + (h.wasm.steps - wasm0)) } st
      h := h'
      let (st'', o', n') := resumeSteps st' k r { budget with fuel := lim.fuel - n }
      st := st''; o := o'; n := n + n'
    | _ => break
  n := n + (h.wasm.steps - wasm0)
  -- Script time passed: the loop's clock moves up to it.
  let time := h.time.atRun h.loop.clock (steps + n)
  h := { h with time, loop := { h.loop with clock := time.sync h.loop.clock } }
  return (⟨st, inst, mem, bs, h, fx, lim, steps + n, jobs, tasks, errors, lastFrame⟩, o)

/-- What the session code asks of the machine. -/
inductive Ask where
  /-- Run export `fa` (a number of `Session.fx`) with these arguments; the machine serves
  the host calls on the session's host state and adds the instructions to `steps`. -/
  | invoke (fa : Nat) (args : Array Value)
  /-- `len` bytes of the guest's memory at `ptr`. -/
  | read (ptr len : Nat)
  /-- Write the bytes into the guest's memory at `ptr`. -/
  | write (ptr : Nat) (bytes : ByteArray)

inductive Reply where
  | ran (o : Outcome)
  | bytes (r : Except String ByteArray)
  | wrote (r : Except String Unit)
  deriving Inhabited

/-- A session program. `ask q s k`: the machine answers `q` on session `s` and the
program goes on with `k` of the session and the reply. -/
inductive Prog (α : Type) where
  | done (a : α)
  | ask (q : Ask) (s : Session) (k : Session → Reply → Prog α)

def Prog.bind : Prog α → (α → Prog β) → Prog β
  | .done a, f => f a
  | .ask q s k, f => .ask q s fun s r => (k s r).bind f

instance : Monad Prog where
  pure := .done
  bind := Prog.bind

/-- The interpreter's answer to one ask. The store is taken apart before a write, so the
memory is written in place. -/
def Session.serveAsk (s : Session) : Ask → Session × Reply
  | .invoke fa args => let (s, o) := s.run fa args; (s, .ran o)
  | .read p n => (s, .bytes (s.store.readMem s.mem p n))
  | .write p b =>
    let ⟨st, inst, mem, bs, h, fx, lim, steps, jobs, tasks, errors, lastFrame⟩ := s
    match st.writeMem mem p b with
    | .ok st => (⟨st, inst, mem, bs, h, fx, lim, steps, jobs, tasks, errors, lastFrame⟩, .wrote (.ok ()))
    | .error e => (⟨st, inst, mem, bs, h, fx, lim, steps, jobs, tasks, errors, lastFrame⟩, .wrote (.error e))

/-- Run a program with the interpreter. -/
def Prog.runLocal : Prog α → α
  | .done a => a
  | .ask q s k => let (s, r) := s.serveAsk q; runLocal (k s r)

/-- `runLocal` is a monad morphism to `Id`: on the interpreter a program is its steps, in
order, each ask answered by `serveAsk` as it comes. So the interpreter path computes what
the same code computed before it was a program. -/
@[simp] theorem Prog.runLocal_pure (a : α) : (pure a : Prog α).runLocal = a := rfl

theorem Prog.runLocal_bind (p : Prog α) (f : α → Prog β) : (p >>= f).runLocal = (f p.runLocal).runLocal := by
  induction p with
  | done a => rfl
  | ask q s k ih =>
    show (Prog.bind (.ask q s k) f).runLocal = _
    simp only [Prog.bind, Prog.runLocal]
    exact ih _ _

/-- Run export `fa` on the machine. -/
def Session.runP (s : Session) (fa : Nat) (args : Array Value) : Prog (Session × Outcome) :=
  .ask (.invoke fa args) s fun s r => .done (s, match r with
    | .ran o => o
    | _ => .trap (.host "the machine answered a run with no outcome"))

/-- On the interpreter, a run on the machine is `Session.run`. -/
theorem runP_local (s : Session) (fa : Nat) (args : Array Value) :
    (s.runP fa args).runLocal = s.run fa args := by
  simp only [Session.runP, Prog.runLocal, Session.serveAsk]

def i32v (x : Int) : Value := .i32 (Int.toNat (x % 4294967296)).toUInt32

def Session.fail (s : Session) (what : String) : Session :=
  { s with errors := if s.errors.size < 256 then s.errors.push what else s.errors }

/-- An export that answers one i32. -/
def Session.i32P (s : Session) (fa : Nat) (args : Array Value) : Prog (Session × Option Nat) := do
  let (s, o) ← s.runP fa args
  return match o with
    | .values #[.i32 r] => (s, some r.toNat)
    | .values _ => (s, some 0)
    | o => (s.fail s!"WasmVM: {o.describe}", none)

/-- Copy `b` into the module (`qjs_alloc`, with a NUL after it). -/
def Session.putP (s : Session) (b : ByteArray) : Prog (Session × Option Nat) := do
  match ← s.i32P s.fx.alloc #[.i32 (b.size + 1).toUInt32] with
  | (s, some p) =>
    if p == 0 then return (s.fail "qjs_alloc gave 0", none)
    .ask (.write p (b.push 0)) s fun s r => .done (match r with
      | .wrote (.ok ()) => (s, some p)
      | .wrote (.error e) => (s.fail e, none)
      | _ => (s.fail "the machine answered a write with no result", none))
  | (s, none) => return (s, none)

def Session.freeP (s : Session) (p : Nat) : Prog Session := do
  return (← s.runP s.fx.free #[.i32 p.toUInt32]).1

def u32At (b : ByteArray) (i : Nat) : Nat :=
  b[i]!.toNat + b[i+1]!.toNat * 256 + b[i+2]!.toNat * 65536 + b[i+3]!.toNat * 16777216

def Session.readP (s : Session) (p n : Nat) : Prog (Session × Except String ByteArray) :=
  .ask (.read p n) s fun s r => .done (s, match r with
    | .bytes b => b
    | _ => .error "the machine answered a read with no bytes")

/-- A result block (status, text), freed after reading. -/
def Session.resultP (s : Session) (p : Nat) : Prog (Session × Nat × String) := do
  if p == 0 then return (s.fail "no result block", 2, "")
  match ← s.readP p 8 with
  | (s, .error e) => return (s.fail e, 2, "")
  | (s, .ok hdr) =>
    let status := u32At hdr 0
    let len := u32At hdr 4
    let (s, b) ← s.readP (p + 8) len
    let text := match b with
      | .ok b => (String.fromUTF8? b).getD "<not UTF-8>"
      | .error _ => ""
    return (← s.freeP p, status, text)

/-- An export that answers a result block. -/
def Session.blockP (s : Session) (fa : Nat) (args : Array Value) : Prog (Session × Nat × String) := do
  match ← s.i32P fa args with
  | (s, some p) => s.resultP p
  | (s, none) => return (s, 2, "")

/-- Run a classic script. -/
def Session.evalP (s : Session) (src : String) : Prog (Session × Nat × String) := do
  let b := src.toUTF8
  match ← s.putP b with
  | (s, some p) =>
    let (s, r) ← s.blockP s.fx.eval #[.i32 p.toUInt32, .i32 b.size.toUInt32]
    return (← s.freeP p, r)
  | (s, none) => return (s, 2, "")

/-- `qjs_page`: 0 the document URL; 1 the current script node (`-1` none). -/
def Session.setUrlP (s : Session) (url : String) : Prog Session := do
  let b := url.toUTF8
  match ← s.putP b with
  | (s, some p) => (← s.runP s.fx.page #[.i32 0, .i32 p.toUInt32, .i32 b.size.toUInt32]).1.freeP p
  | (s, none) => return s

def Session.setScriptP (s : Session) (node : Int) : Prog Session := do
  return (← s.runP s.fx.page #[.i32 1, .i32 0, i32v node]).1

/-- Queue the `load` event of each new `about:blank` frame (HTML §4.8.5 "iframe load
event steps", as a task). -/
def Session.blankLoads (s : Session) : Session := Id.run do
  let navs := s.host.dom.navigations
  if navs.all (!·.2.isEmpty) then return s
  let mut s := s
  for (el, url) in navs do
    if url.isEmpty then
      s := { s with host := { s.host with loop := s.host.loop.queueTask .domManipulation 0 (some { type := "load", target := el }) } }
  return { s with host := { s.host with dom := { s.host.dom with navigations := navs.filter (!·.2.isEmpty) } } }

/-- The microtask checkpoint: run promise jobs until none is pending, at most `limits.jobs`. -/
def Session.runJobsP (s : Session) : Prog Session := do
  let mut s := s
  for _ in [0:s.limits.jobs] do
    match ← s.i32P s.fx.runJob #[] with
    | (s', some 1) => s := { s' with jobs := s'.jobs + 1 }
    | (s', some 0) => s := s'; break
    | (s', some _) => s := { s' with jobs := s'.jobs + 1 }
    | (s', none) => s := s'; break
  return s.blankLoads

/-- Event flags of `qjs_dispatch`: 1 bubbles, 2 cancelable, 4 composed. -/
def flagsOf (type : String) : Nat :=
  -- enter and leave do not bubble, can not be canceled and are not composed (UI Events
  -- §5.3, Pointer Events 3 §4.2)
  if type == "mouseenter" || type == "mouseleave" || type == "pointerenter" || type == "pointerleave" then 0
  -- these bubble and are composed, and can not be canceled
  else if type == "pointercancel" || type == "gotpointercapture" || type == "lostpointercapture" then 5
  -- drag events (HTML §6.11.5 table): all bubble and are composed; `dragleave` and `dragend`
  -- can not be canceled
  else if type == "dragleave" || type == "dragend" then 5
  else if type == "dragstart" || type == "drag" || type == "dragenter" || type == "dragover" || type == "drop" then 7
  else if type == "click" || type == "auxclick" || type == "dblclick" || type == "contextmenu" || type == "wheel"
      || type.startsWith "mouse" || type.startsWith "pointer" then 7
  -- keys and `beforeinput` bubble, can be canceled and are composed; `input` can not be canceled
  else if type == "keydown" || type == "keyup" || type == "keypress" || type == "beforeinput" then 7
  else if type == "input" then 5
  -- touch events bubble and are composed; `touchcancel` can not be canceled (Touch Events §5)
  else if type == "touchstart" || type == "touchmove" || type == "touchend" then 7
  else if type == "touchcancel" then 5
  else if type == "DOMContentLoaded" then 1
  else 0

def Session.loop (s : Session) : Loop := s.host.loop
def Session.setLoop (s : Session) (l : Loop) : Session := { s with host := { s.host with loop := l } }

/-- Dispatch an event of the user agent, with no microtask checkpoint. -/
def Session.dispatchOnlyP (s : Session) (target : Nat) (type : String) : Prog (Session × Bool) := do
  let b := type.toUTF8
  match ← s.putP b with
  | (s, some p) =>
    let (s, status, text) ← s.blockP s.fx.dispatch #[.i32 target.toUInt32, .i32 p.toUInt32, .i32 b.size.toUInt32, .i32 (flagsOf type).toUInt32]
    let s ← s.freeP p
    let s := if status == 1 then s.fail text else s
    return ({ s with tasks := s.tasks + 1 }, text == "prevented")
  | (s, none) => return (s, false)

/-- Dispatch an event of the user agent; then the microtask checkpoint. -/
def Session.dispatchP (s : Session) (target : Nat) (type : String) : Prog (Session × Bool) := do
  let (s, prevented) ← s.dispatchOnlyP target type
  return (← s.runJobsP, prevented)

/-- Run one callback of a timer (target -1) or of an animation frame (-2). -/
def Session.callbackOnlyP (s : Session) (cb : Nat) (target : Int) (arg : Nat) : Prog Session := do
  let (s, status, text) ← s.blockP s.fx.call #[i32v cb, i32v target, i32v arg]
  let s := if status == 1 then s.fail text else s
  return { s with tasks := s.tasks + 1 }

/-- Run one callback, then the microtask checkpoint. -/
def Session.callbackP (s : Session) (cb : Nat) (target : Int) (arg : Nat) : Prog Session := do
  (← s.callbackOnlyP cb target arg).runJobsP

/-- Run what the event loop gave. A task's steps end (`EventLoop.State.finish`: an interval
is armed again, and the currently running task is null again) before the microtask
checkpoint, as in HTML §8.1.7.3 steps 6 and 7: so a timer set from a microtask does not
take the nesting level of the task before it. -/
def Session.runTaskP (s : Session) (r : L4Factoidal.EventLoop.Run) : Prog Session := do
  let s := { s with host := match r.kind with | .frame => s.host.tickTimeline | _ => s.host.tickTask }
  match r.kind with
  | .task =>
    match r.event with
    | some e =>
      let s := (← s.dispatchOnlyP e.target e.type).1
      (s.setLoop s.loop.finish).runJobsP
    | none =>
      let s ← s.callbackOnlyP r.callback (-1) 0
      -- A timeout's callback runs once; an interval's stays.
      let periodic : Bool := match s.loop.current with
        | some t => match t.timer with
          | some tm => tm.periodic
          | none => false
        | none => false
      let s := s.setLoop s.loop.finish
      if periodic = true then s.runJobsP
      else
        let (s, _) ← s.runP s.fx.release #[.i32 r.callback.toUInt32]
        s.runJobsP
  | .microtask => s.callbackP r.callback (-1) 0
  | .frame => s.callbackP r.callback (-2) r.now

/-- The next animation frame time: frames come every 16 ms of the virtual clock. -/
def Session.nextFrame (s : Session) : Option Nat :=
  if s.loop.frames.isEmpty then none else
  let t := (s.loop.clock + 15) / 16 * 16
  some (if s.lastFrame == some t then t + 16 else t)

/-! ### The event loop's host, with runs on the machine

`DriverM` is `EventLoop.Driver` with `run` in a monad: the same loop, step for step
(`DriverM.ofDriver_advanceGo`: in `Id` it is `Driver.advanceGo`), so the theorems of
`EventLoop.Driver` (one animation frame batch per advance) are about this loop. -/

structure DriverM (m : Type → Type) (σ : Type) where
  loop : σ → Loop
  setLoop : σ → Loop → σ
  run : σ → L4Factoidal.EventLoop.Run → m σ

namespace DriverM
variable {m : Type → Type} [Monad m] {σ : Type} (d : DriverM m σ)

def frameGo : Nat → σ → m σ
  | 0, s => pure s
  | fuel + 1, s =>
    let (l, r) := (d.loop s).frameStep
    let s := d.setLoop s l
    match r with
    | some r => do frameGo fuel (← d.run s r)
    | none => pure s

def frame (s : σ) : m σ :=
  let s := d.setLoop s (d.loop s).render
  d.frameGo ((d.loop s).frameBatch.length + 1) s

def advanceGo (target : Nat) : Nat → Option Nat → σ → Nat → m (σ × Nat × Bool)
  | 0, _, s, frames => pure (s, frames, true)
  | fuel + 1, slot, s, frames =>
    let (l, r) := (d.loop s).step
    let s := d.setLoop s l
    match r with
    | some r => do advanceGo target fuel slot (← d.run s r) frames
    | none =>
      let goal := match slot with | some f => min f target | none => target
      let (l, fired) := (d.loop s).advanceTo goal
      let s := d.setLoop s l
      if fired.isEmpty ∧ slot = some l.clock then
        if l.frames.isEmpty then advanceGo target fuel none s frames
        else do advanceGo target fuel none (← d.frame s) (frames + 1)
      else if fired.isEmpty ∧ target ≤ l.clock then pure (s, frames, false)
      else advanceGo target fuel slot s frames

/-- A pure driver as a driver in `Id`. -/
def ofDriver (d : L4Factoidal.EventLoop.Driver σ) : DriverM Id σ := ⟨d.loop, d.setLoop, d.run⟩

theorem ofDriver_frameGo (d : L4Factoidal.EventLoop.Driver σ) :
    ∀ (fuel : Nat) (s : σ), (ofDriver d).frameGo fuel s = d.frameGo fuel s := by
  intro fuel; induction fuel with
  | zero => intro s; rfl
  | succ fuel ih =>
    intro s
    simp only [frameGo, L4Factoidal.EventLoop.Driver.frameGo]
    split <;> simp_all [ofDriver, bind, pure]

theorem ofDriver_frame (d : L4Factoidal.EventLoop.Driver σ) (s : σ) :
    (ofDriver d).frame s = d.frame s := by
  simp only [frame, L4Factoidal.EventLoop.Driver.frame, ofDriver_frameGo]; rfl

/-- In `Id`, this loop is `EventLoop.Driver.advanceGo`. -/
theorem ofDriver_advanceGo (d : L4Factoidal.EventLoop.Driver σ) (target : Nat) :
    ∀ (fuel : Nat) (slot : Option Nat) (s : σ) (frames : Nat),
      (ofDriver d).advanceGo target fuel slot s frames = d.advanceGo target fuel slot s frames := by
  intro fuel; induction fuel with
  | zero => intro slot s frames; rfl
  | succ fuel ih =>
    intro slot s frames
    simp only [advanceGo, L4Factoidal.EventLoop.Driver.advanceGo]
    first
      | (simp only [ih, ofDriver_frame]; rfl)
      | (simp only [ih, ofDriver_frame]; simp [ofDriver, bind, pure])
      | (split <;> (try split) <;> (try split) <;> (try split) <;> simp [ih, ofDriver_frame, ofDriver, bind, pure])

end DriverM

/-- The session as a host of the event loop: the loop's runs are callbacks in the
module, on the machine. -/
def Session.driver : DriverM Prog Session :=
  { loop := Session.loop, setLoop := Session.setLoop, run := Session.runTaskP }

/-- Run the event loop until the virtual clock is at `target` and no task waits, or
`maxTasks` steps have run. The clock stops at each due timer, in order. At most one
animation frame batch runs, at the last frame time the advance reaches
(`EventLoop.frameSlot`; `EventLoop.Driver.advanceGo_frames`): a host that fell behind
gets one frame with the latest time, as a browser does, not every missed frame. The
answer says whether the loop ran out of steps. -/
def Session.advanceP (s : Session) (target : Nat) (maxTasks : Nat := 100000) : Prog (Session × Bool) := do
  let slot := L4Factoidal.EventLoop.frameSlot s.loop.clock target s.lastFrame
  let (s, frames, out) ← Session.driver.advanceGo target maxTasks slot s 0
  return ({ s with lastFrame := if frames == 0 then s.lastFrame else slot }, out)

/-- No task, timer or animation frame waits. -/
def Session.quiet (s : Session) : Bool :=
  s.loop.idle && s.loop.timers.isEmpty && s.loop.frames.isEmpty

/-- Run the loop until nothing waits (no task, armed timer or animation frame), or the
virtual clock has moved `budgetMs`, or `maxTasks` steps. The answer says whether it
ended quiet. -/
def Session.settleP (s : Session) (budgetMs : Nat) (maxTasks : Nat := 100000) : Prog (Session × Bool) := do
  let stop := s.loop.clock + budgetMs
  let mut s := s
  for _ in [0:maxTasks] do
    let (s', _) ← s.advanceP s.loop.clock 1000
    s := s'
    if s.quiet && !s.host.web.net.waiting && s.host.web.net.syncWanted.isNone then return (s, true)
    -- A request waits for the embedder: give the session back (not quiet).
    if s.host.web.net.waiting || s.host.web.net.syncWanted.isSome then return (s, false)
    -- A navigation waits for the embedder: give the session back (not quiet).
    if s.host.dom.navigations.any (!·.2.isEmpty) then return (s, false)
    let next := match s.loop.timers, s.nextFrame with
      | t :: _, some f => min t.due f
      | t :: _, none => t.due
      | [], some f => f
      | [], none => s.loop.clock
    if next > stop then
      let (s', _) ← s.advanceP stop 1000
      return (s', s'.quiet)
    let (s', _) ← s.advanceP next 1000
    s := s'
  return (s, s.quiet)

/-- The node itself when it is an element, else its nearest element ancestor (a click on
text goes to the element that holds it), else the node. -/
def elementOf (d : Arena) (n : Nat) : Nat := Id.run do
  let mut k := n
  for _ in [0:d.size + 1] do
    if k ≥ d.size || (d.get k).type == .element then return k
    match (d.get k).parent with
    | some p => k := p
    | none => return n
  return n

/-- A click of the user at `node` (a task of the user interaction source); then the loop
runs at the current time. -/
def Session.clickP (s : Session) (node : Nat) : Prog Session := do
  let target := elementOf s.host.dom.dom node
  let s := s.setLoop (s.loop.queueTask .userInteraction 0 (some { type := "click", target }))
  return (← s.advanceP s.loop.clock).1


/-- Dispatch an event of the user agent with the pointer data `init` (a JSON object the
prelude reads with `node_query` op 16), then the microtask checkpoint. -/
def Session.dispatchWithP (s : Session) (target : Nat) (type init : String) : Prog (Session × Bool) := do
  let s := { s with host := { s.host with event := init } }
  let (s, prevented) ← s.dispatchP target type
  return ({ s with host := { s.host with event := "" } }, prevented)

def Session.setPointer (s : Session) (p : PointerState) : Session := { s with host := { s.host with pointer := p } }

/-- The init of the `message` event of a message from another session (HTML §9.3.3, the
posted message task): the data as its serialization, the source's origin, and the frame
it came through (-1 from the parent). -/
def messageInit (m : L4Factoidal.HTML.FrameSessions.Message) : String :=
  let q := fun (t : String) => "\"" ++ L4Factoidal.JSON.escapeString t ++ "\""
  "{\"data\":" ++ q m.data ++ ",\"origin\":" ++ q m.origin ++ ",\"frame\":" ++
    (if m.toParent then toString m.frame else "-1") ++ "}"

/-- Deliver a message from another session: a `message` event at the window. -/
def Session.deliverP (s : Session) (m : L4Factoidal.HTML.FrameSessions.Message) : Prog Session := do
  let (s, _) ← s.dispatchWithP windowId "message" (messageInit m)
  s.runJobsP

/-- The nearest inclusive ancestor of `a` that is also an inclusive ancestor of `b` (HTML
"click": the press and the release on different elements click their common ancestor). -/
def commonAncestor (d : Arena) (a b : Nat) : Nat :=
  let pb := path d b
  ((path d a).find? fun k => k < d.size && (d.get k).type == .element && pb.contains k).getD b

/-- The frame of a time: the clock in 16 ms steps, as `nextFrame`. -/
def frameOf (clock : Nat) : Nat := clock / 16

/-- `pointermove`, then `mousemove` unless the press's `pointerdown` was canceled. -/
def Session.moveNowP (s : Session) (target : Nat) (init : String) : Prog Session := do
  let p := s.host.pointer
  let (s, _) ← s.dispatchWithP target "pointermove" init
  let s ← if p.pressed.isSome && p.canceled then pure s else (·.1) <$> s.dispatchWithP target "mousemove" init
  return s.setPointer { s.host.pointer with moveFrame := some (frameOf s.loop.clock), pending := none }

/-- The move that waits, when its frame has come. -/
def Session.flushMoveP (s : Session) : Prog Session :=
  match s.host.pointer.pending with
  | some (target, init) => if s.host.pointer.moveFrame == some (frameOf s.loop.clock) then pure s else s.moveNowP target init
  | none => pure s

/-- When the move that waits is due: the next frame. -/
def Session.moveWake (s : Session) : Option Nat :=
  match s.host.pointer.pending, s.host.pointer.moveFrame with
  | some _, some f => some ((f + 1) * 16)
  | _, _ => none

inductive PointerKind where | down | move | up | cancel
  deriving BEq, Repr

/-- Pointer input of the user at `node` (Pointer Events 3, UI Events §5): a press is
`pointerdown` then `mousedown`; a release is `pointerup`, `mouseup`, then `click` at the
common ancestor of the press and the release; a move is `pointermove` and `mousemove`,
at most one in a frame (a later move in the same frame replaces the one that waits); a
cancel is `pointercancel`. A canceled `pointerdown` stops the compatibility mouse events
of its press, not the click. `init` is the JSON of the coordinates and buttons. What is
due runs first; then the loop runs at the current time. -/
def Session.pointerP (s : Session) (kind : PointerKind) (node : Nat) (init : String) : Prog Session := do
  let target := elementOf s.host.dom.dom node
  let (s, _) ← s.advanceP s.loop.clock
  let s ← if kind == .move then pure s else s.flushMoveP
  let p := s.host.pointer
  let s ← match kind with
    | .down => do
      let (s, prevented) ← s.dispatchWithP target "pointerdown" init
      let s ← if prevented then pure s else (·.1) <$> s.dispatchWithP target "mousedown" init
      pure (s.setPointer { s.host.pointer with pressed := some target, canceled := prevented })
    | .up => do
      let (s, _) ← s.dispatchWithP target "pointerup" init
      let s ← if p.pressed.isSome && p.canceled then pure s else (·.1) <$> s.dispatchWithP target "mouseup" init
      let s ← match p.pressed with
        | some pressed => (·.1) <$> s.dispatchWithP (commonAncestor s.host.dom.dom pressed target) "click" init
        | none => pure s
      pure (s.setPointer { s.host.pointer with pressed := none, canceled := false })
    | .cancel => do
      let (s, _) ← s.dispatchWithP target "pointercancel" init
      pure (s.setPointer { s.host.pointer with pressed := none, canceled := false, pending := none })
    | .move =>
      if p.moveFrame == some (frameOf s.loop.clock) then pure (s.setPointer { p with pending := some (target, init) })
      else s.moveNowP target init
  return (← s.advanceP s.loop.clock).1

/-- The viewport moved to `width` by `height` CSS pixels: reads lay out again, and `resize`
is dispatched at the window (CSSOM View §13.1) when the size changed. -/
def Session.resizeP (s : Session) (width height : Nat) : Prog Session := do
  let r := s.host.reads
  if r.width == width && r.height == height then return s
  let s := { s with host := { s.host with reads := { r with width, height, kept := none } } }
  return (← s.dispatchP windowId "resize").1

/-- Layouts made for the reads of scripts. -/
def Session.layouts (s : Session) : Nat := s.host.reads.layouts

/-! ### The same actions with the interpreter -/

def Session.i32 (s : Session) (fa : Nat) (args : Array Value) : Session × Option Nat := (s.i32P fa args).runLocal
def Session.put (s : Session) (b : ByteArray) : Session × Option Nat := (s.putP b).runLocal
def Session.freePtr (s : Session) (p : Nat) : Session := (s.freeP p).runLocal
def Session.result (s : Session) (p : Nat) : Session × Nat × String := (s.resultP p).runLocal
def Session.block (s : Session) (fa : Nat) (args : Array Value) : Session × Nat × String := (s.blockP fa args).runLocal
def Session.eval (s : Session) (src : String) : Session × Nat × String := (s.evalP src).runLocal
def Session.setUrl (s : Session) (url : String) : Session := (s.setUrlP url).runLocal
def Session.setScript (s : Session) (node : Int) : Session := (s.setScriptP node).runLocal
def Session.runJobs (s : Session) : Session := s.runJobsP.runLocal
def Session.dispatchOnly (s : Session) (target : Nat) (type : String) : Session × Bool := (s.dispatchOnlyP target type).runLocal
def Session.dispatch (s : Session) (target : Nat) (type : String) : Session × Bool := (s.dispatchP target type).runLocal
def Session.callbackOnly (s : Session) (cb : Nat) (target : Int) (arg : Nat) : Session := (s.callbackOnlyP cb target arg).runLocal
def Session.callback (s : Session) (cb : Nat) (target : Int) (arg : Nat) : Session := (s.callbackP cb target arg).runLocal
def Session.runTask (s : Session) (r : L4Factoidal.EventLoop.Run) : Session := (s.runTaskP r).runLocal
def Session.advance (s : Session) (target : Nat) (maxTasks : Nat := 100000) : Session × Bool := (s.advanceP target maxTasks).runLocal
def Session.settle (s : Session) (budgetMs : Nat) (maxTasks : Nat := 100000) : Session × Bool := (s.settleP budgetMs maxTasks).runLocal
def Session.click (s : Session) (node : Nat) : Session := (s.clickP node).runLocal
def Session.dispatchWith (s : Session) (target : Nat) (type init : String) : Session × Bool := (s.dispatchWithP target type init).runLocal
def Session.moveNow (s : Session) (target : Nat) (init : String) : Session := (s.moveNowP target init).runLocal
def Session.flushMove (s : Session) : Session := s.flushMoveP.runLocal
def Session.pointer (s : Session) (kind : PointerKind) (node : Nat) (init : String) : Session := (s.pointerP kind node init).runLocal
def Session.resize (s : Session) (width height : Nat) : Session := (s.resizeP width height).runLocal

/-! ## Starting a page -/

/-- The module, decoded and validated once. `base` is an instance after `_initialize`,
`qjs_new` (the prelude) and page mode, on an empty document: each page starts from a
copy of it with its own arena, so the prelude runs once, not once per page. -/
structure Module' where
  module : Module
  valid : ValidModule
  bytes : Nat
  base : Option Session := none

/-- An arena with only a document node (node 0). -/
def emptyDocument : Arena := { nodes := #[{ type := .document, doc := 0 }] }

def memOf (st : Store) (ia : Nat) : Nat :=
  match st.export? ia "memory" with
  | some (.mem a) => a
  | _ => st.mems.size + 1

/-- The exports a page needs, in this order: the eight of `Exports`, then `_initialize`,
`qjs_new` and `qjs_page_mode`. On the AOT path an export's number is its place here. -/
def exportNames : Array String :=
  #["qjs_alloc", "qjs_free", "qjs_eval", "qjs_call", "qjs_dispatch", "qjs_run_job", "qjs_page",
    "qjs_release", "_initialize", "qjs_new", "qjs_page_mode"]

/-- The exports, each found by `find`. -/
def Exports.of (find : String → Except String Nat) : Except String (Exports × Nat × Nat × Nat) := do
  let alloc ← find "qjs_alloc"
  let free ← find "qjs_free"
  let evalF ← find "qjs_eval"
  let callF ← find "qjs_call"
  let dispatchF ← find "qjs_dispatch"
  let runJob ← find "qjs_run_job"
  let page ← find "qjs_page"
  let release ← find "qjs_release"
  let init ← find "_initialize"
  let qnew ← find "qjs_new"
  let mode ← find "qjs_page_mode"
  return ({ alloc, free, eval := evalF, call := callF, dispatch := dispatchF, runJob, page, release }, init, qnew, mode)

/-- After instantiation: `_initialize`, `qjs_new` (the prelude) and page mode. -/
def Session.initP (s : Session) (init qnew mode : Nat) : Prog (Except String Session) := do
  let (s, o) ← s.runP init #[]
  if let .values _ := o then pure () else return .error s!"_initialize: {o.describe}"
  let (s, r) ← s.i32P qnew #[]
  if r != some 0 then return .error s!"qjs_new: {r} {s.errors.toList}"
  let (s, _) ← s.runP mode #[.i32 1]
  return .ok s

/-- Instantiate the module on arena `dom`, run `_initialize`, `qjs_new` (the prelude)
and page mode. -/
def instantiatePage (m : Module') (dom : Arena) (lim : Limits := {}) : Except String Session := do
  let (st, ex, bs) ← Wasi.link ({ pageLimit := lim.pages } : Store) m.module accepts
  let (st, ia) ← match instantiate st m.valid ex with
    | (_, .error e) => throw s!"instantiate: {e.toString}"
    | (st, .ok (ia, none)) => pure (st, ia)
    | (_, .ok (_, some _)) => throw "the module has a start function"
  let fa := fun (name : String) => match st.export? ia name with
    | some (.func a) => Except.ok a
    | _ => Except.error s!"the module has no export {name}"
  let (fx, init, qnew, mode) ← Exports.of fa
  let host : Host := { dom := { dom, commandLimit := lim.commands, logLimit := lim.logs }, web := { entropy := lim.entropy, docEncoding := lim.encoding } }
  let s : Session := { store := st, inst := ia, mem := memOf st ia, bindings := bs, host, fx, limits := lim }
  (s.initP init qnew mode).runLocal

def prepare (bytes : ByteArray) (lim : Limits := {}) : Except String Module' := do
  let md ← match Binary.decode bytes with
    | .ok md => pure md
    | .error e => throw s!"decode: {e.toString}"
  let vm ← match validate md with
    | .ok vm => pure vm
    | .error e => throw s!"validate: {e.toString}"
  let m : Module' := { module := md, valid := vm, bytes := bytes.size }
  let base ← instantiatePage m emptyDocument lim
  return { m with base := some base }

/-- The document of an `iframe` with no `src` (HTML §7.3.1 "about:blank"): an HTML
document with `html`, `head` and `body` and no doctype. -/
def aboutBlank : Arena := Id.run do
  let el := fun (d : Arena) (name : String) => d.create { type := .element, doc := 0, ns := some L4Factoidal.DOM.htmlNS, lname := name }
  let d : Arena := { nodes := #[{ type := .document, doc := 0 }] }
  let (d, html) := el d "html"
  let d := d.linkChild 0 html none
  let (d, head) := el d "head"
  let d := d.linkChild html head none
  let (d, body) := el d "body"
  return d.linkChild html body none

-- `touchesSheets`: in about:blank (html 1, head 2, body 3) with a `style` element (4) in the
-- head and a `div` (5, with a child 6) in the body, a write under the head or of the style
-- element changes the rules; one of the div does not; a detached `link rel=stylesheet` (7)
-- appended does, and a detached `link rel=preload` (8) does not.
private def sheetsArena : Arena :=
  let el := fun (d : Arena) (name : String) => d.create { type := .element, doc := 0, ns := some L4Factoidal.DOM.htmlNS, lname := name }
  let link := fun (d : Arena) (rel : String) =>
    d.create { type := .element, doc := 0, ns := some L4Factoidal.DOM.htmlNS, lname := "link", attrs := #[{ lname := "rel", value := rel }] }
  let (d, st) := el aboutBlank "style"
  let d := d.linkChild 2 st none
  let (d, dv) := el d "div"
  let d := d.linkChild 3 dv none
  let (d, sp) := el d "span"
  let d := d.linkChild dv sp none
  let (d, _) := link d "stylesheet"
  (link d "preload").1
#guard touchesSheets sheetsArena [4] && touchesSheets sheetsArena [2] && touchesSheets sheetsArena [0]
#guard !touchesSheets sheetsArena [5] && !touchesSheets sheetsArena [3, 6] && touchesSheets sheetsArena [3, 7]
#guard !touchesSheets sheetsArena [8] && !touchesSheets sheetsArena [3, 8]
-- `sheetSignature`: the one connected `style` (4, under `head` 2); the detached `link`s do
-- not count. A `style` moved to another parent changes it; a `span` moved does not, nor
-- does a `link` of another type made connected.
#guard (sheetSignature sheetsArena).map (fun (p, n, _, _) => (p, n)) == #[(some 2, "style")]
#guard sheetSignature ((sheetsArena.linkChild 3 4 none)) != sheetSignature sheetsArena
#guard sheetSignature ((sheetsArena.linkChild 3 6 none)) == sheetSignature sheetsArena
#guard (sheetSignature ((sheetsArena.linkChild 3 7 none))).size == 2
-- `childWrite`: the parent and the nodes added; a node outside the arena gives none
#guard (childWrite sheetsArena "insert_before" (fun i => [3, 5, 0][i]!)).all fun (p, ns) => p == 3 && ns.length == 2 && ns.contains 5 && ns.contains 6
#guard (childWrite sheetsArena "insert_before" (fun i => [3, 5, 0][i]!)).isSome
#guard (childWrite sheetsArena "text_content_set" (fun i => [5][i]!)).all fun (p, ns) => p == 5 && ns.length == 2 && ns.contains 5 && ns.contains 6
#guard (childWrite sheetsArena "text_content_set" (fun i => [5][i]!)).isSome
#guard childWrite sheetsArena "append_child" (fun i => [3, 99][i]!) == none
#guard childWrite sheetsArena "set_attribute" (fun i => [3, 5][i]!) == none
-- `reflectedWrite`: a node outside the arena, a text node or an unknown row gives none
#guard reflectedWrite sheetsArena 99 "0\x00x" == none && reflectedWrite sheetsArena 1000000 "" == none
#guard reflectedWrite sheetsArena 5 "999999\x00x" == none

/-- The navigations that wait for the embedder: an `iframe` and its `src` URL. The
`load` events of `about:blank` documents are queued here, as tasks. -/
def Session.frameLoads (s : Session) : Array (Nat × String) :=
  s.host.dom.navigations.filter (!·.2.isEmpty)

/-- The embedder's answer to the navigation of `el`: its new document (`none` when it
could not be loaded, which keeps the old one). The document joins the arena and the
`load` event at `el` is queued. -/
def Session.attachFrame (s : Session) (el : Nat) (doc : Option Arena) : Session := Id.run do
  let h := s.host.dom
  let navs := h.navigations.filter (·.1 != el)
  let mut h := { h with navigations := navs, frameRequests := h.frameRequests.filter (·.1 != el) }
  if let some d := doc then
    let (dom, root) := h.dom.graft d
    h := Hosts.Dom.noteFrameDoc { h with dom, frames := (h.frames.filter (·.1 != el)).push (el, root) } el root
  let s := { s with host := { s.host with dom := h } }
  return s.setLoop (s.loop.queueTask .networking 0 (some { type := "load", target := el }))

/-- A frame's navigation ends with document `source` ("" is `about:blank`;
`Hosts.Dom.attachDocument`): its classic scripts run in the page's realm, in document order,
each with the current script set (so `document` is the frame's document while it runs) and
a microtask checkpoint after it; then the `load` event at the `iframe` is a task, and the
window's when it was waiting for this frame. `scripts` are the script elements of `source`
parsed on its own, with their sources. A frame of another origin, or one whose sandbox
forbids scripts, runs none here (`Hosts.Dom.realmScripts`, asked after the document is
attached: the origin is the one of the URL it came from). -/
def Session.loadFrameP (s : Session) (el : Nat) (source : String) (scripts : Array (Nat × String))
    (xml : Bool := false) (responseUrl : Option String := none) : Prog Session := do
  let (dom, root) := Hosts.Dom.attachDocument s.host.dom el source xml responseUrl
  -- asked of the frame as it is after this navigation (`Hosts.Dom.realmScripts`)
  let scripts := Hosts.Dom.realmScripts dom el scripts
  let mut s := { s with host := { s.host with dom } }
  if let some root := root then
    for (node, src) in scripts do
      s ← s.setScriptP (node + root : Nat)
      let (s', status, text) ← s.evalP src
      s := if status == 1 then s'.fail text else s'
      s ← s.runJobsP
    s ← s.setScriptP (-1)
  s := s.setLoop (s.loop.queueTask .networking 0 (some { type := "load", target := el }))
  -- the last frame that the window's load event waited for
  if s.host.dom.loadWaits && !Hosts.Dom.framesLoading s.host.dom then
    s := { s with host := { s.host with dom := { s.host.dom with loadWaits := false } } }
    s := s.setLoop (s.loop.queueTask .domManipulation 0 (some { type := "load", target := windowId }))
  return s

def Session.loadFrame (s : Session) (el : Nat) (source : String) (scripts : Array (Nat × String))
    (xml : Bool := false) : Session :=
  (s.loadFrameP el source scripts xml).runLocal

/-- The arena of a page with its frames' documents grafted in (`Dom.graft`), and each
`iframe` element with the root of its document. -/
def graftFrames (dom : Arena) (frames : Array (Nat × Arena)) : Arena × Array (Nat × Nat) := Id.run do
  let mut dom := dom
  let mut framed : Array (Nat × Nat) := #[]
  for (el, doc) in frames do
    if el < dom.size then
      let (d, root) := dom.graft doc
      dom := d
      framed := framed.push (el, root)
  return (dom, framed)

/-- The page's scripts, `DOMContentLoaded`, the frames' and the window's `load` events,
and the tasks due at time 0, on a session that holds the page's arena. -/
def Session.startP (s : Session) (url : String) (scripts : Array (Nat × String)) (framed : Array (Nat × Nat))
    (aboutBase : Option String := none) (aboutPolicyURL : Option String := none) :
    Prog Session := do
  -- The page's own `iframe` elements get their browsing contexts before its scripts run
  -- (HTML §4.8.5); a page with none pays one look at its nodes. Their initial about:blank
  -- documents are there before any script runs, and that load is not an event scripts see.
  let d0 := { s.host.dom with
    url
    bases := {
      parsed := some s.host.dom.dom.size
      about := aboutBase.toArray.map fun u => (0, u)
      aboutPolicies := aboutPolicyURL.toArray.map fun u => (0, u, [])
      encoding := L4Factoidal.WHATWG.Encoding.getEncoding s.limits.encoding
      policies := L4Factoidal.Net.Xhr.cspOf s.limits.csp s.limits.cspReportOnly s.limits.cspMeta } }
  let web := { s.host.web with net := { enabled := s.limits.network, page := L4Factoidal.Net.PageFetch.Page.ofUrl url s.limits.hostCors s.limits.pageAddress s.limits.tor, client := url, policy := L4Factoidal.Net.Xhr.policyOfHeader s.limits.referrerPolicy, csp := L4Factoidal.Net.Xhr.cspOf s.limits.csp s.limits.cspReportOnly s.limits.cspMeta, violations := s.limits.cspViolations, syncOk := s.limits.syncOk, syncAnswers := s.limits.syncAnswers, mayBlock := s.limits.mayBlock } }
  -- the engine's audio output and autoplay setting (`Limits.audioDevice`, `autoplay`)
  let web := { web with audio := { web.audio with device := s.limits.audioDevice, autoplay := s.limits.autoplay } }
  let s := { s with host := { s.host with web } }
  let d0 := Id.run do
    let mut d0 := d0
    for (el, doc) in framed do
      d0 := d0.ensureBases
      let parent := (d0.dom.get el).doc
      let context := d0.baseContext parent
      let inherited := d0.documentBase parent
      d0 := { d0 with
        bases := { d0.bases with
          about := d0.bases.about.push (doc, inherited)
          aboutPolicies := d0.bases.aboutPolicies.push (doc, context.policyURL.getD context.url, context.policies) } }
      d0 := { d0 with bases := DOM.BaseURL.update d0.bases d0.dom d0.baseContext (.tree #[doc]) }
    return d0
  let d0 := if d0.framing && d0.dom.nodes.any Hosts.Dom.frameOwner then
    let d1 := Hosts.Dom.connectFrames d0 #[0]
    { d1 with navigations := d1.navigations.filter (!·.2.isEmpty) } else d0
  let s := { s with host := { s.host with dom := d0 } }
  let s := (← s.runP s.fx.page #[.i32 2, .i32 0, .i32 0]).1
  let mut s ← s.setUrlP url
  for (node, src) in scripts do
    s ← s.setScriptP node
    let (s', status, text) ← s.evalP src
    s := if status == 1 then s'.fail text else s'
    s ← s.runJobsP
  s ← s.setScriptP (-1)
  s := (← s.dispatchP 0 "DOMContentLoaded").1
  for (el, _) in framed do
    s := s.setLoop (s.loop.queueTask .domManipulation 0 (some { type := "load", target := el }))
  -- The window's load event waits for frames still loading (`Hosts.Dom.State.loadWaits`).
  if Hosts.Dom.framesLoading s.host.dom then
    s := { s with host := { s.host with dom := { s.host.dom with loadWaits := true } } }
  else
    s := s.setLoop (s.loop.queueTask .domManipulation 0 (some { type := "load", target := windowId }))
  return (← s.advanceP 0).1

/-- Start a page: its classic scripts in document order (each with the current script set
and a microtask checkpoint after it), `DOMContentLoaded` at the document, then the `load`
event at the window as a task, and the tasks that are due at time 0. `scripts` are the
script element's node and its source. `frames` are the `iframe` elements whose documents
the embedder loaded, each with its document parsed on its own: each joins the page's arena
(`Dom.graft`), and its `load` event at the `iframe` is a task before the window's. The
frames share the page's script realm. `origins`: this is a sandboxed frame's own session
(`HTML.FrameSessions`), with its own origin and its parent's. -/
def start (m : Module') (dom : Arena) (url : String) (scripts : Array (Nat × String)) (lim : Limits := {})
    (frames : Array (Nat × Arena) := #[]) (reads : Reads := {}) (time : ScriptClock := {})
    (origins : Option (L4Factoidal.HTML.Frames.Origin × L4Factoidal.HTML.Frames.Origin) := none)
    (aboutBase : Option String := none) (aboutPolicyURL : Option String := none) : Except String Session := do
  let (dom, framed) := graftFrames dom frames
  let s : Session ← match m.base with
    | some b =>
      let domHost : DomHost := { dom, commandLimit := lim.commands, logLimit := lim.logs, frames := framed, framing := lim.frames, hostLoads := lim.hostLoads, popupBlocker := lim.popupBlocker, selfOrigin := origins.map (·.1), parentOrigin := origins.map (·.2) }
      let host : Host := { dom := domHost, reads, time, web := { entropy := lim.entropy, docEncoding := lim.encoding, privileged := lim.privileged } }
      pure { b with host, limits := lim, steps := 0 }
    | none => do
      let s ← instantiatePage m dom lim
      let web : Hosts.WebApi.State := { entropy := lim.entropy, docEncoding := lim.encoding, privileged := lim.privileged }
      let dh := { s.host.dom with frames := framed, framing := lim.frames, hostLoads := lim.hostLoads, popupBlocker := lim.popupBlocker, selfOrigin := origins.map (·.1), parentOrigin := origins.map (·.2) }
      pure { s with host := { s.host with dom := dh, reads, time, web } }
  let s := { s with host := { s.host with dom := { s.host.dom with gpu := L4Factoidal.PageGpu.State.empty lim.gpuPage lim.gpuReplay } } }
  -- the documents the embedder gave for frames are recorded for `Hosts.Dom.nodeReachable`
  let s := { s with host := { s.host with dom := framed.foldl (fun d (el, root) => Hosts.Dom.noteFrameDoc d el root) s.host.dom } }
  return (s.startP url scripts framed aboutBase aboutPolicyURL).runLocal

/-! ## What a turn did -/

def Session.commands (s : Session) : Array Hosts.Dom.Command := s.host.dom.commands
def Session.logs (s : Session) : Array String := s.host.dom.logs

/-- Changes recorded since the start (`Hosts.Dom.State.changes`). -/
def Session.changes (s : Session) : Nat := s.host.dom.changes

/-- The cost contract of a turn: the arena changed exactly when a change was recorded,
so a host lays the page out again only then (`changed`). A write of the value an
attribute or data already has records nothing. -/
def changed (before after : Session) : Bool := after.changes != before.changes

-- `carriesRules` (issue 871): a style element, and a link whose rel has `stylesheet`
#guard carriesRules ({ lname := "style" } : L4Factoidal.DOM.Node)
#guard carriesRules ({ lname := "link", attrs := #[{ lname := "rel", value := "Alternate  StyleSheet" }] } : L4Factoidal.DOM.Node)
#guard !carriesRules ({ lname := "link", attrs := #[{ lname := "rel", value := "mw-deduplicated-inline-style" }] } : L4Factoidal.DOM.Node)
#guard !carriesRules ({ lname := "link", attrs := #[{ lname := "rel", value := "preload" }] } : L4Factoidal.DOM.Node)
#guard !carriesRules ({ lname := "link" } : L4Factoidal.DOM.Node)
#guard !carriesRules ({ lname := "div", attrs := #[{ lname := "rel", value := "stylesheet" }] } : L4Factoidal.DOM.Node)

end L4Factoidal.WasmVM.Hosts.Page
