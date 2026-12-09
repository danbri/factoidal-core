/-
L4Factoidal.WasmVM.Hosts.PageEvents: the event code of a page session over any script
engine (record: docs/designissues/2026-11-08-lean-js-engine.md, section 11).

`Hosts.Page` holds the session code for QuickJS-NG in WasmVM, as a program of asks
(`Page.Prog`). The same steps for an engine that Lean runs directly (BubblePopJS, the
JavaScript engine written in Lean, `Hosts.LeanJS`) are here, over an `Engine`: the four things a page needs of a
script engine (dispatch an event of the user agent, run a callback, forget a callback,
run the microtask checkpoint). Everything else is the page's `Host` (`Hosts.Page.Host`:
the DOM arena and its commands, the event loop, the listeners, the script clock, the
pointer) and is decided here, with the same functions of `L4Factoidal.EventLoop` and
the same order as `Hosts.Page`:

- a task's steps end (`EventLoop.State.finish`) before its microtask checkpoint
  (HTML §8.1.7.3 steps 6 and 7);
- a timeout's callback is forgotten after it runs, an interval's is kept;
- at most one animation frame batch per advance, at the last frame time it reaches
  (`EventLoop.frameSlot`), through `Page.DriverM`, whose theorems
  (`DriverM.ofDriver_advanceGo`) say it is `EventLoop.Driver.advanceGo`;
- pointer input as Pointer Events 3 and UI Events: a press, a release with its click at
  the common ancestor, at most one move a frame;
- the low-level events of WebDriver's actions (`WebDriver.Actions.Low`: a key, a pointer
  at a viewport point, a wheel) as trusted DOM events: the target of a pointer event is
  the topmost element of the layout's hit test at the point (measure op 35, the answer
  `document.elementFromPoint` gets), with its boundary events (`WebDriver.Input.boundary`),
  the click of a release and its count; every default action of a key or of a press is
  run through `WebDriver.Input.afterCancelable`, so a cancelled event has none
  (`Input.afterCancelable_cancelled`). Only a host's action reaches these functions
  (`WebScripts`, action `actions`): no import of page script calls them.
-/
import L4Factoidal.WasmVM.Hosts.Page
import L4Factoidal.WebDriver.Input
import L4Factoidal.WebDriver.HostKeys
-- not used here: the WebDriver endpoint's protocol, reached by the lab's `WebScripts` through this module

namespace L4Factoidal.WasmVM.Hosts.PageEvents
open L4Factoidal.WasmVM.Hosts.Page
open L4Factoidal.WebDriver

/-- What the event code needs of a script engine's session `σ`. -/
structure Engine (σ : Type) where
  host : σ → Host
  setHost : σ → Host → σ
  /-- Dispatch an event of the user agent at a target, with no microtask checkpoint: the
  session, and whether a listener canceled it. -/
  dispatchOnly : σ → Nat → String → σ × Bool
  /-- Run one callback the page registered: a timer (target -1) or an animation frame
  callback (target -2, `arg` the frame time). -/
  callbackOnly : σ → Nat → Int → Nat → σ
  /-- Forget a callback (a timeout that has run). -/
  release : σ → Nat → σ
  /-- The microtask checkpoint of the engine. -/
  runJobs : σ → σ
  lastFrame : σ → Option Nat
  setLastFrame : σ → Option Nat → σ

namespace Engine
variable {σ : Type} (e : Engine σ)

def loop (s : σ) : Loop := (e.host s).loop
def setLoop (s : σ) (l : Loop) : σ := e.setHost s { e.host s with loop := l }

/-- Queue the `load` event of each new `about:blank` frame (as `Page.Session.blankLoads`). -/
def blankLoads (s : σ) : σ := Id.run do
  let h := e.host s
  let navs := h.dom.navigations
  if navs.all (!·.2.isEmpty) then return s
  let mut loop := h.loop
  for (el, url) in navs do
    if url.isEmpty then loop := loop.queueTask .domManipulation 0 (some { type := "load", target := el })
  return e.setHost s { h with loop, dom := { h.dom with navigations := navs.filter (!·.2.isEmpty) } }

/-- The microtask checkpoint, then the frames it asked for. -/
def checkpoint (s : σ) : σ := e.blankLoads (e.runJobs s)

def dispatch (s : σ) (target : Nat) (type : String) : σ × Bool :=
  let (s, prevented) := e.dispatchOnly s target type
  (e.checkpoint s, prevented)

def callback (s : σ) (cb : Nat) (target : Int) (arg : Nat) : σ :=
  e.checkpoint (e.callbackOnly s cb target arg)

/-- Run what the event loop gave (as `Page.Session.runTaskP`). -/
def runTask (s : σ) (r : L4Factoidal.EventLoop.Run) : σ :=
  -- the timeline moves at frames while an animation runs (`Host.tickTask`)
  let s := e.setHost s (match r.kind with | .frame => (e.host s).tickTimeline | _ => (e.host s).tickTask)
  match r.kind with
  | .task =>
    match r.event with
    | some ev =>
      let s := (e.dispatchOnly s ev.target ev.type).1
      e.checkpoint (e.setLoop s (e.loop s).finish)
    | none =>
      let s := e.callbackOnly s r.callback (-1) 0
      let periodic : Bool := match (e.loop s).current with
        | some t => match t.timer with
          | some tm => tm.periodic
          | none => false
        | none => false
      let s := e.setLoop s (e.loop s).finish
      if periodic then e.checkpoint s else e.checkpoint (e.release s r.callback)
  | .microtask => e.callback s r.callback (-1) 0
  | .frame => e.callback s r.callback (-2) r.now

/-- The next animation frame time: every 16 ms of the virtual clock. -/
def nextFrame (s : σ) : Option Nat :=
  if (e.loop s).frames.isEmpty then none else
  let t := ((e.loop s).clock + 15) / 16 * 16
  some (if e.lastFrame s == some t then t + 16 else t)

def driver : DriverM Id σ := { loop := e.loop, setLoop := e.setLoop, run := fun s r => e.runTask s r }

/-- Run the event loop to `target` (as `Page.Session.advanceP`). -/
def advance (s : σ) (target : Nat) (maxTasks : Nat := 100000) : σ × Bool :=
  let slot := L4Factoidal.EventLoop.frameSlot (e.loop s).clock target (e.lastFrame s)
  let (s, frames, out) := (e.driver.advanceGo target maxTasks slot s 0 : Id _)
  (e.setLastFrame s (if frames == 0 then e.lastFrame s else slot), out)

/-- The event loop's host as a pure driver: `driver` is it in `Id` (`ofDriver_advanceGo`). -/
def pureDriver : L4Factoidal.EventLoop.Driver σ := ⟨e.loop, e.setLoop, fun s r => e.runTask s r⟩

/-- `advance` in slices: before each step of the loop `stop` is asked of the session (a host's
budget for one turn), and when it holds the advance ends there, between two tasks; the
answer's last part says so, and the host asks again for what is still due, after it has
taken its input. Each slice goes on from where the last stopped
(`EventLoop.Driver.advanceGoStop_resume`), so the page sees what one advance would have
shown it; with a `stop` that never holds it is `advance` (`advanceUntil_never`). -/
def advanceUntil (s : σ) (target : Nat) (stop : σ → Bool) (maxTasks : Nat := 100000) : σ × Bool × Bool :=
  let slot := L4Factoidal.EventLoop.frameSlot (e.loop s).clock target (e.lastFrame s)
  let (s, frames, out, rest) := e.pureDriver.advanceGoStop stop target maxTasks slot s 0
  (e.setLastFrame s (if frames == 0 then e.lastFrame s else slot), out, rest.isSome)

/-- Kind: equivalence (a host that does not slice sees no change). Says: with a `stop` that
never holds, `advanceUntil` is `advance` and does not stop. -/
theorem advanceUntil_never (s : σ) (target maxTasks : Nat) :
    e.advanceUntil s target (fun _ => false) maxTasks =
      ((e.advance s target maxTasks).1, (e.advance s target maxTasks).2, false) := by
  have hd : (e.driver.advanceGo target maxTasks
      (L4Factoidal.EventLoop.frameSlot (e.loop s).clock target (e.lastFrame s)) s 0 : Id _) =
      e.pureDriver.advanceGo target maxTasks
        (L4Factoidal.EventLoop.frameSlot (e.loop s).clock target (e.lastFrame s)) s 0 :=
    DriverM.ofDriver_advanceGo e.pureDriver target _ _ _ _
  have hn := e.pureDriver.advanceGoStop_never_stops target maxTasks
    (L4Factoidal.EventLoop.frameSlot (e.loop s).clock target (e.lastFrame s)) s 0
  have he := e.pureDriver.advanceGoStop_never target maxTasks
    (L4Factoidal.EventLoop.frameSlot (e.loop s).clock target (e.lastFrame s)) s 0
  unfold advanceUntil advance
  dsimp only
  rw [hd, he]
  revert hn
  generalize e.pureDriver.advanceGoStop (fun _ => false) target maxTasks
    (L4Factoidal.EventLoop.frameSlot (e.loop s).clock target (e.lastFrame s)) s 0 = r
  obtain ⟨s', f', o, x⟩ := r
  intro hn
  simp only at hn
  subst hn
  rfl

def quiet (s : σ) : Bool := (e.loop s).idle && (e.loop s).timers.isEmpty && (e.loop s).frames.isEmpty

/-- Run until nothing waits, or the clock has moved `budgetMs` (as `Page.Session.settleP`).
`waits`: the session waits for its embedder (a worker's script, `Hosts.LeanJSWorkers`), so
time stops there as for a frame's navigation. -/
def settle (s : σ) (budgetMs : Nat) (maxTasks : Nat := 100000) (waits : σ → Bool := fun _ => false) : σ × Bool := Id.run do
  let stop := (e.loop s).clock + budgetMs
  let mut s := s
  for _ in [0:maxTasks] do
    s := (e.advance s (e.loop s).clock 1000).1
    if (e.host s).web.net.waiting || (e.host s).web.net.syncWanted.isSome then return (s, false)
    if e.quiet s then return (s, true)
    if (e.host s).dom.navigations.any (!·.2.isEmpty) || waits s then return (s, false)
    let next := match (e.loop s).timers, e.nextFrame s with
      | t :: _, some f => min t.due f
      | t :: _, none => t.due
      | [], some f => f
      | [], none => (e.loop s).clock
    if next > stop then
      let s' := (e.advance s stop 1000).1
      return (s', e.quiet s')
    s := (e.advance s next 1000).1
  return (s, e.quiet s)

/-- A click of the user at `node`; then the loop runs at the current time. -/
def click (s : σ) (node : Nat) : σ :=
  let target := elementOf (e.host s).dom.dom node
  let s := e.setLoop s ((e.loop s).queueTask .userInteraction 0 (some { type := "click", target }))
  (e.advance s (e.loop s).clock).1

def setEvent (s : σ) (init : String) : σ := e.setHost s { e.host s with event := init }

def dispatchWith (s : σ) (target : Nat) (type init : String) : σ × Bool :=
  let (s, prevented) := e.dispatch (e.setEvent s init) target type
  (e.setEvent s "", prevented)

def setPointer (s : σ) (p : PointerState) : σ := e.setHost s { e.host s with pointer := p }

def moveNow (s : σ) (target : Nat) (init : String) : σ :=
  let p := (e.host s).pointer
  let s := (e.dispatchWith s target "pointermove" init).1
  let s := if p.pressed.isSome && p.canceled then s else (e.dispatchWith s target "mousemove" init).1
  e.setPointer s { (e.host s).pointer with moveFrame := some (frameOf (e.loop s).clock), pending := none }

def flushMove (s : σ) : σ :=
  match (e.host s).pointer.pending with
  | some (target, init) => if (e.host s).pointer.moveFrame == some (frameOf (e.loop s).clock) then s else e.moveNow s target init
  | none => s

def moveWake (s : σ) : Option Nat :=
  match (e.host s).pointer.pending, (e.host s).pointer.moveFrame with
  | some _, some f => some ((f + 1) * 16)
  | _, _ => none

/-- The live href of an HTML, SVG or MathML link. A detached element has no link effect. -/
def activeLinkHref (d : L4Factoidal.DOM.Dom) (n : Nat) : Option String :=
  if !d.connected n then none
  else if L4Factoidal.DOM.Forms.isHtml d n ["a", "area"] then
    L4Factoidal.DOM.Forms.attr? d n "href"
  else if L4Factoidal.DOM.Forms.isSvgLink d n then
    (L4Factoidal.DOM.Forms.attr? d n "href").orElse
      (fun _ => d.getAttributeNS? n (some "http://www.w3.org/1999/xlink") "href")
  else if L4Factoidal.DOM.Forms.isMathmlLink d n then L4Factoidal.DOM.Forms.attr? d n "href"
  else none

/-- Dispatch a click for a released press. When the presented link is the
activation target, read its href from the DOM after the dispatch. -/
def releaseClick (s : σ) (pressed : Option Nat) (target : Nat) (init : String)
    (presentedLink : Option Nat) : σ × Option ClickDefault :=
  match pressed with
  | none => (s, none)
  | some node =>
    let dom := (e.host s).dom.dom
    let click := commonAncestor dom node target
    let link := presentedLink.filter (fun n => L4Factoidal.DOM.Forms.activationTarget dom click true == some n)
    let (s, prevented) := e.dispatchWith s click "click" init
    let href := if prevented then none else link.bind (activeLinkHref (e.host s).dom.dom)
    (s, some { allowed := !prevented, href })

/-- Kind: cancellation.
Says: a release with a press reports the inverse of the dispatched click's cancellation result.
Does not say: the host applied the reply. -/
theorem releaseClick_default (s : σ) (node target : Nat) (init : String) (presentedLink : Option Nat) :
    (e.releaseClick s (some node) target init presentedLink).2.map (·.allowed) =
      some (!(e.dispatchWith s (commonAncestor (e.host s).dom.dom node target) "click" init).2) :=
  rfl

/-- Kind: cancellation.
Says: a release without a press reports no click default.
Does not say: how the host routes a release. -/
theorem releaseClick_unpressed (s : σ) (target : Nat) (init : String) (presentedLink : Option Nat) :
    e.releaseClick s none target init presentedLink = (s, none) :=
  rfl

/-- Kind: cancellation.
Says: a cancelled click produces no link href even for a matching presented link.
Does not say: which script listener cancelled the click. -/
theorem releaseClick_cancelledLink (s : σ) (node target : Nat) (init : String)
    (presentedLink : Option Nat)
    (h : (e.dispatchWith s (commonAncestor (e.host s).dom.dom node target) "click" init).2 = true) :
    ((e.releaseClick s (some node) target init presentedLink).2.bind (·.href)).isNone = true := by
  simp [releaseClick, h]

/-- The default action of a primary press on a select shown as a list box
(`DOM.FormControls.listBoxSelect`): "pick an option" at the row under the pointer, which the
prelude asks Lean for (`@listbox`, node query 186 "y", `DOM.FormControls.listBoxRow`). -/
def listBoxPress (s : σ) (k : Nat) (primary : Bool) (init : String) : σ :=
  -- the select pickers: light dismiss, and a press on a drop-down box toggles its picker
  let s := if !primary then s else
    let h := e.host s
    e.setHost s { h with dom := Hosts.Dom.pickerPress h.dom k }
  if primary && L4Factoidal.DOM.FormControls.listBoxSelect (e.host s).dom.dom k then
    (e.dispatchWith s k "@listbox" init).1
  else s

/-- Pointer input of the user at `node` (as `Page.Session.pointerP`). -/
def pointer (s : σ) (kind : PointerKind) (node : Nat) (init : String)
    (presentedLink : Option Nat := none) : σ :=
  let target := elementOf (e.host s).dom.dom node
  let s := (e.advance s (e.loop s).clock).1
  let s := if kind == .move then s else e.flushMove s
  let p := (e.host s).pointer
  let s := match kind with
    | .down =>
      let (s, prevented) := e.dispatchWith s target "pointerdown" init
      -- the default action of the press, as in `lowPointer`: when neither `pointerdown` nor
      -- `mousedown` was canceled, the focusable area there takes the focus, else the focused
      -- element loses it (`DOM.Focus.pressTarget`, through the prelude's focus update steps)
      let s := Input.afterCancelable prevented (fun s =>
        let (s, downCanceled) := e.dispatchWith s target "mousedown" init
        Input.afterCancelable downCanceled (fun s =>
          e.listBoxPress (e.dispatch s target "@focus").1 target true init) s) s
      e.setPointer s { (e.host s).pointer with pressed := some target, canceled := prevented }
    | .up =>
      let s := (e.dispatchWith s target "pointerup" init).1
      let s := if p.pressed.isSome && p.canceled then s else (e.dispatchWith s target "mouseup" init).1
      let (s, clickDefault) := e.releaseClick s p.pressed target init presentedLink
      e.setPointer s { (e.host s).pointer with pressed := none, canceled := false, clickDefault }
    | .cancel =>
      let s := (e.dispatchWith s target "pointercancel" init).1
      e.setPointer s { (e.host s).pointer with pressed := none, canceled := false, pending := none }
    | .move =>
      if p.moveFrame == some (frameOf (e.loop s).clock) then e.setPointer s { p with pending := some (target, init) }
      else e.moveNow s target init
  (e.advance s (e.loop s).clock).1

/-- The init of an `InputEvent` as JSON: its `inputType`, `data` and target ranges (each
"start node, start offset, end node, end offset"). -/
def inputInit (inputType : String) (data : Option String) (ranges : List L4Factoidal.DOM.Range.Rng := []) : String :=
  let n := fun (k : Nat) => L4Factoidal.JSON.Json.number (toString k)
  (L4Factoidal.JSON.Json.object [("inputType", .string inputType),
    ("data", match data with
      | some v => .string v
      | none => .null),
    ("ranges", .array (ranges.map fun r => .array [n r.start.node, n r.start.offset, n r.stop.node, n r.stop.offset]))]).toString

/-- The init of `@edit`, the default action of a key in a text control: the command and
its value, which the page's glue gives to `textEdit` (op 179). -/
def editInit (command value : String) : String :=
  (L4Factoidal.JSON.Json.object [("command", .string command), ("value", .string value)]).toString

/-- The init of `@pick`: the option that a key picks in a select. -/
def pickInit (option : Nat) : String :=
  (L4Factoidal.JSON.Json.object [("option", .number (toString option))]).toString

/-- The computed values of measure op 20 ("name\x00value\x00…") say `display: none`. -/
def displayNone (values : String) : Bool :=
  let xs := (values.splitOn "\x00").toArray
  (List.range (xs.size / 2)).any fun i => xs[2 * i]! == "display" && xs[2 * i + 1]! == "none"

#guard displayNone "display\x00none\x00width\x00auto\x00"
#guard !displayNone "display\x00block\x00visibility\x00none\x00"

/-- The element is being rendered: neither it nor an ancestor (across shadow roots) has
`display: none` in the layout of the page as it is now (measure op 20), which is made and
kept. Without a layout every element counts as rendered. -/
def rendered (s : σ) (n : Nat) : σ × Bool :=
  let s := e.setHost s (e.host s).measured.1
  let d := (e.host s).dom.dom
  match (e.host s).reads.kept with
  | none => (s, true)
  | some (_, f) => Id.run do
    let mut k := n
    for _ in [0:d.size + 1] do
      if k ≥ d.size then break
      let node := d.get k
      if node.type == .element then
        if (f k 20 "").any displayNone then return (s, false)
      match node.parent with
      | some p => k := p
      | none =>
        match (if d.isShadowRoot k then node.host else none) with
        | some host => k := host
        | none => break
    return (s, true)

/-- Sequential focus within the current document, from `current` (none: from the start, or
from the end when `backward`). Evaluate display against the current cascade and move the focus
through the same event path as the page's focus method. The flag is false when the document
has no further focusable area in that direction: then the focus leaves the document for the
browser's chrome (HTML §6.6.5, "sequential navigation search algorithm": the user agent may
move to a focusable area outside the document; issue
https://github.com/danbri/factoidal-core/issues/1578). -/
def sequentialFocusFrom (s : σ) (current : Option Nat) (backward : Bool) : σ × Bool := Id.run do
  let d := (e.host s).dom.dom
  let root := (current.map (d.shadowIncludingRoot ·)).getD 0
  let mut work := s
  for id in L4Factoidal.DOM.Focus.sequentialCandidates d root current backward do
    let (next, displayed) := e.rendered work id
    work := next
    if displayed then
      let visible := match (e.host work).reads.kept with
        | none => true
        | some (_, f) => f id 42 "" != some "hidden"
      if visible then return ((e.dispatch work id "@focus-key").1, true)
  return (work, false)

/-- `sequentialFocusFrom` the focused element. -/
def sequentialFocus (s : σ) (backward : Bool) : σ × Bool :=
  e.sequentialFocusFrom s (Hosts.Dom.focusedElement (e.host s).dom.dom) backward

/-- A key of the user (`up`: its release). `keydown` is fired at the focused element,
then falls back to the editing host or body when there is no focus. A focused disclosure
summary handles Space by activating on release. When no listener canceled `keydown`,
`keypress` is fired for a key with a character (`press`: its init). When
that is not canceled and the key edits (`DOM.Editing.keyCommandIn`), `beforeinput` is
fired at the editing host; when that is not canceled the editing command runs and
`input` is fired. In a focused text control (`Dom.textKeyOf`) `beforeinput` is fired at
the control and then `@edit`, where the page's glue runs the command (op 179). ArrowLeft
and ArrowRight move the caret. `keyDefault` of the pointer state records whether the host
may scroll for the key. `init` is the JSON init of the
keyboard events. Everything after `keydown` is a default action of the key: it runs
through `Input.afterCancelable`, so a canceled `keydown` has none of it. -/
def key (s : σ) (up : Bool) (init : String) (k : L4Factoidal.DOM.Editing.KeyInput)
    (press : Option String := none) (again : Bool := false) : σ :=
  let s := (e.advance s (e.loop s).clock).1
  let target := Hosts.Dom.keyTarget (e.host s).dom
  let space := k.key == " "
  let focusedSummary := fun (s : σ) =>
    let d := (e.host s).dom.dom
    L4Factoidal.DOM.Forms.isDetailsSummary d target && Hosts.Dom.focusedElement d == some target
  if up then
    let (s, prevented) := e.dispatchWith s target "keyup" init
    let s := if !space then s else
      let p := (e.host s).pointer
      let s := e.setPointer s { p with spaceSummary := none }
      if !prevented && p.spaceSummary == some target && focusedSummary s then
        let (s, shown) := e.rendered s target
        if shown then e.click s target else s
      else s
    (e.advance s (e.loop s).clock).1
  else
    let (s, prevented) := e.dispatchWith s target "keydown" init
    let summarySpace := space && !k.shift && !k.ctrl && !k.alt && !k.cmd && focusedSummary s
    let tab := k.key == "Tab" && !k.ctrl && !k.alt && !k.cmd
    -- Esc is the close request of this platform (HTML §6.10.1): "the user agent must interpret
    -- the key being pressed down as the close request", after its keydown, which a listener
    -- may cancel; the page's close watchers are then processed (`@close-request`)
    let escape := k.key == "Escape"
    let p := (e.host s).pointer
    let s := e.setPointer s { p with
      spaceSummary := if space && !again then none else p.spaceSummary
      keyDefault := some (!prevented && !summarySpace && !tab && !Hosts.Dom.keyEdits (e.host s).dom) }
    let s := Input.afterCancelable prevented (fun s =>
      let (s, pressPrevented) := match press with
        | some pressInit => e.dispatchWith s target "keypress" pressInit
        | none => (s, false)
      Input.afterCancelable pressPrevented (fun s =>
        if summarySpace then
          if again || !focusedSummary s then s else
            e.setPointer s { (e.host s).pointer with spaceSummary := some target }
        else if escape then (e.dispatch s 0 "@close-request").1
        else if tab then
          -- No further focusable area: the key is left to the host (`keyDefault`), which moves
          -- the focus to its chrome (issue 1578).
          (match e.sequentialFocus s k.shift with
          | (s, true) => s
          | (s, false) => e.setPointer s { (e.host s).pointer with keyDefault := some true })
        else
          match Hosts.Dom.keyCommandOf (e.host s).dom k, Hosts.Dom.keyHost (e.host s).dom with
          | some (command, value), some host =>
            let inputType := L4Factoidal.DOM.Editing.inputTypeOf command
            let data := L4Factoidal.DOM.Editing.inputDataOf command value
            let (h, ix) := (e.host s).editRules
            let s := e.setHost s h
            let ranges := (Hosts.Dom.editTarget h.dom ix command value).toList
            let (s, prevented) := e.dispatchWith s host "beforeinput" (inputInit inputType data ranges)
            Input.afterCancelable prevented (fun s =>
              let h := e.host s
              let ds := h.dom
              let h := { h with dom := emptyDomHost }
              let (dom, ok, ev) := Hosts.Dom.editKey ds ix command value
              let s := e.setHost s { h with dom, reads := h.reads.wrote }
              match ok, ev with
              | true, some (at_, it, d) => (e.dispatchWith s at_ "input" (inputInit it d)).1
              | _, _ => s) s
          | _, _ =>
            -- a caret key in a text control: the page's glue moves the control's selection
            -- (`@edit` with a `@caret` command, op 179); no `beforeinput` or `input` (issue 1578)
            match Hosts.Dom.caretKeyOf (e.host s).dom k with
            | some (control, command) => (e.dispatchWith s control "@edit" (editInit command "")).1
            | none =>
            match Hosts.Dom.textKeyOf (e.host s).dom k with
            | some (control, command, value) =>
              -- a text control: `beforeinput` at it, then the page's glue runs the command on
              -- its value and selection (`@edit`: `Editing.textEdit`, op 179) and fires `input`;
              -- a control that a listener hid (display: none on it or an ancestor) is not edited
              let inputType := L4Factoidal.DOM.Editing.inputTypeOf command
              let data := L4Factoidal.DOM.Editing.inputDataOf command value
              let (s, shown) := e.rendered s control
              if !shown then s else
              let (s, prevented) := e.dispatchWith s control "beforeinput" (inputInit inputType data [])
              Input.afterCancelable prevented (fun s =>
                let (s, shown) := e.rendered s control
                if !shown then s else (e.dispatchWith s control "@edit" (editInit command value)).1) s
            | none =>
              -- a key in a focused select picks an option (`selectKeyOf`; HTML §4.10.7 "pick an
              -- option"): `@pick`, where the prelude sets it and sends the select update notifications
              match Hosts.Dom.pickerKey (e.host s).dom k with
              | some dom => let h := e.host s; e.setHost s { h with dom }
              | none =>
              match Hosts.Dom.selectKeyOf (e.host s).dom k with
              | some (sel, o) => (e.dispatchWith s sel "@pick" (pickInit o)).1
              | none =>
              -- Enter (no modifier) in a field that has implicit submission (HTML §4.10.21.2,
              -- `DOM.FormControls.implicitSubmission`): a click at the form's default button, or
              -- the form submitted from itself (`@submit`, the prelude's submit steps)
              let plain := k.key == "Enter" && !k.shift && !k.ctrl && !k.alt && !k.cmd
              match (if plain then Hosts.Dom.implicitOf (e.host s).dom else none) with
              | some (.click b) => e.click s b
              | some (.submit f) => (e.dispatch s f "@submit").1
              | none =>
              let h := e.host s
              e.setHost s { h with dom := Hosts.Dom.caretMove h.dom k }) s) s
    (e.advance s (e.loop s).clock).1

/-! ### Low-level input events (`WebDriver.Actions.Low`) -/

/-- The layout of the page as it is now is made and kept when the kept one is not
current, so the reads of an input event share it with the scripts' reads after it. -/
def keepLayout (s : σ) : σ := e.setHost s (e.host s).measured.1

/-- The element and its ancestor elements, the element first; from a shadow root the
chain goes on at its host. -/
def chainOf (d : Arena) (n : Nat) : List Nat := Id.run do
  let mut out : Array Nat := #[]
  let mut k := n
  for _ in [0:d.size + 1] do
    if k ≥ d.size then break
    let node := d.get k
    if node.type == .element then out := out.push k
    match node.parent with
    | some p => k := p
    | none =>
      match (if d.isShadowRoot k then node.host else none) with
      | some host => k := host
      | none => break
  return out.toList

/-- The element under a viewport point: the topmost element of the layout's hit test
there (measure op 35, the answer of `document.elementFromPoint`; `Input.pointerTarget`
with no capture), else the document element. The page of a script session does not scroll;
a host that scrolls the page itself gives the scroll of the frame it shows
(`PointerState.shownScroll`), and the page point is the viewport point plus that scroll.
Without it a tap on a phone page that the person had scrolled hit the element at that point
of the page's top: a tap on the Settings pod field gave no focus
(https://github.com/danbri/factoidal-core/issues/1518). -/
def hitAt (s : σ) (x y : Int) : σ × Nat :=
  let s := e.keepLayout s
  let h := e.host s
  let d := h.dom.dom
  let x := x + h.pointer.shownScroll.1
  let y := y + h.pointer.shownScroll.2
  let hit : Option Nat :=
    if x < 0 || y < 0 || x ≥ 65536 || y ≥ 65536 then none
    else match h.reads.kept with
      | some (_, f) => (f (x.toNat * 65536 + y.toNat) 35 "").bind Input.hitOf
      | none => none
  -- HTML §6.3: "Hit-testing must act as if the 'pointer-events' CSS property were set to
  -- 'none'" on an inert node. Content outside the modal dialog that blocks the document is
  -- under that dialog's `::backdrop`, which covers the viewport and whose events target the
  -- dialog (HTML §4.11.5, "a pointer event that hits the ::backdrop pseudo element of a dialog
  -- will result in event having a target of the dialog element itself"); a node inert only
  -- by an `inert` attribute gives the event to the document element
  (s, match Input.pointerTarget none hit with
    | some n =>
      let el := elementOf d n
      let blk := L4Factoidal.DOM.Focus.blockingDialog d
      if !L4Factoidal.DOM.Focus.inert d blk el then el
      else match blk with
        | some b => if L4Factoidal.DOM.Focus.inert d none el then (d.documentElement 0).getD 0 else b
        | none => (d.documentElement 0).getD 0
    | none => (d.documentElement 0).getD 0)

/-- Dispatch the events of a plan (`Input.boundary`), each with the init of its related
target. -/
def firePlanned (s : σ) (init : Option Nat → String) (plan : List Input.Planned) : σ :=
  plan.foldl (fun s ev => (e.dispatchWith s ev.2.1 ev.1 (init ev.2.2)).1) s

/-- The touch event of a touch pointer (`WebDriver.Touch`): `touchstart` at the element
under a press, `touchmove` and `touchend` (`touchcancel`) at the element the touch started
on. A pointer that is not a touch, or a move of a touch that is not down, has none. -/
def touchEvent (s : σ) (phase : Actions.Phase) (pointerId : Nat) (hit : Nat) (x y : Int) (mods : Actions.Mods) : σ :=
  let p := (e.host s).pointer
  let fire := fun (s : σ) (surface : Touch.Surface) (type : String) (q : Touch.Point) =>
    let s := e.setPointer s { (e.host s).pointer with touches := surface }
    (e.dispatchWith s q.target type (Touch.init surface q.target q mods)).1
  match phase with
  | .down =>
    let q : Touch.Point := { id := pointerId, target := hit, x, y }
    fire s (p.touches.start q) "touchstart" q
  | .move =>
    match p.touches.move pointerId x y with
    | some (surface, q) => fire s surface "touchmove" q
    | none => s
  | .up =>
    match p.touches.finish pointerId x y with
    | some (surface, q) => fire s surface "touchend" q
    | none => s
  | .cancel =>
    match p.touches.finish pointerId x y with
    | some (surface, q) => fire s surface "touchcancel" q
    | none => s

/-- Process pending pointer capture (`Capture.process`): `lostpointercapture` and
`gotpointercapture` at their elements. -/
def processCapture (s : σ) (pointerId : Nat) (init : String) : σ :=
  let (c, evs) := (e.host s).pointer.capture.process pointerId
  let s := e.setPointer s { (e.host s).pointer with capture := c }
  evs.foldl (fun s ev => (e.dispatchWith s ev.2 ev.1 init).1) s

/-- The implicit release of pointer capture after `pointerup` or `pointercancel`
(`Capture.implicit`); the pointer, unless it is the mouse, is no longer active. -/
def releaseCapture (s : σ) (pointerId : Nat) (init : String) : σ :=
  let (c, evs) := (e.host s).pointer.capture.implicit pointerId
  let p := (e.host s).pointer
  let s := e.setPointer s { p with capture := c, active := p.active.filter (· != pointerId) }
  evs.foldl (fun s ev => (e.dispatchWith s ev.2 ev.1 init).1) s

/-! ### Drag and drop (HTML §6.11.5, decisions in `DOM.DragDrop`)

A press of the mouse's primary button on a draggable element arms a drag (`DragDrop.source`);
a move of `DragDrop.threshold` px or more from the press starts it with `dragstart`. Then each
move runs the steps of the processing model (`dragStep`), and the release ends it
(`dragFinish`). The drag data store is the prelude's; after each drag event the prelude answers
its `effectAllowed`, `dropEffect` and whether it has text (`dragEchoOp`). -/

/-- The point and buttons of a drag event. -/
structure DragAt where
  x : Int
  y : Int
  button : Int := 0
  buttons : Nat := 1
  mods : Actions.Mods := {}

/-- Fire the drag event `type` at `target` ("fire a DND event", HTML §6.11.5): its
`dropEffect` and the store's mode from `DragDrop`; `fresh` makes a new drag data store
(`dragstart`). The answer: the session, whether a listener canceled it, the prelude's echo. -/
def dragEvent (s : σ) (target : Nat) (type : String) (g : L4Factoidal.DOM.DragDrop.Drag) (at_ : DragAt)
    (fresh : Bool := false) (related : Option Nat := none) : σ × Bool × L4Factoidal.DOM.DragDrop.Echo :=
  let s := e.setPointer s { (e.host s).pointer with dragEcho := "" }
  let items := if fresh then L4Factoidal.DOM.DragDrop.initialItems (e.host s).dom.dom g.source else []
  let init := Input.dragInit at_.x at_.y at_.button at_.buttons at_.mods (L4Factoidal.DOM.DragDrop.mode type)
    (L4Factoidal.DOM.DragDrop.eventDropEffect type g) fresh related items
  let (s, canceled) := e.dispatchWith s target type init
  (s, canceled, L4Factoidal.DOM.DragDrop.Echo.parse (e.host s).pointer.dragEcho)

/-- One step of the drag-and-drop processing model (HTML §6.11.5, "every 350ms ... and when
the pointer moves") with the pointer over `hit`: `drag` at the source node (canceled: the
current drag operation is "none" and the step ends); when the element under the pointer is
not the current target element, `dragenter` at it (related target: the previous one) and
`dragleave` at the previous one (related target: the new one), and it becomes the current
target element (the module text of `DOM.DragDrop` says why); then `dragover` at the current
target element, and the current drag operation from it. -/
def dragStep (s : σ) (g : L4Factoidal.DOM.DragDrop.Drag) (hit : Nat) (at_ : DragAt) : σ × L4Factoidal.DOM.DragDrop.Drag :=
  let (s, canceled, _) := e.dragEvent s g.source "drag" g at_
  if canceled then (s, { g with op := "none" }) else
  let (s, g) :=
    if g.current == some hit then (s, g) else
    let prev := g.current
    let (s, _, _) := e.dragEvent s hit "dragenter" g at_ (related := prev)
    let s := match prev with
      | some p => (e.dragEvent s p "dragleave" g at_ (related := some hit)).1
      | none => s
    (s, { g with current := some hit })
  let (s, canceled, echo) := e.dragEvent s hit "dragover" g at_
  let d := (e.host s).dom.dom
  let op :=
    if canceled then L4Factoidal.DOM.DragDrop.operation g.effectAllowed echo.dropEffect
    else if g.hasText && L4Factoidal.DOM.DragDrop.acceptsText d hit then
      L4Factoidal.DOM.DragDrop.textOperation g.effectAllowed g.kind
    else "none"
  (s, { g with op })

/-- The end of a drag (HTML §6.11.5, "Otherwise, if the user ended the drag-and-drop
operation"): with a current target element and a drag operation other than "none" and `drop`
true, `drop` at the target (canceled: the operation is the `dropEffect` the page left; not
canceled: a text control that accepts the text gets it inserted, "@drop-text"); otherwise `dragleave` at the target. Then
`dragend` at the source node with the operation. A drop that no listener canceled keeps the
operation that `dragover` chose, as the engines do (HTML says "none"; WPT `drop/030.html`). -/
def dragFinish (s : σ) (g : L4Factoidal.DOM.DragDrop.Drag) (at_ : DragAt) (drop : Bool) : σ :=
  let (s, g) := match g.current with
    | some t =>
      if drop && g.op != "none" then
        let (s, canceled, echo) := e.dragEvent s t "drop" g at_
        if canceled then (s, { g with op := echo.dropEffect })
        else if g.hasText && L4Factoidal.DOM.DragDrop.acceptsText (e.host s).dom.dom t then
          ((e.dispatch s t "@drop-text").1, g)
        -- HTML §6.11.5 resets the operation to "none" here; Chrome, Firefox and WebKit keep
        -- the operation that `dragover` chose, and WPT `drop/030.html` requires it at `dragend`
        else (s, g)
      else ((e.dragEvent s t "dragleave" g at_).1, { g with op := "none" })
    | none => (s, { g with op := "none" })
  (e.dragEvent s g.source "dragend" g at_).1

/-- The drag starts (HTML §6.11.5 steps 1 to 6): `dragstart` at the source node, with a new
drag data store in read/write mode. Canceled: no drag (the session after `dragstart`, and
`false`: the move stays an ordinary move). Else the pointer's event stream is suppressed (Pointer Events 3 §11.1
"suppressing a pointer event stream": `pointercancel`, then `pointerout` and `pointerleave`)
and the first step runs at `hit`. -/
def dragBegin (s : σ) (src : Nat) (hit : Nat) (at_ : DragAt) (pointerInit : Option Nat → String) : σ × Bool :=
  let d := (e.host s).dom.dom
  let g : L4Factoidal.DOM.DragDrop.Drag := { source := src, kind := L4Factoidal.DOM.DragDrop.kindOf d src }
  let (s, canceled, echo) := e.dragEvent s src "dragstart" g at_ (fresh := true)
  if canceled then (e.setPointer s { (e.host s).pointer with drag := .idle }, false) else
  let g := { g with effectAllowed := echo.effectAllowed, hasText := echo.hasText }
  let p := (e.host s).pointer
  let over := p.over.getD src
  let s := (e.dispatchWith s over "pointercancel" (pointerInit none)).1
  let s := e.releaseCapture s 1 (pointerInit none)
  let s := e.firePlanned s pointerInit (Input.boundary "pointer" (some (chainOf (e.host s).dom.dom over)) none)
  let s := e.setPointer s { (e.host s).pointer with over := none, drag := .dragging g }
  let (s, g) := e.dragStep s g hit at_
  (e.setPointer s { (e.host s).pointer with drag := .dragging g }, true)

/-- A pointer event at a viewport point (Pointer Events 3, UI Events §5): first the
boundary events of the element now under the pointer; then
- a move: `pointermove`, and `mousemove` for a mouse or pen unless its press was canceled;
- a press: `pointerdown` when no button was held (else `pointermove`, Pointer Events 3
  §4.1.1.2 chorded buttons); when that was not canceled, `mousedown`; when that was not
  canceled, the focus moves to the focusable area at the press; `contextmenu` for the
  secondary button;
- a release: `pointerup` when no button stays held (else `pointermove`), `mouseup` unless
  the press was canceled, then `click` (primary button) or `auxclick` at the common
  ancestor of the press and the release, and `dblclick` after the second click of a pair;
  a touch then leaves (`pointerout`, `pointerleave`);
- a cancel: `pointercancel`, and the pointer leaves.
A touch pointer also fires its touch events (`touchEvent`) after its pointer event.
`detail` is the click count. -/
def lowPointer (s : σ) (phase : Actions.Phase) (type : Actions.PointerType) (pointerId : Nat) (x y : Int)
    (button : Int) (buttons : Nat) (mods : Actions.Mods) (props : Actions.Props) : σ :=
  let s := (e.advance s (e.loop s).clock).1
  let (s, under) := e.hitAt s x y
  let mouse := type != Actions.PointerType.touch
  let init := fun (detail : Nat) (related : Option Nat) =>
    Input.pointerInit type pointerId x y button buttons mods props detail related
  let at_ : DragAt := { x, y, button, buttons, mods }
  -- a drag in progress (HTML §6.11.5): the pointer's own events are suppressed until it ends
  match (e.host s).pointer.drag, phase with
  | .dragging g, .move =>
    let (s, g) := e.dragStep s g under at_
    (e.advance (e.setPointer s { (e.host s).pointer with drag := .dragging g }) (e.loop s).clock).1
  | .dragging g, .up =>
    if buttons != 0 then (e.advance s (e.loop s).clock).1 else
    let s := e.dragFinish s g at_ true
    -- after the drag, the release is a `mouseup` at the element under the pointer, as Chrome
    -- and Firefox give it (WPT `interactiveelements/draggable_button.html` waits for it)
    let s := (e.dispatchWith s under "mouseup" (init 1 none)).1
    let s := e.setPointer s { (e.host s).pointer with drag := .idle, pressed := none, canceled := false }
    (e.advance s (e.loop s).clock).1
  | .dragging g, .cancel =>
    let s := e.dragFinish s g at_ false
    let s := e.setPointer s { (e.host s).pointer with drag := .idle, pressed := none, canceled := false }
    (e.advance s (e.loop s).clock).1
  | .dragging _, .down => (e.advance s (e.loop s).clock).1
  | _, _ =>
  -- pointer capture (§10.3): the pending capture is processed before the event, and a
  -- captured pointer's events go to its capture target
  let s := e.processCapture s pointerId (init 0 none)
  let hit := (e.host s).pointer.capture.target pointerId under
  -- a pointer other than the mouse is active from its press to its release
  let s := if pointerId == 1 then s else match phase with
    | .down => e.setPointer s { (e.host s).pointer with active := pointerId :: ((e.host s).pointer.active.filter (· != pointerId)) }
    | _ => s
  let d := (e.host s).dom.dom
  let p := (e.host s).pointer
  let prev := p.over.map (chainOf d)
  let next := chainOf d hit
  let plan := Input.boundary "pointer" prev (some next) ++ (if mouse then Input.boundary "mouse" prev (some next) else [])
  let s := e.firePlanned s (init 0) plan
  let s := e.setPointer s { (e.host s).pointer with over := some hit }
  let s := match phase with
    | .move =>
      let s := (e.dispatchWith s hit "pointermove" (init 0 none)).1
      if !mouse then e.touchEvent s .move pointerId hit x y mods
      else
      let s := if p.pressed.isSome && p.canceled then s else (e.dispatchWith s hit "mousemove" (init 0 none)).1
      -- an armed press starts a drag once the pointer is past the threshold (`DragDrop.beyond`)
      match (e.host s).pointer.drag with
      | .armed src x0 y0 =>
        if !L4Factoidal.DOM.DragDrop.beyond x0 y0 x y then s else
        (e.dragBegin s src under at_ (init 0)).1
      | _ => s
    | .down =>
      let b := button.toNat
      let now := (e.loop s).clock
      let count := Input.clickCount p.last now x y b
      -- every touch is a pointer of its own: its press is always its first button
      let first := p.pressed.isNone || !mouse
      let (s, canceled) :=
        if first then e.dispatchWith s hit "pointerdown" (init count none)
        else ((e.dispatchWith s hit "pointermove" (init count none)).1, p.canceled)
      let press : Input.LastPress := { time := now, x, y, button := b, count }
      let s := e.setPointer s { (e.host s).pointer with pressed := some hit, canceled := canceled, last := some press }
      let (s, downCanceled) := if !mouse || canceled then (s, true) else
          let (s, downCanceled) := e.dispatchWith s hit "mousedown" (init count none)
          -- the default action of the press: the focusable area there takes the focus, else
          -- the focused element loses it (`DOM.Focus.pressTarget`; "@focus" is not an event
          -- but the prelude's focus update steps)
          (Input.afterCancelable downCanceled (fun s =>
            e.listBoxPress (e.dispatch s hit "@focus").1 hit (b == 0) (init count none)) s, downCanceled)
      -- a press of the mouse's primary button that `mousedown` left alone may start a drag
      -- (`DragDrop.source`; HTML §6.11.5)
      let src := if type == Actions.PointerType.mouse && b == 0 && first && !downCanceled then
          L4Factoidal.DOM.DragDrop.source (e.host s).dom.dom hit else none
      let armed : L4Factoidal.DOM.DragDrop.Phase := match src with
        | some n => .armed n x y
        | none => .idle
      let s := e.setPointer s { (e.host s).pointer with drag := armed }
      let s := if mouse then s else e.touchEvent s .down pointerId hit x y mods
      if b == 2 then (e.dispatchWith s hit "contextmenu" (init 0 none)).1 else s
    | .up =>
      let b := button.toNat
      let count := match p.last with
        | some l => l.count
        | none => 1
      let last := buttons == 0
      let s := (e.dispatchWith s hit (if last || !mouse then "pointerup" else "pointermove") (init count none)).1
      -- implicit release of pointer capture after `pointerup` (§10.4)
      let s := if last || !mouse then e.releaseCapture s pointerId (init 0 none) else s
      let s := if mouse then s else e.touchEvent s .up pointerId hit x y mods
      let s := if !mouse then s else
        Input.afterCancelable p.canceled (fun s => (e.dispatchWith s hit "mouseup" (init count none)).1) s
      let s := match p.pressed with
        | some pressed =>
          let at_ := commonAncestor (e.host s).dom.dom pressed hit
          -- A tap of a touch or pen pointer: the focus moves before the click, as the default
          -- action of the compatibility `mousedown` that browsers fire after the tap (Touch
          -- Events §8, Pointer Events §11 "compatibility mouse events"; not when `pointerdown`
          -- was canceled). Without it a tap on a text control of a phone page gave it no focus
          -- and no keyboard (issue https://github.com/danbri/factoidal-core/issues/1473).
          let s := if mouse || p.canceled then s else (e.dispatch s at_ "@focus").1
          let s := (e.dispatchWith s at_ (Input.clickType b) (init count none)).1
          if b == 0 && count % 2 == 0 then (e.dispatchWith s at_ "dblclick" (init count none)).1 else s
        | none => s
      let held : Option Nat := if last then none else p.pressed
      let dragAfter : L4Factoidal.DOM.DragDrop.Phase := if last then .idle else (e.host s).pointer.drag
      let s := e.setPointer s { (e.host s).pointer with pressed := held, canceled := !last && p.canceled, drag := dragAfter }
      if mouse then s else
        let s := e.firePlanned s (init 0) (Input.boundary "pointer" (some (chainOf (e.host s).dom.dom hit)) none)
        e.setPointer s { (e.host s).pointer with over := none }
    | .cancel =>
      let s := (e.dispatchWith s hit "pointercancel" (init 0 none)).1
      let s := e.releaseCapture s pointerId (init 0 none)
      let s := if mouse then s else e.touchEvent s .cancel pointerId hit x y mods
      let s := e.firePlanned s (init 0) (Input.boundary "pointer" (some (chainOf (e.host s).dom.dom hit)) none)
      e.setPointer s { (e.host s).pointer with pressed := none, canceled := false, pending := none, over := none, drag := .idle }
  (e.advance s (e.loop s).clock).1

/-- A wheel turned at a viewport point: `wheel` at the element there. The page of a
script session does not scroll, so the event has no default action. -/
def lowWheel (s : σ) (x y dx dy : Int) (mods : Actions.Mods) : σ :=
  let s := (e.advance s (e.loop s).clock).1
  let (s, hit) := e.hitAt s x y
  let s := (e.dispatchWith s hit "wheel" (Input.wheelInit x y dx dy mods)).1
  (e.advance s (e.loop s).clock).1

/-- A key goes down or up (`key`), with `keypress` for a key that has a character. -/
def lowKey (s : σ) (down : Bool) (data : Keys.KeyData) (mods : Actions.Mods) (again : Bool) : σ :=
  e.key s (!down) (Input.keyInit data mods again)
    { key := data.key, shift := mods.shift, ctrl := mods.ctrl, alt := mods.alt, cmd := mods.cmd }
    ((Input.keypressChar data.key mods).map fun c => Input.keyInit data mods again (some c)) again

/-- One low-level input event as the DOM events of the user. -/
def dispatchLow (s : σ) (low : Actions.Low) : σ :=
  -- HTML §6.4.1: an activation triggering input event gives the window user activation before
  -- it is dispatched; the page's close watcher manager is told (`@activation`, HTML §6.10.2
  -- "notify the close watcher manager about user activation")
  let s := if L4Factoidal.WebDriver.Input.activates low then (e.dispatch s 0 "@activation").1 else s
  match low with
  | .key down data mods again => e.lowKey s down data mods again
  | .pointer phase type pointerId x y button buttons mods props =>
    e.lowPointer s phase type pointerId x y button buttons mods props
  | .wheel x y dx dy mods => e.lowWheel s x y dx dy mods

/-- What a step of WebDriver's actions reads of the page: the viewport, and with
`layout` the in-view centre point of an element reference (`resolve` finds its node)
from its box in the layout (measure op 17), which is then made and kept. -/
def inputEnv (resolve : Arena → String → Option Nat) (s : σ) (layout : Bool) : σ × Actions.Env :=
  let s := if layout then e.keepLayout s else s
  let h := e.host s
  let width := h.reads.width
  let height := h.reads.height
  let boxes : Option (Nat → Nat → Option String) := if layout then h.reads.kept.map (fun k => fun n op => k.2 n op "") else none
  let d := h.dom.dom
  let centre : String → Option (Int × Int) := fun ref =>
    match boxes, resolve d ref with
    | some f, some node =>
      ((f node 17).bind Input.boxOf).map fun b => Actions.inViewCentre width height b.1 b.2.1 b.2.2.1 b.2.2.2
    | _, _ => none
  (s, { width := width, height := height, centre := centre })

/-- The engine as the driver of WebDriver's actions (`Actions.perform`): each low-level
event is dispatched as above, and a tick's duration moves the clock. -/
def inputDriver (resolve : Arena → String → Option Nat) : Actions.Driver σ :=
  let wait : σ → Nat → σ := fun s ms => if ms == 0 then s else (e.advance s ((e.loop s).clock + ms)).1
  { env := e.inputEnv resolve, dispatch := e.dispatchLow, wait := wait }

/-- The viewport moved: reads lay out again, and `resize` at the window when it changed. -/
def resize (s : σ) (width height : Nat) : σ :=
  let r := (e.host s).reads
  if r.width == width && r.height == height then s else
  let s := e.setHost s { e.host s with reads := { r with width, height, kept := none } }
  (e.dispatch s windowId "resize").1

end Engine

end L4Factoidal.WasmVM.Hosts.PageEvents
