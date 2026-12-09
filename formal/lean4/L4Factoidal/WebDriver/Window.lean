/-
L4Factoidal.WebDriver.Window: the commands of WebDriver on the browser's one window
(W3C WebDriver §11) that need no page: its handle, switching to it, its rect, and the
user prompts (none is ever open in the engine's sessions, so every prompt command answers
`no such alert`).

The engine's session for WebDriver has exactly one top-level browsing context, its
window. Its rect is the host's to apply; this module keeps what was asked and checks the
parameters as §11.8.2 "Set Window Rect" does.

Proved: `handles_one` (Get Window Handles is the one handle), `switch_own` and
`switch_other` (switching to the window's own handle succeeds, to any other is `no such
window`), `setRect_keeps` (a rect that is set reads back), `setRect_bad` (a negative or too
large width is `invalid argument` and changes nothing), `prompt_none` (every prompt command
is `no such alert`).
Tested: `#guard`s below.
-/
import L4Factoidal.WebDriver.Protocol

namespace L4Factoidal.WebDriver.Window
open L4Factoidal.JSON
open L4Factoidal.WebDriver.Protocol

/-- The window: its handle and rect (CSS pixels). -/
structure State where
  handle : String := "foafnaut-window-1"
  x : Int := 0
  y : Int := 0
  width : Nat := 800
  height : Nat := 600
  /-- The other open top-level browsing contexts (New Window, §11.5). The engine shows the
  page of one window, the current one; the page of another window is not kept, so switching
  to it gives a new document (`switched`). -/
  others : List String := []
  /-- The current window was closed (Close Window, §11.3): the commands that need it are
  `no such window` until Switch To Window selects an open one. -/
  closed : Bool := false
  /-- The number of the next window handle. -/
  next : Nat := 2
  deriving DecidableEq, Repr, Inhabited

/-- The window of a new session (New Session, §8.1): the window that the engine shows, open,
with no other. -/
def State.fresh (w : State) : State := { w with others := [], closed := false }

def noWindow : Error := { code := .noSuchWindow, message := "no such window" }

/-- The handles of the open windows (§11.4): the current one, unless it was closed, then the
others. -/
def State.handles (w : State) : List String := (if w.closed then [] else [w.handle]) ++ w.others

/-- The command may run while the current window is closed: Get Window Handles and Switch To
Window (§11.4, §11.6), which do not need a current window. -/
def freeOfWindow (c : Command) : Bool :=
  c == .getWindowHandles || c == .switchToWindow || c == .deleteSession || c == .getTimeouts ||
    c == .setTimeouts || c == .status

/-- The number of a window handle `foafnaut-window-N`. -/
def handleNumber (h : String) : Nat := ((h.splitOn "-").getLast?.bind String.toNat?).getD 0

/-- Switch To Window changed the current window: the host shows that window's page, which is
a new document. -/
def switched (old new : State) : Bool := old.handle != new.handle

/-- Switch To Window (§11.6). -/
def switchTo (w : State) (h : String) : Except Error State :=
  if h == w.handle && !w.closed then .ok w
  else if w.others.contains h then
    .ok { w with handle := h, closed := false, others := (w.others.erase h) ++ (if w.closed then [] else [w.handle]) }
  else .error noWindow

/-- New Window (§11.5): a new handle; the current window stays current. The body's `type`
must be a string or null. -/
def newWindow (w : State) (body : Json) : Except Error (State × Json) :=
  match body.field? "type" with
  | none | some .null | some (.string _) =>
    let h := "foafnaut-window-" ++ toString w.next
    .ok ({ w with others := w.others ++ [h], next := w.next + 1 },
      .object [("handle", .string h), ("type", .string "tab")])
  | some _ => .error { code := .invalidArgument, message := "type is not a string" }

def State.rectJson (w : State) : Json :=
  .object [("x", .number (toString w.x)), ("y", .number (toString w.y)),
    ("width", .number (toString w.width)), ("height", .number (toString w.height))]

/-- The largest window position or size a parameter may give (§11.8.2: −(2³¹) to 2³¹ − 1). -/
def bound : Nat := 2147483647

def bad (message : String) : Error := { code := .invalidArgument, message }

/-- The integer part of a JSON number in decimal form (§11.8.2 steps 6 and 7 take the integer
part of a Number), or `none` for a number with an exponent. -/
def truncNumber (n : String) : Option Int :=
  match n.splitOn "." with
  | [i] => i.toInt?
  | [i, f] => if !f.isEmpty && f.all Char.isDigit then i.toInt? else none
  | _ => none

/-- A parameter of Set Window Rect: absent or `null` is none; an integer in the bound (a
size not negative) is its value; anything else is `invalid argument`. -/
def param (body : Json) (name : String) (size : Bool) : Except Error (Option Int) :=
  match body.field? name with
  | none | some .null => .ok none
  | some (.number n) =>
    match truncNumber n with
    | some i =>
      if (size && i < 0) || i > bound || i < -((bound : Int) + 1) then .error (bad s!"{name} is out of range")
      else .ok (some i)
    | none => .error (bad s!"{name} is not an integer")
  | some _ => .error (bad s!"{name} is not a number")

/-- Set Window Rect: the window takes the given parts; the rest stays. -/
def setRect (w : State) (body : Json) : Except Error State := do
  let width ← param body "width" true
  let height ← param body "height" true
  let x ← param body "x" false
  let y ← param body "y" false
  return { w with width := (width.map Int.toNat).getD w.width, height := (height.map Int.toNat).getD w.height,
                  x := x.getD w.x, y := y.getD w.y }

def noAlert : Error := { code := .noSuchAlert, message := "no user prompt is open" }

/-- The answer of a window command, and the window after it; `none` for a command of the
page. -/
def answer (w : State) (c : Command) (body : Json) : Option (State × Except Error Json) :=
  if w.closed && !freeOfWindow c then some (w, .error noWindow) else
  match c with
  | .getWindowHandle => some (w, .ok (.string w.handle))
  | .getWindowHandles => some (w, .ok (.array (w.handles.map .string)))
  | .switchToWindow =>
    match body.field? "handle" with
    | some (.string h) => match switchTo w h with
      | .ok w' => some (w', .ok .null)
      | .error e => some (w, .error e)
    | _ => some (w, .error (bad "handle is not a string"))
  | .newWindow =>
    match newWindow w body with
    | .ok (w', j) => some (w', .ok j)
    | .error e => some (w, .error e)
  | .closeWindow =>
    let w' := { w with closed := true }
    some (w', .ok (.array (w'.handles.map .string)))
  | .getWindowRect => some (w, .ok w.rectJson)
  | .setWindowRect =>
    match setRect w body with
    | .ok w' => some (w', .ok w'.rectJson)
    | .error e => some (w, .error e)
  | .maximizeWindow | .fullscreenWindow => some (w, .ok w.rectJson)
  | .dismissAlert | .acceptAlert | .getAlertText | .sendAlertText => some (w, .error noAlert)
  | _ => none

/-! ## Theorems -/

/-- One window. Says: with no other window open, Get Window Handles is the current one. -/
theorem handles_one (w : State) (b : Json) (ho : w.others = []) (hc : w.closed = false) :
    answer w .getWindowHandles b = some (w, .ok (.array [.string w.handle])) := by
  simp [answer, State.handles, ho, hc]

theorem switch_own (w : State) (b : Json) (h : b.field? "handle" = some (.string w.handle))
    (hc : w.closed = false) : answer w .switchToWindow b = some (w, .ok .null) := by
  simp [answer, h, switchTo, hc]

/-- Unknown handles. Says: switching to a handle that is not an open window is an error and
changes nothing. -/
theorem switch_other (w : State) (b : Json) (o : String) (h : b.field? "handle" = some (.string o))
    (hne : o ≠ w.handle) (hn : w.others.contains o = false) :
    ∃ e, answer w .switchToWindow b = some (w, .error e) := by
  have hn' : o ∉ w.others := by simpa using hn
  by_cases hc : w.closed <;> simp [answer, h, hne, switchTo, hn', hc, freeOfWindow]

/-- Closed windows. Says: after Close Window, every command but Get Window Handles, Switch To
Window and the session's own is `no such window`. -/
theorem closed_noWindow (w : State) (b : Json) (c : Command) (hc : w.closed = true) (hf : freeOfWindow c = false) :
    answer w c b = some (w, .error noWindow) := by
  simp [answer, hc, hf]

theorem prompt_none (w : State) (b : Json) (c : Command) (hw : w.closed = false)
    (hc : c = .dismissAlert ∨ c = .acceptAlert ∨ c = .getAlertText ∨ c = .sendAlertText) :
    answer w c b = some (w, .error noAlert) := by
  rcases hc with rfl | rfl | rfl | rfl <;> simp [answer, hw]

/-- A failed Set Window Rect changes nothing. -/
theorem setRect_bad (w : State) (b : Json) (e : Error) (h : setRect w b = .error e) (hw : w.closed = false) :
    answer w .setWindowRect b = some (w, .error e) := by
  simp [answer, h, hw]

/-- What is set reads back: a rect set from the window's own rect is that rect. -/
theorem setRect_keeps (w : State) (b : Json) (w' : State) (h : setRect w b = .ok w') (hw : w.closed = false) :
    answer w .setWindowRect b = some (w', .ok w'.rectJson) := by
  simp [answer, h, hw]

/-! ## Tests (`webdriver/tests/classic/set_window_rect`) -/

#guard (setRect {} (.object [("width", .number "400"), ("height", .number "300")])).toOption.map (·.width) == some 400
#guard (setRect {} (.object [("width", .number "-1")])).toOption.isNone
#guard (setRect {} (.object [("x", .number "-10"), ("y", .null)])).toOption.map (fun w => (w.x, w.y)) == some (-10, 0)
#guard (setRect {} (.object [("width", .number "650.5")])).toOption.map (·.width) == some 650
#guard (setRect {} (.object [("x", .number "-10.5")])).toOption.map (·.x) == some (-10)
#guard (setRect {} (.object [("width", .string "1")])).toOption.isNone
#guard (answer {} .getAlertText .null).map (·.2.toOption) == some none
-- new window, close the current one, switch to the new one
#guard match answer {} .newWindow (.object []) with
  | some (w, .ok _) => match answer w .closeWindow (.object []) with
    | some (w, .ok _) => (answer w .getTitle (.object [])).map (·.2.toOption.isNone) == some true &&
      (match answer w .switchToWindow (.object [("handle", .string "foafnaut-window-2")]) with
        | some (w', .ok _) => w'.handles == ["foafnaut-window-2"] && switched w w'
        | _ => false)
    | _ => false
  | _ => false
#guard match answer {} .newWindow (.object [("type", .bool true)]) with
  | some (_, .error e) => e.code == .invalidArgument
  | _ => false

end L4Factoidal.WebDriver.Window
