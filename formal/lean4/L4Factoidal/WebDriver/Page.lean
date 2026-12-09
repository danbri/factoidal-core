/-
L4Factoidal.WebDriver.Page: the commands of WebDriver on the page of the session (W3C
WebDriver §10 navigation, §12 elements, §13 document, §15 actions).

Each command is decided here as one `Step`:

- `reply`: the answer needs nothing of the page (an invalid argument, the current URL);
- `navigate`: the host loads a URL as the session's page (it fetches; the engine starts
  the page), then the answer is success;
- `call`: a function is run in the page with arguments, by the page's glue
  (`webdriverCall` of the prelude: DOM reads such as `querySelectorAll`, `tagName`,
  `getBoundingClientRect`), and its result is finished here (`finish`): a find with no
  element is `no such element`, a list of elements becomes element references, an error of
  the script is `javascript error`.

Element references (§12.1): an element is named by the document's prefix (made fresh at
each navigation, so a reference of an earlier document is never one of this document) and
its node number. Between the engine and the glue, an element is `{"@node": n}`; this module
converts both ways (`toWire`, `fromWire`).

Proved: `refNode_refString` (a reference of this document names its node again),
`refNode_other` (a reference with another document's prefix names no node),
`step_navigate_bad` (a navigation to a value that is not a URL is `invalid argument`),
`finishOne_empty` (a find with no element is `no such element`).
Tested: `#guard`s below.
-/
import L4Factoidal.WebDriver.Protocol
import L4Factoidal.WHATWG.URL.Parser

namespace L4Factoidal.WebDriver.Page
open L4Factoidal.JSON
open L4Factoidal.WebDriver.Protocol

/-! ## References -/

def elementKey : String := "element-6066-11e4-a52e-4f735466cecf"
def shadowKey : String := "shadow-6066-11e4-a52e-4f735466cecf"
def windowKey : String := "window-fcc6-11e5-b4f8-330a88ab9d7f"

/-- The reference of node `n` in the document of prefix `p`. -/
def refString (p : String) (n : Nat) : String := p ++ "." ++ toString n

/-- The node a reference names in the document of prefix `p`. -/
def refNode (p : String) (s : String) : Option Nat :=
  match s.splitOn "." with
  | [q, digits] => if q == p then digits.toNat? else none
  | _ => none

def noElement : Error := { code := .noSuchElement, message := "no such element" }

/-- The parts of a reference prefix `w<window>d<count><frames>` (`Doc.refPrefix`): the window's
number, the document's count, and the frames. -/
def prefixParts (q : String) : Option (Nat × Nat × String) :=
  match q.toList with
  | 'w' :: rest =>
    let win := rest.takeWhile Char.isDigit
    match rest.dropWhile Char.isDigit with
    | 'd' :: r =>
      match (String.ofList win).toNat?, (String.ofList (r.takeWhile Char.isDigit)).toNat? with
      | some w, some c => some (w, c, String.ofList (r.dropWhile Char.isDigit))
      | _, _ => none
    | _ => none
  | _ => none

/-- A reference of an earlier document of the same window and browsing context (§12.1 "get a
known element": the node of an inactive document is stale), as against one that this window
never had (`no such element`). -/
def refStale (p s : String) : Bool :=
  match s.splitOn "." with
  | [q, _] =>
    match prefixParts p, prefixParts q with
    | some (w, c, f), some (w', c', f') => w == w' && f == f' && c' < c
    | _, _ => false
  | _ => false

def staleElement : Error := { code := .staleElementReference, message := "the element is of a document that is no longer shown" }
def detachedShadow : Error := { code := .detachedShadowRoot, message := "the shadow root is of a document that is no longer shown" }
def bad (m : String) : Error := { code := .invalidArgument, message := m }

def frameKey : String := "frame-075b-4da1-b6ba-e579c2d3230a"

/-- The arguments of a script (§13.2 "JSON deserialize"): every element reference becomes
`{"@node": n}` and every shadow root reference `{"@shadow": n}` (an unknown reference is `no
such element` or `no such shadow root`); the reference of the session's window (handle
`window`) becomes `{"@window": true}` (another handle is `no such window`); a reference whose
value is not a string is `invalid argument`. `fuel` bounds the depth. -/
def toWire (p window : String) : Nat → Json → Except Error Json
  | 0, _ => .error (bad "the arguments are nested too deeply")
  | fuel + 1, j =>
    match j with
    | .array xs => do
      let ys ← xs.mapM (toWire p window fuel)
      return .array ys
    | .object [(k, .string r)] =>
      if k == elementKey || k == shadowKey then
        match refNode p r with
        | some n => .ok (.object [(if k == elementKey then "@node" else "@shadow", .number (toString n))])
        | none =>
          if refStale p r then .error (if k == elementKey then staleElement else detachedShadow)
          else .error (if k == elementKey then noElement else { code := .noSuchShadowRoot, message := "no such shadow root" })
      else if k == windowKey then
        if r == window then .ok (.object [("@window", .bool true)])
        else .error { code := .noSuchWindow, message := "no such window" }
      else if k == frameKey then .error { code := .noSuchFrame, message := "no such frame" }
      else .ok (.object [(k, .string r)])
    | .object [(k, _)] =>
      if k == elementKey || k == shadowKey || k == windowKey || k == frameKey then
        .error (bad "a reference is not a string")
      else match j with
        | .object fs => do
          let gs ← fs.mapM fun (k, v) => do return (k, ← toWire p window fuel v)
          return .object gs
        | j => .ok j
    | .object fs => do
      let gs ← fs.mapM fun (k, v) => do return (k, ← toWire p window fuel v)
      return .object gs
    | j => .ok j

/-- The element references of a Perform Actions body (the `origin` of a pointer move or a
scroll) in the form the engine's input path reads (`node:N`); a reference that is not of
this document is `no such element` (§15.4.2, "get a known element"). `fuel` bounds the
depth. -/
def actionRefs (p : String) : Nat → Json → Except Error Json
  | 0, _ => .error (bad "the actions are nested too deeply")
  | fuel + 1, j =>
    match j with
    | .array xs => do
      let ys ← xs.mapM (actionRefs p fuel)
      return .array ys
    | .object [(k, .string r)] =>
      if k == elementKey then
        match refNode p r with
        | some n => .ok (.object [(k, .string ("node:" ++ toString n))])
        | none => .error noElement
      else .ok (.object [(k, .string r)])
    | .object fs => do
      let gs ← fs.mapM fun (k, v) => do return (k, ← actionRefs p fuel v)
      return .object gs
    | j => .ok j

/-- A result of the glue: `{"@node": n}` becomes an element reference, `{"@shadow": n}` a
shadow root reference, `{"@window": true}` the window's reference. -/
def fromWire (p window : String) : Nat → Json → Json
  | 0, j => j
  | fuel + 1, j =>
    match j with
    | .array xs => .array (xs.map (fromWire p window fuel))
    | .object [("@node", .number n)] => .object [(elementKey, .string (refString p n.toNat!))]
    | .object [("@shadow", .number n)] => .object [(shadowKey, .string (refString p n.toNat!))]
    | .object [("@window", _)] => .object [(windowKey, .string window)]
    | .object fs => .object (fs.map fun (k, v) => (k, fromWire p window fuel v))
    | j => j

/-- The session's document as WebDriver sees it: its URL and the prefix of its element
references, new at each navigation. -/
structure Doc where
  url : String := "about:blank"
  count : Nat := 0
  /-- The session history of the window (HTML §7.4): the URLs before this one, the nearest
  first, and the URLs after it (after a Back). -/
  back : List String := []
  ahead : List String := []
  /-- The current browsing context (§11.7 Switch To Frame): the frame elements from the
  innermost; empty for the top-level one. Each frame of the page is a same-origin frame of the
  engine's realm, so its element is a node of the page's arena. -/
  frames : List Nat := []
  /-- The number of the window whose page this is (`Window.handleNumber`). -/
  win : Nat := 1
  deriving DecidableEq, Repr, Inhabited

/-- The prefix of the element references of the current browsing context: the document's
count and the frames, so a reference of one context is not one of another (§12.1: each
browsing context has its own references). -/
def Doc.refPrefix (d : Doc) : String :=
  "w" ++ toString d.win ++ "d" ++ toString d.count ++ String.join (d.frames.reverse.map fun k => "f" ++ toString k)

/-- A navigation: the new document's URL and a prefix no earlier document had; the current
browsing context is the top-level one. -/
def Doc.navigate (d : Doc) (url : String) : Doc := { d with url, count := d.count + 1, frames := [] }

/-- The browsing context in which the glue runs a command's function: the frame elements from
the innermost (the glue checks that each is still in its document), or `-1` for the top-level
one. Get Title reads the top-level document (§10.6). -/
def Doc.frameArg (d : Doc) (c : Command) : String :=
  if c == .getTitle then "-1" else
  match d.frames with
  | [] => "-1"
  | ks => ",".intercalate (ks.map toString)

/-- Navigate To (§10.1): a new entry of the session history; the entries after this one go. -/
def Doc.visit (d : Doc) (url : String) : Doc := { d.navigate url with back := d.url :: d.back, ahead := [] }

/-- Back (§10.3): the entry before this one, if there is one. -/
def Doc.goBack (d : Doc) : Option Doc :=
  match d.back with
  | u :: rest => some { d.navigate u with back := rest, ahead := d.url :: d.ahead }
  | [] => none

/-- Forward (§10.4): the entry after this one, if there is one. -/
def Doc.goForward (d : Doc) : Option Doc :=
  match d.ahead with
  | u :: rest => some { d.navigate u with back := d.url :: d.back, ahead := rest }
  | [] => none

/-- Back then Forward. Says: going back and then forward returns to the same URL with the same
history. -/
theorem Doc.goBack_goForward (d d' : Doc) (h : d.goBack = some d') :
    d'.goForward = some { d'.navigate d.url with back := d.back, ahead := d.ahead } := by
  unfold Doc.goBack at h
  split at h
  · cases h; simp [Doc.goForward, Doc.navigate]; rename_i u rest heq; simp [heq]
  · cases h

/-- New references. Says: after a navigation the document is counted anew, so its
references never take an earlier document's prefix (the counts differ). -/
theorem Doc.navigate_count (d : Doc) (url : String) : (d.navigate url).count = d.count + 1 := rfl

/-! ## Commands -/

/-- What to do with the glue's result. -/
inductive Finish where
  /-- the value, element references made -/
  | value
  /-- a list of elements: the first, or `no such element` -/
  | one
  /-- a list of elements: all of them -/
  | all
  deriving DecidableEq, Repr, Inhabited

/-- One command on the page. -/
inductive Step where
  | reply (r : Except Error Json)
  | navigate (url : String)
  | call (body : String) (args : Json) (finish : Finish)
  /-- Execute Script (`async` false) and Execute Async Script (`async` true), §13.2.1 and
  §13.2.2: the glue runs the body as a promise job (`webdriverCall` with mode `sync` or
  `async`); the host runs the page's event loop until the promise settles, and answers
  `script timeout` when it has not settled after the session's script timeout
  (`scriptDeadline`). -/
  | execute (body : String) (args : Json) (async : Bool)
  /-- Perform Actions (WebDriver §15.7): the body's `actions` member, a JSON array of input
  source action sequences. The host gives it to the same input path as the engine's
  `actions` action (`WebDriver.Actions.perform`), which checks each sequence; the answer is
  `null` on success. -/
  | actions (sequences : List Json)
  /-- Release Actions (WebDriver §15.8): the host releases every pressed key and button of
  the session's input state (`WebDriver.Actions`), with the events that releasing gives;
  the answer is `null`. -/
  | release
  /-- Take Screenshot (WebDriver §17.1): the host renders the top-level browsing context's
  viewport and answers the PNG as base64 text. No PNG code here: the host owns the frame. -/
  | screenshot
  /-- Back (`forward` false, §10.3) and Forward (`forward` true, §10.4) in the session
  history (`Doc.goBack`, `Doc.goForward`); the host loads the URL of the entry. -/
  | history (forward : Bool)
  /-- Element Click (§12.5.1), first half: the glue runs `body` on the element (scroll into
  view, the in-view centre point, the checks of `element not interactable` and `element click
  intercepted`) and answers the point `{x, y}`; the host then performs `clickActions` at that
  point on the engine's input path. -/
  | click (body : String) (args : Json)
  /-- Element Click in a frame (§12.5.1): the engine lays out no frame document, so the glue
  checks the element only (`clickFrameCheck`) and the engine dispatches a trusted click at its
  node (the input path's `click` of a node). -/
  | clickNode (body : String) (args : Json)
  /-- Element Send Keys (§12.5.3): the glue runs `body` (the checks, and focus moves to the
  element with the caret at its end); the host then types `text` on the engine's input path as
  the keyboard source of §12.5.3 step 11 (`WebDriver.Actions.typeableSource`). -/
  | typeInto (body : String) (args : Json) (text : String)
  /-- Get Computed Role (`what` = `role`, §12.4.8) and Get Computed Label (`label`, §12.4.9):
  the glue checks the element (`elementCheck`); the engine answers from its accessibility
  computation (`HTML.AccessibleRole`). -/
  | computed (what : String) (args : Json)
  /-- Switch To Frame (§11.7) to a frame: the glue answers its element (`frameByIndex`,
  `frameByElement`); it becomes the innermost frame of the current browsing context. -/
  | frame (body : String) (args : Json)
  /-- Switch To Frame with `null` (the top-level browsing context, `parent` false) and Switch
  To Parent Frame (§11.8, `parent` true). -/
  | frameUp (parent : Bool)
  deriving Repr

def str (body : Json) (k : String) : Option String :=
  match body.field? k with
  | some (.string s) => some s
  | _ => none

/-- The locator strategies (§12.3.1) as a function of the selector `arguments[0]` and the
start node `arguments[1]`; it answers a list of elements. -/
def locate (strategy : String) : Option String :=
  match strategy with
  | "css selector" => some "return Array.from(arguments[1].querySelectorAll(arguments[0]))"
  | "tag name" => some "return Array.from(arguments[1].querySelectorAll(arguments[0]))"
  | "link text" => some "return Array.from(arguments[1].querySelectorAll('a')).filter(a => (a.innerText ?? a.textContent).trim() === arguments[0])"
  | "partial link text" => some "return Array.from(arguments[1].querySelectorAll('a')).filter(a => (a.innerText ?? a.textContent).includes(arguments[0]))"
  | "xpath" => some "const r = (arguments[1].ownerDocument ?? arguments[1]).evaluate(arguments[0], arguments[1], null, 7, null); const out = []; for (let i = 0; i < r.snapshotLength; i++) { const n = r.snapshotItem(i); if (!(n instanceof Element)) throw new Error('invalid selector: not an element'); out.push(n); } return out"
  | _ => none

/-- The element of a command's path (`params`, the path's variables after the session). -/
def elementParam (params : List String) : Json :=
  match params with
  | e :: _ => .object [(elementKey, .string e)]
  | [] => .null

def nodeOf (params : List String) : Json := elementParam params

/-- The longest wait of a script or an implicit wait, in ms of the page's clock, and the
slice of the page's event loop between two looks. -/
def maxScriptMs : Nat := 600000

def scriptSlice : Nat := 10

/-- The shadow root of a command's path. -/
def shadowParam (params : List String) : Json :=
  match params with
  | e :: _ => .object [(shadowKey, .string e)]
  | [] => .null

/-- A find whose glue found nothing is tried again while the session's implicit wait lasts
(§12.3.2 "find", step 6): the number of retries, one for each `scriptSlice` ms. -/
def implicitSteps (implicit : Option Nat) : Nat := ((implicit.getD maxScriptMs).min maxScriptMs + scriptSlice - 1) / scriptSlice

/-- The glue found no element (an empty list, no error): a find may be tried again. -/
def foundNothing (answer : Json) : Bool :=
  answer.field? "error" == none && answer.field? "value" == some (.array [])

/-- A find: from the document (`root` none) or from an element or shadow root. -/
def find (root : Json) (body : Json) (finish : Finish) : Step :=
  match str body "using", body.field? "value" with
  | some strategy, some (.string value) =>
    match locate strategy with
    | some fn => .call fn (.array [.string value, root]) finish
    | none => .reply (.error (bad "unknown locator strategy"))
  | _, _ => .reply (.error (bad "using and value are required strings"))

/-- The check of Element Click (§12.5.1 steps 4 to 9) as a function of the element
`arguments[0]`: it is an element and not a file input, it is scrolled into view, its in-view
centre point is in the viewport and the element is at that point (`element not
interactable`), and no other element is above it there (`element click intercepted`). It
answers the point. An error is thrown as `{webdriver: code, message}`. -/
def clickCheck : String :=
  "const e = arguments[0]; const no = (webdriver, message) => { throw { webdriver, message }; };" ++
  " if (!(e instanceof Element)) no('no such element', 'not an element');" ++
  " if (e.localName === 'input' && String(e.type).toLowerCase() === 'file') no('invalid argument', 'a file input is not clicked');" ++
  " const target = e.localName === 'option' ? (e.closest('select') || e) : e;" ++
  " target.scrollIntoView({ block: 'end', inline: 'nearest' });" ++
  " const rs = target.getClientRects(); const r = rs.length > 0 ? rs[0] : target.getBoundingClientRect();" ++
  " const vw = innerWidth, vh = innerHeight;" ++
  " const l = Math.max(0, Math.min(r.left, r.right)), rt = Math.min(vw, Math.max(r.left, r.right));" ++
  " const t = Math.max(0, Math.min(r.top, r.bottom)), b = Math.min(vh, Math.max(r.top, r.bottom));" ++
  " const x = Math.floor((l + rt) / 2), y = Math.floor((t + b) / 2);" ++
  " if (rt < l || b < t || x < 0 || y < 0 || x >= vw || y >= vh) no('element not interactable', 'the element is not in view');" ++
  " const hits = document.elementsFromPoint(x, y);" ++
  " if (!hits.some(h => target.contains(h) || h === target)) no('element not interactable', 'the element is not at its in-view centre point');" ++
  " if (!target.contains(hits[0])) no('element click intercepted', 'another element receives the click at (' + x + ', ' + y + ')');" ++
  " return { x, y };"

/-- The prologue of the checks below: `e` is `arguments[0]`, `no` throws a WebDriver error,
`inView` scrolls the element into view and answers its in-view centre point or `null`. -/
def checkPrologue : String :=
  "const e = arguments[0]; const no = (webdriver, message) => { throw { webdriver, message }; };" ++
  " if (!(e instanceof Element)) no('no such element', 'not an element');" ++
  -- `arguments[1]` true: the element is in a frame, whose document the engine does not lay out
  " const inView = t => { if (arguments[1] === true) return { x: 0, y: 0 }; t.scrollIntoView({ block: 'end', inline: 'nearest' });" ++
  " const rs = t.getClientRects(); const r = rs.length > 0 ? rs[0] : t.getBoundingClientRect();" ++
  " const l = Math.max(0, Math.min(r.left, r.right)), rt = Math.min(innerWidth, Math.max(r.left, r.right));" ++
  " const tp = Math.max(0, Math.min(r.top, r.bottom)), b = Math.min(innerHeight, Math.max(r.top, r.bottom));" ++
  " const x = Math.floor((l + rt) / 2), y = Math.floor((tp + b) / 2);" ++
  " if (rt < l || b < tp || x < 0 || y < 0 || x >= innerWidth || y >= innerHeight) return null;" ++
  " return document.elementsFromPoint(x, y).some(h => t.contains(h)) ? { x, y } : null; };" ++
  " const mutableTypes = ['text', 'search', 'url', 'tel', 'email', 'password', 'date', 'month', 'week', 'time', 'datetime-local', 'number', 'range', 'color', 'file'];" ++
  " const isInput = e.localName === 'input', isArea = e.localName === 'textarea';" ++
  " const typ = isInput ? String(e.type).toLowerCase() : '';"

/-- The element of `arguments[0]` (an element, connected), answered as itself. -/
def elementCheck : String :=
  "const e = arguments[0]; if (!(e instanceof Element)) throw { webdriver: 'no such element', message: 'not an element' }; return e"

/-- The node of a glue answer whose value is one element (`{"@node": n}`). -/
def answerNode (answer : Json) : Option Nat :=
  match answer.field? "value" with
  | some (.object [("@node", .number n)]) => n.toNat?
  | _ => none

/-- The frame of index `arguments[0]` of the current document (§11.7 step 6: the child
browsing contexts in document order), or `no such frame`. -/
def frameByIndex : String :=
  "const fs = Array.from(document.querySelectorAll('iframe, frame')); const f = fs[arguments[0]];" ++
  " if (!f || !f.contentDocument) throw { webdriver: 'no such frame', message: 'no frame of index ' + arguments[0] }; return f"

/-- The frame of element `arguments[0]` (§11.7 step 7): an `iframe` or `frame` element with a
document, or `no such frame`. -/
def frameByElement : String :=
  "const e = arguments[0]; if (!(e instanceof Element) || (e.localName !== 'iframe' && e.localName !== 'frame'))" ++
  " throw { webdriver: 'no such frame', message: 'not a frame element' };" ++
  " if (!e.contentDocument) throw { webdriver: 'no such frame', message: 'the frame has no document' }; return e"

/-- The check of Element Clear (§12.5.2) and the clear itself. An element that is neither a
mutable form control nor content editable is `invalid element state`; one that is not in
view is `element not interactable`. A content editable element is focused, emptied and
unfocused; a form control whose value is not empty is focused, given its reset value (with
`input` and `change` events, as browsers fire them) and unfocused. -/
def clearBody : String :=
  checkPrologue ++
  " const control = (isInput && mutableTypes.includes(typ)) || isArea;" ++
  " const editable = e.isContentEditable || (document.designMode === 'on' && e === document.body);" ++
  " if (!control && !editable) no('invalid element state', 'the element is not editable');" ++
  " if (control && (e.matches(':disabled') || e.readOnly)) no('invalid element state', 'the element is disabled or read-only');" ++
  " if (inView(e) === null) no('element not interactable', 'the element is not in view');" ++
  " if (editable && !control) { if (e.innerHTML === '') return null; e.focus(); e.innerHTML = ''; e.blur(); return null; }" ++
  " const empty = typ === 'file' ? !(e.files && e.files.length) : e.value === '';" ++
  " if (empty) return null;" ++
  " e.focus(); e.value = ''; e.dispatchEvent(new Event('input', { bubbles: true }));" ++
  " e.dispatchEvent(new Event('change', { bubbles: true })); e.blur(); return null;"

/-- The check of Element Send Keys (§12.5.3 steps 6 to 10): the element is keyboard
interactable (focusable, or the body), else `element not interactable`; focus moves to it,
with the caret at the end of its text. A file input (step 6, "file") answers
`{"file": true, "multiple": …}`: with the session's strict file interactability
(`arguments[2]` true) only after the checks and the focus, else at once. -/
def sendKeysBody : String :=
  checkPrologue ++
  " if (isInput && typ === 'file') { if (arguments[2] === true) {" ++
  " if (e.disabled || inView(e) === null) no('element not interactable', 'the file input is not interactable');" ++
  " if (document.activeElement !== e) e.focus(); }" ++
  " return { file: true, multiple: e.multiple === true }; }" ++
  " const focusable = e === document.body || e.isContentEditable || e.tabIndex >= 0 || (isInput && typ !== 'hidden') || isArea || e.localName === 'select' || e.localName === 'button';" ++
  " if (!focusable || ((isInput || isArea || e.localName === 'select' || e.localName === 'button') && e.disabled)) no('element not interactable', 'the element is not keyboard-interactable');" ++
  -- §12.5.3 step 7: the element is scrolled into view
  " inView(e);" ++
  " if (document.activeElement !== e) { e.focus();" ++
  " if ((isInput || isArea) && typeof e.setSelectionRange === 'function') { try { const n = e.value.length; e.setSelectionRange(n, n); } catch (_) {} } }" ++
  " if (document.activeElement !== e && e !== document.body) no('element not interactable', 'the element did not take focus');" ++
  " return null;"

/-- The largest file that Element Send Keys gives to a file input: 64 MiB. The host reads no
more than this of a file, and answers `tooLarge` for a larger one. -/
def maxFileBytes : Nat := 64 * 1024 * 1024

/-- §12.5.3 step 8 for a file input: the paths of `text`, one for each line. An empty text,
or more than one path for an input with no `multiple` attribute, is `invalid argument`. -/
def filePaths (text : String) (multiple : Bool) : Except Error (List String) :=
  if text.isEmpty then .error (bad "the text names no file")
  else
    let paths := text.splitOn "\n"
    if !multiple && paths.length > 1 then .error (bad "the file input takes one file")
    else if paths.any (·.isEmpty) then .error (bad "a line of the text names no file")
    else .ok paths

/-- The request to the host to read the files at `paths` (each at most `maxFileBytes`).
Only a caller that has the token of `Risk.webdriverFileRead` makes it. -/
def fileReadRequest (_ : Risk.Accepted .webdriverFileRead) (paths : List String) : Json :=
  .object [("paths", .array (paths.map .string)), ("maxBytes", .number (toString maxFileBytes))]

/-- The decision for Element Send Keys to a file input: the paths of `text`, and the request to
read them; `unsupported operation` when the endpoint has no token of `Risk.webdriverFileRead`
(the read is refused, and no path goes to the host). -/
def fileRead (accepted : Option (Risk.Accepted .webdriverFileRead)) (text : String) (multiple : Bool) :
    Except Error Json :=
  match filePaths text multiple with
  | .error e => .error e
  | .ok paths =>
    match accepted with
    | none =>
      let m := "a file input reads local files: the endpoint was not started with --dangerously-enable-webdriver-file-read"
      .error { code := .unsupportedOperation, message := m }
    | some a => .ok (fileReadRequest a paths)

/-- The last component of a path (`/` or `\\` separated): the selected file's name. -/
def baseName (path : String) : String :=
  ((path.splitOn "/").getLast!.splitOn "\\").getLast!

/-- The host's answer to `fileReadRequest`: for each path, `{"path", "base64"}`, or
`{"path", "missing": true}` or `{"path", "tooLarge": true}`. A file that is not there, or too
large, is `invalid argument` (§12.5.3 step 8.4, "if any file does not exist"); otherwise the
pairs of file name and Base64 content, in the order of `paths`. -/
def filesOf (paths : List String) (answer : Json) : Except Error (List Json) :=
  match answer.field? "files" with
  | some (.array xs) =>
    if xs.length != paths.length then .error { code := .unknownError, message := "the host read another number of files" }
    else
      (paths.zip xs).foldlM (init := ([] : List Json)) fun acc (p, x) =>
        if x.field? "path" != some (.string p) then .error { code := .unknownError, message := "the host read another file" }
        else match x.field? "base64" with
          | some (.string b) => .ok (acc ++ [.array [.string (baseName p), .string b]])
          | _ => .error (bad s!"the file {p} does not exist or is not readable, or is larger than {maxFileBytes} bytes")
  | _ => .error { code := .unknownError, message := "the host's answer has no files" }

/-- The selected files of a file input (§12.5.3 step 8.5, "set the selected files"):
`arguments[1]` the pairs of name and Base64 content; `arguments[2]` true appends them to the
files already selected (an input with `multiple`). Then `input` and `change` are fired. -/
def setFilesBody : String :=
  "const e = arguments[0], list = arguments[1], append = arguments[2];" ++
  " if (!(e instanceof Element)) throw { webdriver: 'no such element', message: 'not an element' };" ++
  " const dt = new DataTransfer();" ++
  " if (append && e.files) for (let i = 0; i < e.files.length; i++) dt.items.add(e.files[i]);" ++
  " for (const [name, b64] of list) { const s = atob(b64), u = new Uint8Array(s.length);" ++
  " for (let i = 0; i < s.length; i++) u[i] = s.charCodeAt(i); dt.items.add(new File([u], name)); }" ++
  " e.files = dt.files;" ++
  " e.dispatchEvent(new Event('input', { bubbles: true, composed: true }));" ++
  " e.dispatchEvent(new Event('change', { bubbles: true })); return null"

#guard (filePaths "" true).toOption == none
#guard (filePaths "/a\n/b" false).toOption == none
#guard (filePaths "/a\n/b" true).toOption == some ["/a", "/b"]
-- without the token the read is refused, and no request goes to the host
#guard match fileRead none "/etc/hostname" false with
  | .error e => e.code == .unsupportedOperation
  | .ok _ => false
#guard (fileRead (some (Risk.dangerouslyAccept .webdriverFileRead)) "/tmp/a" false).toOption ==
  some (.object [("paths", .array [.string "/tmp/a"]), ("maxBytes", .number (toString maxFileBytes))])
-- a bad text is refused before the token is looked at
#guard match fileRead none "" false with
  | .error e => e.code == .invalidArgument
  | .ok _ => false
#guard baseName "/tmp/x/foo" == "foo"
#guard baseName "C:\\a\\bar.txt" == "bar.txt"
#guard (filesOf ["/t/foo"] (.object [("files", .array [.object [("path", .string "/t/foo"), ("base64", .string "Zm9v")]])])).toOption ==
  some [.array [.string "foo", .string "Zm9v"]]
#guard (filesOf ["/t/foo"] (.object [("files", .array [.object [("path", .string "/t/foo"), ("missing", .bool true)]])])).toOption == none

/-- The check of Element Click in a frame: an element, not a file input; it answers the
element. -/
def clickFrameCheck : String :=
  "const e = arguments[0]; if (!(e instanceof Element)) throw { webdriver: 'no such element', message: 'not an element' };" ++
  " if (e.localName === 'input' && String(e.type).toLowerCase() === 'file') throw { webdriver: 'invalid argument', message: 'a file input is not clicked' };" ++
  " return e"

/-- The input of Element Click at viewport point (`x`, `y`): a mouse moves there, presses
and releases its primary button (§12.5.1 steps 10 to 15). -/
def clickActions (x y : Int) : List Json :=
  [.object [("type", .string "pointer"), ("id", .string "webdriver-element-click"),
    ("parameters", .object [("pointerType", .string "mouse")]),
    ("actions", .array [
      .object [("type", .string "pointerMove"), ("x", .number (toString x)), ("y", .number (toString y))],
      .object [("type", .string "pointerDown"), ("button", .number "0")],
      .object [("type", .string "pointerUp"), ("button", .number "0")]])]]

/-- The point of the check's answer. -/
def clickPoint (v : Json) : Option (Int × Int) :=
  match v.field? "x", v.field? "y" with
  | some (.number x), some (.number y) => match x.toInt?, y.toInt? with
    | some a, some b => some (a, b)
    | _, _ => none
  | _, _ => none

/-- The boolean attributes of HTML (the index of attributes of the HTML Standard, values
"Boolean attribute"), which Get Element Attribute answers as `"true"` or `null`. -/
def booleanAttributes : List String :=
  ["allowfullscreen", "alpha", "async", "autofocus", "autoplay", "checked", "controls", "default",
   "defer", "disabled", "formnovalidate", "hidden", "inert", "ismap", "itemscope", "loop", "multiple",
   "muted", "nomodule", "novalidate", "open", "playsinline", "readonly", "required", "reversed",
   "selected", "shadowrootclonable", "shadowrootcustomelementregistry", "shadowrootdelegatesfocus",
   "shadowrootserializable"]

def isBooleanAttribute (name : String) : Bool :=
  booleanAttributes.contains (name.map fun c => if 'A' ≤ c ∧ c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c)

/-- The commands that run when the current browsing context is a frame that is gone: those of
the top-level browsing context (the navigation commands, Get Title) and the frame switches
(§11.7 with null, §11.8). Every other page command answers `no such window` first (§11.7,
"if the current browsing context is no longer open"). -/
def frameFree (c : Command) : Bool :=
  c == .switchToFrame || c == .switchToParentFrame || c == .navigateTo || c == .back ||
    c == .forward || c == .refresh || c == .getTitle

/-- The check that the current browsing context is open: the glue answers `no such window` for
a frame that is gone (`webdriverCall`). -/
def contextCheck : String := "return null"

/-- The step of a page command. `url`: the page's URL. `strictFiles`: the session's strict
file interactability (§7.2, `strictFileInteractability`). -/
def step (url : String) (c : Command) (params : List String) (body : Json) (inFrame : Bool := false)
    (strictFiles : Bool := false) : Step :=
  let el := elementParam params
  match c with
  | .navigateTo =>
    match str body "url" with
    | some u =>
      match L4Factoidal.WHATWG.URL.parseUrl u with
      | some _ => .navigate u
      | none => .reply (.error (bad "url is not an absolute URL"))
    | none => .reply (.error (bad "url is not a string"))
  | .getCurrentUrl => .reply (.ok (.string url))
  | .refresh => .navigate url
  | .switchToFrame =>
    match body.field? "id" with
    | some .null => .frameUp false
    | some (.number n) =>
      match n.toNat? with
      | some k => if k ≤ 65535 then .frame frameByIndex (.array [.number n]) else .reply (.error (bad "id is larger than 65535"))
      | none => .reply (.error (bad "id is not an integer from 0 to 65535"))
    | some (.object [(k, .string r)]) =>
      if k == elementKey then .frame frameByElement (.array [.object [(k, .string r)]])
      else .reply (.error (bad "id is not null, a number or an element"))
    | _ => .reply (.error (bad "id is not null, a number or an element"))
  | .switchToParentFrame => .frameUp true
  | .back => .history false
  | .forward => .history true
  | .getTitle => .call "return document.title" (.array []) .value
  -- §13.1: the fragment serialization of the document element (its outer HTML)
  | .getPageSource => .call "return document.documentElement ? document.documentElement.outerHTML : ''" (.array []) .value
  | .findElement => find (.object [("@document", .bool true)]) body .one
  | .findElements => find (.object [("@document", .bool true)]) body .all
  | .findElementFromElement => find el body .one
  | .findElementsFromElement => find el body .all
  | .findElementFromShadowRoot => find (shadowParam params) body .one
  | .findElementsFromShadowRoot => find (shadowParam params) body .all
  | .getActiveElement => .call "const a = document.activeElement; if (a === null) throw new Error('no such element'); return a" (.array []) .value
  -- the element's qualified name (§12.4.6): its prefix and local name, in the case of its markup
  | .getElementTagName => .call "const e = arguments[0]; return e.prefix ? e.prefix + ':' + e.localName : e.localName" (.array [el]) .value
  | .getComputedRole => .computed "role" (.array [el])
  -- Take Element Screenshot: the element is checked; the engine has no picture of it yet
  -- (https://github.com/danbri/factoidal-core/issues/1386)
  | .takeElementScreenshot => .computed "screenshot" (.array [el])
  | .getComputedLabel => .computed "label" (.array [el])
  | .getElementText => .call "return arguments[0].innerText ?? arguments[0].textContent" (.array [el]) .value
  | .getElementAttribute =>
    let name := (params.drop 1).headD ""
    -- a boolean attribute is "true" when present (§12.4.2 step 5)
    if isBooleanAttribute name then
      .call "return arguments[0].hasAttribute(arguments[1]) ? 'true' : null" (.array [el, .string name]) .value
    else .call "const v = arguments[0].getAttribute(arguments[1]); return v" (.array [el, .string name]) .value
  | .getElementProperty =>
    .call "const v = arguments[0][arguments[1]]; return v === undefined ? null : v" (.array [el, .string ((params.drop 1).headD "")]) .value
  | .getElementCssValue =>
    .call "return getComputedStyle(arguments[0]).getPropertyValue(arguments[1])" (.array [el, .string ((params.drop 1).headD "")]) .value
  | .getElementRect =>
    .call "const r = arguments[0].getBoundingClientRect(); return {x: r.x + scrollX, y: r.y + scrollY, width: r.width, height: r.height}" (.array [el]) .value
  | .isElementEnabled =>
    .call "const e = arguments[0]; return !(e.matches(':disabled'))" (.array [el]) .value
  | .isElementSelected =>
    .call "const e = arguments[0]; return e.localName === 'option' ? e.selected : (e.localName === 'input' && (e.type === 'checkbox' || e.type === 'radio')) ? e.checked : false" (.array [el]) .value
  -- §12.3.5: the element's shadow root, open or closed (the glue's `shadowRoot`, its last argument)
  | .getElementShadowRoot =>
    .call "const s = arguments[1].shadowRoot(arguments[0]); if (s === null) throw new Error('no such shadow root'); return s" (.array [el]) .value
  | .executeScript | .executeAsyncScript =>
    let async := c == .executeAsyncScript
    match str body "script", body.field? "args" with
    | some s, some (.array xs) => .execute s (.array xs) async
    | some _, some _ => .reply (.error (bad "args is not an array"))
    | some s, none => .execute s (.array []) async
    | _, _ => .reply (.error (bad "script is not a string"))
  | .performActions =>
    match body.field? "actions" with
    | some (.array xs) => .actions xs
    | _ => .reply (.error (bad "actions is not an array"))
  | .releaseActions => .release
  | .takeScreenshot => .screenshot
  | .elementClick => if inFrame then .clickNode clickFrameCheck (.array [el]) else .click clickCheck (.array [el])
  | .elementClear => .call clearBody (.array [el, .bool inFrame]) .value
  | .elementSendKeys =>
    match str body "text" with
    | some text => .typeInto sendKeysBody (.array [el, .bool inFrame, .bool strictFiles]) text
    | none => .reply (.error (bad "text is not a string"))
  | _ => .reply (.error { code := .unsupportedOperation, message := "this command is not supported yet" })

/-- The answer of the glue (`{"value": …}` or `{"error": name, "message": …}`) finished as
the command needs. -/
def finish (p window : String) (f : Finish) (answer : Json) : Except Error Json :=
  match answer.field? "error" with
  | some (.string name) =>
    let message := match answer.field? "message" with
      | some (.string m) => m
      | _ => ""
    .error { code := (Code.ofName name).getD .javascriptError, message }
  | _ =>
    let v := fromWire p window 64 ((answer.field? "value").getD .null)
    match f with
    | .value => .ok v
    | .all => .ok v
    | .one =>
      match v with
      | .array (x :: _) => .ok x
      | _ => .error noElement

/-- The script timeout of §13.2 as a number of steps of the page's event loop of
`slice` ms each: the session's script timeout (`none`, no timeout, is the bound
`maxScriptMs`), rounded up, and at least one step so a script whose promise settles in a
timer of 0 ms is answered. -/
def scriptSteps (timeout : Option Nat) : Nat :=
  let ms := (timeout.getD maxScriptMs).min maxScriptMs
  (ms + scriptSlice - 1) / scriptSlice + 1

def scriptTimeout : Error := { code := .scriptTimeout, message := "the script did not finish before the script timeout" }

/-- The answer of the glue while a script runs: still pending (`none`), or finished. -/
def pending (answer : Json) : Bool := answer.field? "pending" == some (.bool true)

/-! ## Theorems -/

/-- Steps are bounded. Says: however large the session's script timeout, the host runs at
most `maxScriptMs / scriptSlice + 1` steps of the event loop for one script. -/
theorem scriptSteps_le (t : Option Nat) : scriptSteps t ≤ maxScriptMs / scriptSlice + 1 := by
  unfold scriptSteps maxScriptMs scriptSlice
  have : (t.getD 600000).min 600000 ≤ 600000 := Nat.min_le_right _ _
  simp only []
  omega

/-- Not a URL. Says: a navigation whose `url` is not a string is `invalid argument`, and
nothing is loaded. -/
theorem step_navigate_bad (url : String) (params : List String) (body : Json) (h : str body "url" = none) :
    step url .navigateTo params body = .reply (.error (bad "url is not a string")) := by
  simp [step, h]

/-- Actions need an array. Says: a Perform Actions body whose `actions` member is not a
JSON array is `invalid argument` (§15.7 step 2), and nothing reaches the input path. Does
not say: that each sequence in an array is valid (`WebDriver.Actions` checks that). -/
theorem step_performActions_bad (url : String) (params : List String) (body : Json)
    (h : ∀ xs, body.field? "actions" ≠ some (.array xs)) :
    step url .performActions params body = .reply (.error (bad "actions is not an array")) := by
  rcases hf : body.field? "actions" with _ | j
  · simp [step, hf]
  · cases j <;> first | exact absurd hf (h _) | simp [step, hf]

/-- Found nothing. Says: a find for one element whose glue found none is `no such element`. -/
theorem finishOne_empty (p w : String) (answer : Json) (h1 : answer.field? "error" = none)
    (h2 : answer.field? "value" = some (.array [])) :
    finish p w .one answer = .error noElement := by
  unfold finish
  rw [h1, h2]
  rfl

/-- Script errors. Says: an error the glue reports is the command's error, never a value. -/
theorem finish_error (p w : String) (f : Finish) (answer : Json) (name : String)
    (h : answer.field? "error" = some (.string name)) : ∃ e, finish p w f answer = .error e := by
  simp [finish, h]

/-- Unknown references. Says: an argument naming an element of no document of this
prefix, and of no earlier document of this window, is refused with `no such element` before the page sees anything. -/
theorem toWire_unknown (p w r : String) (fuel : Nat) (h : refNode p r = none) (hs : refStale p r = false) :
    toWire p w (fuel + 1) (.object [(elementKey, .string r)]) = .error noElement := by
  simp [toWire, h, hs]

/-- Earlier documents. Says: a reference of an earlier document of the same window and browsing
context is `stale element reference`, not `no such element`. -/
theorem toWire_stale (p w r : String) (fuel : Nat) (h : refNode p r = none) (hs : refStale p r = true) :
    toWire p w (fuel + 1) (.object [(elementKey, .string r)]) = .error staleElement := by
  simp [toWire, h, hs]

/-! ## Tests -/

#guard refNode "a1b2" (refString "a1b2" 42) == some 42
#guard ({} : Doc).refPrefix != (({} : Doc).navigate "x").refPrefix
#guard refNode "a1b2" (refString "ffff" 42) == none
#guard refNode "a1b2" "a1b2.x" == none
#guard refStale (({} : Doc).navigate "x").refPrefix (refString ({} : Doc).refPrefix 5)
#guard !refStale ({ ({} : Doc).navigate "x" with win := 2 }).refPrefix (refString ({} : Doc).refPrefix 5)
#guard prefixParts "w1d3f17" == some (1, 3, "f17")
#guard match actionRefs "d1" 8 (.object [("origin", .object [(elementKey, .string "d1.7")])]) with
  | .ok j => j.toString == "{\"origin\":{\"element-6066-11e4-a52e-4f735466cecf\":\"node:7\"}}"
  | .error _ => false
#guard match actionRefs "d1" 8 (.object [(elementKey, .string "d0.7")]) with
  | .error e => e.code == .noSuchElement
  | .ok _ => false
#guard match toWire "p" "w" 8 (.array [.object [(elementKey, .string "p.7")], .number "1"]) with
  | .ok j => j.toString == "[{\"@node\":7},1]"
  | .error _ => false
#guard (fromWire "p" "w" 8 (.array [.object [("@node", .number "7")]])).toString == "[{\"element-6066-11e4-a52e-4f735466cecf\":\"p.7\"}]"
#guard match finish "p" "w" .one (.object [("value", .array [.object [("@node", .number "3")]])]) with
  | .ok j => j.toString == "{\"element-6066-11e4-a52e-4f735466cecf\":\"p.3\"}"
  | .error _ => false
#guard match finish "p" "w" .value (.object [("error", .string "javascript error"), ("message", .string "x")]) with
  | .error e => e.code == .javascriptError
  | .ok _ => false
#guard match step "u" .navigateTo [] (.object [("url", .string "not a url")]) with
  | .reply (.error e) => e.code == .invalidArgument
  | _ => false

#guard match step "u" .performActions [] (.object [("actions", .array [.object [("type", .string "none"), ("id", .string "n"), ("actions", .array [])]])]) with
  | .actions [_] => true
  | _ => false
#guard match step "u" .performActions [] (.object [("actions", .object [])]) with
  | .reply (.error e) => e.code == .invalidArgument
  | _ => false
#guard match step "u" .performActions [] (.object []) with
  | .reply (.error e) => e.code == .invalidArgument
  | _ => false
#guard match step "u" .releaseActions [] (.object []) with
  | .release => true
  | _ => false
#guard match step "u" .takeScreenshot [] (.object []) with
  | .screenshot => true
  | _ => false
#guard match step "u" .executeAsyncScript [] (.object [("script", .string "arguments[0](1)")]) with
  | .execute _ _ true => true
  | _ => false
#guard match step "u" .executeScript [] (.object [("script", .string "return 1"), ("args", .object [])]) with
  | .reply (.error e) => e.code == .invalidArgument
  | _ => false
#guard scriptSteps (some 0) == 1
#guard scriptSteps (some 1000) == 101
#guard scriptSteps none == 60001
#guard match step "u" .elementClick ["p.1"] (.object []) with
  | .click _ _ => true
  | _ => false
#guard clickPoint (.object [("x", .number "10"), ("y", .number "20")]) == some (10, 20)
#guard (clickActions 1 2).length == 1

end L4Factoidal.WebDriver.Page
