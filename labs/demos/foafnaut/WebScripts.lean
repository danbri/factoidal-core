import L4Factoidal.WasmVM.Hosts.Page
import L4Factoidal.WasmVM.Hosts.PageAot
import L4Factoidal.WasmVM.Hosts.LeanJSRealm
import L4Factoidal.WasmVM.Hosts.LeanJSWorkers
import L4Factoidal.DOM.OfXml
import L4Factoidal.WHATWG.Encoding.Sniff
import L4Factoidal.HTML.CspSource
import WebRenderScript
import WebWasm
import WebShell
import L4Factoidal.WebDriver.Protocol
import L4Factoidal.WebDriver.Window
import L4Factoidal.WebDriver.Carry
import L4Factoidal.WebDriver.Page
import L4Factoidal.WebDriver.Cookies
import L4Factoidal.WebDriver.Prompts
import L4Factoidal.WebDriver.BiDi

/-!
# WebScripts: page scripts run by Lean in the Foafnaut engine

The `scriptSession` operation (record: docs/designissues/2026-11-08-page-scripts.md).
QuickJS-NG, compiled to WebAssembly, runs in WasmVM inside this engine, on the page's
DOM arena (`WasmVM.Hosts.Page`). The HTML event loop model (`L4Factoidal.EventLoop`)
decides every next callback: timers, animation frames, the listener order of each
event. The host only moves time and passes clicks; it runs no page script.

The guest module is not in the repository and not in the engine. A host gives its bytes
once: through the font byte call with the family `guest:quickjs`
(`web_document_font_call_bin`, so no new export), or as Base64 (`action:"load"`).

Request `{"op":"scriptSession","action":A,...}`, with the page HTML as the call's HTML
argument for `start`:

- `info`: `{"ops":[...],"module":bool,"bytes":n}`. A host asks this first; an engine
  without this op answers "unknown document operation" (issue 1274).
- `load`: `moduleBase64`, the guest module.
- `start`: `url`, `resources` (`[{nodeId, source}]` for `src` scripts, as for
  stylesheets), optional `commandLimit` and `logLimit`. Runs the classic scripts in document order,
  `DOMContentLoaded`, then the `load` event. With `sliceSteps` on BubblePopJS (a host that shows
  the page between slices): the classic scripts run, then the module scripts, the events and the
  tasks due at once until the start ran that many steps; it stops between two of them, the turn
  has `startMore`, and each `advance` goes on (`LeanJS.startSome`).
  `inputOnly:true` is the narrow BubblePop default-input start: the actual parsed source must
  contain no executable script, event-handler attribute or frame owner. It runs the built-in
  focus/editing prelude and no author script sources; it cannot resume a pending script start.
  It is not the general policy for disabling scripts in a document containing executable code.
- `click` (`node`), `advance` (`ms`: move the virtual clock; with `sliceSteps` on BubblePopJS,
  stop between two tasks once the scripts ran that many steps, so the host takes input
  before the rest, which is then due at once), `settle` (`budgetMs`: run
  until no task, timer or frame waits), `turn` (run what is due now), `close`.
- `pointer` (`kind` down, move, up or cancel; `node`; the coordinates of the `nodeAt`
  answer; `button`, `buttons`, `pointerType`): the pointer and mouse events of
  `Page.Session.pointer`, with a click on release; at most one move in a frame. A host
  that finds no `pointer` in `info` sends `click`. In BubblePopJS the reply includes
  `clickDefault` when a click was dispatched. It is false when the page canceled the click.
  A release with `presentedLink` also reports `clickHref` if that link was the
  activation target and still has an href after dispatch.
- `actions` (BubblePopJS sessions): input of the user as WebDriver's Perform Actions
  (`L4Factoidal.WebDriver.Actions`; W3C WebDriver §15). `actions` is the request's list of
  input sources (key, pointer, wheel, none) with their actions, or `text` is a text to type
  (Element Send Keys); `release:true` then runs Release Actions. An element origin is
  `{"element-6066-11e4-a52e-4f735466cecf": "path:0/1/2"}`: the child indices from the
  document (`s` enters a shadow root). The actions run tick by tick as trusted keyboard,
  pointer, mouse and wheel events at the element the layout's hit test gives
  (`Hosts.PageEvents.dispatchLow`). A request that WebDriver refuses (`invalid argument`,
  `move target out of bounds`, `no such element`) changes nothing after the point of the
  error and the turn has `inputError` (`error`, `message`). Only this action and `key`
  change the session's trusted input state (`LeanJS.Session.trusted`).
- `key` (BubblePopJS sessions): a key a person pressed in a host, on the same path as
  `actions` (`WebDriver.HostKeys`): `text` (committed text, typed as Element Send Keys
  types it), or `mac` (a macOS virtual key code) or `key` (a DOM key value), with
  `modifiers` (1 Shift, 2 Command, 4 Option, 8 Control), and `phase` "down" or "up" from a
  host that reports key releases (a held key: downs, the later ones repeats, then one up;
  `HostKeys.actionsAt`); with no `phase`, a whole press. `info` has `keyPhases`. The turn's `keyDefault` says
  whether the host may scroll for the key (its `keydown` was not canceled and it went to
  no text control or editing host). A press gives the focus to the focusable area there (as
  `actions` does), and Enter in a field of a form submits it (`DOM.FormControls.implicitSubmission`).
- A turn whose page asked to navigate itself (a form submitted, GET or POST:
  `HTML.FormSubmission.plan`, DomOps op 170) has `navigate` (`url`, `method`, and for POST
  `body` and `contentType`; `target` `_blank` for a new page), once; the embedder loads it.
- `webdriverStart` (`address`, `port`, `platform`, `dangerouslyEnable`): a WebDriver
  endpoint (`WebDriver.Gate.start`: off unless `dangerouslyEnable`, which only the test
  runner's `--dangerously-enable-webdriver-endpoint` sends; loopback, or with
  `dangerouslyEnableNetwork` and `client` the network mode: a private IPv4 address and one
  client); answers its `secret`. With `carry` (what `webdriverCarry` answered in the engine
  session that this one replaces at a navigation) and `url`, the same checks run and the
  secret, lock count and WebDriver session stay (`WebDriver.Carry.resume`). `webdriver` (`method`, `path`, `host`, `origin`, `body`,
  `peer`): one request of its
  listener, answered `{status, body}` (`WebDriver.Protocol.handle`: the gate first), or
  `{readFiles: {paths, maxBytes}}` for Element Send Keys to a file input when `webdriverStart`
  had `dangerouslyEnableFileRead` (`Risk.webdriverFileRead`). The host then reads those files
  and sends `webdriverFiles` (`read`: `{files: [{path, base64} | {path, missing} | {path,
  tooLarge}]}`), answered `{status, body}`.
- `message` (`data`: JSON text, `origin`): a message of the embedder to the page, as a
  `message` event at the window (a test host answers a page's request this way).
- `resize` (`width`, `height`): the viewport in CSS pixels; `resize` at the window.
- `frame` (`node`, `url`, and `bytesBase64` with `contentType`, or `source`, with
  `resources`; or `failed`): the embedder's answer to a frame navigation of a turn's
  `navigations` (a host that sets `navigations:true` in `start` loads frames' URLs; without
  it a frame with a URL keeps `about:blank`). `srcdoc` frames are Lean's own. The frame's
  document joins the arena (`Command.frameDocument`), its scripts run in the page's realm
  with `document` the frame's, and its `load` event follows (`frameLoads` counts the
  `srcdoc` loads of a turn).
- `csp` and `cspReportOnly` in `start`: the `Content-Security-Policy` and
  `Content-Security-Policy-Report-Only` fields of the page's response (several fields joined
  with commas). With the page's `meta` policies they are the session's policy
  (`Net.Xhr.cspOf`): scripts it forbids do not run, requests it forbids are not made, and
  each violation is a `securitypolicyviolation` event.
- `referrerPolicy` in `start`, in `frame` and in each `fetched` result: the `Referrer-Policy`
  field of the response the document or worker script came with (several fields joined
  with commas; absent or "" for none). The requests of that document or worker carry a
  `Referer` under it (`Net.PageFetch.referrerOf`); a host that does not send it gets the
  default policy.
- `fetched` (`results`: `[{id, status, url, contentType, source}]`): BubblePopJS's
  dedicated workers (`Hosts.LeanJSWorkers`). A turn whose workers wait for scripts lists
  them in `fetches` (`[{id, url, kind}]`, kind `worker` or `script`; and `settle` stops
  there); the embedder fetches them and answers with this action (status 0, a status not
  2xx, or a type that is not JavaScript: a network error), which then runs what is due.
  With `nativeWorkerScripts:true` and `network:true` in `start`, Lean drives dedicated
  worker entries and same-origin classic imports through `netRequests`, `net` and
  `netCancels`. Each worker's imports use its own response policy and source table.

- `net` (`results`: `[{id, status, statusText, url, headers, bodyBase64}]`, optional
  `elapsedMs`): the host's answers to a turn's `netRequests` (a host that sets
  `network:true` in `start` makes page requests; without it `XMLHttpRequest` is not defined).
  A request with `resolve:true` asks only for the addresses of its URL's host name: its
  answer is `{id, addresses}` and nothing goes to the server. A request with `address` and
  `port` goes to that address only; the host does not resolve the name again (DNS
  rebinding, `Net.PageFetch.emit`). `pageAddress` in `start`: the address the host loaded
  the page from, when it knows it (a local one lets the page reach local addresses).
  `tor:true` in `start` (with `network:true`): Tor mode (`Net.PageFetch.Page.tor`). Then every
  request has `tor:true` and `partition` (the page's origin: the Tor circuit set to use), and
  none has `resolve` or `address`: the host gives it to its Tor client and resolves no name
  itself. Without `tor` the request JSON has no `tor` or `partition` field.
  `elapsedMs` moves the virtual clock before the answers apply (a test host's waiting time).
  On BubblePopJS a dedicated worker's requests are in `netRequests` too, as the page's (ids
  from the page's numbering), and their answers go to the worker (`LeanJSWorkers.giveNet`).
- `syncAnswer` (`answer`, the form of one `results` entry): a sync `XMLHttpRequest` was reached.
  A turn with `netSync` (one request) carries nothing else and changes nothing: the host
  makes the request and answers here, and the action runs again from its start with the
  answer (undo and redo; on a run with several, one more each time). Not on the AOT path.
  Status 0 is a network failure. Every decision is `L4Factoidal.Net.PageFetch`.

`start` also takes `width` and `height` (the viewport in CSS pixels: `innerWidth`,
`innerHeight`), `layout` (the render request whose `layoutFields` lay the page out for
the layout reads of its scripts, `WebDocument.measure`) and `instructionsPerMs` (the
rate of the script clock, `Page.ScriptClock`; by default 100000 for QuickJS-NG in WasmVM and
`LeanJS.stepsPerMs` for BubblePopJS).

Every answer but `info` and `close` is a turn: `session`, `clock`, `changed`,
`commandCount`, `commands` (the whole list, compacted: one write per attribute and per
character data, so bounded by the DOM, in the JSON form of `WebRenderScript.commandJson`,
only when `changed` or `full:true`), `changes` (all changes since the start), the new `logs` and
`errors`, `timers`, `nextTimer`, `frames`, `nextWake`, `quiet`, `instructions`, `jobs`, `animated`
(the animated values of the session's last layout, when it is of the page and the time now: `animatedOf`),
`tasks`, `layouts` (layouts made for the layout reads of scripts in the turn) and `ns`.

**AOT** (docs/designissues/2026-11-08-wasmvm-aot.md). A host with a WebAssembly engine of
its own gives the guest with the family `guest:quickjs-aot`: Lean decodes, validates and
translates it (`Hosts.PageAot.prepare`), and `aotModule` answers the host module as a raw
section of `web_document_call_bin`, with the import table in the head. Then every action
runs the same session program (`Hosts.Page.Prog`) with the host as its machine: while the
program waits for the guest, the answer is `{"session","aot":ASK,"writes"}`; the host does
the ask and calls `resume` with the reply, and passes each import call of the guest to
`host`. The host decides nothing: it copies bytes and calls the functions Lean names.

**BubblePopJS** (docs/designissues/2026-11-08-lean-js-engine.md, section 11), the
JavaScript engine written in Lean. With `engine:"bubblepop"` in `start`, the page's
scripts run in it (`Hosts.LeanJS`): no guest module, the same prelude, the same imports served by
`Hosts.Page` on the same arena, the same typed commands, and the same event code
(`Hosts.PageEvents`). Every later action of that session runs on it; the answers have the
same fields, and `engine:"bubblepop"`. `info` lists the engines (`engines`).

The cost contract: `changed` is true exactly when the turn recorded a DOM change. A
host renders again only then; the render request carries the command list, which is part
of the layout key (`WebDocument.layoutFields`), so a render with the same list reuses the
kept layout (`WebDocument.lookupLayout_eq`). No DOM change: no layout.
-/

set_option compiler.extract_closed false

namespace WebScripts
open L4Factoidal
open L4Factoidal.WasmVM.Hosts

def num (n : Nat) : JSON.Json := .number (toString n)

private def str (j : JSON.Json) (key : String) (fallback : String := "") : String :=
  match j.field? key with | some (.string s) => s | _ => fallback

private def natField (j : JSON.Json) (key : String) : Option Nat :=
  match j.field? key with | some (.number n) => n.toNat? | _ => none

/-- Marks of what a host has already been given. -/
structure Marks where
  logs : Nat := 0
  errors : Nat := 0

/-- Counts of a session before a turn. Only counts: a turn that kept the whole session
alive would copy the module's memory at its first write. -/
structure Before where
  changes : Nat := 0
  /-- The glyph warp of the page (`WebApi.State.glyphWarp`): a turn that changes it is a
  changed turn, so the host draws a new frame. -/
  glyphWarp : Option String := none
  steps : Nat := 0
  jobs : Nat := 0
  tasks : Nat := 0
  layouts : Nat := 0
  /-- The measures that styled the whole document, and those that styled part of it
  (`Page.Reads.wholeStyles`, `partStyles`). -/
  wholeStyles : Nat := 0
  partStyles : Nat := 0
  /-- The layout and style reads (`Page.Reads.queries`, `queryOps`): at most 201 rows. -/
  queries : Nat := 0
  queryOps : Array (Nat × Nat) := #[]

def Before.of (s : Page.Session) : Before :=
  { changes := s.changes, glyphWarp := s.host.web.glyphWarp, steps := s.steps, jobs := s.jobs, tasks := s.tasks, layouts := s.layouts,
    wholeStyles := s.host.reads.wholeStyles, partStyles := s.host.reads.partStyles,
    queries := s.host.reads.queries, queryOps := s.host.reads.queryOps }

def Before.ofLean (s : LeanJS.Session) : Before :=
  { changes := s.changes, glyphWarp := s.host.web.glyphWarp, steps := s.steps, jobs := s.jobs, tasks := s.tasks, layouts := s.layouts,
    wholeStyles := s.host.reads.wholeStyles, partStyles := s.host.reads.partStyles,
    queries := s.host.reads.queries, queryOps := s.host.reads.queryOps }

/-- The reads of each op made since `before`, as "op:count" words: the ops a turn asked for. -/
def readOpsSince (before now : Array (Nat × Nat)) : String :=
  " ".intercalate (now.toList.filterMap fun (op, n) =>
    let was := ((before.find? (·.1 == op)).map (·.2)).getD 0
    if n > was then some s!"{op}:{n - was}" else none)

/-- A turn on the AOT path, waiting for the host. `fresh`: the program, before the
host has made the page's instance; `paused`: stopped at an ask. -/
inductive Stage where
  | fresh (prog : Page.Prog (Except String Page.Session))
  | paused (p : PageAot.Paused (Except String Page.Session))

structure Turn where
  id : Nat
  before : Before
  marks : Marks
  full : Bool
  ns : Nat
  stage : Stage
  /-- The size of the guest's memory, as the host last said. -/
  memSize : Nat := 0
  /-- Writes Lean took at once (they fit the memory); the host makes them before the
  next ask. -/
  pending : Array (Nat × ByteArray) := #[]

/-- Where a BubblePopJS `start` waits for a sync answer: the page and URL of the start, the
session before the classic script that waited, that script and the ones after it, the module
graphs and the scripts that did not load (`startLean`). -/
structure StartPoint where
  html : String
  url : String
  session : LeanJS.Session
  todo : List (Nat × String)
  mods : LeanJSModules.Loaded
  missing : Array String

instance : Inhabited StartPoint := ⟨{ html := "", url := "", session := default, todo := [], mods := {}, missing := #[] }⟩

/-- What the engine says of its audio output (`WebAudioRun`, plan
docs/designissues/2026-11-26-foafnaut-audio-plan.md, section 13): the device's sample rate and
channel count (none: no real-time audio, as in the Wasm build). A new session takes it
(`Page.Limits.audioDevice`). -/
structure AudioEnv where
  device : Option (Float × Nat) := none
  deriving Inhabited

/-- The physical key that the window will release, and the DOM key it produced.
Printable keys may first be reported without a value, followed by committed text. -/
structure NativePressedKey where
  id : Nat
  modifiers : Nat
  value : Option WebDriver.HostKeys.HostKey := none
  deriving DecidableEq

/-- What the engine holds between calls: the prepared module and one session. -/
structure Held where
  module : Option Page.Module' := none
  /-- Canvas 2D pixels go in script turns as host commands (`gpu`) when the host replays page GPU
  commands (`gpuReplay: true`: the Deno host and the Hub). False for a host that replays only
  page WebGPU and WebGL (`gpuReplay: "commands"`: the Rust desktop host and the iOS and Android
  view host, issue https://github.com/danbri/factoidal-core/issues/1311), which gets Canvas 2D
  in its composite frames. Set by each `start`. -/
  gpuCanvasTurns : Bool := true
  moduleBytes : Nat := 0
  session : Option (Nat × Page.Session × Marks) := none
  nextSession : Nat := 1
  /-- The guest translated for the host's engine (`guest:quickjs-aot`). -/
  aot : Option PageAot.Prepared := none
  /-- The AOT turn that waits for the host. -/
  turn : Option Turn := none
  /-- The size of the guest's memory after the last AOT turn. -/
  memSize : Nat := 0
  /-- The Lean engine's realm with the page objects, made at its first page. -/
  leanBase : Option LeanJS.Session := none
  /-- The session on the Lean engine. -/
  leanSession : Option (Nat × LeanJS.Session × Marks) := none
  /-- Keys of this document, kept by physical identity until release or focus loss. -/
  nativePressedKeys : List NativePressedKey := []
  /-- Optional desktop title receipts for the current BubblePopJS document. -/
  reportTabTitle : Bool := false
  lastTabTitle : Option String := none
  /-- The sessions of the current page's sandboxed frames (`HTML.FrameSessions`), by
  `iframe` element, on the interpreter and on the Lean engine; and the arena size up to
  which the page was searched for frames. -/
  frames : Array (Nat × Page.Session) := #[]
  leanFrames : Array (Nat × LeanJS.Session) := #[]
  frameScan : Nat := 0
  /-- The answers of the sync requests of the action being redone (`Net.Xhr`). -/
  syncCache : Array Net.PageFetch.Answer := #[]
  /-- The modules a `start` that waits for sync answers fetched and parsed
  (`LeanJSModules.Fetched`): read only while `syncCache` holds that start's answers, and
  cleared with it, so the next attempt does not decode and parse them again. -/
  moduleMemo : Array LeanJSModules.Fetched := #[]
  /-- The action that waits for the answer to a sync request (`netSync`), and its page and
  request; `syncAnswer` puts the answer in `syncCache` and does the action again. -/
  pendingSync : Option (String × String × JSON.Json) := none
  /-- The entropy of a `start` that waits for sync answers: the start is done again with the
  same, so `Math.random` and `crypto` give the rerun what they gave the run whose request
  the host has answered (a token a script drew is the token the request carried). -/
  startEntropy : Option ByteArray := none
  /-- A BubblePopJS `start` that stopped at a classic script waiting for a sync answer
  (`LeanJS.startUntil`): `syncAnswer` goes on from the session before that script
  (`LeanJS.start_eq_from`) instead of making the whole start again. -/
  startPoint : Option StartPoint := none
  /-- The rest of a BubblePopJS `start` that stopped at its step budget (`sliceSteps`;
  `LeanJS.startSome`): the module scripts and the events still to run, and the scripts that
  did not load. The session's next `advance`, `turn` or `settle` goes on from it; while it is
  held the turn's `nextWake` is the clock (the rest is due at once) and `startMore` is true. -/
  startTodo : Option (LeanJS.StartRest × Array String) := none
  /-- The parse of the page of a `start` that waits for sync answers (its tree, scripts, the
  scripts that did not load, whether it has module scripts), by page, URL and syntax: each
  attempt of the same start parses the same text the same way, so the attempts after the first
  take it (a news page waited for 130 module answers: 1.4 s of parsing). -/
  startParsed : Option (String × String × String × (Array (Nat × String) × Array String × Bool × DOM.Dom)) := none
  /-- The dedicated workers of that session's page (`Hosts.LeanJSWorkers`). -/
  leanWorkers : LeanJSWorkers.Workers := {}
  /-- The embedder uses the ordinary byte transport for dedicated worker entries. -/
  nativeWorkerScripts : Bool := false
  /-- The `layout` request of the session's `start`: its layout reads (`Page.Reads.measure`)
  are made anew from it before each action, with the fonts and images held then. -/
  layoutRequest : JSON.Json := .object []
  /-- The WebDriver endpoint, when the test runner started one (`webdriverStart`): the
  gate's configuration (secret, port), the protocol's state and what this browser is. -/
  webdriver : Option (WebDriver.Gate.Config × WebDriver.Protocol.Server × WebDriver.Protocol.Browser × WebDriver.Window.State × WebDriver.Page.Doc) := none
  /-- The user prompt of the WebDriver session's page that is open (`WebDriver.Prompts`), and
  the command whose page run opened it; that run was undone and is made again with the answer. -/
  wdPrompt : Option (WebDriver.Prompts.Open × WebDriver.Protocol.Command × List String × JSON.Json) := none
  /-- The answers that the next page start of the WebDriver session gives to the dialogs it
  opens (`Page.Limits.prompts`): those given so far to the dialogs of this load. -/
  wdLoadAnswers : Array String := #[]
  /-- The token of `Risk.webdriverFileRead`, when `webdriverStart` accepted it
  (`dangerouslyEnableFileRead`): Element Send Keys to a file input may then ask the host to read
  the files that the client names (`WebDriver.Page.fileRead`). -/
  wdFileRead : Option (Risk.Accepted .webdriverFileRead) := none
  /-- A file upload that waits for the host's read (`webdriverFiles`): the request for the host,
  the file input, the paths, and whether the files are appended (`multiple`). -/
  wdFiles : Option (JSON.Json × JSON.Json × List String × Bool) := none
  /-- WebDriver BiDi (`WebDriver.BiDi`): the BiDi state of the session, and the open WebSocket
  connections by the number that the host was given (`bidiConnect`). A connection value is made
  only by `BiDi.connect` and `session.new`; the host holds only its number. -/
  wdBidi : WebDriver.BiDi.State := {}
  wdConns : List (Nat × WebDriver.BiDi.Conn) := []
  wdNextConn : Nat := 1
  /-- The engine's audio output, set by the engine before each call (`WebAudioRun.before`); a
  session started then takes it (`audioLimits`). -/
  audio : AudioEnv := {}

instance : Inhabited Held := ⟨{}⟩

/-- The audio fields of a new session's limits: the engine's device, and the permission to start
real-time contexts with no user activation when the `start` request has
`dangerouslyPermitAudio: true`. This is the only acceptance of `Risk.audioWithoutActivation` outside
tests. The browser's window sends the field only for the command-line option
`--dangerously-permit-audio` or the Settings switch, and warns when it is on (owner, 2026-11-26,
`CLAUDE.md` "Audio: AAC through AudioToolbox, HRTF data, autoplay rule"); the start request is the
host's, and no page content reaches it. -/
def audioLimits (held : Held) (request : JSON.Json) (lim : Page.Limits) : Page.Limits :=
  { lim with audioDevice := held.audio.device,
             autoplay := if request.field? "dangerouslyPermitAudio" == some (.bool true)
               then some (Risk.dangerouslyAccept .audioWithoutActivation) else none }

/-- The limits of a new session from the engine's start request: `audioLimits`, and the popup
blocker (`Page.Limits.popupBlocker`), off when the request has `allowPopups: true`. The WPT runner
sends it, as the WPT configurations of Chrome (`--disable-popup-blocking`) and Firefox
(`dom.disable_open_during_load`) turn their blockers off; the start request is the host's, and no
page content reaches it. Issue https://github.com/danbri/factoidal-core/issues/1538. -/
def startLimits (held : Held) (request : JSON.Json) (lim : Page.Limits) : Page.Limits :=
  { audioLimits held request lim with
    popupBlocker := (request.field? "allowPopups" != some (.bool true))
    privileged := WebApi.browserPage (str request "url") }

/-- Kind: authority. Says: a session started by `startLimits` is privileged (the page global
`foafnaut`, `WebApi` op 230) only when the start request's document address is a page of the
browser itself (`foafnaut://...`). Does not say: that the host sends the true address (the
hosts load `foafnaut://` addresses only from the engine's own page sources). -/
theorem startLimits_privileged (held : Held) (request : JSON.Json) (lim : Page.Limits)
    (h : (startLimits held request lim).privileged = true) :
    WebApi.browserPage (str request "url") = true := h

/-! `Held` is a field of the engine's state (`WebDocument.Engine`), passed in and given back
by each operation here (issue 390). The caller takes it out of the state before the call,
so the session is not shared and its arrays change in place. -/

/-- Entropy for session `id`'s `crypto.getRandomValues` (`Hosts.WebApi`): 32 bytes of the
machine's generator (`WebWasm.Machine.randomBytes`: `IO.getRandomBytes`, the operating
system's natively and the browser's `crypto.getRandomValues` under Emscripten), then the
session number. Empty when the machine has none (`Id`): the page then has no
`getRandomValues`. -/
def entropy {M : Type → Type} [Monad M] [WebWasm.Machine M] (id : Nat) : M ByteArray := do
  let b ← WebWasm.Machine.randomBytes 32
  return if b.isEmpty then b else b ++ (toString id).toUTF8

/-- Entropy for the workers a turn of session `id` makes (`LeanJSWorkers.Agents.entropy`):
32 fresh bytes `b` of the machine's generator, drawn once for the turn (`turnBytes`), then the
worker's number `id * 65536 + w`, so no two workers share their seed material and none is the
page's. Empty when the machine has none (`Id`). -/
def workerEntropyOf (id : Nat) (b : ByteArray) : Nat → ByteArray :=
  fun w => if b.isEmpty then b else b ++ (toString (id * 65536 + w)).toUTF8

/-- The 32 fresh bytes of a turn (`WebWasm.Machine.randomBytes`), from which its workers' and
its new frames' entropy is made (`workerEntropyOf`, `frameEntropyOf`): one draw a turn. -/
def turnBytes {M : Type → Type} [Monad M] [WebWasm.Machine M] : M ByteArray :=
  WebWasm.Machine.randomBytes 32

def workerEntropy {M : Type → Type} [Monad M] [WebWasm.Machine M] (id : Nat) : M (Nat → ByteArray) :=
  return workerEntropyOf id (← turnBytes)

/-- The `layout` request of a `start` (`Held.layoutRequest`). -/
def layoutOf (request : JSON.Json) : JSON.Json := (request.field? "layout").getD (.object [])

/-- Entropy for the script sessions of the sandboxed frames that a turn of session `id`
starts (`HTML.FrameSessions`): the turn's fresh bytes `b` (`turnBytes`), then `frame:`, `id`
and the `iframe` element `el`; the suffix starts with a letter, so it is never a worker's
(`workerEntropyOf`). A frame's HMAC_DRBG (`Hosts.WebApi`) so never starts from its page's
seed or another frame's: with the page's entropy it would repeat the page's random values,
generated keys and ECDSA nonces (record docs/designissues/2026-11-09-crypto-boundary-security.md,
finding F1). `parent` is the page's entropy: a frame gets none when its page has none, nor
when the machine has none (`Id`). -/
def frameEntropyOf (id : Nat) (parent b : ByteArray) : Nat → ByteArray :=
  fun el => if parent.isEmpty || b.isEmpty then ByteArray.empty
    else b ++ ("frame:" ++ toString id ++ ":" ++ toString el).toUTF8

def actions : List String := ["info", "load", "start", "click", "pointer", "key", "nativeKey", "actions", "message", "webdriverStart", "webdriverCarry", "webdriver", "webdriverFiles", "bidiConnect", "bidi", "bidiClose", "webdriverEndSession", "computed", "resize", "advance", "presentation", "settle", "turn", "close",
  "aotModule", "resume", "host", "frame", "navResponse", "fetched", "net", "syncAnswer", "cookies", "gpuRead", "replaceCheck", "sequentialFocus"]

/-- The actions that name a session the engine holds (`session` in the request). -/
def sessionActions : List String := ["click", "pointer", "key", "actions", "message", "computed", "resize", "advance", "presentation", "settle", "turn",
  "resume", "host", "frame", "navResponse", "fetched", "net", "cookies", "gpuRead"]

/-- The start of the error answer that says the session is gone: the host ends the page's
scripts on it (stops its timers and frames) and asks nothing more of that session. -/
def endedPrefix : String := "scriptSession: session ended: "

/-- The answer after an action, given the session it named (`named`) and the session the
engine held before (`before`) and after (`after`) the call. An action on the current session
that left the engine without it (a failed AOT turn: `answerTurn`) answers that the session
ended, with the cause, so no host takes the answer as a turn or asks the session again. -/
def sealAnswer (action : String) (named before after : Option Nat) (answer : Except String String) : Except String String :=
  if sessionActions.contains action && named.isSome && named == before && after != before then
    .error (endedPrefix ++ match answer with
      | .error e => e
      | .ok _ => "the engine no longer holds it")
  else answer

/-- For every action on the current session `i`: after the call the engine holds session
`i`, or the answer says the session ended. -/
theorem sealAnswer_keeps (action : String) (i : Nat) (after : Option Nat) (answer : Except String String)
    (ha : sessionActions.contains action = true) :
    after = some i ∨ ∃ e, sealAnswer action (some i) (some i) after answer = .error (endedPrefix ++ e) := by
  by_cases h : after = some i
  · exact .inl h
  · refine .inr ⟨match answer with | .error e => e | .ok _ => "the engine no longer holds it", ?_⟩
    unfold sealAnswer
    have ha' : action ∈ sessionActions := by simpa using ha
    rw [if_pos (by simp [ha', h])]

/-- An action that keeps the session keeps its answer. -/
theorem sealAnswer_same (action : String) (named before : Option Nat) (answer : Except String String) :
    sealAnswer action named before before answer = answer := by
  simp [sealAnswer]

/-- The text of an answer, for the checks below. -/
def answerText : Except String String → String
  | .ok a => "ok:" ++ a
  | .error e => "error:" ++ e
#guard answerText (sealAnswer "advance" (some 3) (some 3) none (.error "x")) == "error:scriptSession: session ended: x"
#guard answerText (sealAnswer "advance" (some 3) (some 3) (some 3) (.ok "a")) == "ok:a"
#guard answerText (sealAnswer "start" (some 3) (some 3) (some 4) (.ok "a")) == "ok:a"
#guard answerText (sealAnswer "advance" (some 2) (some 3) none (.error "n")) == "error:n"
#guard answerText (sealAnswer "advance" (some 3) (some 3) none (.ok "{}")) == "error:scriptSession: session ended: the engine no longer holds it"

/-- An answer object with `nextSession` first: the number of the next session. -/
def withNext (n : Nat) (answer : String) : String :=
  if answer.startsWith "{" then "{\"nextSession\":" ++ toString n ++ "," ++ (answer.drop 1).toString else answer

/-- Prepare the guest module: decode, validate, and run the prelude once. -/
def loadModule (held : Held) (bytes : ByteArray) : Held × Except String String :=
  if bytes.size > 8388608 then (held, .error "scriptSession: guest module exceeds 8 MiB") else
  match Page.prepare bytes with
  | .ok m => ({ held with module := some m, moduleBytes := bytes.size, session := none },
      .ok (JSON.Json.object [("module",.bool true),("bytes",num bytes.size)]).toString)
  | .error e => (held, .error s!"scriptSession: guest module: {e}")

/-- Prepare the guest for the host's engine: decode, validate, translate (no run in Lean). -/
def loadAot (held : Held) (bytes : ByteArray) : Held × Except String String :=
  if bytes.size > 8388608 then (held, .error "scriptSession: guest module exceeds 8 MiB") else
  match PageAot.prepare bytes with
  | .ok p => ({ held with aot := some p, module := none, moduleBytes := bytes.size, session := none, turn := none },
      .ok (JSON.Json.object [("module",.bool true),("aot",.bool true),("bytes",num bytes.size),
        ("hostBytes",num p.bytes.size)]).toString)
  | .error e => (held, .error s!"scriptSession: guest module for AOT: {e}")

/-- The guest module as bytes, from `fontLoadBin` with the family `guest:quickjs` (for
the interpreter) or `guest:quickjs-aot` (for the host's engine). -/
def loadModuleBytes (held : Held) (family : String) (bytes : ByteArray) : Held × Except String String :=
  let (held, r) := if family == "guest:quickjs-aot" then loadAot held bytes else loadModule { held with aot := none } bytes
  (held, r.map (withNext held.nextSession))

def commandsJson (s : Page.Session) : JSON.Json :=
  .array (s.commands.toList.map WebRenderScript.commandJson)


/-- What a turn's answer reads of a session, on either engine. -/
structure View where
  host : Page.Host
  steps : Nat
  jobs : Nat
  tasks : Nat
  errors : Array String
  nextFrame : Option Nat
  moveWake : Option Nat
  quiet : Bool
  /-- The page's last user activation (the trusted input state's time); BubblePopJS only. -/
  activated : Option Nat := none

def View.ofPage (s : Page.Session) : View :=
  { host := s.host, steps := s.steps, jobs := s.jobs, tasks := s.tasks, errors := s.errors,
    nextFrame := s.nextFrame, moveWake := s.moveWake, quiet := s.quiet && !s.host.web.net.waiting }

def View.ofLean (s : LeanJS.Session) : View :=
  let e := LeanJS.engine
  { host := s.host, steps := s.steps, jobs := s.jobs, tasks := s.tasks, errors := s.errors,
    nextFrame := e.nextFrame s, moveWake := e.moveWake s, quiet := e.quiet s && !s.host.web.net.waiting,
    activated := s.trusted.activated }

/-- The page's real-time audio contexts for a turn's answer (`audio`), by context id: the state
of each and the frames its rendering side reported. -/
def audioJson (a : L4Factoidal.WebAudio.Api.State) : JSON.Json :=
  .array ((a.realtime.toArray.qsort (fun x y => x.1 < y.1)).toList.map fun (ctx, rt) =>
    .object [("ctx", num ctx), ("state", .string rt.state.text), ("framesRendered", num rt.framesRendered),
      ("framesPlayed", num rt.framesPlayed), ("underruns", num rt.underruns)])

/-- The animated values a turn's answer gives (`animated`): those of the session's last
layout, when that layout is of the page as it is now (no write since, `Reads.version`) and
of the timeline's time now (`Reads.keptNow`): then they are the values the page's scripts
read, and a host passes them to its render requests (`WebDocument.withAnimated`'s field),
so that the frame on screen shows what the scripts see. A page with no animation gives
the empty list then. When the last layout is older than the page or the time, nothing is
answered (a host keeps the list it has): an old value is never given as the present one.
The cost is none: no cascade and no layout is made for the answer. -/
def animatedOf (reads : Page.Reads) (now : Int) : Option (List L4Factoidal.Rendering.Animation.Override) :=
  if reads.kept.map (·.1) == some reads.version && reads.keptNow == now then
    some ((reads.styleKept.map (·.overrides)).getD [])
  else none

/-- Kind: property. Says: with a layout of the page as it is and of the time now, the
answer is the animated values that layout was made with (none for a page without
animations). -/
theorem animatedOf_fresh (reads : Page.Reads) (now : Int)
    (hv : reads.kept.map (·.1) = some reads.version) (hn : reads.keptNow = now) :
    animatedOf reads now = some ((reads.styleKept.map (·.overrides)).getD []) := by
  simp [animatedOf, hv, hn]

/-- Kind: property. Says: when the page was written since its last layout (or was never
laid out), no animated value is answered: a turn never gives values of an older page. -/
theorem animatedOf_written (reads : Page.Reads) (now : Int)
    (hv : (reads.kept.map (·.1) == some reads.version) = false) :
    animatedOf reads now = none := by
  simp [animatedOf, hv]

/-- Kind: property. Says: when the timeline moved since the last layout, no animated
value is answered: a turn never gives values of an earlier time. -/
theorem animatedOf_earlier (reads : Page.Reads) (now : Int) (hn : reads.keptNow ≠ now) :
    animatedOf reads now = none := by
  simp [animatedOf, hn]

/-- The most time between two turns while a real-time audio context runs (plan 13.3). -/
def audioTurnMs : Nat := 25

/-- The host replays page GPU commands (`gpuReplay`: `true`, or `"commands"` for a host that takes
Canvas 2D in its frames; issue https://github.com/danbri/factoidal-core/issues/1311). -/
def gpuReplayAsked (request : JSON.Json) : Bool :=
  request.field? "gpuReplay" == some (.bool true) || request.field? "gpuReplay" == some (.string "commands")

/-- The answer of a turn. `canvasTurns`: `Held.gpuCanvasTurns`. -/
def turnAnswerOf (id : Nat) (before : Before) (s : View) (marks : Marks) (full : Bool) (ns : Nat)
    (extra : List (String × JSON.Json) := []) (canvasTurns : Bool := true) : String × Marks :=
  let dom := s.host.dom
  let changed := dom.changes != before.changes || s.host.web.glyphWarp != before.glyphWarp
  let loop := s.host.loop
  let logs := dom.logs
  let fields : List (String × JSON.Json) := [
    ("session",num id),("clock",num loop.clock),("changed",.bool changed),
    ("commandCount",num dom.commands.size),("changes",num dom.changes)] ++
    (if changed || full then [("commands",.array (dom.commands.toList.map WebRenderScript.commandJson))] else []) ++ [
    ("logs",.array ((logs.extract marks.logs logs.size).toList.map .string)),
    ("errors",.array ((s.errors.extract marks.errors s.errors.size).toList.map .string)),
    ("activated",match s.activated with | some t => num t | none => .null),
    ("audioActivated",.bool s.host.web.audio.activated),("audio",audioJson s.host.web.audio),
    ("timers",num loop.timers.length),
    ("nextTimer",match loop.timers with | t :: _ => num t.due | [] => .null),
    ("frames",num loop.frames.length),
    -- a task still queued (an advance that stopped between tasks, `sliceSteps`) is due now
    -- a real-time audio context that runs, or waits for its rendering side to answer a call: a
    -- turn at most 25 ms ahead, so that its events are delivered (`WebAudio.Api.needsTurns`)
    ("nextWake",match [if loop.idle then none else some loop.clock, loop.timers.head?.map (·.due), s.nextFrame, s.moveWake,
        if L4Factoidal.WebAudio.Api.needsTurns s.host.web.audio then some (loop.clock + audioTurnMs) else none].filterMap (fun x => x) with
      | [] => .null
      | t :: ts => num (ts.foldl min t)),
    ("quiet",.bool s.quiet),
    ("instructions",num (s.steps - before.steps)),("jobs",num (s.jobs - before.jobs)),
    ("tasks",num (s.tasks - before.tasks)),("layouts",num (s.host.reads.layouts - before.layouts)),
    ("wholeStyles",num (s.host.reads.wholeStyles - before.wholeStyles)),("partStyles",num (s.host.reads.partStyles - before.partStyles)),
    ("wholeWhy",.string (" ".intercalate (s.host.reads.wholeWhy.toList.map fun (k, n) => k ++ ":" ++ toString n))),
    -- (why each layout was made, counted since the session started: `Page.Host.layoutWhy`)
    ("layoutWhy",.string (" ".intercalate (s.host.reads.layoutWhy.toList.map fun (k, n) => k ++ ":" ++ toString n))),
    ("reads",num (s.host.reads.queries - before.queries)),("readOps",.string (readOpsSince before.queryOps s.host.reads.queryOps)),
    ("ns",num ns)] ++
    (match animatedOf s.host.reads s.host.anim.now with
      | some values => [("animated",.array (values.map fun o =>
          .array [.number (toString o.node),.string o.property,.string o.value,.bool o.transition]))]
      | none => []) ++ extra
  let text := (JSON.Json.object fields).toString
  -- The page's GPU commands, validated by Lean (L4Factoidal.PageGpu): the host replays them
  -- on its WebGPU device. They need no layout; the canvas rectangles come with a render.
  let gpu := dom.gpuOut
  -- Canvas 2D (PageCanvas): the pixels of each canvas drawn in the turn, as host commands
  -- of the same list (a texture, then its pixels), blitted like a WebGPU canvas.
  -- Only for a host that replays the page's GPU commands (`gpuReplay`, `PageGpu.State.replay`):
  -- another host gets the canvas pixels in its frames (`WebDocument.canvasImageNodes`), and the
  -- pixels of each drawn canvas in each turn (RLE, base64) would be work that it throws away
  -- (issue 1473: Particle Rex on the iPhone).
  let canvas := if dom.gpu.replay && canvasTurns then dom.canvas.hostCmds else []
  let text := if gpu.isEmpty && canvas.isEmpty then text else
    (text.dropEnd 1).toString ++ ",\"gpuPage\":" ++ toString dom.gpu.page ++ ",\"gpu\":[" ++
      ",".intercalate (gpu.toList.map PageGpu.Wire.HostCmd.json ++ canvas.map (PageCanvas.HostCmd.json dom.gpu.page)) ++ "]}"
  (text, { logs := logs.size, errors := s.errors.size })

def turnAnswer (id : Nat) (before : Before) (s : Page.Session) (marks : Marks) (full : Bool) (ns : Nat)
    (extra : List (String × JSON.Json) := []) (canvasTurns : Bool := true) : String × Marks :=
  turnAnswerOf id before (View.ofPage s) marks full ns extra canvasTurns

/-- The page requests and cancels a turn carries away (the host keeps them from here). -/
def netDrained (w : WebApi.State) : WebApi.State :=
  { w with net := { w.net with outbox := #[], cancels := #[], syncAnswers := #[], syncUsed := 0 } }

/-- The canvas store after a turn answer: the canvas pixels are the host's when the turn carried
them (`gpuReplay`). Another host gets them from a frame, which resets the damage itself
(`WebDocument.canvasesSent`, issue https://github.com/danbri/factoidal-core/issues/1502): until
2026-12-08 the damage was reset after every turn, so a composite frame had no drawn rectangle. -/
def canvasAfterTurn (dom : Dom.State) (canvasTurns : Bool := true) : PageCanvas.Store :=
  if dom.gpu.replay && canvasTurns then dom.canvas.sent else dom.canvas

/-- The session after a turn answer: the GPU commands it carried are the host's now. -/
def drained (s : Page.Session) (canvasTurns : Bool := true) : Page.Session :=
  { s with host := { s.host with dom := { s.host.dom with gpuOut := #[], canvas := canvasAfterTurn s.host.dom canvasTurns,
                                                           gpu := s.host.dom.gpu.newFrame, pageNavigation := none },
                                  web := netDrained s.host.web } }

def drainedLean (s : LeanJS.Session) (canvasTurns : Bool := true) : LeanJS.Session :=
  -- the page's own navigation is said once (`navFields`)
  let s := if s.host.dom.pageNavigation.isNone then s else s.setHost { s.host with dom := { s.host.dom with pageNavigation := none } }
  let h := s.host
  let web := if h.web.net.outbox.isEmpty && h.web.net.cancels.isEmpty && h.web.net.syncAnswers.isEmpty then h.web else netDrained h.web
  if h.dom.gpuOut.isEmpty && (h.dom.canvas.drawn.isEmpty || !h.dom.gpu.replay) && h.web.net.outbox.isEmpty && h.web.net.cancels.isEmpty && h.web.net.syncAnswers.isEmpty then s else
  s.setHost { h with dom := { h.dom with gpuOut := #[], canvas := canvasAfterTurn h.dom canvasTurns, gpu := h.dom.gpu.newFrame }, web }

/-- The host's answers to the page's GPU readbacks (`PageGpu.deliver`; record
2026-11-14-gpu-compute-and-webnn.md): `results` of `{ticket, dataBase64}` or
`{ticket, error: true}`. Each answered ticket is the page's callback (the prelude's
`mapAsync` registered it), queued as a task; an answer for no waiting readback, or of the
wrong size, is dropped (the readback then fails). -/
def gpuGive (h : Page.Host) (request : JSON.Json) : Page.Host := Id.run do
  let xs := match request.field? "results" with
    | some (.array xs) => xs
    | _ => []
  -- the host's watchdog: a frame of the page's GPU work did not finish in time (page-gpu.mjs)
  let lost := xs.any fun x => x.field? "lost" == some (.bool true)
  let mut gpu := if lost then h.dom.gpu.lose else h.dom.gpu
  -- a lost page's waiting readbacks end: their callbacks run and find no bytes
  let mut loop := if lost then h.dom.gpu.pending.foldl (fun l r => l.queueTask .other r.1) h.loop else h.loop
  for x in xs.take PageGpu.maxPending do
    let t := (natField x "ticket").getD 0
    if (PageGpu.pendingOf gpu t).isNone then continue
    let data := match x.field? "dataBase64" with
      | some (.string b) => Rendering.SfntProfile.decodeBase64 b
      | _ => none
    gpu := match data.bind (PageGpu.deliver gpu t) with
      | some g => g
      | none => PageGpu.fail gpu t
    loop := loop.queueTask .other t
  return { h with dom := { h.dom with gpu }, loop }

/-- What Canvas 2D draws with and the layout reads, given anew before each action: the
fonts and images the engine holds may have changed since the page started (`fontLoad`,
`imageLoad`, `imageDrop`), and a read lays the page out with those held at the read, as
the frame does. A layout already made for the DOM's version is kept (`Reads.kept`).

The last style measure (`Reads.styleKept`) and the elements written since it
(`Reads.styleWrites`) are kept too: the cascade reads the DOM, its style sheets and the
viewport, not the held fonts or images, and `Host.measureNow` styles the whole document again
when any of those changed (viewport, `version`, sheet signature). Until 2026-12-03 both were
cleared here, so every action, the presentation turn of each animation frame included,
styled the whole document (`wholeWhy` "first"). -/
def setReads (held : Held) (env : PageCanvas.Env) (measure : Option Page.Measure) : Held :=
  let page := fun (h : Page.Host) => { h with reads := { h.reads with canvasEnv := env, measure } }
  { held with
    session := held.session.map fun (id, s, m) => (id, { s with host := page s.host }, m),
    leanSession := held.leanSession.map fun (id, s, m) => (id, s.setHost (page s.host), m) }

/-- The session's reads after the page it lays out changed with no write of its scripts: the
kept layout is dropped and the version raised, so the next read lays the page out again
and styles it whole (`Reads.styleVersion` stays behind the version: a cascade, never a
stale style). -/
def staleReads (held : Held) : Held :=
  let page := fun (h : Page.Host) => { h with reads := { h.reads with kept := none, version := h.reads.version + 1 } }
  { held with
    session := held.session.map fun (id, s, m) => (id, { s with host := page s.host }, m),
    leanSession := held.leanSession.map fun (id, s, m) => (id, s.setHost (page s.host), m) }

/-- The held layout request after an action that carries `layout`: a host sends it when the
page its session lays out changed after `start` (a style sheet or an image that it
fetched late, for an element a script made; an imported sheet; another text size), so the
layout that the page's scripts read is the one the page is drawn with. `start` sets the
request itself. A `layout` that is the held one changes nothing and keeps the kept layout.
Until 2026-11-14 the request was fixed at `start`: late sheets reached the renders and not
the scripts' reads. -/
def takeLayout (held : Held) (action : String) (request : JSON.Json) : Held :=
  if action == "start" then held else
  match request.field? "layout" with
  | some layout => if layout == held.layoutRequest then held else staleReads { held with layoutRequest := layout }
  | none => held

/-- Kind: property. Says: `start` is not touched by `takeLayout` (it sets the layout request
itself). -/
theorem takeLayout_start (held : Held) (request : JSON.Json) : takeLayout held "start" request = held := by
  simp [takeLayout]

/-- Kind: property (zero cost). Says: an action with no `layout` field leaves the session
as it was: its layout request, its kept layout and its version. A host that never sends
the field pays nothing. -/
theorem takeLayout_absent (held : Held) (action : String) (request : JSON.Json)
    (h : request.field? "layout" = none) : takeLayout held action request = held := by
  unfold takeLayout
  split <;> simp [h]

/-- The page's arena, parsed as `WebDocument.prepareDOM` parses it, so node numbers agree
with a render's replay of the commands. -/
def parse (html url : String) (kind : String := "") : Except String DOM.Dom :=
  if html.utf8ByteSize > 16777216 then .error "document HTML exceeds 16 MiB"
  else if DOM.xmlSyntax url kind then DOM.parseXmlDocument html
  else .ok (DOM.parseHtmlDocument html)

/-- Validate input-only startup before the generic start can resume a continuation.
The current document is parsed once and carried into startup. This narrow mode admits
no author script/handler entry points or child frames; the built-in input prelude still runs. -/
def inputOnlyDocument (enabled pending : Bool) (html url kind : String) :
    Except String (Option DOM.Dom) := do
  if !enabled then return none
  if pending then throw "scriptSession: default input cannot resume a script startup"
  let dom ← parse html url kind
  if !WebRenderScript.inputOnlyAllowed dom then
    throw "scriptSession: default input requires a scriptless document without frames"
  return some dom

/-- Kind: compatibility property.
Says: an ordinary start needs no extra parse or input-only admission check.
Does not say: ordinary page scripts are permitted by every browser setting. -/
theorem inputOnlyDocument_normal (pending : Bool) (html url kind : String) :
    inputOnlyDocument false pending html url kind = .ok none := rfl

/-- Kind: refusal property.
Says: input-only startup refuses a pending continuation before parsing or running it.
Does not say: all possible host interleavings are modelled by the supplied pending flag. -/
theorem inputOnlyDocument_pending (html url kind : String) :
    inputOnlyDocument true true html url kind =
      .error "scriptSession: default input cannot resume a script startup" := rfl

#print axioms inputOnlyDocument_normal
#print axioms inputOnlyDocument_pending

#guard (inputOnlyDocument true false "<input>" "https://example.test/" "").isOk
#guard !(inputOnlyDocument true false "<input onfocus='1'>" "https://example.test/" "").isOk
#guard !(inputOnlyDocument true false "<iframe srcdoc='&lt;script>1&lt;/script>'></iframe>" "https://example.test/" "").isOk

/-- The classic scripts in document order, with the sources a host supplied for `src`
scripts. A `src` script with no source is skipped and reported. `modules`: the engine runs
module scripts (BubblePopJS, `LeanJSModules`), so they are not reported, and a classic script
with `nomodule` is not run; the third answer says whether the page has a module script. -/
def scriptSources (dom : DOM.Dom) (request : JSON.Json) (modules : Bool := false) :
    Except String (Array (Nat × String) × Array String × Bool) := do
  let resources := match request.field? "resources" with | some (.array rs) => rs | _ => []
  if resources.length > 64 then throw "scriptSession: more than 64 script resources"
  let mut out := #[]
  let mut missing := #[]
  let mut hasModule := false
  for r in WebRenderScript.scriptRecords dom do
    let kind := str r "kind"
    let some id := natField r "nodeId" | throw "scriptSession: script nodeId"
    if kind == "module" then
      hasModule := true
      if !modules then missing := missing.push s!"module script {id} is not run"
    if kind != "classic" then continue
    if modules && r.field? "nomodule" == some (.bool true) then continue
    let src := str r "src"
    if src.isEmpty then out := out.push (id, str r "source")
    else
      match resources.find? (fun x => natField x "nodeId" == some id) with
      | some x =>
        let source := str x "source"
        if source.utf8ByteSize > WebRender.maxSourceBytes then throw "scriptSession: a script exceeds 16 MiB"
        out := out.push (id, source)
      | none => missing := missing.push s!"script {src} was not supplied"
  return (out, missing, hasModule)

/-- The pointer data of a `pointer` request as the JSON init of its events: the
coordinates of the `nodeAt` answer (`clientX`, `clientY`, `pageX`, `pageY`, `offsetX`,
`offsetY`), `button`, `buttons`, `pointerId`, `pressure`, `width`, `height`, and
`pointerType` (mouse, pen or touch). Only numbers of these names pass, so the prelude
reads nothing else. -/
def pointerInit (request : JSON.Json) : String :=
  let numeric := ["clientX","clientY","pageX","pageY","offsetX","offsetY","screenX","screenY","movementX","movementY",
    "button","buttons","pointerId","pressure","width","height","tiltX","tiltY"]
  let fields := numeric.filterMap fun k => match request.field? k with
    | some (.number n) => some (k,JSON.Json.number n)
    | _ => none
  let kind := str request "pointerType" "mouse"
  let kind := if ["mouse","pen","touch"].contains kind then kind else "mouse"
  let screen := (if fields.any (·.1 == "screenX") then [] else (fields.find? (·.1 == "clientX")).map (fun f => ("screenX",f.2)) |>.toList) ++
    (if fields.any (·.1 == "screenY") then [] else (fields.find? (·.1 == "clientY")).map (fun f => ("screenY",f.2)) |>.toList)
  let modifiers := match natField request "modifiers" with
    | none => []
    | some flags => [("shiftKey", .bool (flags.testBit 0)), ("metaKey", .bool (flags.testBit 1)),
      ("altKey", .bool (flags.testBit 2)), ("ctrlKey", .bool (flags.testBit 3))]
  (JSON.Json.object (fields ++ screen ++ modifiers ++ [("pointerType",.string kind),("isPrimary",.bool true)] ++
    (if fields.any (·.1 == "pointerId") then [] else [("pointerId",num 1)]))).toString

def boolField (request : JSON.Json) (k : String) : Bool := request.field? k == some (.bool true)

/-! ### The viewport `meta` element (issue 1473)

A mobile browser lays a page out at the width that the page's `<meta name="viewport">`
asks for and scales the result to the screen: Mobile Safari (WebKit
`Source/WebCore/page/ViewportConfiguration.cpp`, `webpageParameters`: width 980 when the page
has no viewport `meta`) and Chrome on Android (the same 980 default). `width=device-width` is
the screen width in CSS px; `width=N` is N; with no width, `initial-scale=s` gives the screen
width divided by s. `viewportMetaOn` decides whether a request uses it: the request field
`viewportMeta: true` (the layout differential's captures), or an iOS host (`platform: "ios"`)
with Boring mode on (`boringMode: true`, the saved setting, which the host passes as a fact:
Mobile Safari does this). Without it the page is laid out at the window width, as before;
desktop hosts send no `platform: "ios"`. -/

/-- Whether a layout request lays the page out at its viewport `meta` width. -/
def viewportMetaOn (request : JSON.Json) : Bool :=
  request.field? "viewportMeta" == some (.bool true) ||
    (request.field? "platform" == some (.string "ios") && request.field? "boringMode" == some (.bool true))

#guard viewportMetaOn (.object [("viewportMeta",.bool true)])
#guard viewportMetaOn (.object [("platform",.string "ios"),("boringMode",.bool true)])
#guard !viewportMetaOn (.object [("platform",.string "ios"),("boringMode",.bool false)])
#guard !viewportMetaOn (.object [("platform",.string "ios")])
#guard !viewportMetaOn (.object [("platform",.string "mac"),("boringMode",.bool true)])
#guard !viewportMetaOn (.object [])

/-- The `content` of the last `<meta name="viewport">` of the document (WebKit takes the
last one); none when there is none. -/
def viewportMetaContent (dom : DOM.Dom) : Option String := Id.run do
  let mut found : Option String := none
  for id in dom.treeOrder 0 do
    let n := dom.get id
    if DOM.Dom.isHtmlElement n "meta" && (Rendering.CSS.attrValue n "name").trimAscii.toString.toLower == "viewport" then
      found := some (Rendering.CSS.attrValue n "content")
  return found

/-- The pairs of a viewport `content`: separated by `,` or `;`, `key=value`, keys and values
ASCII-lowercased and trimmed. -/
def viewportPairs (content : String) : List (String × String) :=
  ((content.replace ";" ",").splitOn ",").filterMap fun part =>
    match part.splitOn "=" with
    | [k, v] => some (k.trimAscii.toString.toLower, v.trimAscii.toString.toLower)
    | _ => none

/-- A non-negative decimal in thousandths ("1.25" is 1250); none when it is not one. -/
def thousandths (s : String) : Option Nat :=
  match s.splitOn "." with
  | [w] => w.toNat?.map (· * 1000)
  | [w, f] =>
    let w := if w.isEmpty then some 0 else w.toNat?
    let f3 := (f.take 3).toString
    let f := if f3.isEmpty then some 0 else f3.toNat?.map (· * 10 ^ (3 - f3.length))
    match w, f with
    | some a, some b => some (a * 1000 + b)
    | _, _ => none
  | _ => none

/-- WebKit's layout width for a page with no viewport `meta` (`webpageParameters`). -/
def defaultLayoutWidth : Nat := 980

/-- The layout width in CSS px of a page whose viewport `content` is `content`, on a screen
`deviceCss` CSS px wide. -/
def viewportLayoutWidth (content : Option String) (deviceCss : Nat) : Nat :=
  match content with
  | none => defaultLayoutWidth
  | some c =>
    let ps := viewportPairs c
    match ps.lookup "width" with
    | some "device-width" => deviceCss
    | some v =>
      match (v.takeWhile Char.isDigit).toString.toNat? with
      | some w => min 10000 (max 1 w)
      | none => deviceCss
    | none =>
      match (ps.lookup "initial-scale").bind thousandths with
      | some s => if s == 0 then deviceCss else min 10000 (max 1 (deviceCss * 1000 / s))
      | none => deviceCss

#guard viewportLayoutWidth none 390 == 980
#guard viewportLayoutWidth (some "width=device-width, initial-scale=1") 390 == 390
#guard viewportLayoutWidth (some "width=1120") 390 == 1120
#guard viewportLayoutWidth (some "initial-scale=1.0") 390 == 390
#guard viewportLayoutWidth (some "initial-scale=0.5") 390 == 780
#guard viewportLayoutWidth (some " WIDTH = Device-Width ; user-scalable=no") 412 == 412
#guard thousandths "1.25" == some 1250 && thousandths ".5" == some 500 && thousandths "x" == none

/-- The page viewport in CSS px that page scripts see (`innerWidth`, `innerHeight`,
`document.documentElement.clientWidth`, `matchMedia` widths), for a window `width` by `height`
CSS px: with `viewportMetaOn`, the layout width of the page's viewport `meta`
(`viewportLayoutWidth`) and the height in the same ratio, as Mobile Safari's layout viewport;
else the window. -/
def viewportLayoutSize (layout : JSON.Json) (content : Option String) (width height : Nat) : Nat × Nat :=
  if !viewportMetaOn layout || width == 0 then (width, height) else
  let w := viewportLayoutWidth content width
  (w, height * w / width)

#guard viewportLayoutSize (.object [("viewportMeta",.bool true)]) none 390 700 == (980, 1758)
#guard viewportLayoutSize (.object [("viewportMeta",.bool true)]) (some "width=device-width") 390 700 == (390, 700)
#guard viewportLayoutSize (.object []) none 390 700 == (390, 700)

/-- The page's viewport in CSS pixels: the window's `width`, and its `height` less the
full chrome of `shell` (the rows that a render lays the page out in,
`WebDocument.layoutTop`), in device pixels, over the screen's device pixels for each CSS
pixel, `zoomUnit` (percent; 100 if absent), as `WebDocument.layOut` lays the page out. -/
def viewport (request : JSON.Json) : Option (Nat × Nat) := do
  let w ← natField request "width"
  let h ← natField request "height"
  let top := match request.field? "shell" with
    | some j => WebShell.fullHeight (WebShell.Shell.ofJson j) w
    | none => 0
  let unit := match natField request "zoomUnit" with | some u => if u == 0 then 100 else u | none => 100
  if unit == 100 then return (w, max 1 (h - top))
  return (max 1 (w*100/unit), max 1 ((h - top)*100/unit))

/-- The page's viewport as its scripts see it (`innerWidth`, `innerHeight`, the root's
`clientWidth`, `matchMedia` widths): `viewport`, then, when the session's `layout` lays the
page out at its viewport `meta` width (`viewportMetaOn`), that layout width
(`viewportLayoutSize`), so that scripts and the frames agree (issue 1473). -/
def pageViewport (layout request : JSON.Json) (dom : DOM.Dom) : Option (Nat × Nat) :=
  (viewport request).map fun (w, h) => viewportLayoutSize layout (viewportMetaContent dom) w h

#guard pageViewport (.object [("platform",.string "ios"),("boringMode",.bool true)])
  (.object [("width",.number "1170"),("height",.number "2100"),("zoomUnit",.number "300")])
  (DOM.parseHtmlDocument "<p>no meta</p>") == some (980, 1758)
#guard pageViewport (.object [("platform",.string "ios"),("boringMode",.bool true)])
  (.object [("width",.number "1170"),("height",.number "2100"),("zoomUnit",.number "300")])
  (DOM.parseHtmlDocument "<meta name=viewport content='width=1120'><p>x</p>") == some (1120, 2010)
#guard pageViewport (.object [("platform",.string "ios"),("boringMode",.bool true)])
  (.object [("width",.number "1170"),("height",.number "2100"),("zoomUnit",.number "300")])
  (DOM.parseHtmlDocument "<meta name=viewport content='width=device-width'><p>x</p>") == some (390, 700)
#guard pageViewport (.object [("platform",.string "mac"),("boringMode",.bool true)])
  (.object [("width",.number "1170"),("height",.number "2100"),("zoomUnit",.number "300")])
  (DOM.parseHtmlDocument "<p>no meta</p>") == some (390, 700)

def pointerKind : String → Option Page.PointerKind
  | "down" => some .down | "move" => some .move | "up" => some .up | "cancel" => some .cancel | _ => none


/-! ## The AOT path: the session program with the host as its machine -/

private def b64Digit (n : Nat) : UInt8 :=
  if n < 26 then (65 + n).toUInt8 else if n < 52 then (71 + n).toUInt8
  else if n < 62 then (n - 4).toUInt8 else if n == 62 then 43 else 47

/-- Base64 of bytes. -/
def base64 (b : ByteArray) : String := Id.run do
  let mut out := ByteArray.emptyWithCapacity ((b.size + 2) / 3 * 4)
  let mut i := 0
  for _ in [0:(b.size + 2) / 3] do
    let x0 := b[i]!.toNat
    let x1 := if i + 1 < b.size then b[i+1]!.toNat else 0
    let x2 := if i + 2 < b.size then b[i+2]!.toNat else 0
    let w := x0 * 65536 + x1 * 256 + x2
    out := out.push (b64Digit (w / 262144)) |>.push (b64Digit (w / 4096 % 64))
    out := out.push (if i + 1 < b.size then b64Digit (w / 64 % 64) else 61)
    out := out.push (if i + 2 < b.size then b64Digit (w % 64) else 61)
    i := i + 3
  return String.fromUTF8! out

def writesJson (ws : Array (Nat × ByteArray)) : JSON.Json :=
  .array (ws.toList.map fun (p, b) => .array [num p, .string (base64 b)])

def typeName : WasmVM.ValType → String
  | .i32 => "i32" | .i64 => "i64" | .f32 => "f32" | .f64 => "f64" | _ => "ref"

/-- The head of `aotModule`: what the host needs to make an instance and pass calls back.
For import `k` (named `aot.i{k}`): its parameter and result types and the ranges its host
function reads (`[ptrArg, lenArg, bound]`). -/
def moduleHead (p : PageAot.Prepared) : JSON.Json :=
  .object [("bytes",num p.bytes.size),("guestBytes",num p.guestBytes),
    ("importModule",.string WasmVM.Aot.importModule),("fuel",.string WasmVM.Aot.fuelExport),
    ("memory",.string "memory"),("exports",.array (Page.exportNames.toList.map .string)),
    ("imports",.array ((p.types.zip p.reads).zipIdx.toList.map fun ((t, rs), k) => .object [
      ("name",.string (WasmVM.Aot.importName k)),
      ("params",.array (t.params.toList.map (.string ∘ typeName))),
      ("results",.array (t.results.toList.map (.string ∘ typeName))),
      ("reads",.array (rs.map fun r => .array [num r.ptr, num r.len, num r.bound]))]))]

private def intOf? : JSON.Json → Option Int
  | .number n => n.toInt?
  | .string n => n.toInt?
  | _ => none

/-- An argument of the host as a value of type `t`: i32 as a JavaScript number (signed or
not), i64 as a decimal string (a JavaScript BigInt). -/
def valueOf (t : WasmVM.ValType) (j : JSON.Json) : Option WasmVM.Value :=
  match t, intOf? j with
  | .i32, some i => some (.i32 (Int.toNat (i % 4294967296)).toUInt32)
  | .i64, some i => some (.i64 (Int.toNat (i % 18446744073709551616)).toUInt64)
  | _, _ => none

def valueJson : WasmVM.Value → JSON.Json
  | .i32 v => num v.toNat
  | .i64 v => .string (toString v.toNat)
  | _ => .null

def askJson (fuel : Nat) : Page.Ask → JSON.Json
  | .invoke fa args => .object [("do",.string "invoke"),("export",.string (Page.exportNames[fa]?.getD "")),
      ("args",.array (args.toList.map valueJson)),("fuel",num fuel)]
  | .read p n => .object [("do",.string "read"),("ptr",num p),("len",num n)]
  | .write p b => .object [("do",.string "write"),("ptr",num p),("bytes",.string (base64 b))]

abbrev Result := Except String Page.Session

/-- Go on until an ask for the host or the end. A write that fits the memory is taken at
once (the host makes it before the next ask, in order); one that does not is an error to
the program, as the interpreter's `writeMem` gives. -/
def stepTurn (t : Turn) (cur : Result ⊕ PageAot.Paused Result) : Turn × Option Result := Id.run do
  let mut t := t
  let mut cur := cur
  for _ in [0:1048576] do
    match cur with
    | .inl r => return (t, some r)
    | .inr p =>
      match p.ask with
      | .write ptr b =>
        if ptr + b.size ≤ t.memSize then
          t := { t with pending := t.pending.push (ptr, b) }
          cur := p.resume (.wrote (.ok ()))
        else cur := p.resume (.wrote (.error "out of bounds memory access"))
      | _ => return ({ t with stage := .paused p }, none)
  return (t, some (.error "scriptSession: too many writes in a row"))

/-- The answer after a step: the next ask, or the turn's answer. -/
def answerTurn (held : Held) (t : Turn) (r : Option Result) (ns : Nat) : Held × Except String String :=
  let t := { t with ns := t.ns + ns }
  let writes := ("writes", writesJson t.pending)
  match r with
  | none =>
    let ask := match t.stage with
      | .fresh _ => JSON.Json.object [("do",.string "instantiate")]
      | .paused p => askJson p.session.limits.fuel p.ask
    ({ held with turn := some { t with pending := #[] } },
     .ok (JSON.Json.object [("session",num t.id),("aot",ask),writes]).toString)
  | some (.error e) => ({ held with turn := none, session := none }, .error s!"scriptSession: {e}")
  | some (.ok s) =>
    let (answer, marks) := turnAnswer t.id t.before s t.marks t.full t.ns [writes,("memSize",num t.memSize)] held.gpuCanvasTurns
    ({ held with turn := none, session := some (t.id, drained s held.gpuCanvasTurns, marks), memSize := t.memSize }, .ok answer)

/-- Begin an AOT turn with a program. -/
def beginTurn {M : Type → Type} [Monad M] [WebWasm.Machine M] (held : Held) (id : Nat) (before : Before) (marks : Marks) (full : Bool) (fresh : Bool)
    (prog : Page.Prog Result) : M (Held × Except String String) := do
  let t : Turn := { id, before, marks, full, ns := 0, stage := .fresh prog, memSize := held.memSize }
  if fresh then return answerTurn held t none 0
  let ((t, r), ns) ← WebWasm.timed fun _ => stepTurn t (PageAot.Prog.next prog)
  return answerTurn held t r ns

/-- The host's reply to the ask the turn waits on. -/
def resumeTurn {M : Type → Type} [Monad M] [WebWasm.Machine M] (held : Held) (t : Turn) (reply : JSON.Json) : M (Held × Except String String) := do
  let memSize := (natField reply "memSize").getD t.memSize
  let t := { t with memSize }
  let fail := fun (e : String) => answerTurn held t (some (.error e)) 0
  match t.stage with
  | .fresh prog =>
    if let some (.string e) := reply.field? "error" then return fail s!"host instance: {e}"
    let ((t, r), ns) ← WebWasm.timed fun _ => stepTurn t (PageAot.Prog.next prog)
    return answerTurn held t r ns
  | .paused p =>
    let next : Except String (PageAot.Paused Result × Page.Reply) := match p.ask with
      | .invoke _ _ =>
        let left := ((reply.field? "fuel").bind intOf?).getD 0
        let o : WasmVM.Outcome := match reply.field? "values", reply.field? "trap", reply.field? "exit" with
          | some (.array vs), _, _ => .values (vs.toArray.filterMap (valueOf .i32))
          | _, some (.string m), _ => .trap (.host m)
          | _, _, some (.number n) => .exit (n.toNat?.getD 0)
          | _, _, _ => .trap (.host "the host gave no outcome")
        .ok (PageAot.ranReply p o left)
      | .read _ _ =>
        match reply.field? "bytes", reply.field? "error" with
        | some (.string b), _ => match Rendering.SfntProfile.decodeBase64 b with
          | some bytes => .ok (p, .bytes (.ok bytes))
          | none => .error "the host's bytes are not Base64"
        | _, some (.string e) => .ok (p, .bytes (.error e))
        | _, _ => .error "the host gave no bytes"
      | .write _ _ => .error "a write is not asked of the host"
    match next with
    | .error e => return fail e
    | .ok (p, r) =>
      let ((t, r), ns) ← WebWasm.timed fun _ => stepTurn t (p.resume r)
      return answerTurn held t r ns

/-- One import call of the guest, passed back by the host while it runs an export. -/
def hostCall {M : Type → Type} [Monad M] [WebWasm.Machine M] (held : Held) (aot : PageAot.Prepared) (t : Turn) (request : JSON.Json) :
    M (Held × Except String String) := do
  match t.stage with
  | .fresh _ => return (held, .error "scriptSession: no run waits for a host call")
  | .paused p =>
    let id := (natField request "id").getD 0
    let memSize := (natField request "memSize").getD t.memSize
    let args := match request.field? "args" with | some (.array a) => a | _ => []
    let params := (aot.types[id]?.map (·.params)).getD #[]
    let vals := (params.toList.zip args).filterMap fun (ty, j) => valueOf ty j
    let segs := match request.field? "reads" with
      | some (.array rs) => rs.toArray.filterMap fun r => match r with
        | .array [.number q, .string b] => match q.toNat?, Rendering.SfntProfile.decodeBase64 b with
          | some q, some bytes => some (q, bytes)
          | _, _ => none
        | _ => none
      | _ => #[]
    if vals.length != params.size || args.length != params.size then
      return (held, .ok (JSON.Json.object [("trap",.string s!"aot: wrong arguments for import {id}")]).toString)
    let fuelLeft := ((request.field? "fuel").bind intOf?).getD (Int.ofNat p.session.limits.fuel)
    let ((p, r, writes), ns) ← WebWasm.timed fun _ => PageAot.serveHost p id vals.toArray memSize segs fuelLeft
    let t := { t with stage := .paused p, memSize, ns := t.ns + ns }
    let answer := match r with
      | .values vs => JSON.Json.object [("results",.array (vs.toList.map valueJson)),("writes",writesJson writes)]
      | .trap m => .object [("trap",.string m)]
      | .exit n => .object [("exit",num n)]
    return ({ held with turn := some t }, .ok answer.toString)

/-! ## BubblePopJS, the engine written in Lean -/

/-! ### Frame documents (HTML §4.8.5)

The script session gives every connected `iframe` a browsing context (`frames:true`):
`about:blank` at once, a `srcdoc` document that Lean parses and loads after the turn
(`srcdocLoads`), and a URL for the embedder when it set `navigations:true` in `start`: each
turn lists them (`navigations`), and the embedder answers each with the action `frame`. A
frame's scripts run in the page's realm with `document` the frame's
(`Page.Session.loadFrameP`, `LeanJS.loadFrame`). Not on the AOT path (the Hub). -/

/-- Rounds of `srcdoc` loads after a turn (for frames in frames). -/
def frameRounds : Nat := 4

/-- A navigation that Lean answers itself, with no request to the embedder: a `srcdoc`
document, or a `blob:` URL (File API §8.3: the entry is in the engine, and only its own
origin reads it). -/
def leanNavigation (u : String) : Bool := u == "about:srcdoc" || u.startsWith "blob:"

/-- The document of a frame's navigation to the `blob:` URL `u`: the blob's text when the
page's own origin made the URL (`Net.Xhr.State.blobOf`) and its type is `text/html`,
decoded as a document is (HTML §13.2.3, with the charset of the type). Else "", which
leaves the frame at `about:blank` (a network error for the navigation). -/
def blobDocument (h : Page.Host) (u : String) : String :=
  match h.web.net.blobOf u with
  | some (type, bytes) =>
    let mime := L4Factoidal.WHATWG.MimeType.parse type
    if mime.map (·.essence) == some "text/html" then
      (L4Factoidal.WHATWG.Encoding.Sniff.decodeDocumentFast bytes (mime.bind (·.param "charset"))).2
    else ""
  | none => ""

/-- The documents of frames that wait for Lean (`leanNavigation`: `srcdoc`, and `blob:` URLs):
Lean parses each and loads it with its inline scripts, at most `frameRounds` rounds. A page
with no waiting navigation pays one look at an empty list. -/
def srcdocLoads {σ : Type} (host : σ → Page.Host) (load : σ → Nat → String → Array (Nat × String) → σ) (s : σ) :
    σ × Nat := Id.run do
  let mut s := s
  let mut n := 0
  for _ in [0:frameRounds] do
    let navs := (host s).dom.navigations.filter (leanNavigation ·.2)
    if navs.isEmpty then break
    for (el, u) in navs do
      let src := if u == "about:srcdoc" then (Dom.attrValue? (host s).dom.dom el "srcdoc").getD "" else blobDocument (host s) u
      let scripts := ((scriptSources (DOM.parseHtmlDocument src) (.object [])).toOption.map (·.1)).getD #[]
      s := load s el src scripts
      n := n + 1
  return (s, n)

/-- A byte string (one character for each byte: `HTML.FormSubmission.isoDecode`) as Base64. -/
def isoBase64 (s : String) : String :=
  L4Factoidal.JS.Base64.toBase64 (ByteArray.mk (s.toList.toArray.map fun c => c.toNat.toUInt8)) false true

/-- The frame navigations the embedder is to answer (action `frame`): an `iframe` and a URL;
for a form's POST (`Hosts.Dom.State.frameRequests`) also `method` "post", `bodyBase64` and
`contentType`, which the embedder sends as the request. -/
def hostNavigations (h : Page.Host) : JSON.Json :=
  .array ((h.dom.navigations.filter fun (_, u) => !u.isEmpty && !leanNavigation u).toList.map fun (el, u) =>
    let post := match h.dom.frameRequests.find? fun r => r.1 == el && r.2.1 == u with
      | some (_, _, body, ct) => [("method", .string "post"), ("bodyBase64", .string (isoBase64 body)), ("contentType", .string ct)]
      | none => []
    .object ([("nodeId", num el), ("url", .string u)] ++ post))

/-- The navigation of the page itself that a turn asked for (a form submitted:
`Hosts.Dom.State.pageNavigation`), as `navigate` (`url`, `method`, and for POST `body` (one
character for each byte), the same bytes as `bodyBase64`, and `contentType`; `target` `_blank`
for a new page); said once (`navReported`). -/
def navFields (h : Page.Host) : List (String × JSON.Json) :=
  match h.dom.pageNavigation with
  | none => []
  | some n =>
    [("navigate", .object ([("url", .string n.url), ("method", .string n.method)] ++
      (if n.method == "post" then [("body", .string n.body), ("bodyBase64", .string (isoBase64 n.body)),
        ("contentType", .string n.contentType)] else []) ++
      (if n.target.isEmpty then [] else [("target", .string n.target), ("noopener", .bool n.noopener)]) ++
      (if n.referrer.isEmpty then [] else [("referrer", .string n.referrer)])))]

/-- The frame fields of a turn answer, only when there is something to say: `navigations`
for the embedder, and `frameLoads`, the `srcdoc` documents Lean loaded in the turn. -/
def frameFields (h : Page.Host) (loads : Nat) : List (String × JSON.Json) :=
  let waiting := h.dom.navigations.any fun (_, u) => !u.isEmpty && !leanNavigation u
  (if waiting then [("navigations", hostNavigations h)] else []) ++ (if loads == 0 then [] else [("frameLoads", num loads)])

/-- Whether a response's `Content-Type` is `text/plain` (its MIME type's essence). -/
def plainTextType (ct : String) : Bool :=
  (L4Factoidal.WHATWG.MimeType.parse ct).map (·.essence) == some "text/plain"

/-- HTML "page load processing model for text files": a document whose body is a `pre` with
the text, which the tokenizer reads in the PLAINTEXT state after a `pre` start tag and one
LF (which the `pre` drops, so a first LF of the text stays); here as markup with `&` and `<`
escaped, which parses to the same tree. -/
def plainTextDocument (text : String) : String :=
  "<!DOCTYPE html><html><head></head><body><pre>\n" ++
    (text.replace "&" "&amp;" |>.replace "<" "&lt;") ++ "</pre></body></html>"

#guard plainTextDocument "a&#601;<b>" == "<!DOCTYPE html><html><head></head><body><pre>\na&amp;#601;&lt;b></pre></body></html>"
#guard plainTextType "text/plain; charset=UTF-8" && !plainTextType "text/html"

/-- The document of a `frame` action (the embedder's answer to a navigation): `bytesBase64`
with `contentType` (decoded by Lean: HTML §13.2.3 sniffing with the transport charset, then
the Encoding Standard's decoder, `WHATWG.Encoding.Sniff.decodeDocumentFast`), or `source`
as text; empty, or `failed:true`, for a load that failed (the frame keeps `about:blank`).
Parsed as XML for an `.xht`, `.xhtml` or `.svg` URL. With its classic scripts and the sources of
the `resources` the embedder read (node numbers of the document parsed on its own). -/
def frameDocument (request : JSON.Json) : Except String (String × Bool × Array (Nat × String) × String) := do
  let url := str request "url"
  -- (encoding100) the document's encoding: the decode's here, or the name the embedder sends
  -- with `source` when it decoded the bytes (`encoding`)
  let (src, enc) ← if request.field? "failed" == some (.bool true) then pure ("", "") else
    match request.field? "bytesBase64" with
    | some (.string b) =>
      match Rendering.SfntProfile.decodeBase64 b with
      | some bytes =>
        let ct := str request "contentType"
        let label := if ct.isEmpty then none
          else (L4Factoidal.WHATWG.Encoding.Sniff.extractFromMeta ct).orElse fun _ =>
            if ct.contains ';' || ct.contains '/' then none else some ct
        let (e, t) := L4Factoidal.WHATWG.Encoding.Sniff.decodeDocumentFast bytes label
        pure (t, e.name)
      | none => throw "bytesBase64 is not Base64"
    | _ => pure (str request "source", str request "encoding")
  if src.isEmpty then return ("", false, #[], enc)
  -- a `text/plain` response (with `source`) is a text document (HTML "page load processing
  -- model for text files"): its text in a `pre`, read as text, never as markup
  let src := if request.field? "bytesBase64" == none && plainTextType (str request "contentType") then plainTextDocument src else src
  let dom ← parse src url (str request "syntax")
  let (scripts, _) ← scriptSources dom request
  return (src, DOM.xmlSyntax url (str request "syntax"), scripts, enc)


/-! ### Sandboxed frames: script sessions of their own (`HTML.FrameSessions`)

A frame whose document has an opaque origin and may run scripts (`Hosts.Dom.sessionFrames`:
`sandbox` with `allow-scripts` and without `allow-same-origin`, and a `srcdoc`) gets a
session of its own: its own arena, heap and event loop, with smaller budgets
(`frameLimits`). After each turn of the page, `pumpFrames` makes the sessions of new such
frames, then hands messages between the sessions (`FrameSessions.exchange`, at most
`frameRounds` rounds), each frame's session running its due tasks at the page's clock. A
page with no `iframe` element pays one look at the nodes made in the turn. Not on the AOT
path (the Hub). -/

/-- The budgets of a frame's session: an eighth of the page's instructions for one task,
at most 32 MiB of memory, at most 4096 commands and 256 console lines, so a frame cannot
starve its page. -/
def frameLimits (lim : Page.Limits) (fEnt : Nat → ByteArray) (el : Nat) : Page.Limits :=
  { lim with entropy := fEnt el, fuel := lim.fuel / 8, pages := min lim.pages 512, commands := min lim.commands 4096, logs := 256, frames := false,
             -- a frame's session has its own outbox, which the engine does not take (`WebAudioRun`):
             -- no real-time audio in a sandboxed frame (`new AudioContext()` answers NotSupportedError)
             audioDevice := none,
             -- no frame is privileged: not a `foafnaut://` page framed by a web page, not a frame
             -- of a `foafnaut://` page (`WebApi.State.privileged`, op 230; issue 1562)
             privileged := false }

/-- Kind: authority. Says: the session of every frame (a sandboxed `srcdoc` frame, a frame of
another origin, the auxiliary of `window.open`) has no page global `foafnaut`, whatever the
page's limits were. -/
theorem frameLimits_unprivileged (lim : Page.Limits) (fEnt : Nat → ByteArray) (el : Nat) :
    (frameLimits lim fEnt el).privileged = false := rfl

/-- Tasks a frame's session may run in one round; rounds of messages in one pump; frames
with sessions in one page. -/
def frameTasks : Nat := 1000
def maxFrameSessions : Nat := 16

/-- What the pump needs of a session type. -/
structure FrameOps (σ : Type) where
  host : σ → Page.Host
  setHost : σ → Page.Host → σ
  deliver : σ → HTML.FrameSessions.Message → σ
  advanceTo : σ → Nat → σ
  /-- A frame's session for the `iframe` element `el` (its own entropy: `frameLimits`). -/
  start : Nat → DOM.Dom → Array (Nat × String) → HTML.Frames.Origin × HTML.Frames.Origin → String → String → Option σ
  /-- A frame's navigation ends with a document: `loadFrame` of the engine. -/
  load : σ → Nat → String → Array (Nat × String) → σ

/-- One session's part of an exchange: the messages for it delivered, its due tasks run at
`clock`, and the messages it posted taken from its outbox. -/
def frameRun {σ : Type} (ops : FrameOps σ) (clock : Nat) (s : σ) (ms : Array HTML.FrameSessions.Message) :
    σ × Array HTML.FrameSessions.Message :=
  let s := ms.foldl ops.deliver s
  let s := ops.advanceTo s clock
  let h := ops.host s
  (ops.setHost s { h with outbox := #[] }, h.outbox)

/-- Whether the nodes made since the arena had `scanned` nodes hold an `iframe` element. -/
def newIframe (d : DOM.Dom) (scanned : Nat) : Bool := Id.run do
  for i in [scanned:d.size] do
    if DOM.Dom.isHtmlElement (d.get i) "iframe" then return true
  return false

/-- The entropy of the frames a turn of the interpreter's session `id` may start: fresh bytes
are drawn only when the turn made an `iframe` element, so a page with none draws nothing. -/
def frameEntropyIf {M : Type → Type} [Monad M] [WebWasm.Machine M] (id : Nat) (parent : ByteArray) (d : DOM.Dom) (scanned : Nat) :
    M (Nat → ByteArray) := do
  if newIframe d scanned then return frameEntropyOf id parent (← turnBytes) else return fun _ => ByteArray.empty

/-- After a turn of the page: sessions for its new sandboxed frames, then the messages. -/
def pumpFrames {σ : Type} (ops : FrameOps σ) (parent : σ) (frames : Array (Nat × σ)) (scanned : Nat) :
    σ × Array (Nat × σ) × Nat := Id.run do
  let h := ops.host parent
  let d := h.dom.dom
  let mut frames := frames
  if newIframe d scanned then
    for (el, src, f) in Dom.sessionFrames h.dom do
      if !frames.any (·.1 == el) && frames.size < maxFrameSessions then
        let dom := DOM.parseHtmlDocument src
        let scripts := ((scriptSources dom (.object [])).toOption.map (·.1)).getD #[]
        let inherited := ((h.dom.frames.find? (·.1 == el)).bind fun frame =>
          (h.dom.bases.about.find? (·.1 == frame.2)).map (·.2)).getD
            (h.dom.ensureBases.documentBase (d.get el).doc)
        let context := h.dom.baseContext (d.get el).doc
        if let some c := ops.start el dom scripts (f.origin, Dom.pageOrigin h.dom) inherited (context.policyURL.getD context.url) then
          frames := frames.push (el, c)
  if frames.isEmpty then return (parent, frames, d.size)
  let clock := h.loop.clock
  let mut m : HTML.FrameSessions.SessionMap σ := { parent, frames }
  let mut pending : Array HTML.FrameSessions.Message := #[]
  for _ in [0:frameRounds] do
    let (m', out) := HTML.FrameSessions.exchange (frameRun ops clock) m pending
    m := m'
    pending := out
    if pending.isEmpty then break
  return (m.parent, m.frames, d.size)

def pageFrameOps (m : Page.Module') (lim : Page.Limits) (fEnt : Nat → ByteArray) : FrameOps Page.Session :=
  { host := (·.host), setHost := fun s h => { s with host := h },
    deliver := fun s msg => (s.deliverP msg).runLocal,
    advanceTo := fun s c => (s.advance c frameTasks).1,
    start := fun el dom scripts o inherited policyURL =>
      (Page.start m dom "about:srcdoc" scripts (frameLimits lim fEnt el) #[] {} {} (some o) (some inherited) (some policyURL)).toOption,
    load := fun s el src scripts => s.loadFrame el src scripts }

def leanFrameOps (base : LeanJS.Session) (lim : Page.Limits) (fEnt : Nat → ByteArray) : FrameOps LeanJS.Session :=
  { host := (·.host), setHost := LeanJS.Session.setHost,
    deliver := fun s msg =>
      let e := LeanJS.engine
      e.checkpoint (e.dispatchWith s Page.windowId "message" (Page.messageInit msg)).1,
    advanceTo := fun s c => (LeanJS.engine.advance s c frameTasks).1,
    start := fun el dom scripts o inherited policyURL => some (LeanJS.start base dom "about:srcdoc" scripts (frameLimits lim fEnt el) {} {} (some o) {} (some inherited) (some policyURL)),
    load := fun s el src scripts => LeanJS.loadFrame s el src scripts }

/-- The frames' sessions after frame `el` took the document `src` of `url` (the embedder's
answer to a navigation): a document of another origin whose scripts may run gets a session
of its own, as a sandboxed `srcdoc` frame does, with the frame's origin and the page's
(`LeanJS.start` with `origins`). Its scripts never run in the page's realm
(`Hosts.Dom.realmScripts`, `realmScripts_needs_access`), and the two sessions share only the
messages of `HTML.FrameSessions.exchange`. The session of a former document of the frame is
dropped. A page whose frames are all of its own origin pays one comparison here. -/
def crossFrameSessions (base : Option LeanJS.Session) (page : LeanJS.Session) (fEnt : Nat → ByteArray)
    (frames : Array (Nat × LeanJS.Session)) (el : Nat) (src url : String) (scripts : Array (Nat × String)) :
    Array (Nat × LeanJS.Session) :=
  let rest := frames.filter fun (p : Nat × LeanJS.Session) => p.1 != el
  let d := page.host.dom
  let f := Dom.elementFrame d el
  match base, parse src url with
  | some base, .ok dom =>
    if src.isEmpty || Dom.frameAccessible d el || !f.scriptsMayRun || rest.size ≥ maxFrameSessions then rest
    else
      -- no requests and no frames of its own: nothing would answer them from this session
      let lim := { frameLimits page.limits fEnt el with network := false, hostLoads := false }
      rest.push (el, LeanJS.start base dom url scripts lim {} {} (some (f.origin, Dom.pageOrigin d)))
  | _, _ => rest

/-- A page whose scripts name `XMLHttpRequest`: a later action may make a sync request, so
each action keeps the session before it (`Net.Xhr.State.mayBlock`). Other pages pay nothing. -/
def mentionsXhr (scripts : Array (Nat × String)) : Bool :=
  scripts.any fun (_, src) => (src.splitOn "XMLHttpRequest").length > 1

/-- Whether an action keeps an undo, to undo a run that asks for a sync request
(`netSyncAnswer`): when the page has made an XHR or its scripts name `XMLHttpRequest`, for every
action at every heap size. The undo costs what the action writes, not the heap (`undoShell`,
`undoBegin`, `undoBack`; `JS.UndoLog`). -/
def keepsUndo (wants : Bool) : Bool := wants

/-- A sync request may be made from any action of such a page, a timer's and a network
callback's as a click's, whatever the size of its heap (there is no heap limit). -/
theorem keepsUndo_wanted : keepsUndo true = true := rfl

/-- A page that never named `XMLHttpRequest` and made none keeps nothing, as before. -/
theorem keepsUndo_unwanted : keepsUndo false = false := rfl

/-- The session from before an action, without the heap's object and environment arrays
(`JS.HeapOf.undoShell`). With the undo logs of the running session it is the whole session
from before (`undoBack`). It holds no reference to the arrays, so the action's writes change
them in place: no copy of the heap at the first write, no free of it at the end. -/
def undoShell (s : LeanJS.Session) : LeanJS.Session := { s with heap := s.heap.undoShell }

/-- The running session of an action that may be undone: its heap logs the old value of each
object and environment the action writes, once (`JS.HeapOf.undoBegin`). -/
def undoBegin (s : LeanJS.Session) : LeanJS.Session := { s with heap := s.heap.undoBegin }

/-- Undo an action: the session from before it, from its `undoShell` and the session at its end
(`JS.HeapOf.undoTo`, `JS.UndoLog.restore_of_inv`). -/
def undoBack (shell now : LeanJS.Session) : LeanJS.Session :=
  let h := now.heap
  { shell with heap := shell.heap.undoTo h }

/-- An action that is not undone: its logs are dropped. -/
def undoEnd (s : LeanJS.Session) : LeanJS.Session := { s with heap := s.heap.undoEnd }

/-- Undo keeps every field of the session from before the action but the heap's two arrays,
which come from the logs. -/
theorem undoBack_fields (s now : LeanJS.Session) :
    (undoBack (undoShell s) now).api = s.api ∧ (undoBack (undoShell s) now).limits = s.limits ∧
    (undoBack (undoShell s) now).trusted = s.trusted ∧
    (undoBack (undoShell s) now).heap.toColdHeap = { s.heap.toColdHeap with undoObjs := {}, undoEnvs := {} } ∧
    (undoBack (undoShell s) now).heap.objs = now.heap.undoObjs.restore now.heap.objs ∧
    (undoBack (undoShell s) now).heap.envs = now.heap.undoEnvs.restore now.heap.envs := by
  simp [undoBack, undoShell, JS.HeapOf.undoTo, JS.HeapOf.undoShell]

/-- Undo with logs that hold (`JS.UndoLog.Inv`, kept by every write of the heap and set up by
`undoBegin`) gives back the heap's arrays from before the action, every cell. -/
theorem undoBack_arrays (s now : LeanJS.Session)
    (ho : JS.UndoLog.Inv s.heap.objs now.heap.undoObjs now.heap.objs)
    (he : JS.UndoLog.Inv s.heap.envs now.heap.undoEnvs now.heap.envs) :
    (undoBack (undoShell s) now).heap.objs = s.heap.objs ∧ (undoBack (undoShell s) now).heap.envs = s.heap.envs := by
  have := undoBack_fields s now
  exact ⟨this.2.2.2.2.1.trans (ho.back), this.2.2.2.2.2.trans (he.back)⟩

/-- The logs of `undoBegin` hold at the start of the action. -/
theorem undoBegin_inv (s : LeanJS.Session) :
    JS.UndoLog.Inv s.heap.objs (undoBegin s).heap.undoObjs (undoBegin s).heap.objs ∧
    JS.UndoLog.Inv s.heap.envs (undoBegin s).heap.undoEnvs (undoBegin s).heap.envs := by
  simp only [undoBegin, JS.HeapOf.undoBegin]
  exact ⟨JS.UndoLog.inv_start _, JS.UndoLog.inv_start _⟩

/-- One request to the host, as JSON. -/
def wireJson (w : Net.PageFetch.Wire) : JSON.Json :=
  .object ([("id", num w.id), ("method", .string w.method), ("url", .string w.url),
      ("headers", .array (w.headers.map fun (n, v) => .array [.string n, .string v]))] ++
      (match w.body with | some b => [("bodyBase64", .string (WHATWG.Base64.encode b))] | none => []) ++
      (if w.resolve then [("resolve", .bool true)] else []) ++
      (if w.address.isEmpty then [] else [("address", .string w.address), ("port", num w.port)]) ++
      (if w.tor then [("tor", .bool true), ("partition", .string w.partition)] else []))

/-- The answer that undoes this run and asks the host for one sync request. -/
def netSyncAnswer (id : Nat) (w : Net.PageFetch.Wire) : Except String String :=
  .ok (JSON.Json.object [("session", num id), ("netSync", wireJson w)]).toString

/-- A sync-answer list for a run, on the Lean engine's net state. `snap`: the action keeps the
session before it (only a page that has made an `XMLHttpRequest` pays that copy, see `run`). -/
def setSync (w : WebApi.State) (snap : Bool) (cache : Array Net.PageFetch.Answer) : WebApi.State :=
  { w with net := { w.net with syncOk := snap, syncAnswers := cache, syncUsed := 0, syncWanted := none } }

/-- The page requests of a turn: `netRequests`, and `netCancels` for the host to stop. Only
when there are some. -/
def netFields (h : Page.Host) : List (String × JSON.Json) :=
  let net := h.web.net
  (if net.outbox.isEmpty then [] else [("netRequests", .array (net.outbox.toList.map wireJson))]) ++
  (if net.cancels.isEmpty then [] else [("netCancels", .array (net.cancels.toList.map num))])

/-- One answer of action `net` (`Net.PageFetch.Answer`). -/
def netAnswer (x : JSON.Json) : Nat × Net.PageFetch.Answer :=
  let hs : List (String × String) := match x.field? "headers" with
    | some (.array xs) => xs.filterMap fun
      | .array [.string n, .string v] => some (n, v)
      | _ => none
    | _ => []
  let body := match x.field? "bodyBase64" with
    | some (.string b) => (Rendering.SfntProfile.decodeBase64 b).getD ByteArray.empty
    | _ => ByteArray.empty
  let addresses : List String := match x.field? "addresses" with
    | some (.array xs) => xs.filterMap fun | .string a => some a | _ => none
    | _ => []
  let answer : Net.PageFetch.Answer :=
    { status := (natField x "status").getD 0, statusText := str x "statusText", headers := hs, body := body, url := str x "url",
      addresses }
  ((natField x "id").getD 0, answer)

/-- The answers of action `net`. -/
def netResults (request : JSON.Json) : Array (Nat × Net.PageFetch.Answer) :=
  match request.field? "results" with
  | some (.array xs) => xs.toArray.map netAnswer
  | _ => #[]

/-- Apply the host's answers: each answered request's callback is a task on the networking
source of the event loop (`Net.Xhr.give`). -/
def netGiveAll (h : Page.Host) (answers : Array (Nat × Net.PageFetch.Answer)) : Page.Host := Id.run do
  let mut net := h.web.net
  let mut loop := h.loop
  for (id, a) in answers do
    let (net', cb) := Net.Xhr.give net id a
    net := net'
    if let some c := cb then loop := loop.queueTask .networking c
  return { h with web := { h.web with net }, loop }

def netGive (h : Page.Host) (request : JSON.Json) : Page.Host := netGiveAll h (netResults request)

/-- The focused element (`Node.states` bit 8, as `Dom.focusedElement`), found with a loop and
no list: the scan runs on every turn. -/
def focusedNode (d : DOM.Dom) : Option Nat := Id.run do
  for k in [0:d.size] do
    if (d.get k).states &&& 8 != 0 then return some k
  return none

/-- The kind of text entry that the focused element takes, for a host whose keyboard is shown
on demand (the iOS and Android hosts; issue https://github.com/danbri/factoidal-core/issues/1473):
the `type` state of a mutable `input` text control (`text`, `search`, `url`, `tel`, `password`;
`DOM.Editing.mutableTextControl`), `textarea`, or `editable` for an editing host; none when the
focus is elsewhere. -/
def textEntryKind (d : DOM.Dom) : Option String :=
  match focusedNode d with
  | some f =>
    if DOM.Editing.mutableTextControl d f then
      some (if DOM.Editing.tagOf d f == "textarea" then "textarea"
        else DOM.Editing.inputTypeState (d.getAttributeNS? f none "type"))
    else if DOM.Focus.editingHost d f then some "editable" else none
  | none => none

/-- The turn's `textEntry` (`{"type": kind}`), only while the focus is in a text control or an
editing host. A host shows its soft keyboard while a turn has it and sends its keys to the page
(action `key`). Every turn carries it, so a host that reads each turn knows when the focus left. -/
def textEntryFields (s : LeanJS.Session) : List (String × JSON.Json) :=
  match textEntryKind s.host.dom.dom with
  | some k => [("textEntry", .object [("type", .string k)])]
  | none => []

/-- The page holds input of the person that a new document would lose: the focus is in a text
control or an editing host (`textEntryKind`), or an `input` has a non-empty value with its dirty
value flag set (HTML §4.10.5, `Node.dirtyValue`). A loop with no list, as `focusedNode`. -/
def holdsUserInput (d : DOM.Dom) : Bool := Id.run do
  if (textEntryKind d).isSome then return true
  for k in [0:d.size] do
    if let some v := (d.get k).dirtyValue then
      if !v.isEmpty then return true
  return false

/-- Action `replaceCheck` (issue https://github.com/danbri/factoidal-core/issues/1524): may the
host replace the page that the session holds with a new document now? A host that draws a page
again by itself (the new tab page after a feed fetch) asks first; while the page holds the
person's input (`holdsUserInput`) the answer is no, and the host asks again later. With no
session the answer is yes: no script session, so no typed value. -/
def replaceAnswer (hold : Bool) : JSON.Json :=
  .object ([("replace", .bool !hold)] ++
    (if hold then [("reason", .string "the page holds the person's input")] else []))

/-- Kind: user-interface invariant. Says: while the page holds the person's input
(`holdsUserInput`), `replaceAnswer` says "do not replace". Does not say: that a host asks before
it replaces a page (the hosts are tested: `tools/ios/test_start_page_feeds.py`). -/
theorem replaceAnswer_holds (hold : Bool) (h : hold = true) :
    (replaceAnswer hold).field? "replace" = some (.bool false) := by
  subst h; rfl

#print axioms replaceAnswer_holds

/-- The error of the turn's Perform Actions (`actions`), if WebDriver refused it. -/
def inputFields (s : LeanJS.Session) : List (String × JSON.Json) :=
  (match s.trusted.error with
  | some er => [("inputError", .object [("error", .string er.code.name), ("message", .string er.message)])]
  | none => []) ++
  -- whether the host may scroll for the last key (`PointerState.keyDefault`)
  (match s.host.pointer.keyDefault with
  | some b => [("keyDefault", .bool b)]
  | none => []) ++
  (match s.host.pointer.clickDefault with
  | some click => [("clickDefault", .bool click.allowed)] ++
    (match click.href with | some href => [("clickHref", .string href)] | none => [])
  | none => [])

/-- The input error and default-action results are reported once. -/
def inputReported (s : LeanJS.Session) : LeanJS.Session :=
  let s := if s.trusted.error.isNone then s else s.setTrusted { s.trusted with error := none }
  if s.host.pointer.keyDefault.isNone && s.host.pointer.clickDefault.isNone then s
  else s.setHost { s.host with pointer := { s.host.pointer with keyDefault := none, clickDefault := none } }

/-- The node of an element reference of a host's `actions`: `path:` and the child indices
from the document (`WebDriver.Input.resolvePath`). -/
def refNode (d : DOM.Dom) (ref : String) : Option Nat :=
  if ref.startsWith "path:" then
    WebDriver.Input.resolvePath (fun n => (d.get n).kids) (fun n => (d.get n).shadow) 0 (String.ofList (ref.toList.drop 5))
  -- `node:N`: the node number of a WebDriver element reference (`WebDriver.Page.actionRefs`)
  else if ref.startsWith "node:" then
    (String.ofList (ref.toList.drop 5)).toNat?.bind fun n => if n < d.size then some n else none
  else none

/-- The input sources of an `actions` request: its `text` typed at the keyboard, else its
`actions` (`WebDriver.Actions.parse`). -/
def inputSources (request : JSON.Json) : Except WebDriver.Error (List WebDriver.Actions.Source) :=
  match request.field? "text" with
  | some (.string text) => .ok [WebDriver.Actions.typeableSource text]
  | _ => WebDriver.Actions.parse request

/-- The key of a host's `key` request (`WebDriver.HostKeys.HostKey`): committed `text`, a
macOS key code `mac`, or a DOM key value `key`, with the `modifiers` bits (1 Shift, 2
Command, 4 Option, 8 Control). -/
def hostKeyOf (request : JSON.Json) : Option WebDriver.HostKeys.HostKey :=
  let bits := (natField request "modifiers").getD 0
  match request.field? "text", natField request "mac", request.field? "key" with
  | some (.string t), _, _ => some (.text t)
  | _, some code, _ => some (.mac code bits)
  | _, _, some (.string k) => some (.dom k bits)
  | _, _, _ => none

abbrev NativeKeyAction := WebDriver.HostKeys.Phase × WebDriver.HostKeys.HostKey × Nat

/-- SDL gives layout-aware ASCII key symbols for chords, and fixed symbols for
non-printing keys. The ordinary printable key comes as committed text instead. -/
private def sdlPageKey (code modifiers : Nat) : Option WebDriver.HostKeys.HostKey :=
  let named := [(8, "Backspace"), (9, "Tab"), (13, "Enter"), (27, "Escape"), (32, " "),
    (127, "Delete"), (1073741898, "Home"), (1073741899, "PageUp"),
    (1073741901, "End"), (1073741902, "PageDown"), (1073741903, "ArrowRight"),
    (1073741904, "ArrowLeft"), (1073741905, "ArrowDown"), (1073741906, "ArrowUp"),
    (1073741912, "Enter")]
  let key := (named.find? (·.1 == code)).map Prod.snd <|>
    (if modifiers &&& 10 != 0 && 32 ≤ code && code < 127 then
      let c := Char.ofNat code
      some (String.singleton (if modifiers &&& 1 != 0 then WebDriver.HostKeys.shifted c else c))
    else none)
  key.map (.dom · modifiers)

private def nativeDownKey (kind code modifiers : Nat) : Option WebDriver.HostKeys.HostKey :=
  if kind == 16 then sdlPageKey code modifiers
  else (WebDriver.HostKeys.ofMac code modifiers).map (fun _ => .mac code modifiers)

def nativeKeyLimit : Nat := 64

private def rememberNativeKey (pressed : List NativePressedKey) (key : NativePressedKey) :
    List NativePressedKey :=
  key :: pressed.filter (·.id != key.id)

/-- Convert a raw window event to the existing trusted-key actions. A missing
physical release (chords or a full table) is a complete press. At most one
action is returned for an ordinary event. Focus loss releases only keys recorded
by this document. -/
def nativeKeyPlan (pressed : List NativePressedKey) (kind a b flags : Nat) :
    List NativePressedKey × List NativeKeyAction :=
  if kind == 14 then
    ([], pressed.filterMap (fun p => p.value.map fun key => (.up, key, p.modifiers)))
  else if kind == 17 || kind == 18 then
    match pressed.find? (·.id == a) with
    | some p => (pressed.filter (·.id != a), p.value.toList.map (fun key => (.up, key, b)))
    | none => (pressed, [])
  else if kind == 9 then
    let scalar := Char.ofNat a
    let key := WebDriver.HostKeys.HostKey.text (String.singleton scalar)
    let prior := if flags &&& 2 != 0 then pressed.find? (·.id == b) else none
    match prior with
    | none => (pressed, [(.press, key, 0)])
    | some p =>
      -- The named space from key-down and its text are the same physical action.
      if a == 32 && p.value.any (fun k => match k with | .text _ => false | _ => true) then
        (pressed, [])
      else if p.value.any (fun k => k != key) then
        -- Later scalars of a composed string are complete text presses.
        (pressed, [(.press, key, p.modifiers)])
      else
        (rememberNativeKey pressed {p with value := some key}, [(.down, key, p.modifiers)])
  else if kind == 5 || kind == 16 then
    let value := nativeDownKey kind a b
    let prior := pressed.find? (·.id == a)
    if flags &&& 2 == 0 || b &&& 10 != 0 ||
        (pressed.length >= nativeKeyLimit && prior.isNone) then
      (pressed, value.toList.map (fun key => (.press, key, b)))
    else
      let remembered : NativePressedKey := ⟨a, b, value <|> (prior.bind (·.value))⟩
      (rememberNativeKey pressed remembered, value.toList.map (fun key => (.down, key, b)))
  else (pressed, [])

theorem nativeKeyPlan_focusLoss (pressed : List NativePressedKey) (a b flags : Nat) :
    (nativeKeyPlan pressed 14 a b flags).1 = [] := rfl

#print axioms nativeKeyPlan_focusLoss

#guard (nativeKeyPlan [] 17 0 0 2).2.isEmpty
#guard (nativeKeyPlan [] 18 0 0 2).2.isEmpty
#guard
  let down := nativeKeyPlan [] 5 0 1 2
  let text := nativeKeyPlan down.1 9 'A'.toNat 0 2
  (nativeKeyPlan text.1 17 0 0 2).2 == [(.up, .text "A", 0)]

/-- The first user activation releases Web Audio's autoplay rule (`WebAudio.Api.activate`: a
context may start, and the `resume()` calls that waited go on). A later one changes nothing there:
once `activated` holds, a `resume()` does not wait. -/
def audioActivated (h : Page.Host) : Page.Host :=
  if h.web.audio.activated then h
  else { h with web := { h.web with audio := WebAudio.Api.activate h.web.audio } }

/-- HTML §6.4.3, "activation notification" step 3: the window's last activation timestamp is
the current time (`HTML.UserActivation.notify`), on the script clock that page script reads it
with (op 207, `Hosts.Page` `web_api`). Only this function, which runs on trusted input, sets it
(`HTML.UserActivation.op_no_gain`: page script can only read or consume it). Issue
https://github.com/danbri/factoidal-core/issues/1533. -/
def userActivated (h : Page.Host) : Page.Host :=
  { h with web := { h.web with activation := HTML.UserActivation.notify h.web.activation (h.time.sync h.loop.clock) } }

/-- User activation of a BubblePopJS page from the host's trusted input, before the event is
dispatched (HTML §6.4.1, "activation notification"): its time in the trusted input state,
`userActivated` and `audioActivated`. -/
def activateLean (a : LeanJSWorkers.Agents) (clock : Nat) : LeanJSWorkers.Agents :=
  let page := a.page.setTrusted { a.page.trusted with activated := some clock }
  let page := if page.heap.host.isNone then page else page.setHost (audioActivated (userActivated page.host))
  { a with page }

/-- User activation of a page of the QuickJS engine (`Page.Session`), which has no trusted input
state of its own: `userActivated` and `audioActivated`. -/
def activatePage (s : Page.Session) : Page.Session := { s with host := audioActivated (userActivated s.host) }

/-- Whether a host's pointer event (action `pointer`: `kind`, and `pointerType` "mouse", "pen" or
"touch", default "mouse") gives user activation: the rule of WebDriver's pointer actions,
`WebDriver.Input.pointerActivates`. -/
def hostPointerActivates (kind : Page.PointerKind) (request : JSON.Json) : Bool :=
  let phase : WebDriver.Actions.Phase := match kind with
    | .down => .down | .up => .up | .move => .move | .cancel => .cancel
  let type : WebDriver.Actions.PointerType := match str request "pointerType" "mouse" with
    | "pen" => .pen | "touch" => .touch | _ => .mouse
  WebDriver.Input.pointerActivates phase type

/-- The scroll of the frame that a host which scrolls the page itself shows (`scroll` `{x, y}`
of its `actions` request, CSS px; `PointerState.shownScroll`, read by `PageEvents.hitAt`);
(0, 0) when the request has none (issue https://github.com/danbri/factoidal-core/issues/1518). -/
def withShownScroll (request : JSON.Json) (a : LeanJSWorkers.Agents) : LeanJSWorkers.Agents :=
  let shown : Nat × Nat := match request.field? "scroll" with
    | some sc => ((natField sc "x").getD 0, (natField sc "y").getD 0)
    | none => (0, 0)
  let h := a.page.host
  { a with page := a.page.setHost { h with pointer := { h.pointer with shownScroll := shown } } }

/-- Input of the user as WebDriver's Perform Actions (`Actions.perform`, then Release
Actions with `release`) over the engine (`PageEvents.inputDriver`): the one place the
trusted input state changes. An event that gives user activation (`WebDriver.Input.activates`)
records its time, and gives the page's Web Audio state its sticky activation
(`WebAudio.Api.activate`: a context may start, and the `resume()` calls that waited go on). -/
def performInput (sources : List WebDriver.Actions.Source) (release : Bool) (a : LeanJSWorkers.Agents) :
    LeanJSWorkers.Agents :=
  let e := LeanJSWorkers.engine
  let base := e.inputDriver refNode
  -- HTML §6.4.1: the activation notification comes before the event is dispatched, so the
  -- event's own listeners see the activation (a `resume()` in a pointerdown listener goes on).
  let dispatch := fun (a : LeanJSWorkers.Agents) (low : WebDriver.Actions.Low) =>
    if WebDriver.Input.activates low then base.dispatch (activateLean a (e.loop a).clock) low
    else base.dispatch a low
  let d : WebDriver.Actions.Driver LeanJSWorkers.Agents := { env := base.env, dispatch := dispatch, wait := base.wait }
  let start : WebDriver.Actions.Run LeanJSWorkers.Agents := { engine := a, input := a.page.trusted.actions }
  let r := WebDriver.Actions.perform d start sources
  let r := if release then WebDriver.Actions.release d r else r
  let a := r.engine
  { a with page := a.page.setTrusted { a.page.trusted with actions := r.input, error := r.error } }

/-- Read the live DOM only on subscribed turns that changed it. The same title
is sent once until the next different title, including an empty title. -/
def tabTitleReceipt (subscribed changed : Bool) (last : Option String)
    (dom : DOM.Dom) : Option String :=
  if subscribed && changed then
    let title := (WebRenderScript.documentTitle dom |>.take 256).toString
    if last == some title then none else some title
  else none

theorem tabTitleReceipt_unsubscribed (changed : Bool) (last : Option String) (dom : DOM.Dom) :
    tabTitleReceipt false changed last dom = none := by
  rfl

theorem tabTitleReceipt_unchanged (subscribed : Bool) (last : Option String) (dom : DOM.Dom) :
    tabTitleReceipt subscribed false last dom = none := by
  cases subscribed <;> rfl

theorem tabTitleReceipt_first (dom : DOM.Dom) :
    tabTitleReceipt true true none dom =
      some (WebRenderScript.documentTitle dom |>.take 256).toString := by
  rfl

/-- The answer of a turn of the Lean engine; the session, its workers and its sandboxed
frames' sessions are kept. A page with workers adds `workers` (how many run) and `fetches`
(the scripts they wait for). `fEnt` is the entropy of frames that get a session in this turn
(`frameEntropy`). -/
def leanTurn (held : Held) (id : Nat) (before : Before) (a : LeanJSWorkers.Agents) (marks : Marks) (full : Bool) (ns : Nat)
    (fEnt : Nat → ByteArray) : Held × Except String String :=
  -- the action is done: its undo logs, if it kept them, are dropped (`undoEnd`)
  let page := a.page
  let a := { a with page := default }
  let a := { a with page := undoEnd page }
  let a := if held.nativeWorkerScripts then LeanJSWorkers.emitEntries a else a
  let (s, loads) := srcdocLoads (·.host) (fun s el src scripts => LeanJS.loadFrame s el src scripts) a.page
  let (s, frames, scan) := match held.leanBase with
    | some base => pumpFrames (leanFrameOps base s.limits fEnt) s held.leanFrames held.frameScan
    | none => (s, held.leanFrames, held.frameScan)
  let workers : List (String × JSON.Json) :=
    if a.w.list.isEmpty && a.w.loads.isEmpty then [] else
    [("workers", num a.w.list.size)] ++
      (if held.nativeWorkerScripts || a.w.loads.isEmpty then [] else [("fetches", .array a.w.fetches)])
  let view := View.ofLean s
  let view := if a.waits then { view with quiet := false } else view
  -- a start that stopped at its step budget: the rest is due at once
  let view := if held.startTodo.isSome then { view with quiet := false, moveWake := some s.host.loop.clock } else view
  let title := tabTitleReceipt held.reportTabTitle (s.changes != before.changes)
    held.lastTabTitle s.host.dom.dom
  let titleFields := match title with
    | some value => [("tabTitle", JSON.Json.string value)]
    | none => []
  let (answer, marks) := turnAnswerOf id before view marks full ns
    ([("engine",.string "bubblepop")] ++ (if held.startTodo.isSome then [("startMore", .bool true)] else []) ++
      frameFields s.host loads ++ workers ++ netFields s.host ++ inputFields s ++ textEntryFields s ++ navFields s.host ++ titleFields)
    held.gpuCanvasTurns
  let lastTabTitle := title.orElse (fun _ => held.lastTabTitle)
  let held := { held with
    leanSession := some (id, inputReported (drainedLean s held.gpuCanvasTurns), marks)
    leanWorkers := a.w
    leanFrames := frames
    frameScan := scan
    lastTabTitle := lastTabTitle }
  (held, .ok answer)

/-- The end of a BubblePopJS start from the session after its classic scripts: the module
scripts and the events (`LeanJS.startFinish`), the scripts that did not load, and the
scripts of the workers the page made, asked for. -/
def startRest (base : LeanJS.Session) (wEnt : Nat → ByteArray) (mods : LeanJSModules.Loaded) (missing : Array String)
    (s : LeanJS.Session) : LeanJSWorkers.Agents :=
  let s := LeanJS.startFinish s mods
  let s := missing.foldl LeanJS.Session.fail s
  LeanJSWorkers.pump { page := s, base := some base, entropy := wEnt }

/-- Go on with a start that stopped at its step budget (`LeanJS.startSome` from the rest
`t`, with the budget `stop`): the page with its workers pumped, and what is still left. When
nothing is left the scripts that did not load are reported, as `startRest` does. -/
def startGoOn (stop : LeanJS.Session → Bool) (t : LeanJS.StartRest × Array String) (a : LeanJSWorkers.Agents) :
    LeanJSWorkers.Agents × Option (LeanJS.StartRest × Array String) :=
  match LeanJS.startSome stop t.1.graph a.page t.1.lives t.1.scripts with
  | (s, none) => (LeanJSWorkers.pump { a with page := t.2.foldl LeanJS.Session.fail s }, none)
  | (s, some r) => (LeanJSWorkers.pump { a with page := s }, some (r, t.2))

/-- The end of a BubblePopJS start from the session after its classic scripts, for a host
that gave a step budget (`sliceSteps`): as `startRest` until the start ran `k` steps, then it
stops between two module scripts, before the events or between two tasks, and the rest is
kept (`startGoOn`). -/
def startRestSliced (base : LeanJS.Session) (wEnt : Nat → ByteArray) (mods : LeanJSModules.Loaded) (missing : Array String)
    (k : Nat) (s : LeanJS.Session) : LeanJSWorkers.Agents × Option (LeanJS.StartRest × Array String) :=
  let s := (s.api? "script" #[.num (-1)]).1
  startGoOn (fun x => max 1 k ≤ x.steps) (⟨mods.graph, #[], mods.scripts.toList⟩, missing)
    { page := s, base := some base, entropy := wEnt }

/-- Kind: equivalence (a host that gives no budget sees no change). Says: going on with a
budget that never stops, from the session after the classic scripts, is `startRest`. -/
theorem startGoOn_never (base : LeanJS.Session) (wEnt : Nat → ByteArray) (mods : LeanJSModules.Loaded)
    (missing : Array String) (s : LeanJS.Session) :
    (startGoOn (fun _ => false) (⟨mods.graph, #[], mods.scripts.toList⟩, missing)
      { page := (s.api? "script" #[.num (-1)]).1, base := some base, entropy := wEnt }).1 =
      startRest base wEnt mods missing s := by
  simp only [startGoOn, startRest, LeanJS.startSome_never, LeanJS.startFinish_eq]

/-- The answer of a BubblePopJS start: the turn, or the sync request it waits for (with the
point to go on from when a classic script waited, `StartPoint`). -/
def startEnd (held : Held) (html : String) (request : JSON.Json) (id : Nat) (base : LeanJS.Session)
    (ent : ByteArray) (memo : Array LeanJSModules.Fetched) (mods : LeanJSModules.Loaded) (missing : Array String)
    (b : ByteArray) (r : (LeanJSWorkers.Agents × Option (LeanJS.StartRest × Array String)) ⊕ (LeanJS.Session × LeanJS.Session × List (Nat × String))) (ns : Nat) :
    Held × Except String String :=
  let waiting := { held with leanBase := some base, pendingSync := some ("start", html, request), startEntropy := some ent, moduleMemo := memo, startTodo := none }
  match r with
  | .inr (s, k, todo) =>
    match s.host.web.net.syncWanted with
    | some w => ({ waiting with startPoint := some { html, url := str request "url", session := k, todo, mods, missing } }, netSyncAnswer id w)
    | none => (held, .error "scriptSession: a start stopped with no request")
  | .inl (a, todo) =>
    match a.page.host.web.net.syncWanted with
    | some w => ({ waiting with startPoint := none }, netSyncAnswer id w)
    | none =>
      let held := { held with
        startTodo := todo
        leanBase := some base
        session := none
        leanSession := none
        nativePressedKeys := []
        nextSession := id + 1
        leanWorkers := {}
        nativeWorkerScripts := request.field? "nativeWorkerScripts" == some (.bool true) &&
          request.field? "network" == some (.bool true)
        layoutRequest := layoutOf request
        syncCache := #[]
        moduleMemo := #[]
        pendingSync := none
        startEntropy := none
        startPoint := none
        startParsed := none
        frames := #[]
        leanFrames := #[]
        frameScan := 0
        reportTabTitle := request.field? "tabTitleHint" == some (.bool true)
        lastTabTitle := none }
      leanTurn held id {} a {} true ns (frameEntropyOf id ent b)

/-- `start` on the Lean engine: its realm is made at the first page (the prelude runs
once), and each page starts from it with its own arena. -/
def startLean {M : Type → Type} [Monad M] [WebWasm.Machine M] (held : Held) (html : String) (request : JSON.Json) (measure : JSON.Json → Option Page.Measure)
    (canvas : PageCanvas.Env := {}) : M (Held × Except String String) := do
  let url := str request "url"
  let checkedInput := inputOnlyDocument (boolField request "inputOnly")
    (held.startPoint.isSome || held.pendingSync.isSome || held.startTodo.isSome)
    html url (str request "syntax")
  if let .error message := checkedInput then return (held, .error message)
  let inputDom := checkedInput.toOption.join
  let commands := min 1048576 ((natField request "commandLimit").getD L4Factoidal.WasmVM.Hosts.Dom.maxCommands)
  let logs := min 1048576 ((natField request "logLimit").getD 1024)
  let id := held.nextSession
  let hostLoads := request.field? "navigations" == some (.bool true)
  let network := request.field? "network" == some (.bool true)
  let hostCors := request.field? "hostCors" == some (.bool true)
  let tor := request.field? "tor" == some (.bool true)
  -- a start that stopped at a script waiting for this answer goes on from there
  if let some p := held.startPoint then
    if !held.syncCache.isEmpty && p.html == html && p.url == url then
      if let (some base, some ent) := (held.leanBase, held.startEntropy) then
        let answers := held.syncCache.extract p.mods.used held.syncCache.size
        let k := p.session.setHost { p.session.host with web := { p.session.host.web with
          net := { p.session.host.web.net with syncAnswers := answers, syncWanted := none } } }
        let b ← turnBytes
        let wEnt := workerEntropyOf id b
        let slice := natField request "sliceSteps"
        let (r, ns) ← WebWasm.timed fun _ =>
          match LeanJS.startUntil k p.todo with
          | (s, some (k', todo)) => Sum.inr (s, k', todo)
          | (s, none) => Sum.inl (match slice with
            | some n => startRestSliced base wEnt p.mods p.missing n s
            | none => (startRest base wEnt p.mods p.missing s, none))
        return startEnd held html request id base ent held.moduleMemo p.mods p.missing b r ns
  let held := { held with startPoint := none }
  -- a start done again after a sync request (its answers are in `syncCache`) keeps its entropy
  let ent ← match held.startEntropy with
    | some e => if held.syncCache.isEmpty then entropy id else pure e
    | none => entropy id
  let lim : Page.Limits := startLimits held request { commands, logs, gpuPage := id, gpuReplay := gpuReplayAsked request, entropy := ent, encoding := str request "encoding", frames := true, hostLoads, network, hostCors, tor, pageAddress := str request "pageAddress", referrerPolicy := str request "referrerPolicy", syncOk := true, syncAnswers := held.syncCache }
  -- a page that a WebDriver session loads: its dialogs are the session's (`HTML.UserPrompts`)
  let lim := if held.webdriver.isSome then { lim with prompts := ({} : L4Factoidal.HTML.UserPrompts.State).forRun held.wdLoadAnswers } else lim
  let syn := str request "syntax"
  let kept := match held.startParsed with
    | some (h, u, sy, p) => if !held.syncCache.isEmpty && h == html && u == url && sy == syn then some p else none
    | none => none
  let made := show Except String (Array (Nat × String) × Array String × Bool × DOM.Dom) from do
    -- An input-only start uses the checked arena and runs no author script source.
    if let some dom := inputDom then return (#[], #[], false, dom)
    if let some p := kept then return p
    let dom ← parse html url syn
    let (scripts, missing, hasModule) ← scriptSources dom request (modules := true)
    return (scripts, missing, hasModule, dom)
  match made with
  | .error e => return (held, .error s!"scriptSession: {e}")
  | .ok (scripts, missing, hasModule, dom) =>
    -- Content Security Policy: the page's policy (its response's fields from the embedder, its
    -- `meta` elements) decides which of its classic scripts run; the others are violations
    let cspMeta := L4Factoidal.HTML.CspSource.metaText dom 0
    let scripts0 := scripts
    -- the inline import maps are inline scripts for the policy too (HTML "prepare the script
    -- element" step 19); one that it blocks is not registered (`blockedMaps`)
    let maps := LeanJSModules.importMapSources dom
    let (kept, cspViolations) := L4Factoidal.HTML.CspSource.filterScripts (str request "csp") (str request "cspReportOnly")
      (L4Factoidal.Net.PageFetch.Page.ofUrl url hostCors (str request "pageAddress") tor) dom (LeanJSModules.baseOf dom url) (scripts ++ maps)
    let mapIds := maps.map (·.1)
    let scripts := kept.filter fun ks => !mapIds.contains ks.1
    let blockedMaps := mapIds.filter fun k => !kept.any (·.1 == k)
    let lim := { lim with csp := str request "csp", cspReportOnly := str request "cspReportOnly", cspMeta, cspViolations }
    let (base, ns0) ← WebWasm.timed fun _ => match held.leanBase with
      | some b => Except.ok b
      | none => LeanJS.prepare
    match base with
    | .error e => return (held, .error s!"scriptSession: BubblePopJS: {e}")
    | .ok base =>
      -- module scripts: their graphs are fetched first (each request a `netSync` and the start
      -- made again), so no script runs before they are all there. A page with none pays nothing.
      let page := Net.PageFetch.Page.ofUrl url hostCors (str request "pageAddress") tor
      -- the modules of the attempts before, while this start's answers are held (a first
      -- attempt, with no answers, takes none)
      let memo := if held.syncCache.isEmpty then #[] else held.moduleMemo
      let (loaded, memo) := if hasModule then LeanJSModules.load dom url page held.syncCache memo blockedMaps else (.ok {}, #[])
      if let .error w := loaded then
        -- no script ran: the parse is kept for the next attempt (`startParsed`)
        let parsed := some (html, url, syn, (scripts0, missing, hasModule, dom))
        return ({ held with leanBase := some base, pendingSync := some ("start", html, request), startEntropy := some ent, moduleMemo := memo, startParsed := parsed }, netSyncAnswer id w)
      let mods := match loaded with | .ok m => m | .error _ => {}
      let lim := { lim with syncAnswers := held.syncCache.extract mods.used held.syncCache.size }
      let (vw, vh) := (pageViewport (layoutOf request) request dom).getD (800, 600)
      let reads : Page.Reads := { measure := measure ((request.field? "layout").getD (.object [])), width := vw, height := vh, canvasEnv := canvas }
      -- BubblePopJS steps, not QuickJS instructions: its own rate (`LeanJS.stepsPerMs`)
      let rate := max 1 ((natField request "instructionsPerMs").getD LeanJS.stepsPerMs)
      let b ← turnBytes
      let wEnt := workerEntropyOf id b
      let lim := { lim with mayBlock := network && mentionsXhr scripts }
      let begin := LeanJS.startBegin base dom url lim reads { instructionsPerMs := rate } (resolved := mods.resolved) (blockedImportMaps := blockedMaps)
      -- a page that may make sync requests stops at the first classic script that waits for an
      -- answer and keeps the point (`LeanJS.startUntil`); any other page runs them all (`LeanJS.start`)
      -- a host that gave a step budget (`sliceSteps`) gets the start in slices (`startRestSliced`)
      let finish := fun (s : LeanJS.Session) => match natField request "sliceSteps" with
        | some n => startRestSliced base wEnt mods missing n s
        | none => (startRest base wEnt mods missing s, none)
      let (r, ns) ← WebWasm.timed fun _ =>
        if lim.mayBlock then
          match LeanJS.startUntil begin scripts.toList with
          | (s, some (k, todo)) => Sum.inr (s, k, todo)
          | (s, none) => Sum.inl (finish s)
        else Sum.inl (finish (LeanJS.startScripts begin scripts.toList))
      return startEnd held html request id base ent memo mods missing b r (ns0 + ns)

/-- A presentation of the page needs no layout: the render composites the page's animations
(`Page.Host.compositorOn`: each one is a CSS animation or transition of `transform` or
`opacity`, and no script listens for their events), the last layout is of the page as it is
(no write since it: `Reads.version`), and the compositor snapshot of that layout is still of
the page (`CompositorKept.validFor`: the same version, the same script changes of animations,
the same `Compositor.key`; an animation that starts changes the key, one that ends at rate 1
with an end delay of 0 or more does not: `Compositor.keyPlayer`). The render then
takes the animated values from the timeline time and that snapshot
(`WebDocument.compositedFrame`). The snapshot's thunk is not forced here. -/
def presentationKeeps (host : Page.Host) : Bool :=
  host.compositorOn && host.reads.kept.any (·.1 == host.reads.version) &&
    host.compositor.any (·.validFor host.reads.version host.reads.animEpoch host.anim)

/-- The same layout and animation sample that page reads get, requested for
presentation even when no script read the layout. A page whose animations the render
composites has no animation frames: the presentation is its rendering update
(`Host.catchUp`), and it makes a layout only when `presentationKeeps` is false after the
catch-up. A script that reads the layout later makes its own (`Host.measured`, of its time).

Until 2026-12-03 every presentation of such a page made a layout (`Host.measured` after the
catch-up, whose time had moved, so `keptNow` was old): a page with a running real-time
AudioContext, which asks a turn every 25 ms (`audioTurnMs`), laid itself out in every
presentation turn on the iPhone, 33 to 72 ms a turn
(docs/designissues/2026-12-03-bubblepopview-frame-path.md section 9.12;
docs/designissues/2026-12-03-css-compositor.md, "A turn that changes nothing"). -/
def presentationHost (host : Page.Host) : Page.Host :=
  if host.compositorOn then
    let host := host.catchUp
    if presentationKeeps host then host else host.measured.1
  else host.measured.1

/-- A fresh layout wins over a second request at the same animation time. -/
theorem presentationHost_fresh (host : Page.Host) (answers : Page.Answers)
    (kept : host.reads.kept = some (host.reads.version, answers))
    (time : host.reads.keptNow = host.anim.now) (hc : host.compositorOn = false) :
    presentationHost host = host := by
  simp only [presentationHost, hc]
  exact congrArg Prod.fst (Page.Host.measured_kept host answers kept (.inr time))

/-- Kind: bookkeeping. Says: the timeline's catch-up of a composited page leaves the layout
reads as they were (it moves the animations, and may ask a frame). Does not say: that the
kept layout is of the new time. -/
theorem catchUp_reads (host : Page.Host) : host.catchUp.reads = host.reads := by
  unfold Page.Host.catchUp
  dsimp only
  split
  · rfl
  · split <;> simp [Page.Host.askAnimationFrame_reads]

/-- Kind: cost (a presentation of a composited page makes no layout). Says: on a page whose
animations the render composites, when `presentationKeeps` holds after the catch-up, the
presentation is the catch-up alone. Does not say: that a script read after it makes no
layout (it makes one, of its time: `Host.measured`), nor that the frame's render is cheap. -/
theorem presentationHost_composited (host : Page.Host) (hc : host.compositorOn = true)
    (hk : presentationKeeps host.catchUp = true) :
    presentationHost host = host.catchUp := by
  simp only [presentationHost, hc, hk, ↓reduceIte]

/-- Kind: cost. Says: in the case of `presentationHost_composited` the presentation leaves the
layout reads as they were: no layout and no style is counted (`Reads.layouts`,
`Reads.wholeStyles`, `Reads.partStyles`), and the kept layout and its time are those of before.
Does not say: what the render of the frame costs. -/
theorem presentationHost_composited_reads (host : Page.Host) (hc : host.compositorOn = true)
    (hk : presentationKeeps host.catchUp = true) :
    (presentationHost host).reads = host.reads := by
  rw [presentationHost_composited host hc hk, catchUp_reads]

/-- Kind: property (the case of before 2026-12-03). Says: on a composited page that was
written since its last layout (or that has none), the presentation is the catch-up and then
the layout of the page as it is, as before the change. Does not say: that the layout is a
whole one (`Host.measureNow` styles only what was written when it can). -/
theorem presentationHost_written (host : Page.Host) (hc : host.compositorOn = true)
    (hv : host.reads.kept.any (·.1 == host.reads.version) = false) :
    presentationHost host = host.catchUp.measured.1 := by
  have hk : presentationKeeps host.catchUp = false := by
    simp [presentationKeeps, catchUp_reads, hv]
  simp only [presentationHost, hc, hk, Bool.false_eq_true, ↓reduceIte]

/-- Kind: property (the case of before 2026-12-03). Says: on a page whose animations the
render does not composite (one of them changes layout, a script listens for their events, or
the host does not composite), the presentation is the layout of the page and the time, as
before the change. Does not say: that this layout is new (`presentationHost_fresh`). -/
theorem presentationHost_plain (host : Page.Host) (hc : host.compositorOn = false) :
    presentationHost host = host.measured.1 := by
  simp only [presentationHost, hc, Bool.false_eq_true, ↓reduceIte]

/-- The host's `compositor` flag of a presentation request (`Page.Host.compositorHost`): a
host that computes each frame's animated values from the time (render field `timelineMs`)
says so; one that stops saying so gets the animation frames again. -/
def withCompositorHost (flag : Bool) (host : Page.Host) : Page.Host :=
  if host.compositorHost == flag then host else
  let host := { host with compositorHost := flag }
  if !flag && L4Factoidal.Rendering.Animation.needsFrame host.anim then host.askAnimationFrame else host

/-- The computed role (`role`), the accessible name (`label`) or the accessibility properties
(`properties`, `nodeProperties`) of node `k` of the page (`HTML.AccessibleRole`,
`HTML.AccessibleTree`): WebDriver's Get Computed Role and Get Computed Label (§12.4.8,
§12.4.9). The host after the layout reads that the name needs. -/
def computedOf (h : Page.Host) (k : Nat) (what : String) : Page.Host × String :=
  let d := h.dom.dom
  match what with
  | "role" => (h, L4Factoidal.HTML.AccessibleRole.computedRole d k)
  | "label" =>
    let (host, answers) := h.measured
    let style : L4Factoidal.HTML.AccessibleRole.NameStyle :=
      { displayed := fun n => (answers.bind fun f => f n 42 "") != some "none"
        visible := fun n => (answers.bind fun f => f n 42 "") != some "hidden"
        allowUnboxedRoot := (answers.bind fun f => f k 42 "label-root") == some "native-unboxed" }
    (host, L4Factoidal.HTML.AccessibleRole.accessibleName d k style)
  | "properties" | "nodeProperties" => (h, (L4Factoidal.HTML.AccessibleTree.propertiesIn d k).toString)
  | _ => (h, "")

/-- A find of WebDriver whose glue found nothing (§12.3.2 step 6, the implicit wait): the page's
event loop runs a slice of `WebDriver.Page.scriptSlice` ms and the find runs again, at most
`fuel` times. -/
def webdriverFindWait (a : LeanJSWorkers.Agents) (fn args frame : String) (text : String) (fuel : Nat) :
    LeanJSWorkers.Agents × String :=
  let empty := match JSON.parseJson text with
    | .ok j => WebDriver.Page.foundNothing j
    | .error _ => false
  if !empty then (a, text) else
  match fuel with
  | 0 => (a, text)
  | n + 1 =>
    let e := LeanJSWorkers.engine
    let a := (e.advance a ((e.loop a).clock + WebDriver.Page.scriptSlice)).1
    let (page, v) := a.page.api? "webdriverCall" #[.str fn, .str args, .str "", .str frame]
    let page := page.runJobs
    webdriverFindWait { a with page := page } fn args frame (match v with | .str t => t | _ => "") n

/-- WebDriver's Execute Script and Execute Async Script (§13.2): the page's event loop runs in
slices of `WebDriver.Page.scriptSlice` ms until the script's promise has settled (the glue's
`webdriverResult` is no longer pending), at most `steps` slices; `none` when it has not settled
(`script timeout`). `first` is the glue's answer to the start. -/
def webdriverAwait (a : LeanJSWorkers.Agents) (first : String) (fuel : Nat) : LeanJSWorkers.Agents × Option String :=
  let pendingNow := match JSON.parseJson first with
    | .ok j => WebDriver.Page.pending j
    | .error _ => false
  if !pendingNow then (a, some first) else
  match fuel with
  | 0 => (a, none)
  | n + 1 =>
    let e := LeanJSWorkers.engine
    let a := (e.advance a ((e.loop a).clock + WebDriver.Page.scriptSlice)).1
    let (page, v) := a.page.api? "webdriverResult" #[]
    webdriverAwait { a with page := page } (match v with | .str t => t | _ => "") n

/-- A later action on the Lean engine's session (the actions of `act`). -/
def actLean {M : Type → Type} [Monad M] [WebWasm.Machine M] (held : Held) (action : String) (request : JSON.Json) (id : Nat) (s : LeanJS.Session) (marks : Marks) :
    M (Held × Except String String) := do
  let full := request.field? "full" == some (.bool true)
  -- the page with its workers (`Hosts.LeanJSWorkers`): the page engine's steps, and the
  -- workers' after each checkpoint
  let e := LeanJSWorkers.engine
  let before := Before.ofLean s
  -- Undo needs the session as it was. It is kept only for a page that has made an XHR before
  -- this action or whose scripts name XMLHttpRequest (`mentionsXhr`), and a start, whose undo
  -- is the base realm; other pages pay nothing. The workers are `held.leanWorkers`, kept as
  -- they were when the run is undone.
  -- The undo is not a copy of the session: the session without the heap's arrays
  -- (`undoShell`), and logs of the cells the action writes (`undoBegin`), so an action costs
  -- what it writes at any heap size, and a sync request is answered from any action (a
  -- timer's and a network callback's too; the heap limit of before is gone).
  let keepIt := keepsUndo (s.host.web.net.xhrs.size > 0 || s.host.web.net.mayBlock)
  let snap := if keepIt then some (undoShell s) else none
  let s := if keepIt then undoBegin s else s
  let s0 := s.setHost { s.host with web := setSync s.host.web keepIt held.syncCache }
  -- each worker's entropy is fresh from the machine's generator, as each page's is
  let b ← turnBytes
  let a : LeanJSWorkers.Agents := { page := s0, w := held.leanWorkers, base := held.leanBase, entropy := workerEntropyOf id b }
  let fEnt := frameEntropyOf id s.limits.entropy b
  -- an action that goes on with a start that stopped at its budget answers what is then left of
  -- it (`startTodo`); undone for a sync request, the rest stays as it was
  let runRestWithKeys := fun (keys : List NativePressedKey)
      (f : LeanJSWorkers.Agents → LeanJSWorkers.Agents × Option (LeanJS.StartRest × Array String)) => do
    let (r, ns) ← WebWasm.timed fun _ => f a
    let a' := r.1
    match a'.page.host.web.net.syncWanted, snap with
    | some w, some old => return ({ held with leanSession := some (id, undoBack old a'.page, marks), pendingSync := some (action, "", request) }, netSyncAnswer id w)
    | _, _ =>
      let next := { held with
        syncCache := #[]
        moduleMemo := #[]
        pendingSync := none
        startTodo := r.2
        nativePressedKeys := keys }
      return leanTurn next id before a' marks full ns fEnt
  let runRest := runRestWithKeys held.nativePressedKeys
  let run := fun (f : LeanJSWorkers.Agents → LeanJSWorkers.Agents) => runRest fun a => (f a, held.startTodo)
  -- the whole rest of a start that stopped, for an action that runs what is due without a budget
  let started := fun (a : LeanJSWorkers.Agents) => match held.startTodo with
    | some t => (startGoOn (fun _ => false) t a).1
    | none => a
  let runAll := fun (f : LeanJSWorkers.Agents → LeanJSWorkers.Agents) => runRest fun a => (f (started a), none)
  let keep := fun (msg : String) => pure (f := M) ({ held with leanSession := some (id, undoEnd s, marks) }, Except.error msg)
  match action with
  -- The person's click or pointer event in a host: trusted input. A click, and a pointer event
  -- that `hostPointerActivates` names, give user activation before the events are dispatched.
  | "click" =>
    match natField request "node" with
    | some node => run fun a => e.click (activateLean a (e.loop a).clock) node
    | none => keep "scriptSession: click needs node"
  | "pointer" =>
    match pointerKind (str request "kind"), natField request "node" with
    | some kind, some node =>
      let press := fun a => if hostPointerActivates kind request then activateLean a (e.loop a).clock else a
      run fun a => e.pointer (press a) kind node (pointerInit request) (natField request "presentedLink")
    | _, _ => keep "scriptSession: pointer needs kind (down, move, up, cancel) and node"
  | "nativeKey" =>
    let get := fun field => (natField request field).getD 0
    let (keys, events) := nativeKeyPlan held.nativePressedKeys (get "kind") (get "a") (get "b") (get "flags")
    let (held, answer) ← runRestWithKeys keys fun a =>
      let next := events.foldl (fun a (phase, key, modifiers) =>
        performInput [WebDriver.HostKeys.sourceAt phase a.page.trusted.actions.keys key modifiers] false a) a
      (next, held.startTodo)
    let receipt := if held.nativePressedKeys.isEmpty then "false" else "true"
    return (held, answer.map fun json =>
      if json.endsWith "}" then (json.dropEnd 1).toString ++ ",\"nativeKeysHeld\":" ++ receipt ++ "}" else json)
  | "sequentialFocus" =>
    -- Tab left the browser's address bar (issue 1578): the page focuses its first focusable
    -- area, or its last with `backward` (HTML §6.6.5, from the start of the document).
    run fun a => (e.sequentialFocusFrom a none (boolField request "backward")).1
  | "key" =>
    -- a key a person pressed in a host (the window, the Hub): its WebDriver key actions
    -- (`WebDriver.HostKeys`) on the same trusted path as `actions`
    -- `phase` "down" or "up" (issue 1074): a key that goes down, repeats or goes up, from a
    -- host that reports key releases; absent, a whole press. The keys the session holds decide
    -- the modifiers that change and whether a down is a repeat (`HostKeys.actionsAt`).
    match hostKeyOf request with
    | some k =>
      let phase := WebDriver.HostKeys.Phase.ofString (str request "phase")
      let bits := (natField request "modifiers").getD 0
      run fun a => performInput [WebDriver.HostKeys.sourceAt phase a.page.trusted.actions.keys k bits] false a
    | none => keep "scriptSession: key needs text, mac or key"
  | "actions" =>
    -- input of the user as WebDriver's Perform Actions; the one place the trusted input state changes
    match inputSources request with
    | .error er => run fun a => { a with page := a.page.setTrusted { a.page.trusted with error := some er } }
    | .ok sources => run fun a => performInput sources (boolField request "release") (withShownScroll request a)
  | "computed" =>
    -- WebDriver "Get Computed Role" and "Get Computed Label" for test_driver: the role or the
    -- accessible name of the element the page names (`refNode`; `HTML.AccessibleRole`), answered to the page as the reply to its
    -- request `id`, in the message that the `actions` replies use
    let d := a.page.host.dom.dom
    -- `properties`: the accessibility properties of the element's entry in the engine's
    -- accessibility tree (`HTML.AccessibleTree.propertiesIn`), as JSON text; `nodeProperties`:
    -- those of the entry an accessibility ID names (`element` is the ID).
    let node := if str request "what" == "nodeProperties" then
        (L4Factoidal.HTML.AccessibleTree.ofAccId (str request "element")).bind fun k => if k < d.size then some k else none
      else refNode d (str request "element")
    let (host, value) := match node with
      | some k => computedOf a.page.host k (str request "what")
      | none => (a.page.host, "")
    let found := node.isSome
    let reply := (JSON.Json.object [("type", .string "testdriver-complete"),
      ("id", .number (toString ((natField request "id").getD 0))),
      ("status", .string (if found then "success" else "error")),
      ("message", .string (if found then "" else "no such element")), ("value", .string value)]).toString
    run fun a =>
      let a := { a with page := a.page.setHost host }
      let a := e.checkpoint (e.dispatchWith a Page.windowId "message"
        (Page.messageInit { frame := 0, toParent := false, data := reply, origin := str request "origin" })).1
      (e.advance a (e.loop a).clock).1
  | "message" =>
    -- a message of the embedder to the page: a `message` event at the window
    run fun a =>
      let a := e.checkpoint (e.dispatchWith a Page.windowId "message"
        (Page.messageInit { frame := 0, toParent := false, data := str request "data", origin := str request "origin" })).1
      (e.advance a (e.loop a).clock).1
  | "resize" =>
    match viewport request with
    | some (w, h) => run fun s =>
      let (w, h) := viewportLayoutSize held.layoutRequest (viewportMetaContent s.page.host.dom.dom) w h
      let s := e.resize s w h; (e.advance s (e.loop s).clock).1
    | none => keep "scriptSession: resize needs width and height"
  | "presentation" =>
    let ms := (natField request "ms").getD 0
    let flag := request.field? "compositor" == some (.bool true)
    runAll fun a =>
      let a := {a with page := a.page.setHost (withCompositorHost flag a.page.host)}
      let a := e.flushMove (e.advance a ((e.loop a).clock + ms)).1
      {a with page := a.page.setHost (presentationHost a.page.host)}
  | "advance" =>
    let ms := (natField request "ms").getD 0
    match natField request "sliceSteps", held.startTodo with
    | none, _ => runAll fun s => e.flushMove (e.advance s ((e.loop s).clock + ms)).1
    | some k, some t =>
      -- the rest of a start that stopped at its budget: the next slice of it, and no timer
      -- before the start's own events have run
      runRest fun s =>
        let s := e.flushMove s
        let limit := s.page.steps + max 1 k
        startGoOn (fun x => limit ≤ x.steps) t s
    | some k, none =>
      -- a host that takes input between slices: the advance stops between two tasks once the
      -- page's scripts ran `k` steps in it; what is still due is due at once (`nextWake`), and the
      -- next advance goes on from there (`PageEvents.Engine.advanceUntil`)
      run fun s =>
        let s := e.flushMove s
        let limit := s.page.steps + max 1 k
        (e.advanceUntil s ((e.loop s).clock + ms) (fun a => limit ≤ a.page.steps)).1
  | "settle" => runAll fun s => (e.settle (e.flushMove s) ((natField request "budgetMs").getD 30000) 100000 LeanJSWorkers.Agents.waits).1
  | "turn" => runAll fun s => let s := e.flushMove s; (e.advance s (e.loop s).clock).1
  | "navResponse" =>
    -- the headers of the response to a navigation of `iframe` `node`, before its body: what the
    -- embedder does with it (`HTML.Download.handling`: a document, a download, or a download
    -- that the navigable's sandboxed downloads flag refuses, whose body is not read)
    match natField request "node" with
    | some node =>
      let flags := (L4Factoidal.WasmVM.Hosts.Dom.elementFrame s.host.dom node).flags
      let h := L4Factoidal.HTML.Download.handling flags.downloads (str request "contentDisposition")
      pure ({ held with leanSession := some (id, undoEnd s, marks) },
        Except.ok (JSON.Json.object [("handling", .string h.name)]).toString)
    | none => keep "scriptSession: navResponse needs node"
  | "frame" =>
    match natField request "node", frameDocument request with
    | some node, .ok (src, xml, scripts, enc) =>
      -- the URL the document came from, when the embedder followed redirects (`responseUrl`):
      -- the frame's origin is that URL's
      let named := str request "responseUrl"
      let responseUrl := if named.isEmpty then none else some named
      -- a same-origin frame's scripts run in the page's realm; workers they make are asked
      -- for at once
      let (a', ns) ← WebWasm.timed fun _ => let s := a.page
        LeanJSWorkers.pump { a with page := LeanJS.loadFrame (s.setHost { s.host with dom := (s.host.dom.noteFrameEncoding node enc).noteFramePolicy node (str request "referrerPolicy") }) node src scripts xml responseUrl }
      match a'.page.host.web.net.syncWanted, snap with
      | some w, some old => return ({ held with leanSession := some (id, undoBack old a'.page, marks), pendingSync := some (action, "", request) }, netSyncAnswer id w)
      | _, _ =>
        -- a document of another origin: a session of its own (`crossFrameSessions`)
        let frames := crossFrameSessions held.leanBase a'.page fEnt held.leanFrames node src
          (if named.isEmpty then str request "url" else named) scripts
        return leanTurn { held with syncCache := #[], pendingSync := none, leanFrames := frames } id before a' marks full ns fEnt
    | _, .error e => keep s!"scriptSession: frame: {e}"
    | none, _ => keep "scriptSession: frame needs node"
  | "fetched" =>
    if held.nativeWorkerScripts then keep "scriptSession: workers use the net transport" else
    let got := match request.field? "results" with
      | some (.array xs) => xs.toArray.filterMap fun x =>
        held.leanWorkers.result ((natField x "id").getD 0) ((natField x "status").getD 0) (str x "url")
          (str x "contentType") (str x "source") (str x "contentTypeOptions")
      | _ => #[]
    -- each script's `Referrer-Policy` response field (`referrerPolicy`, "" for none), by the
    -- URL it was asked for: a worker's requests have its script's policy
    let pols := match request.field? "results" with
      | some (.array xs) => xs.toArray.filterMap fun x =>
        (held.leanWorkers.result ((natField x "id").getD 0) ((natField x "status").getD 0) (str x "url")
          (str x "contentType") (str x "source") (str x "contentTypeOptions")).map fun r => (r.1, str x "referrerPolicy")
      | _ => #[]
    run fun s => let s := LeanJSWorkers.give (LeanJSWorkers.notePolicies s pols) got; (e.advance s (e.loop s).clock).1
  | "net" =>
    let ms := (natField request "elapsedMs").getD 0
    run fun a =>
      let a := if ms == 0 then a else (e.advance a ((e.loop a).clock + ms)).1
      -- the answers to workers' requests go to them (`LeanJSWorkers.giveNet`), the rest to the page
      let all := netResults request
      let (a, workerAnswers) := if held.nativeWorkerScripts then LeanJSWorkers.giveEntries a all else (a, all)
      let (a, rest) := LeanJSWorkers.giveNet a workerAnswers
      let a := if rest.size == workerAnswers.size then a else LeanJSWorkers.pump a
      let a := { a with page := a.page.setHost (netGiveAll a.page.host rest) }
      let a := if held.nativeWorkerScripts then LeanJSWorkers.emitEntries a else a
      (e.advance a (e.loop a).clock).1
  | "gpuRead" =>
    run fun a =>
      let a := { a with page := a.page.setHost (gpuGive a.page.host request) }
      (e.advance a (e.loop a).clock).1
  | "cookies" =>
    -- WebDriver "Delete All Cookies" (§14.5), asked by the embedder's test driver: the page
    -- session's jar is emptied. No web_api op does this: a page's scripts can not.
    run fun a =>
      let h := a.page.host
      { a with page := a.page.setHost { h with web := { h.web with net := { h.web.net with cookies := {} } } } }
  | _ => keep "scriptSession: unknown action"

/-- Perform Actions and Release Actions of the WebDriver endpoint (§15.7, §15.8): the engine's
trusted input path, as the host's `actions` request (`performInput`). The answer is `null`, or
the error that WebDriver's actions gave (`inputError`). -/
def webdriverInput {M : Type → Type} [Monad M] [WebWasm.Machine M] (held : Held) (refPrefix : String)
    (seqs : List JSON.Json) (release : Bool) (text : Option String := none) (window frame : String := "") :
    M (Held × Except WebDriver.Error JSON.Json) := do
  -- the element origins are known elements of this document, connected (§15.4.2 "get a known
  -- element": `no such element`, `stale element reference`), before any input
  -- the actions are read first: a malformed one is `invalid argument` before any reference is looked up
  let known : Except WebDriver.Error Unit := match WebDriver.Actions.parse (.object [("actions", .array seqs)]), WebDriver.Page.toWire refPrefix window 64 (.array seqs), held.leanSession with
    | .error e, _, _ => .error e
    | .ok _, .error e, _ => .error e
    | .ok _, .ok wire, some (_, s, _) =>
      match (s.api? "webdriverCall" #[.str "return null", .str wire.toString, .str "", .str frame]).2 with
      | .str t => match JSON.parseJson t with
        | .ok j => (WebDriver.Page.finish refPrefix window .value j).map fun _ => ()
        | .error _ => .ok ()
      | _ => .ok ()
    | .ok _, .ok _, none => .ok ()
  match held.leanSession, known, WebDriver.Page.actionRefs refPrefix 64 (.array seqs) with
  | none, _, _ => return (held, .error { code := .noSuchWindow, message := "no page is loaded" })
  | _, .error e, _ => return (held, .error e)
  | _, _, .error e => return (held, .error e)
  | some (id, s, marks), .ok (), .ok acts =>
    -- `text`: typed at the keyboard as Element Send Keys types it (`inputSources`)
    let req := JSON.Json.object ([("action", .string "actions"), ("session", .number (toString id)),
      ("actions", acts), ("release", .bool release)] ++ (match text with | some t => [("text", .string t)] | none => []))
    let (held', turn) ← actLean { held with leanSession := none } "actions" req id s marks
    match turn with
    | .error m => return (held', .error { code := .unknownError, message := m })
    | .ok text =>
      match JSON.parseJson text with
      | .ok j =>
        match j.field? "inputError" with
        | some err =>
          let name := match err.field? "error" with | some (.string n) => n | _ => ""
          let message := match err.field? "message" with | some (.string m) => m | _ => ""
          return (held', .error { code := (WebDriver.Code.ofName name).getD .unknownError, message })
        | none => return (held', .ok .null)
      | .error _ => return (held', .ok .null)

/-- A page command of the WebDriver endpoint (`Protocol.handle` gave it to the page): the
window's commands (`WebDriver.Window`), the cookies (`WebDriver.Cookies`), then the page's
(`WebDriver.Page`). The answer, and the URL the host loads when the command navigates. -/
def webdriverPage {M : Type → Type} [Monad M] [WebWasm.Machine M] (held : Held) (command : WebDriver.Protocol.Command)
    (params : List String) (body : JSON.Json) (session : WebDriver.Protocol.Session) :
    M (Held × Except WebDriver.Error JSON.Json × Option String) := do
  match held.webdriver with
  | none => return (held, .error { code := .noSuchWindow, message := "no WebDriver endpoint" }, none)
  | some (cfg, srv, browser, window, doc) =>
    let answer : Held → Except WebDriver.Error JSON.Json → Held × Except WebDriver.Error JSON.Json × Option String :=
      fun held result => (held, result, none)
    -- the window's own commands (`WebDriver.Window`), then the page's (`WebDriver.Page`)
    match WebDriver.Window.answer window command body with
    | some (window', result) =>
      -- the last window closed ends the session (§11.3 step 5); another window's page is a
      -- new document
      let srv := if window'.handles.isEmpty then { srv with session := none } else srv
      let doc := if WebDriver.Window.switched window window' then
          { doc.navigate "about:blank" with win := WebDriver.Window.handleNumber window'.handle } else doc
      return answer { held with webdriver := some (cfg, srv, browser, window', doc) } result
    | none =>
    -- the cookie commands on the page's jar (`WebDriver.Cookies`)
    let cookies := held.leanSession.bind fun (id, s, marks) =>
      let net := s.host.web.net
      (WebDriver.Cookies.command command params body (L4Factoidal.Net.Cookies.siteOfUrl doc.url) net.cookies net.now).map
        fun (jar, r) => ((id, s.setHost { s.host with web := { s.host.web with net := { net with cookies := jar } } }, marks), r)
    match cookies with
    | some (ls, r) => return answer { held with leanSession := some ls } r
    | none =>
      -- a frame that is gone answers `no such window` before anything else of the command
      let gone : Option WebDriver.Error := if doc.frames.isEmpty || WebDriver.Page.frameFree command then none else
        held.leanSession.bind fun (_, s, _) =>
          match (s.api? "webdriverCall" #[.str WebDriver.Page.contextCheck, .str "[]", .str "", .str (doc.frameArg command)]).2 with
          | .str t => match JSON.parseJson t with
            | .ok j => match WebDriver.Page.finish doc.refPrefix window.handle .value j with
              | .error e => if e.code == .noSuchWindow then some e else none
              | .ok _ => none
            | .error _ => none
          | _ => none
      match gone with
      | some e => return answer held (.error e)
      | none =>
      let strictFiles := session.capabilities.lookup "strictFileInteractability" == some (.bool true)
      let step := WebDriver.Page.step doc.url command params body (!doc.frames.isEmpty) strictFiles
      match step with
      | .reply result => return answer held result
      | .navigate url =>
        -- the host loads the URL as the session's page (`start`), then gives this answer;
        -- Navigate To makes a new history entry, Refresh does not
        let doc := if command == .refresh then doc.navigate url else doc.visit url
        return ({ held with webdriver := some (cfg, srv, browser, window, doc) }, .ok .null, some url)
      | .call fn args finish =>
        match WebDriver.Page.toWire doc.refPrefix window.handle 64 args, held.leanSession with
        | .error e, _ => return answer held (.error e)
        | .ok _, none => return answer held (.error { code := .noSuchWindow, message := "no page is loaded" })
        | .ok wire, some (id, s, marks) =>
          -- the page's glue runs the function (`webdriverCall`), then the microtasks it queued
          let (s, v) := s.api? "webdriverCall" #[.str fn, .str wire.toString, .str "", .str (doc.frameArg command)]
          let s := s.runJobs
          let text := match v with
            | .str t => t
            | _ => "{\"error\":\"unknown error\",\"message\":\"the page gave no answer\"}"
          -- a find that found nothing is tried again while the implicit wait lasts
          let (s, workers, text) := if finish == .value then (s, held.leanWorkers, text) else
            let a : LeanJSWorkers.Agents := { page := s, w := held.leanWorkers, base := held.leanBase }
            let (a, t) := webdriverFindWait a fn wire.toString (doc.frameArg command) text (WebDriver.Page.implicitSteps session.timeouts.implicit)
            (a.page, a.w, t)
          let held := { held with leanWorkers := workers }
          let result := match JSON.parseJson text with
            | .ok j => WebDriver.Page.finish doc.refPrefix window.handle finish j
            | .error _ => .error { code := .unknownError, message := "the page's answer is not JSON" }
          return answer { held with leanSession := some (id, s, marks) } result
      | .execute fn args async =>
        match WebDriver.Page.toWire doc.refPrefix window.handle 64 args, held.leanSession with
        | .error e, _ => return answer held (.error e)
        | .ok _, none => return answer held (.error { code := .noSuchWindow, message := "no page is loaded" })
        | .ok wire, some (id, s, marks) =>
          -- the glue starts the body as a promise job; the page's event loop runs until the
          -- promise settles or the session's script timeout ends (`webdriverAwait`)
          let (s, v) := s.api? "webdriverCall" #[.str fn, .str wire.toString, .str (if async then "async" else "sync"), .str (doc.frameArg command)]
          let s := s.runJobs
          let a : LeanJSWorkers.Agents := { page := s, w := held.leanWorkers, base := held.leanBase }
          let (a, text) := webdriverAwait a (match v with | .str t => t | _ => "") (WebDriver.Page.scriptSteps session.timeouts.script)
          let result := match text with
            | none => .error WebDriver.Page.scriptTimeout
            | some t => match JSON.parseJson t with
              | .ok j => WebDriver.Page.finish doc.refPrefix window.handle .value j
              | .error _ => .error { code := .unknownError, message := "the page's answer is not JSON" }
          return answer { held with leanSession := some (id, a.page, marks), leanWorkers := a.w } result
      | .actions seqs =>
        let (held', r) ← webdriverInput { held with webdriver := none } doc.refPrefix seqs false none window.handle (doc.frameArg command)
        return answer { held' with webdriver := some (cfg, srv, browser, window, doc) } r
      | .release =>
        let (held', r) ← webdriverInput { held with webdriver := none } doc.refPrefix [] true
        return answer { held' with webdriver := some (cfg, srv, browser, window, doc) } r
      | .click fn args | .typeInto fn args _ =>
        -- Element Click: the check on the page, then a mouse click at the point it answered;
        -- Element Send Keys: the check and focus on the page, then the text typed
        match WebDriver.Page.toWire doc.refPrefix window.handle 64 args, held.leanSession with
        | .error e, _ => return answer held (.error e)
        | .ok _, none => return answer held (.error { code := .noSuchWindow, message := "no page is loaded" })
        | .ok wire, some (id, s, marks) =>
          let (s, v) := s.api? "webdriverCall" #[.str fn, .str wire.toString, .str "", .str (doc.frameArg command)]
          let s := s.runJobs
          let held := { held with leanSession := some (id, s, marks) }
          let checked := match JSON.parseJson (match v with | .str t => t | _ => "") with
            | .ok j => WebDriver.Page.finish doc.refPrefix window.handle .value j
            | .error _ => .error { code := .unknownError, message := "the page's answer is not JSON" }
          match checked, step with
          | .error e, _ => return answer held (.error e)
          | .ok v, .typeInto _ args text =>
            if v.field? "file" == some (.bool true) then
              -- a file input (§12.5.3 step 8): Lean checks the paths and the token, then the
              -- host reads the files (`webdriverFiles`); without the token nothing is read
              let multiple := v.field? "multiple" == some (.bool true)
              match WebDriver.Page.fileRead held.wdFileRead text multiple, args with
              | .error e, _ => return answer held (.error e)
              | .ok request, .array (el :: _) =>
                let paths := (WebDriver.Page.filePaths text multiple).toOption.getD []
                return answer { held with wdFiles := some (request, el, paths, multiple) } (.ok .null)
              | .ok _, _ => return answer held (.error { code := .unknownError, message := "no file input" })
            else
              let (held', r) ← webdriverInput { held with webdriver := none } doc.refPrefix [] false (some text)
              return answer { held' with webdriver := some (cfg, srv, browser, window, doc) } r
          | .ok point, _ =>
            match WebDriver.Page.clickPoint point with
            | none => return answer held (.error { code := .unknownError, message := "the click check gave no point" })
            | some (x, y) =>
              let (held', r) ← webdriverInput { held with webdriver := none } doc.refPrefix (WebDriver.Page.clickActions x y) false
              return answer { held' with webdriver := some (cfg, srv, browser, window, doc) } r
      | .clickNode fn args =>
        -- Element Click in a frame: the check, then a trusted click at the element's node
        match WebDriver.Page.toWire doc.refPrefix window.handle 64 args, held.leanSession with
        | .error e, _ => return answer held (.error e)
        | .ok _, none => return answer held (.error { code := .noSuchWindow, message := "no page is loaded" })
        | .ok wire, some (id, s, marks) =>
          let (s, v) := s.api? "webdriverCall" #[.str fn, .str wire.toString, .str "", .str (doc.frameArg command)]
          let s := s.runJobs
          match JSON.parseJson (match v with | .str t => t | _ => "") with
          | .error _ => return answer { held with leanSession := some (id, s, marks) } (.error { code := .unknownError, message := "the page's answer is not JSON" })
          | .ok j =>
            match WebDriver.Page.finish doc.refPrefix window.handle .value j, WebDriver.Page.answerNode j with
            | .error e, _ => return answer { held with leanSession := some (id, s, marks) } (.error e)
            | .ok _, none => return answer { held with leanSession := some (id, s, marks) } (.error WebDriver.Page.noElement)
            | .ok _, some k =>
              let req := JSON.Json.object [("action", .string "click"), ("session", .number (toString id)), ("node", .number (toString k))]
              let (held', turn) ← actLean { held with leanSession := none } "click" req id s marks
              match turn with
              | .error m => return answer held' (.error { code := .unknownError, message := m })
              | .ok _ => return answer held' (.ok .null)
      | .history forward =>
        match (if forward then doc.goForward else doc.goBack) with
        | none => return answer held (.ok .null)
        | some doc =>
          return ({ held with webdriver := some (cfg, srv, browser, window, doc) }, .ok .null, some doc.url)
      | .frameUp parent =>
        let doc := { doc with frames := if parent then doc.frames.drop 1 else [] }
        return answer { held with webdriver := some (cfg, srv, browser, window, doc) } (.ok .null)
      | .frame fn args =>
        match WebDriver.Page.toWire doc.refPrefix window.handle 64 args, held.leanSession with
        | .error e, _ => return answer held (.error e)
        | .ok _, none => return answer held (.error { code := .noSuchWindow, message := "no page is loaded" })
        | .ok wire, some (id, s, marks) =>
          let (s, v) := s.api? "webdriverCall" #[.str fn, .str wire.toString, .str "", .str (doc.frameArg command)]
          let held := { held with leanSession := some (id, s, marks) }
          match JSON.parseJson (match v with | .str t => t | _ => "") with
          | .error _ => return answer held (.error { code := .unknownError, message := "the page's answer is not JSON" })
          | .ok j =>
            match WebDriver.Page.finish doc.refPrefix window.handle .value j, WebDriver.Page.answerNode j with
            | .error e, _ => return answer held (.error e)
            | .ok _, none => return answer held (.error { code := .noSuchFrame, message := "no such frame" })
            | .ok _, some k =>
              let doc := { doc with frames := k :: doc.frames }
              return answer { held with webdriver := some (cfg, srv, browser, window, doc) } (.ok .null)
      | .computed what args =>
        match WebDriver.Page.toWire doc.refPrefix window.handle 64 args, held.leanSession with
        | .error e, _ => return answer held (.error e)
        | .ok _, none => return answer held (.error { code := .noSuchWindow, message := "no page is loaded" })
        | .ok wire, some (id, s, marks) =>
          let (s, v) := s.api? "webdriverCall" #[.str WebDriver.Page.elementCheck, .str wire.toString, .str "", .str (doc.frameArg command)]
          match JSON.parseJson (match v with | .str t => t | _ => "") with
          | .error _ => return answer { held with leanSession := some (id, s, marks) } (.error { code := .unknownError, message := "the page's answer is not JSON" })
          | .ok j =>
            match WebDriver.Page.finish doc.refPrefix window.handle .value j, WebDriver.Page.answerNode j with
            | .error e, _ => return answer { held with leanSession := some (id, s, marks) } (.error e)
            | .ok _, none => return answer { held with leanSession := some (id, s, marks) } (.error WebDriver.Page.noElement)
            | .ok _, some k =>
              if what == "screenshot" then
                return answer { held with leanSession := some (id, s, marks) }
                  (.error { code := .unsupportedOperation, message := "not supported by this endpoint yet: https://github.com/danbri/factoidal-core/issues/1386" })
              let (host, value) := computedOf s.host k what
              return answer { held with leanSession := some (id, s.setHost host, marks) } (.ok (.string value))
      -- Take Screenshot needs the host's frame; this endpoint does not have it yet
      -- (expected failures in tools/ios/test_wd_endpoint.py).
      | .screenshot =>
        let msg := "not supported by this endpoint yet: https://github.com/danbri/factoidal-core/issues/1386"
        return answer held (.error { code := .unsupportedOperation, message := msg })

/-- A page command whose run may open a user prompt (`HTML.UserPrompts`): the run is made with
the `answers` of the dialogs it opens. When it opens one with no answer, it is undone (the held
state from before it is kept) and the prompt is open; the command answers `null`, as a command
that a user prompt aborts (§13.2 "abort by user prompt"). -/
def webdriverCaptured {M : Type → Type} [Monad M] [WebWasm.Machine M] (held : Held) (answers : Array String)
    (command : WebDriver.Protocol.Command) (params : List String) (body : JSON.Json) (session : WebDriver.Protocol.Session) :
    M (Held × Except WebDriver.Error JSON.Json × Option String) := do
  match held.leanSession with
  | none => webdriverPage held command params body session
  | some (id, s, marks) =>
    let s := s.setHost { s.host with web := { s.host.web with prompts := s.host.web.prompts.forRun answers } }
    let before := { held with leanSession := some (id, s, marks) }
    let (after, result, nav) ← webdriverPage before command params body session
    let after := if nav.isSome then { after with wdLoadAnswers := #[] } else after
    match after.leanSession.bind fun (_, s', _) => s'.host.web.prompts.wanted with
    | some dialog =>
      return ({ before with wdPrompt := some ({ dialog, answers }, command, params, body) }, .ok .null, none)
    | none =>
      -- a navigation that the run started (a link activated, `location` set, a form sent with
      -- GET): the host loads it, and it is a new entry of the session history (§10.1)
      match nav, after.leanSession.bind (fun (_, s', _) => s'.host.dom.pageNavigation), after.webdriver with
      | none, some n, some (cfg, srv, browser, window, doc) =>
        if n.method == "get" && n.target.isEmpty && result.isOk then
          return ({ after with webdriver := some (cfg, srv, browser, window, doc.visit n.url) }, result, some n.url)
        else return (after, result, nav)
      | _, _, _ => return (after, result, nav)

/-- A page command while a user prompt may be open (§16): the four prompt commands, the
session's handler for the others (`WebDriver.Prompts.decide`), and the run of the command. -/
def webdriverPrompted {M : Type → Type} [Monad M] [WebWasm.Machine M] (held : Held)
    (command : WebDriver.Protocol.Command) (params : List String) (body : JSON.Json) (session : WebDriver.Protocol.Session) :
    M (Held × Except WebDriver.Error JSON.Json × Option String) := do
  -- a dialog that the page opened while it loaded is open now
  let held := match held.wdPrompt, held.leanSession with
    | none, some (id, s, marks) =>
      match s.host.web.prompts.wanted with
      | some dialog =>
        let s := s.setHost { s.host with web := { s.host.web with prompts := { s.host.web.prompts with wanted := none } } }
        let o : WebDriver.Prompts.Open := { dialog, answers := held.wdLoadAnswers, atLoad := true }
        let wdPrompt := some (o, command, params, body)
        { held with leanSession := some (id, s, marks), wdPrompt }
      | none => held
    | _, _ => held
  match held.wdPrompt with
  | none => webdriverCaptured held #[] command params body session
  | some (o, c, ps, b) =>
    -- the prompt is answered: the run that opened it is made again with its answer; a dialog of
    -- the load is answered by loading the page again with the answers
    let close := fun (held : Held) (accept : Bool) => do
      let answers := o.answers.push (WebDriver.Prompts.answerOf o accept)
      -- the page already had the default answer (`HTML.UserPrompts.defaultAnswer`): nothing to load again
      if o.atLoad && answers.back? == some (L4Factoidal.HTML.UserPrompts.defaultAnswer o.dialog.kind) then
        return ({ held with wdPrompt := none }, (Except.ok JSON.Json.null : Except WebDriver.Error JSON.Json), (none : Option String))
      else if o.atLoad then
        match held.webdriver with
        | some (cfg, srv, browser, window, doc) =>
          let doc := doc.navigate doc.url
          return ({ held with wdPrompt := none, wdLoadAnswers := answers, webdriver := some (cfg, srv, browser, window, doc) },
            (Except.ok JSON.Json.null : Except WebDriver.Error JSON.Json), some doc.url)
        | none => return ({ held with wdPrompt := none }, .ok .null, none)
      else webdriverCaptured { held with wdPrompt := none } answers c ps b session
    match command with
    | .getAlertText => return (held, .ok (.string o.dialog.message), none)
    | .sendAlertText =>
      match WebDriver.Prompts.sendText o body with
      | .ok o' => return ({ held with wdPrompt := some (o', c, ps, b) }, .ok .null, none)
      | .error e => return (held, .error e, none)
    | .acceptAlert => let (held, _, nav) ← close held true; return (held, .ok .null, if o.atLoad then nav else none)
    | .dismissAlert => let (held, _, nav) ← close held false; return (held, .ok .null, if o.atLoad then nav else none)
    | _ =>
      match WebDriver.Prompts.decide session.capabilities command o with
      | .run => webdriverPage held command params body session
      | .refuse => return (held, .error (WebDriver.Prompts.unexpected o), none)
      | .answer accept notify =>
        let (held, _, nav) ← close held accept
        -- a reload after a dialog of the load comes first; the command is not run then
        if o.atLoad && nav.isSome then return (held, (if notify then .error (WebDriver.Prompts.unexpected o) else .ok .null), nav)
        else if notify then return (held, .error (WebDriver.Prompts.unexpected o), none)
        else if held.wdPrompt.isSome then return (held, .ok .null, none)
        else webdriverCaptured held #[] command params body session

/-- One action on what the engine holds. `measure` lays out an arena for the layout reads
of its scripts (`WebDocument.measure`), with the `layout` request of `start`. -/
def act {M : Type → Type} [Monad M] [WebWasm.Machine M] (held : Held) (action html : String) (request : JSON.Json)
    (measure : JSON.Json → Option Page.Measure := fun _ => none) (canvas : PageCanvas.Env := {}) :
    M (Held × Except String String) := do
  -- a `layout` of the action replaces the held request before the reads are set (`takeLayout`)
  let held := takeLayout held action request
  let held := setReads held canvas (measure held.layoutRequest)
  let full := request.field? "full" == some (.bool true)
  match action with
  | "load" =>
    match Rendering.SfntProfile.decodeBase64 (str request "moduleBase64") with
    | some bytes => return loadModule held bytes
    | none => return (held, .error "scriptSession: moduleBase64 is not Base64")
  | "aotModule" => return (held, .error "scriptSession: aotModule answers bytes (web_document_call_bin)")
  | "resume" =>
    match held.turn with
    | some t =>
      if natField request "session" != some t.id then return (held, .error "scriptSession: not the current session")
      resumeTurn { held with turn := none } t ((request.field? "reply").getD .null)
    | none => return (held, .error "scriptSession: no turn waits for the host")
  | "host" =>
    match held.turn, held.aot with
    | some t, some aot => hostCall held aot t request
    | _, _ => return (held, .error "scriptSession: no turn waits for the host")
  | "webdriverStart" =>
    -- A WebDriver endpoint: remote control of the browser (`WebDriver.Gate`). Only the test
    -- runner sends `dangerouslyEnable`, and only with its `--dangerously-enable-webdriver-endpoint`;
    -- this is the one acceptance of `Risk.webdriverEndpoint` (skills/lean-risk-flags §5).
    -- `Gate.start` refuses without it, off loopback, or with no entropy.
    let enabled : Option (Risk.Accepted .webdriverEndpoint) :=
      if request.field? "dangerouslyEnable" == some (.bool true) then some (Risk.dangerouslyAccept .webdriverEndpoint) else none
    -- The network mode (https://github.com/danbri/factoidal-core/issues/1386): only the iOS test
    -- app sends `dangerouslyEnableNetwork` with `client`, and only with its launch argument
    -- `-BubblePopDangerouslyEnableWebDriverOverNetwork CLIENT`; this is the one acceptance of
    -- `Risk.webdriverEndpointNetwork`. `Gate.start` then refuses an address or client that is not
    -- a private IPv4 address.
    let network : Option WebDriver.Gate.Network :=
      match request.field? "dangerouslyEnableNetwork", request.field? "client" with
      | some (.bool true), some (.string client) =>
        some { accepted := Risk.dangerouslyAccept .webdriverEndpointNetwork, client }
      | _, _ => none
    -- File upload (Element Send Keys to a file input): only the WPT runner sends
    -- `dangerouslyEnableFileRead`, and only with its `--dangerously-enable-webdriver-file-read`;
    -- this is the one acceptance of `Risk.webdriverFileRead` (skills/lean-risk-flags §5).
    let fileRead : Option (Risk.Accepted .webdriverFileRead) :=
      if request.field? "dangerouslyEnableFileRead" == some (.bool true) then some (Risk.dangerouslyAccept .webdriverFileRead) else none
    let held := { held with wdFileRead := fileRead }
    let entropy ← turnBytes
    -- One launch: `Gate.start` checks it, and `Gate.configOf` makes the configuration from it.
    let launch : WebDriver.Gate.Launch := { enabled, address := str request "address", entropy, network }
    match WebDriver.Gate.start launch, natField request "port" with
    | .ok secret, some port =>
      -- `socketBase`: the BiDi upgrade URL's base (`ws://address:port/secret`), for `webSocketUrl`
      let platform := match str request "platform" with | "" => "linux" | p => p
      let socketBase := "ws://" ++ str request "address" ++ ":" ++ toString port ++ "/" ++ secret
      let browser : WebDriver.Protocol.Browser := { platform, socketBase }
      -- `carry`: the state that `webdriverCarry` gave in the engine session that this one
      -- replaces at a navigation (the iOS view host; `WebDriver.Carry`). The start checks above
      -- ran as for a first start; the secret, the lock count and the WebDriver session stay, and
      -- `url` (the committed document) is a new document.
      match request.field? "carry" with
      | none =>
        return ({ held with webdriver := some (WebDriver.Gate.configOf launch secret port, {}, browser, {}, {}) },
          .ok (JSON.Json.object [("secret", .string secret)]).toString)
      | some c =>
        match WebDriver.Carry.decode c with
        | none => return (held, .error "scriptSession: webdriverStart: the carried state is not valid")
        | some carry =>
          let (cfg, srv, window, doc) := WebDriver.Carry.resume carry launch port (str request "url")
          return ({ held with webdriver := some (cfg, srv, browser, window, doc) },
            .ok (JSON.Json.object [("secret", .string cfg.secret), ("carried", .bool true)]).toString)
    | .ok _, none => return (held, .error "scriptSession: webdriverStart needs a port")
    | .error r, _ => return (held, .error s!"scriptSession: the WebDriver endpoint is refused ({repr r})")
  | "webdriverCarry" =>
    -- The endpoint's state, for the engine session that replaces this one at a navigation
    -- (`WebDriver.Carry`); the host gives it back unchanged with the new session's
    -- `webdriverStart`. It holds the secret, which the host already has from the first start.
    match held.webdriver with
    | none => return (held, .error "scriptSession: no WebDriver endpoint")
    | some (cfg, srv, _, window, doc) =>
      return (held, .ok (JSON.Json.object [("carry", WebDriver.Carry.toJson (WebDriver.Carry.ofState cfg srv window doc))]).toString)
  | "webdriver" =>
    -- one request of the endpoint's listener: the gate, then the protocol (`Protocol.handle`)
    match held.webdriver with
    | none => return (held, .error "scriptSession: no WebDriver endpoint")
    | some (cfg, srv, browser, window, doc) =>
      let origin : Option String := match request.field? "origin" with
        | some (.string o) => some o
        | _ => none
      let entropy ← turnBytes
      let r : WebDriver.Protocol.Request := { method := str request "method", path := str request "path", host := str request "host", body := str request "body", entropy, origin, peer := str request "peer" }
      let started := srv.session.isNone
      let (srv, out) := WebDriver.Protocol.handle cfg browser srv r
      -- a new session has the engine's window, open, and no other
      let window := if started && srv.session.isSome then window.fresh else window
      let reply := fun (status : Nat) (body : JSON.Json) =>
        (JSON.Json.object [("status", .number (toString status)), ("body", .string body.toString)]).toString
      -- a new session has no open user prompt
      let wdPrompt := if started && srv.session.isSome then none else held.wdPrompt
      let held := { held with webdriver := some (cfg, srv, browser, window, doc), wdPrompt }
      match out with
      | .reply status body => return (held, .ok (reply status body))
      | .page command params body session =>
        let (held, result, nav) ← webdriverPrompted { held with wdFiles := none } command params body session
        -- a file upload: the host reads the files that Lean named, then `webdriverFiles` answers
        match held.wdFiles, result with
        | some (req, _, _, _), .ok _ =>
          return (held, .ok (JSON.Json.object [("readFiles", req)]).toString)
        | _, _ =>
        let held := { held with wdFiles := none }
        let (status, out) := match result with
          | .ok v => (200, WebDriver.successBody v)
          | .error e => (e.code.status, e.body)
        -- `navigate`: the host loads that URL as the session's page, then gives this answer
        return (held, .ok (JSON.Json.object ([("status", .number (toString status)), ("body", .string out.toString)] ++
          (match nav with | some u => [("navigate", .string u)] | none => []))).toString)
  | "webdriverFiles" =>
    -- the host's read of the files of a file upload (`readFiles`): Lean checks the answer
    -- (`Page.filesOf`), then the page's file input takes the files (`Page.setFilesBody`)
    match held.webdriver, held.wdFiles with
    | some (cfg, srv, browser, window, doc), some (_, el, paths, multiple) =>
      let held := { held with wdFiles := none }
      let reply := fun (r : Except WebDriver.Error JSON.Json) =>
        let (status, out) := match r with
          | .ok v => (200, WebDriver.successBody v)
          | .error e => (e.code.status, e.body)
        (JSON.Json.object [("status", .number (toString status)), ("body", .string out.toString)]).toString
      match WebDriver.Page.filesOf paths ((request.field? "read").getD .null), held.leanSession with
      | .error e, _ => return (held, .ok (reply (.error e)))
      | .ok _, none => return (held, .ok (reply (.error { code := .noSuchWindow, message := "no page is loaded" })))
      | .ok files, some (id, s, marks) =>
        match WebDriver.Page.toWire doc.refPrefix window.handle 64 (.array [el, .array files, .bool multiple]) with
        | .error e => return (held, .ok (reply (.error e)))
        | .ok wire =>
          let (s, v) := s.api? "webdriverCall" #[.str WebDriver.Page.setFilesBody, .str wire.toString, .str "", .str (doc.frameArg .elementSendKeys)]
          let s := s.runJobs
          let held := { held with leanSession := some (id, s, marks), webdriver := some (cfg, srv, browser, window, doc) }
          let r := match JSON.parseJson (match v with | .str t => t | _ => "") with
            | .ok j => (WebDriver.Page.finish doc.refPrefix window.handle .value j).map fun _ => JSON.Json.null
            | .error _ => .error { code := .unknownError, message := "the page's answer is not JSON" }
          return (held, .ok (reply r))
    | _, _ => return (held, .error "scriptSession: no file upload waits for the host")
  | "bidiConnect" =>
    -- a WebSocket upgrade on the endpoint's port (`BiDi.connect`: the gate, then the resource);
    -- answers `{conn}` (the number the host gives with each frame) or `{status}` (403, 404)
    match held.webdriver with
    | none => return (held, .error "scriptSession: no WebDriver endpoint")
    | some (cfg, srv, browser, window, doc) =>
      let origin : Option String := match request.field? "origin" with
        | some (.string o) => some o
        | _ => none
      let r : WebDriver.Gate.Request := { path := str request "path", host := str request "host", origin, peer := str request "peer" }
      let (srv, st, out) := WebDriver.BiDi.connect cfg srv held.wdBidi r
      let held := { held with webdriver := some (cfg, srv, browser, window, doc), wdBidi := st }
      match out with
      | .error status => return (held, .ok (JSON.Json.object [("status", .number (toString status))]).toString)
      | .ok conn =>
        let n := held.wdNextConn
        return ({ held with wdConns := held.wdConns ++ [(n, conn)], wdNextConn := n + 1 },
          .ok (JSON.Json.object [("conn", .number (toString n))]).toString)
  | "bidi" =>
    -- one frame of an open connection (`BiDi.handle`); answers `{message?, navigate?, close?}`:
    -- the host loads `navigate` before it sends `message`, and closes the session's connections
    -- after it when `close`
    match held.webdriver, natField request "conn" with
    | some (cfg, srv, browser, window, doc), some n =>
      match held.wdConns.lookup n with
      | none => return (held, .error "scriptSession: no such BiDi connection")
      | some conn =>
        let entropy ← turnBytes
        -- the open top-level contexts are the windows (`Window.State.handles`); the engine shows
        -- the page of the current one, and another window's page is a new document
        let ctxs : List WebDriver.BiDi.Context := window.handles.map fun h =>
          { id := h, url := (if h == window.handle then doc.url else "about:blank"), clientWindow := h }
        let nextContext := "foafnaut-window-" ++ toString window.next
        let env : WebDriver.BiDi.Env := { browser, entropy, contexts := ctxs, nextContext }
        let frame : WebDriver.BiDi.Frame := match request.field? "text" with
          | some (.string t) => .text t
          | _ => .binary
        let (srv, st, conn, out) := WebDriver.BiDi.handle env srv held.wdBidi conn frame
        let conns := held.wdConns.map fun (k, c) => if k == n then (k, conn) else (k, c)
        match out with
        | .silent =>
          return ({ held with webdriver := some (cfg, srv, browser, window, doc), wdBidi := st, wdConns := conns }, .ok "{}")
        | .reply msg effect =>
          -- the window the engine shows changed: its page is a new document, `about:blank`
          let shown := fun (w' : WebDriver.Window.State) =>
            if WebDriver.Window.switched window w' && !w'.closed then
              ({ doc.navigate "about:blank" with win := WebDriver.Window.handleNumber w'.handle }, [("navigate", JSON.Json.string "about:blank")])
            else (doc, [])
          let (window', doc, extra) : WebDriver.Window.State × WebDriver.Page.Doc × List (String × JSON.Json) := match effect with
            | .navigate _ url => (window, doc.visit url, [("navigate", JSON.Json.string url)])
            | .close => (window, doc, [("close", JSON.Json.bool true)])
            | .create h background =>
              let w1 := { window with others := window.others ++ [h], next := window.next + 1 }
              let w2 := if background then w1 else (WebDriver.Window.switchTo w1 h).toOption.getD w1
              let (d, e) := shown w2
              (w2, d, e)
            | .closeContext c =>
              let w2 := if c == window.handle then
                  match window.others with
                  | h :: _ => (WebDriver.Window.switchTo { window with closed := true } h).toOption.getD { window with closed := true }
                  | [] => { window with closed := true }
                else { window with others := window.others.erase c }
              let (d, e) := shown w2
              (w2, d, e)
            | .activate c =>
              let w2 := (WebDriver.Window.switchTo window c).toOption.getD window
              let (d, e) := shown w2
              (w2, d, e)
            | .release _ | .none => (window, doc, [])
          let window := window'
          -- `input.releaseActions`: the input state is released, as classic Release Actions does
          let held ← match effect with
            | .release _ => do
              let (held', _) ← webdriverInput { held with webdriver := none } doc.refPrefix [] true
              pure held'
            | _ => pure held
          -- the session ended: its connections go
          let conns := if effect == .close then conns.filter (fun (k, _) => k != n) else conns
          return ({ held with webdriver := some (cfg, srv, browser, window, doc), wdBidi := st, wdConns := conns },
            .ok (JSON.Json.object ([("message", .string msg.toString)] ++ extra)).toString)
    | _, _ => return (held, .error "scriptSession: no WebDriver endpoint or no conn")
  | "webdriverEndSession" =>
    -- the host ends the WebDriver session that a client left (a test runner after a client it
    -- stopped): no session, no BiDi state or connections; the next New Session can start. Only
    -- the host sends this action; no request of the endpoint reaches it.
    match held.webdriver with
    | none => return (held, .error "scriptSession: no WebDriver endpoint")
    | some (cfg, srv, browser, window, doc) =>
      let held := { held with webdriver := some (cfg, { srv with session := none }, browser, window, doc) }
      return ({ held with wdBidi := {}, wdConns := [], wdPrompt := none, wdFiles := none }, .ok "{}")
  | "bidiClose" =>
    -- the host's connection closed
    match natField request "conn" with
    | some n => return ({ held with wdConns := held.wdConns.filter (fun (k, _) => k != n) }, .ok "{}")
    | none => return (held, .error "scriptSession: no conn")
  | "close" => return ({ held with session := none, turn := none, leanSession := none, startTodo := none, leanWorkers := {}, frames := #[], leanFrames := #[], frameScan := 0 }, .ok "{\"closed\":true}")
  | _ =>
  if held.turn.isSome then return (held, .error "scriptSession: a turn waits for the host")
  match action with
  | "start" =>
    -- a host that takes Canvas 2D in its frames (`gpuReplay: "commands"`, issue 1311)
    let held := { held with gpuCanvasTurns := request.field? "gpuReplay" != some (.string "commands") }
    if boolField request "inputOnly" && str request "engine" != "bubblepop" then
      return (held, .error "scriptSession: default input uses the built-in engine")
    if str request "engine" == "bubblepop" then startLean held html request measure canvas else
    match held.module, held.aot with
    | none, some aot =>
      -- The AOT path: Lean asks the host for a fresh instance, then runs the program.
      let url := str request "url"
      let commands := min 1048576 ((natField request "commandLimit").getD L4Factoidal.WasmVM.Hosts.Dom.maxCommands)
      let logs := min 1048576 ((natField request "logLimit").getD 1024)
      let made := show Except String (Array (Nat × String) × Array String × DOM.Dom) from do
        let dom ← parse html url (str request "syntax")
        let (scripts, missing, _) ← scriptSources dom request
        return (scripts, missing, dom)
      match made with
      | .error e => return (held, .error s!"scriptSession: {e}")
      | .ok (scripts, missing, dom) =>
        let (vw, vh) := (pageViewport (layoutOf request) request dom).getD (800, 600)
        let reads : Page.Reads := { measure := measure ((request.field? "layout").getD (.object [])), width := vw, height := vh, canvasEnv := canvas }
        let rate := max 1 ((natField request "instructionsPerMs").getD 100000)
        let prog := PageAot.startProg aot dom url scripts (startLimits held request { commands, logs, gpuPage := held.nextSession, gpuReplay := gpuReplayAsked request, entropy := ← entropy held.nextSession, encoding := str request "encoding", network := request.field? "network" == some (.bool true), hostCors := request.field? "hostCors" == some (.bool true), tor := request.field? "tor" == some (.bool true), pageAddress := str request "pageAddress" }) #[] missing
          reads { instructionsPerMs := rate }
        let id := held.nextSession
        beginTurn { held with session := none, leanSession := none, startTodo := none, nextSession := id + 1, layoutRequest := layoutOf request } id {} {} true true prog
    | none, none => return (held, .error "scriptSession: no guest module; load it first")
    | some m, _ =>
      let url := str request "url"
      let commands := min 1048576 ((natField request "commandLimit").getD L4Factoidal.WasmVM.Hosts.Dom.maxCommands)
      let logs := min 1048576 ((natField request "logLimit").getD 1024)
      let ent ← entropy held.nextSession
      let started ← WebWasm.timed fun _ => show Except String Page.Session from do
        let dom ← parse html url (str request "syntax")
        let (scripts, missing, _) ← scriptSources dom request
        let (vw, vh) := (pageViewport (layoutOf request) request dom).getD (800, 600)
        let reads : Page.Reads := { measure := measure ((request.field? "layout").getD (.object [])), width := vw, height := vh, canvasEnv := canvas }
        let rate := max 1 ((natField request "instructionsPerMs").getD 100000)
        let hostLoads := request.field? "navigations" == some (.bool true)
        let s ← Page.start m dom url scripts (startLimits held request { commands, logs, gpuPage := held.nextSession, gpuReplay := gpuReplayAsked request, entropy := ent, encoding := str request "encoding", network := request.field? "network" == some (.bool true), hostCors := request.field? "hostCors" == some (.bool true), tor := request.field? "tor" == some (.bool true), pageAddress := str request "pageAddress", syncOk := true, syncAnswers := held.syncCache, frames := true, hostLoads, mayBlock := request.field? "network" == some (.bool true) && mentionsXhr scripts }) #[] reads { instructionsPerMs := rate }
        return missing.foldl Page.Session.fail s
      match started with
      | (.error e, _) => return (held, .error s!"scriptSession: {e}")
      | (.ok s, ns) =>
        let id := held.nextSession
        match s.host.web.net.syncWanted with
        | some w => return ({ held with pendingSync := some ("start", html, request) }, netSyncAnswer id w)
        | none =>
        let held := { held with syncCache := #[], pendingSync := none }
        let (s, loads) := srcdocLoads (·.host) (fun s el src scripts => s.loadFrame el src scripts) s
        let fEnt ← frameEntropyIf id s.limits.entropy s.host.dom.dom 0
        let (s, frames, scan) := pumpFrames (pageFrameOps m s.limits fEnt) s #[] 0
        let (answer, marks) := turnAnswer id {} s {} true ns (frameFields s.host loads ++ netFields s.host ++ navFields s.host) held.gpuCanvasTurns
        let s := drained s held.gpuCanvasTurns
        return ({ held with session := some (id, s, marks), leanSession := none, startTodo := none, nextSession := id + 1, layoutRequest := layoutOf request, frames, leanFrames := #[], frameScan := scan }, .ok answer)
  | _ =>
    match held.leanSession with
    | some (id, s, marks) =>
      if natField request "session" == some id then actLean { held with leanSession := none } action request id s marks
      else return (held, .error "scriptSession: not the current session")
    | none =>
    match held.session with
    | none => return (held, .error "scriptSession: no session")
    | some (id, s, marks) =>
      if natField request "session" != some id then return (held, .error "scriptSession: not the current session")
      let held := { held with session := none }
      let before := Before.of s
      -- One program for both machines: the interpreter runs it here, the host's engine
      -- runs it ask by ask on the AOT path.
      let run := fun (f : Page.Session → Page.Prog Page.Session) =>
        if held.aot.isSome && held.module.isNone then
          beginTurn held id before marks full false (Except.ok <$> f s)
        else do
          let keepIt := s.host.web.net.xhrs.size > 0 || s.host.web.net.mayBlock
          let snap : Option Page.Session := if keepIt then some s else none
          let s0 : Page.Session := { s with host := { s.host with web := setSync s.host.web keepIt held.syncCache } }
          let (s', ns) ← WebWasm.timed fun _ => (f s0).runLocal
          match s'.host.web.net.syncWanted, snap with
          | some w, some old => return ({ held with session := some (id, old, marks), pendingSync := some (action, "", request) }, netSyncAnswer id w)
          | _, _ =>
          let (s', loads) := srcdocLoads (·.host) (fun s el src scripts => s.loadFrame el src scripts) s'
          let (s', frames, scan) ← match held.module with
            | some m => do
              let fEnt ← frameEntropyIf id s'.limits.entropy s'.host.dom.dom held.frameScan
              pure (pumpFrames (pageFrameOps m s'.limits fEnt) s' held.frames held.frameScan)
            | none => pure (s', held.frames, held.frameScan)
          let (answer, marks) := turnAnswer id before s' marks full ns (frameFields s'.host loads ++ netFields s'.host ++ navFields s'.host) held.gpuCanvasTurns
          return ({ held with session := some (id, drained s' held.gpuCanvasTurns, marks), frames, frameScan := scan, syncCache := #[], pendingSync := none }, Except.ok answer)
      match action with
      | "click" =>
        match natField request "node" with
        | some node => run fun s => (activatePage s).clickP node
        | none => return ({ held with session := some (id, s, marks) }, .error "scriptSession: click needs node")
      | "pointer" =>
        match pointerKind (str request "kind"), natField request "node" with
        | some kind, some node => run fun s =>
            (if hostPointerActivates kind request then activatePage s else s).pointerP kind node (pointerInit request)
        | _, _ => return ({ held with session := some (id, s, marks) }, .error "scriptSession: pointer needs kind (down, move, up, cancel) and node")
      | "resize" =>
        match viewport request with
        | some (w, h) => run fun s => do
            let (w, h) := viewportLayoutSize held.layoutRequest (viewportMetaContent s.host.dom.dom) w h
            let s ← s.resizeP w h
            return (← s.advanceP s.loop.clock).1
        | none => return ({ held with session := some (id, s, marks) }, .error "scriptSession: resize needs width and height")
      | "advance" => run fun s => do
          let (s, _) ← s.advanceP (s.loop.clock + ((natField request "ms").getD 0))
          s.flushMoveP
      | "settle" => run fun s => do
          let s ← s.flushMoveP
          return (← s.settleP ((natField request "budgetMs").getD 30000)).1
      | "turn" => run fun s => do
          let s ← s.flushMoveP
          return (← s.advanceP s.loop.clock).1
      | "frame" =>
        match natField request "node", frameDocument request with
        | some node, .ok (src, xml, scripts, enc) =>
          run fun s => ({ s with host := { s.host with dom := s.host.dom.noteFrameEncoding node enc } } : Page.Session).loadFrameP node src scripts xml
            (if (str request "responseUrl").isEmpty then none else some (str request "responseUrl"))
        | _, .error e => return ({ held with session := some (id, s, marks) }, .error s!"scriptSession: frame: {e}")
        | none, _ => return ({ held with session := some (id, s, marks) }, .error "scriptSession: frame needs node")
      | "net" => run fun s => do
          let ms := (natField request "elapsedMs").getD 0
          let (s, _) ← if ms == 0 then pure (s, true) else s.advanceP (s.loop.clock + ms)
          let s : Page.Session := { s with host := netGive s.host request }
          return (← s.advanceP s.loop.clock).1
      | "gpuRead" => run fun s => do
          let s : Page.Session := { s with host := gpuGive s.host request }
          return (← s.advanceP s.loop.clock).1
      | _ => return ({ held with session := some (id, s, marks) }, .error "scriptSession: unknown action")

/-- The number of the session the engine holds: the Lean engine's, QuickJS's, or that of the
AOT turn waiting on the host. -/
def currentId (held : Held) : Option Nat :=
  match held.leanSession, held.session, held.turn with
  | some (i, _, _), _, _ => some i
  | none, some (i, _, _), _ => some i
  | none, none, some t => some t.id
  | none, none, none => none

/-- The `scriptSession` operation. `html` is the page, for `start`. -/
def op {M : Type → Type} [Monad M] [WebWasm.Machine M] (held : Held) (name html : String) (request : JSON.Json)
    (measure : JSON.Json → Option Page.Measure := fun _ => none)
    (canvas : Unit → PageCanvas.Env := fun _ => {}) : M (Held × Except String (Option String)) := do
  if name != "scriptSession" then return (held, .ok none)
  let action := str request "action"
  if !actions.contains action then return (held, .error "scriptSession: unknown action")
  if action == "info" then
    let (loaded, bytes, aot) := (held.module.isSome || held.aot.isSome, held.moduleBytes, held.aot.isSome)
    return (held, .ok <| some (JSON.Json.object [("ops",.array (actions.map .string)),("module",.bool loaded),
      ("bytes",num bytes),("engine",.string "QuickJS-NG in WasmVM"),("aot",.bool true),("aotLoaded",.bool aot),
      ("engines",.array [.string "quickjs", .string "bubblepop"]),
      -- the `key` action takes `phase` (issue 1074); an older engine has no such field
      ("keyPhases",.bool true)]).toString)
  if action == "replaceCheck" then
    let hold := match held.leanSession, held.session with
      | some (_, s, _), _ => holdsUserInput s.host.dom.dom
      | none, some (_, s, _) => holdsUserInput s.host.dom.dom
      | none, none => false
    return (held, .ok <| some (replaceAnswer hold).toString)
  let (held, action, html, request) :=
    if action == "syncAnswer" then
      match held.pendingSync with
      | some (a, h, r) =>
        let answer := (request.field? "answer").map (fun x => (netAnswer x).2)
        ({ held with syncCache := held.syncCache.push (answer.getD {}), pendingSync := none }, a, h, r)
      | none => (held, action, html, request)
    else (held, action, html, request)
  let before := currentId held
  let (held, answer) ← act held action html request measure (canvas ())
  -- every answer on a named session says whether the engine still holds it (`sealAnswer_keeps`)
  let answer := sealAnswer action (natField request "session") before (currentId held) answer
  return (held, answer.map (some ∘ withNext held.nextSession))

/-- The ops that answer bytes (`web_document_call_bin`): `aotModule`, the host module of
the guest loaded with `guest:quickjs-aot`, as section 0, with `moduleHead` as the head.
Every other request is `op`'s, with no section. -/
def opSections {M : Type → Type} [Monad M] [WebWasm.Machine M] (held : Held) (name html : String) (request : JSON.Json)
    (measure : JSON.Json → Option Page.Measure := fun _ => none)
    (canvas : Unit → PageCanvas.Env := fun _ => {}) : M (Held × Except String (Option (String × Array ByteArray))) := do
  if name == "scriptSession" && str request "action" == "aotModule" then
    let answer := match held.aot with
      | some p => Except.ok ((moduleHead p).toString, #[p.bytes])
      | none => .error "scriptSession: no guest module for AOT; load it with guest:quickjs-aot"
    return (held, answer.map fun (h, b) => some (withNext held.nextSession h, b))
  let (held, answer) ← op held name html request measure canvas
  return (held, answer.map (·.map (·, #[])))

end WebScripts
