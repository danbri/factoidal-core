/-
L4Factoidal.WebDriver.Carry: the state of a WebDriver endpoint that goes from one engine session
to the next when a host replaces the engine session at a navigation (the iOS view host makes a new
engine session for each committed document:
https://github.com/danbri/factoidal-core/issues/1473, "The WebDriver endpoint keeps the old script
session after a navigation").

The old session gives its state as JSON (`toJson`); the host gives that JSON back, unchanged, with
the `webdriverStart` request of the new session. The new session runs the same start checks
(`Gate.start`: the risk token, the address, the client); then `resume` keeps the secret, the
count of refused requests, the WebDriver session, the window, and makes the document a new one
(`Page.Doc.navigate`), so element references of the old document are not taken again.

Proved: `resume_failures` (a navigation does not reset the lock count of the gate),
`resume_secret` (the secret stays: a client keeps its URL), `resume_doc` (the document is counted
anew). `decode` refuses a secret that is not 32 lower-case hexadecimal digits
(`#guard`s below).
Does not say: that the host gives back the same JSON. A host that changes it can at most set a
secret of the same form, a smaller failure count or another WebDriver session; the start checks
and the risk tokens are the same as for a first start.
-/
import L4Factoidal.WebDriver.Gate
import L4Factoidal.WebDriver.Protocol
import L4Factoidal.WebDriver.Window
import L4Factoidal.WebDriver.Page

namespace L4Factoidal.WebDriver.Carry
open L4Factoidal.JSON

/-- What goes from the old engine session to the new one. -/
structure Carry where
  secret : String
  failures : Nat := 0
  session : Option Protocol.Session := none
  window : Window.State := {}
  doc : Page.Doc := {}
  deriving Inhabited

/-- The state of a running endpoint. -/
def ofState (cfg : Gate.Config) (srv : Protocol.Server) (window : Window.State) (doc : Page.Doc) : Carry :=
  { secret := cfg.secret, failures := srv.gate.failures, session := srv.session, window, doc }

private def num (n : Nat) : Json := .number (toString n)
private def int (n : Int) : Json := .number (toString n)

def sessionJson (s : Protocol.Session) : Json :=
  .object [("id", .string s.id), ("capabilities", .object s.capabilities),
    ("timeouts", s.timeouts.toJson), ("http", .bool s.http)]

def toJson (c : Carry) : Json :=
  .object [("secret", .string c.secret), ("failures", num c.failures),
    ("session", match c.session with | some s => sessionJson s | none => .null),
    ("window", .object [("handle", .string c.window.handle), ("x", int c.window.x), ("y", int c.window.y),
      ("width", num c.window.width), ("height", num c.window.height),
      ("others", .array (c.window.others.map .string)), ("closed", .bool c.window.closed), ("next", num c.window.next)]),
    ("doc", .object [("url", .string c.doc.url), ("count", num c.doc.count)])]

/-- A secret of the form that `Gate.secretOf` makes: 32 lower-case hexadecimal digits. -/
def secretForm (s : String) : Bool :=
  s.length == 2 * Gate.secretBytes && s.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

private def natOf (j : Json) (k : String) : Option Nat :=
  match j.field? k with | some (.number n) => n.toNat? | _ => none

private def intOf (j : Json) (k : String) : Option Int :=
  match j.field? k with | some (.number n) => n.toInt? | _ => none

private def strOf (j : Json) (k : String) : Option String :=
  match j.field? k with | some (.string s) => some s | _ => none

def sessionOf (j : Json) : Option (Option Protocol.Session) :=
  match j with
  | .null => some none
  | _ => do
    let id ← strOf j "id"
    let capabilities ← match j.field? "capabilities" with | some (.object fs) => some fs | _ => none
    let timeouts ← match j.field? "timeouts" with
      | some t => (Protocol.Timeouts.merge {} t).toOption
      | none => none
    let http ← match j.field? "http" with | some (.bool b) => some b | _ => none
    return some { id, capabilities, timeouts, http }

/-- The carried state, or `none` when the JSON is not of the form `toJson` makes. -/
def decode (j : Json) : Option Carry := do
  let secret ← strOf j "secret"
  if !secretForm secret then none
  let failures ← natOf j "failures"
  let session ← sessionOf ((j.field? "session").getD .null)
  let w ← j.field? "window"
  let others := match w.field? "others" with
    | some (.array xs) => xs.filterMap fun x => match x with | .string h => some h | _ => none
    | _ => []
  let closed := match w.field? "closed" with | some (.bool b) => b | _ => false
  let window : Window.State :=
    { handle := ← strOf w "handle", x := ← intOf w "x", y := ← intOf w "y",
      width := ← natOf w "width", height := ← natOf w "height", others, closed,
      next := (natOf w "next").getD 2 }
  let d ← j.field? "doc"
  let doc : Page.Doc := { url := ← strOf d "url", count := ← natOf d "count" }
  return { secret, failures, session, window, doc }

/-- The endpoint state of the new engine session, after its start checks passed with launch `l`
on `port`: the carried secret, refusal count, session and window, and the committed document
`url` as a new document. -/
def resume (c : Carry) (l : Gate.Launch) (port : Nat) (url : String) :
    Gate.Config × Protocol.Server × Window.State × Page.Doc :=
  (Gate.configOf l c.secret port, { gate := { failures := c.failures }, session := c.session },
    c.window, c.doc.navigate url)

/-- Says: the gate's count of refused requests is the carried one, so a navigation does not
unlock an endpoint that `Gate.maxFailures` refusals locked. -/
theorem resume_failures (c : Carry) (l : Gate.Launch) (port : Nat) (url : String) :
    (resume c l port url).2.1.gate.failures = c.failures := rfl

/-- Says: the secret of the new configuration is the carried one. -/
theorem resume_secret (c : Carry) (l : Gate.Launch) (port : Nat) (url : String) :
    (resume c l port url).1.secret = c.secret := rfl

/-- Says: the new document has the committed URL and a count one more than the old one, so its
element references have a new prefix (`Page.Doc.navigate_count`). -/
theorem resume_doc (c : Carry) (l : Gate.Launch) (port : Nat) (url : String) :
    (resume c l port url).2.2.2.url = url ∧ (resume c l port url).2.2.2.count = c.doc.count + 1 := ⟨rfl, rfl⟩

private def sample : Carry :=
  { secret := "0123456789abcdef0123456789abcdef", failures := 3,
    session := some { id := "s-1", timeouts := { script := none, pageLoad := some 7, implicit := some 9 } },
    window := { x := -4, width := 390, height := 844 }, doc := { url := "https://example.org/", count := 2 } }

#guard (decode (toJson sample)).map (fun c => (c.secret, c.failures, c.window, c.doc)) ==
  some (sample.secret, 3, sample.window, sample.doc)
#guard ((decode (toJson sample)).bind (·.session)).map (fun s => (s.id, s.timeouts, s.http)) ==
  some ("s-1", { script := none, pageLoad := some 7, implicit := some 9 }, true)
#guard (decode (toJson { sample with session := none })).map (·.session.isNone) == some true
-- a secret of another form is refused
#guard (decode (toJson { sample with secret := "short" })).isNone
#guard (decode (toJson { sample with secret := "0123456789ABCDEF0123456789ABCDEF" })).isNone
#guard (decode (.object [])).isNone
#guard (resume sample {} 4444 "https://example.org/next").2.2.2.refPrefix == "w1d3"

end L4Factoidal.WebDriver.Carry
