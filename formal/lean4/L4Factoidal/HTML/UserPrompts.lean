/-
L4Factoidal.HTML.UserPrompts: the simple dialogs of HTML (§8.8.1: `alert()`, `confirm()`,
`prompt()`) as the page's scripts see them (`web_api` op 212).

Without a WebDriver session (`managed` false) a dialog is answered at once as a user agent
that shows no dialogs does (HTML §8.8.1 "optionally, ... return"): `alert` returns, `confirm`
is false, `prompt` is null. With one, the dialog is modal and WebDriver's user prompt commands
(§16) answer it: the page's run is undone when a dialog opens with no answer (`wanted`), and
made again with the answers given since (`answers`, in the order the dialogs open), so a script
sees the answer at the call, as with a modal dialog. The undo and the new run are the host's
(`WebScripts`, `JS.UndoLog`).

Proved: `ask_unmanaged` (without WebDriver every dialog has its default answer and nothing is
wanted), `ask_answered` (a dialog that has an answer takes it, in order), `ask_wants` (a
managed dialog with no answer is wanted, and keeps the first one wanted).
-/
namespace L4Factoidal.HTML.UserPrompts

/-- A dialog that a script opened: its kind (`alert`, `confirm`, `prompt`), its message and
the default value of a `prompt`. -/
structure Dialog where
  kind : String
  message : String
  default : String := ""
  deriving DecidableEq, Repr, Inhabited

/-- The dialogs of a page session. -/
structure State where
  /-- A WebDriver session answers the dialogs. -/
  managed : Bool := false
  /-- The answers of this run, in the order its dialogs open (`answerOf`). -/
  answers : Array String := #[]
  used : Nat := 0
  /-- The first dialog of this run that had no answer. -/
  wanted : Option Dialog := none
  deriving Inhabited

/-- An answer as the glue reads it: `u` undefined (an `alert`), `t` or `f` (a `confirm`),
`n` null (a dismissed `prompt`), `v` and the text (an accepted `prompt`). -/
def answerOf (kind : String) (accept : Bool) (text : String) : String :=
  match kind with
  | "alert" => "u"
  | "confirm" => if accept then "t" else "f"
  | _ => if accept then "v" ++ text else "n"

/-- The answer of a user agent that shows no dialog. -/
def defaultAnswer (kind : String) : String := answerOf kind false ""

/-- A script opens dialog `d`: its answer, and the state after it. -/
def ask (s : State) (d : Dialog) : State × String :=
  if !s.managed then (s, defaultAnswer d.kind)
  else match s.answers[s.used]? with
    | some a => ({ s with used := s.used + 1 }, a)
    | none => ({ s with wanted := s.wanted.orElse fun _ => some d }, defaultAnswer d.kind)

/-- A run with these answers: the counter and the wanted dialog start again. -/
def State.forRun (s : State) (answers : Array String) : State :=
  { s with managed := true, answers, used := 0, wanted := none }

theorem ask_unmanaged (s : State) (d : Dialog) (h : s.managed = false) :
    ask s d = (s, defaultAnswer d.kind) := by
  simp [ask, h]

theorem ask_answered (s : State) (d : Dialog) (a : String) (h : s.managed = true)
    (ha : s.answers[s.used]? = some a) : ask s d = ({ s with used := s.used + 1 }, a) := by
  simp [ask, h, ha]

theorem ask_wants (s : State) (d : Dialog) (h : s.managed = true) (ha : s.answers[s.used]? = none) :
    (ask s d).1.wanted = s.wanted.orElse (fun _ => some d) := by
  simp [ask, h, ha]

#guard (ask {} { kind := "confirm", message := "m" }).2 == "f"
#guard (ask (({} : State).forRun #["t"]) { kind := "confirm", message := "m" }).2 == "t"
#guard ((ask (({} : State).forRun #[]) { kind := "prompt", message := "m" }).1.wanted.map (·.message)) == some "m"
#guard answerOf "prompt" true "cheese" == "vcheese"

end L4Factoidal.HTML.UserPrompts
