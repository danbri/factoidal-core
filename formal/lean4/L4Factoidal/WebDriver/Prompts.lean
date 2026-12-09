/-
L4Factoidal.WebDriver.Prompts: user prompts in WebDriver (W3C WebDriver §16, "User prompts",
and the `unhandledPromptBehavior` capability of §7).

A dialog that a page's script opens (`alert`, `confirm`, `prompt`: `HTML.UserPrompts`) is open
until a WebDriver command answers it. The run of the page that opened it is undone by the host
and made again with the answer (`HTML.UserPrompts.State.forRun`), so the script sees the
answer at its call. This module decides, for an open prompt and a command:

- Accept Alert, Dismiss Alert, Get Alert Text, Send Alert Text (§16.1 to §16.4);
- for any other command that "tries to handle any user prompts" (`handles`), the session's
  user prompt handler (`behaviour`): accept or dismiss, then run the command or answer
  `unexpected alert open` with the prompt's text (`decide`).

Proved: `decide_free` (a command that does not handle prompts runs with the prompt open),
`decide_ignore` (with the handler `ignore` every other command is refused), `behaviour_default`
(with no capability the handler is `dismiss and notify`).
-/
import L4Factoidal.WebDriver.Protocol
import L4Factoidal.HTML.UserPrompts

namespace L4Factoidal.WebDriver.Prompts
open L4Factoidal.JSON
open L4Factoidal.WebDriver.Protocol (Command)

/-- An open prompt: the dialog, the text that Send Alert Text gave, and the answers of the run
that opened it, given to the dialogs before this one. -/
structure Open where
  dialog : L4Factoidal.HTML.UserPrompts.Dialog
  text : Option String := none
  answers : Array String := #[]
  /-- The dialog opened while the page loaded: answering it loads the page again, with the
  answers (the load can not be undone in part). -/
  atLoad : Bool := false
  deriving Repr, Inhabited

/-- The commands that do not handle user prompts: the session's, the timeouts, the window
handles and Switch To Window, and the four prompt commands (§16). -/
def handles : Command → Bool
  | .status | .newSession | .deleteSession | .getTimeouts | .setTimeouts
  | .getWindowHandle | .getWindowHandles | .switchToWindow
  | .dismissAlert | .acceptAlert | .getAlertText | .sendAlertText => false
  | _ => true

/-- The session's handler for a dialog of kind `kind` (§7 "unhandledPromptBehavior"): a string
for every kind, or an object by kind (`alert`, `confirm`, `prompt`) with `default` for the rest.
None given is `dismiss and notify`. -/
def behaviour (caps : List (String × Json)) (kind : String) : String :=
  match caps.find? (·.1 == "unhandledPromptBehavior") with
  | some (_, .string b) => b
  | some (_, .object fs) =>
    match fs.find? (·.1 == kind) with
    | some (_, .string b) => b
    | _ => match fs.find? (·.1 == "default") with
      | some (_, .string b) => b
      | _ => "dismiss and notify"
  | _ => "dismiss and notify"

/-- What a command does while a prompt is open. -/
inductive Decision where
  /-- the command runs; the prompt stays open -/
  | run
  /-- the prompt is answered (`accept` or dismissed); with `notify` the command answers
  `unexpected alert open`, else it runs -/
  | answer (accept : Bool) (notify : Bool)
  /-- the command answers `unexpected alert open`; the prompt stays open (`ignore`) -/
  | refuse
  deriving DecidableEq, Repr

def decide (caps : List (String × Json)) (c : Command) (o : Open) : Decision :=
  if !handles c then .run else
  match behaviour caps o.dialog.kind with
  | "accept" => .answer true false
  | "accept and notify" => .answer true true
  | "dismiss" => .answer false false
  | "ignore" => .refuse
  | _ => .answer false true

/-- `unexpected alert open`, with the prompt's text as its data (§6.6, §16). -/
def unexpected (o : Open) : Error :=
  { code := .unexpectedAlertOpen, message := "a user prompt is open: " ++ o.dialog.message,
    data := some (.object [("text", .string o.dialog.message)]) }

def noAlert : Error := { code := .noSuchAlert, message := "no user prompt is open" }

/-- The answer that Accept Alert (`accept`) or Dismiss Alert gives to the dialog
(`HTML.UserPrompts.answerOf`): a `prompt` that is accepted returns the text of Send Alert Text,
else its default. -/
def answerOf (o : Open) (accept : Bool) : String :=
  L4Factoidal.HTML.UserPrompts.answerOf o.dialog.kind accept (o.text.getD o.dialog.default)

/-- Send Alert Text (§16.4): the body's `text` is a string; only a `prompt` takes text (an
`alert` or a `confirm` is `element not interactable`). -/
def sendText (o : Open) (body : Json) : Except Error Open :=
  match body.field? "text" with
  | some (.string t) =>
    if o.dialog.kind == "prompt" then .ok { o with text := some t }
    else .error { code := .elementNotInteractable, message := "a " ++ o.dialog.kind ++ " takes no text" }
  | _ => .error { code := .invalidArgument, message := "text is not a string" }

/-! ## Theorems -/

theorem decide_free (caps : List (String × Json)) (c : Command) (o : Open) (h : handles c = false) :
    decide caps c o = .run := by
  simp [decide, h]

theorem decide_ignore (caps : List (String × Json)) (c : Command) (o : Open) (h : handles c = true)
    (hb : behaviour caps o.dialog.kind = "ignore") : decide caps c o = .refuse := by
  simp [decide, h, hb]

theorem behaviour_default (kind : String) : behaviour [] kind = "dismiss and notify" := rfl

/-! ## Tests -/

private def conf : Open := { dialog := { kind := "confirm", message := "cheese" } }

#guard decide [] .getTitle conf == .answer false true
#guard decide [("unhandledPromptBehavior", .string "accept")] .getTitle conf == .answer true false
#guard decide [("unhandledPromptBehavior", .object [("confirm", .string "ignore")])] .getTitle conf == .refuse
#guard decide [("unhandledPromptBehavior", .object [("default", .string "accept and notify")])] .getTitle conf == .answer true true
#guard decide [] .getWindowHandle conf == .run
#guard answerOf conf true == "t"
#guard answerOf { dialog := { kind := "prompt", message := "m", default := "d" } } true == "vd"
#guard (sendText conf (.object [("text", .string "x")])).toOption.isNone
#guard ((unexpected conf).body.field? "value").bind (·.field? "data") == some (.object [("text", .string "cheese")])

end L4Factoidal.WebDriver.Prompts
