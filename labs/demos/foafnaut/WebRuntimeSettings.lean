import L4Factoidal.JSON.Parser
import L4Factoidal.JSON.Serialize

/-! Shared browser runtime choices. The profile and the script planner use one
normalisation and authority rule; hosts carry its values and effects. This module
does not construct an autoplay risk token or start a script engine. -/
namespace WebRuntimeSettings
open L4Factoidal

def engines : List (String × String) :=
  [("bubblepop","BubblePopJS"),("quickjs","QuickJS-NG"),("none","None")]

def defaultEngine (_host : String) : String := "bubblepop"

def setting? (value : String) : Option String :=
  let key := value.trimAscii.toString.toLower
  let key := if key == "quickjs-ng" then "quickjs" else if key == "bubblepopjs" then "bubblepop" else key
  (engines.find? (·.1 == key)).map (·.1)

/-- Missing or unrecognised saved choices keep the established default. Explicit
mutations validate with `setting?` before writing. -/
def storedScriptSetting (value : String) : String :=
  (setting? value).getD (defaultEngine "native")

/-- Only a real JSON boolean true is a saved permission. -/
def permitAudioIn (document : JSON.Json) (field : String) : Bool :=
  document.field? field == some (.bool true)

/-- Kind: default policy.
Says: an absent saved sound choice does not grant permission.
Does not say: that a host passes the restored value to its next session. -/
theorem permitAudioIn_missing (document : JSON.Json) (field : String)
    (missing : document.field? field = none) : permitAudioIn document field = false := by
  rw [permitAudioIn, missing]
  rfl

/-- Kind: input validation.
Says: string-valued sound settings never grant permission, even the string true.
Does not say: that the profile's JSON bytes were fetched or persisted correctly. -/
theorem permitAudioIn_string (document : JSON.Json) (field value : String)
    (stored : document.field? field = some (.string value)) :
    permitAudioIn document field = false := by
  rw [permitAudioIn, stored]
  rfl

/-- The empty trusted command is the historical toggle; unknown words refuse. -/
def audioArgument? (argument : String) : Option String :=
  let key := argument.trimAscii.toString.toLower
  if key == "" || key == "toggle" then some "toggle"
  else if key == "on" || key == "off" then some key
  else none

def chooseAudio (current : Bool) (argument : String) : Option Bool := do
  let choice ← audioArgument? argument
  return if choice == "on" then true else if choice == "off" then false else !current

/-- Kind: input validation.
Says: an invalid sound command produces no new permission value.
Does not say: that an admitted change has been persisted by a native host. -/
theorem chooseAudio_invalid (current : Bool) (argument : String)
    (invalid : audioArgument? argument = none) : chooseAudio current argument = none := by
  simp [chooseAudio, invalid]

/-- Native commands are authorised by typed input or the committed Settings
identity. A base URL or page-provided markup is not that identity. -/
def command (typed onSettings : Bool) (name argument : String) : Option JSON.Json := do
  if !(typed || onSettings) then none else
    let (action, value) ←
      if name == "scripts" then do
        let choice ← setting? argument
        some ("scripts", choice)
      else if name == "permit-audio" then do
        let choice ← audioArgument? argument
        some ("permitAudio", choice)
      else none
    some (.object [("action",.string action),("argument",.string value),
      ("refreshSettings",.bool onSettings)])

/-- Kind: authority invariant.
Says: a command with neither typed authority nor committed Settings authority
cannot produce a runtime preference effect.
Does not say: that the host supplied those two authority facts correctly. -/
theorem command_untrusted (name argument : String) :
    command false false name argument = none := by
  simp [command]

/-- The warning is browser UI, not a string assembled by the native host. The
existing start request remains the only acceptance point for this audio risk. -/
def audioDiagnostics (enabled : Bool) (restored : Bool := false) : JSON.Json :=
  .array (if !enabled then [] else [.object [
    ("source",.string "System"),("severity",.string "warning"),
    ("feature",.string "audio autoplay"),("where",.string "Settings"),
    ("action",.string "sound before interaction permitted"),
    ("message",.string ((if restored then "Restored Settings permit" else "Settings now permit") ++
      " pages to start sound before you click or type in them. The Web Audio autoplay rule is off for new page sessions."))]])

def audioChoicesHTML (enabled : Bool) : String :=
  let state := if enabled then "on" else "off"
  let action := if enabled then "off" else "on"
  "<h2>Sound before interaction</h2><p>Sound permission: " ++ state ++ "</p>" ++
  "<p><a href=\"foafnaut://permit-audio/" ++ action ++ "\">" ++
  (if enabled then "Require a click or key before sound" else "Let pages start sound before I use them") ++
  "</a></p><p>Off by default: real-time sound waits until you click or type in the page. " ++
  "When permitted, any new page may start sound as it loads. Pages started after the change use it; " ++
  "existing page sessions keep their previous choice.</p>"

#print axioms permitAudioIn_missing
#print axioms permitAudioIn_string
#print axioms chooseAudio_invalid
#print axioms command_untrusted

#guard setting? " QuickJS-NG " == some "quickjs"
#guard setting? "BubblePopJS" == some "bubblepop"
#guard setting? "unknown" == none
#guard storedScriptSetting "" == "bubblepop"
#guard storedScriptSetting "unknown" == "bubblepop"
#guard chooseAudio false "on" == some true && chooseAudio true "off" == some false
#guard chooseAudio false "toggle" == some true && chooseAudio true "" == some false
#guard chooseAudio false "true" == none
#guard (command false true "scripts" "QUICKJS-NG").isSome
#guard (command true false "permit-audio" "on").isSome
#guard command false false "permit-audio" "on" == none
#guard audioDiagnostics false == .array []


/-! ### One-of-N choices of Settings

Owner, 2026-12-07, verbatim: "Also also the Settings: TLS root alternatives should be radio
buttons and formatted consistently with other setting chocies." Every Settings choice with one
value of several uses `radioHTML`: a heading with the state as `name: value` (owner,
2026-12-03: a state label has a colon), then one row for each value with a round mark, filled
for the value in use. Each row is a link to the browser command that chooses it; the browser
decides (`WebRoute.settingsOnly`). The chosen row keeps `class="chosen"` (the older button
rows had it; hosts and tests read it). -/

/-- One value of a one-of-N setting: its id, its label (plain text) and the address that
chooses it. -/
structure Choice where
  id : String
  label : String
  href : String
  deriving Repr, BEq

/-- Text for HTML content and attribute values. -/
def htmlEscape (s : String) : String :=
  s.foldl (fun acc c => acc ++ match c with
    | '&' => "&amp;" | '<' => "&lt;" | '>' => "&gt;" | '"' => "&quot;" | c => c.toString) ""

/-- The style rules of the radio rows; each Settings page puts them in its style sheet. -/
def radioCSS : String :=
  ".check{padding-top:6px;line-height:36px}.check a{text-decoration:none}" ++
  ".size{padding-top:8px;font-weight:bold}" ++
  ".radio{display:inline-block;width:22px;height:22px;border:3px solid #184078;border-radius:50%;" ++
  "background:white;vertical-align:middle;margin-right:8px}" ++
  ".radioon{background:#184078}"

/-- The rows of a one-of-N setting `title`, with `current` the id in use. A `current` that is
not a row's id fills no row; the heading then shows `other` (default: `current`). -/
def radioHTML (title current : String) (rows : List Choice) (other : Option String := none) : String :=
  let currentLabel := ((rows.find? (·.id == current)).map (·.label)).getD (other.getD current)
  let row := fun (c : Choice) =>
    let on := c.id == current
    let cls := if on then " class=\"chosen\"" else ""
    let mark := if on then "<span class=\"radio radioon\"></span>" else "<span class=\"radio\"></span>"
    s!"<p class=\"check\"><a{cls} href=\"{htmlEscape c.href}\" role=\"radio\" aria-checked=\"{on}\">{mark}{htmlEscape c.label}</a></p>"
  s!"<h2 class=\"size\">{htmlEscape title}: {htmlEscape currentLabel}</h2>" ++
  s!"<div role=\"radiogroup\" aria-label=\"{htmlEscape title}\">" ++ String.join (rows.map row) ++ "</div>"

#guard radioHTML "TLS trust anchors" "webpki"
    [⟨"platform", "System", "foafnaut://tls-roots/platform"⟩, ⟨"webpki", "Mozilla", "foafnaut://tls-roots/webpki"⟩] ==
  "<h2 class=\"size\">TLS trust anchors: Mozilla</h2><div role=\"radiogroup\" aria-label=\"TLS trust anchors\">" ++
  "<p class=\"check\"><a href=\"foafnaut://tls-roots/platform\" role=\"radio\" aria-checked=\"false\"><span class=\"radio\"></span>System</a></p>" ++
  "<p class=\"check\"><a class=\"chosen\" href=\"foafnaut://tls-roots/webpki\" role=\"radio\" aria-checked=\"true\"><span class=\"radio radioon\"></span>Mozilla</a></p></div>"
#guard (radioHTML "A" "x" [⟨"y", "<b>", "foafnaut://a/y"⟩]).contains "&lt;b&gt;"

-- Exactly one row is filled when `current` is the id of one row; none when it is no row's id.
#guard ((radioHTML "T" "b" [⟨"a", "A", "u"⟩, ⟨"b", "B", "v"⟩]).splitOn "radioon").length == 2
#guard ((radioHTML "T" "c" [⟨"a", "A", "u"⟩, ⟨"b", "B", "v"⟩]).splitOn "radioon").length == 1

end WebRuntimeSettings
