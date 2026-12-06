import L4Factoidal.JSON.Parser
import L4Factoidal.JSON.Serialize
import Std.Data.HashSet

/-! The console tab, `foafnaut://console` (owner, 2026-11-08: "the browser console as another
tab", with "page problems logged by System").

The hosts keep, for each page they show, the entries of its console: the lines that its
scripts wrote (`console.log` and the other console methods, which the QuickJS-NG prelude
sends as one kind of line), the errors of its scripts, and the entries of the source
"System": what liberal mode skipped (`WebAccept.Diagnostic.json`), refusals, and fetches
that failed. They give the entries to the op `consolePage`, and this module writes the page
as HTML, which this engine then lays out and draws like any other page.

Request: `tab` (1-based, the tab whose page the entries are of), `title`, `url`, `entries`
(objects with `source`, `severity`, `message`, and optional `feature`, `where`, `action`),
and `tabs` (`{title,url}` of each open tab), so the page can link to the console of the
others (`foafnaut://console/N`). At most `maxEntries` entries are shown, the last ones. -/
namespace WebConsole
open L4Factoidal

def maxEntries : Nat := 500

private def str (j : JSON.Json) (key : String) (fallback : String := "") : String :=
  match j.field? key with | some (.string s) => s | _ => fallback

def escape (s : String) : String :=
  String.join (s.toList.map fun c =>
    if c == '&' then "&amp;" else if c == '<' then "&lt;" else if c == '>' then "&gt;"
    else if c == '"' then "&quot;" else if c.toNat < 32 && c != '\n' then " " else c.toString)

/-- The class of a severity: "error", "warning", "info", "debug" or "log". -/
def severityClass (severity : String) : String :=
  if severity == "error" then "error" else if severity == "warning" || severity == "warn" then "warning"
  else if severity == "info" then "info" else if severity == "debug" then "debug" else "log"

/-- The levels in the order the page counts them, with the word it shows for one and for more. -/
def levels : List (String × String × String) :=
  [("error","error","errors"),("warning","warning","warnings"),("info","info","info"),("log","log","logs"),("debug","debug","debug")]

/-- A script line of another level than log starts with the level between two U+0001 marks
(the prelude's `console.warn`, `error`, `info`, `debug`): the level and the text. -/
def level (message : String) : Option (String × String) :=
  match message.toList with
  | '\u0001' :: rest =>
    let (name,after) := rest.span (· != '\u0001')
    match after with
    | '\u0001' :: text => some (String.ofList name,String.ofList text)
    | _ => none
  | _ => none

/-- The level class of an entry: the level of its script line, else its severity. -/
def entryClass (e : JSON.Json) : String :=
  severityClass (((level (str e "message")).map (·.1)).getD (str e "severity" "log"))

/-- One entry as a block of the page: a coloured bar and tag for its level, the source and
level as text ("page warn", "System warning"), the message in a fixed-width font (its line
breaks kept; a long line wraps), and the
feature, place and action of a System entry. -/
def entryHTML (e : JSON.Json) : String :=
  let source := str e "source" "page"
  let (named,message) := match level (str e "message") with
    | some (l,text) => (some l,text)
    | none => (none,str e "message")
  let severity := severityClass (named.getD (str e "severity" "log"))
  let shown := named.getD severity
  let detail := [("feature",str e "feature"),("where",str e "where"),("action",str e "action")].filter (!·.2.isEmpty)
  "<div class=\"entry " ++ severity ++ "\"><p><span class=\"tag t-" ++ severity ++ "\">" ++ escape source ++ " " ++ escape shown ++
    "</span></p><p class=\"msg\">" ++ (escape message).replace "\n" "<br>" ++ "</p>" ++
    (if detail.isEmpty then "" else
      "<p class=\"dim\">" ++ "; ".intercalate (detail.map fun (k,v) => k ++ ": " ++ escape v) ++ "</p>") ++ "</div>"

private def count (es : List JSON.Json) (p : JSON.Json → Bool) : Nat := (es.filter p).length

/-- The style of the console page. Light colours (pages are drawn light); no fixed widths, so
the page reads in a window as narrow as a phone; long messages and addresses break anywhere. -/
def style : String :=
  "<style>body{margin:0;font-family:sans-serif;font-size:14px;line-height:20px;color:#1f2328;background:#eef1f5}" ++
  "p{margin:0;padding-top:2px}a{color:#1a4fa0}" ++
  ".top{padding:14px 16px 12px;background:#14213d;color:#ffffff}" ++
  ".top h1{margin:0;font-size:22px;line-height:30px;color:#ffffff}.top p{color:#d6deee}.top a{color:#9cc4ff}" ++
  ".url{font-family:monospace;font-size:13px;overflow-wrap:anywhere}" ++
  ".counts{padding:12px 16px 4px}.chip{display:inline-block;margin:0 6px 6px 0;padding:2px 12px;border-radius:12px;font-weight:bold;font-size:13px;line-height:22px}" ++
  ".c-error{background:#fde2e1;color:#a4161a}.c-warning{background:#fff1c2;color:#7a5200}.c-info{background:#dceaff;color:#14467a}" ++
  ".c-log{background:#e3e6eb;color:#3a424d}.c-debug{background:#ece3fb;color:#4b2a86}.c-system{background:#14213d;color:#ffffff}.c-none{background:#ffffff;color:#8a929c}" ++
  ".list{padding:4px 16px 8px}" ++
  ".entry{margin:6px 0 0;padding:6px 10px 8px;background:#ffffff;border:1px solid #d5dae2;border-left:6px solid #9aa3ae}" ++
  ".entry.error{background:#fff6f6;border-left:6px solid #c62828}.entry.warning{background:#fffaeb;border-left:6px solid #d39e00}" ++
  ".entry.info{border-left:6px solid #2f6fd0}.entry.debug{border-left:6px solid #7b4fc9}" ++
  ".tag{display:inline-block;padding:0 8px;border-radius:4px;font-size:12px;line-height:18px;font-weight:bold}" ++
  ".t-error{background:#c62828;color:#ffffff}.t-warning{background:#d39e00;color:#1f1600}.t-info{background:#2f6fd0;color:#ffffff}" ++
  ".t-log{background:#5d6773;color:#ffffff}.t-debug{background:#7b4fc9;color:#ffffff}" ++
  ".msg{padding-top:4px;font-family:monospace;font-size:13px;line-height:19px;overflow-wrap:anywhere}" ++
  ".dim{color:#5a6270;font-size:13px}.empty{margin:6px 0 0;padding:12px;background:#ffffff;border:1px dashed #b8c0cc;color:#5a6270}" ++
  ".foot{padding:8px 16px 16px}.tabs{padding:0 16px 4px}</style>"

/-- The console page: `(source, title)`. -/
def page (request : JSON.Json) : String × String := Id.run do
  let entries := match request.field? "entries" with | some (.array es) => es | _ => []
  let shown := entries.drop (entries.length - maxEntries)
  let tab := match request.field? "tab" with | some (.number n) => n | _ => "1"
  let tabs := match request.field? "tabs" with | some (.array ts) => ts | _ => []
  let system := count entries (str · "source" == "System")
  let errors := count entries fun e => entryClass e == "error"
  -- The title says the counts, so a tab strip (and a check) reads them.
  let title := s!"Console ({system} System, {entries.length-system} page)"
  let pageTitle := str request "title"
  let head := "<!doctype html><html lang=\"en\"><head><meta charset=\"utf-8\"><meta name=\"viewport\" content=\"width=device-width\"><title>" ++
    title ++ "</title>" ++ style ++ "</head><body><main>"
  -- One chip for each level that has entries, then System; "no entries" when there are none.
  let chips := levels.filterMap fun (cls,one,more) =>
    let n := count entries fun e => entryClass e == cls
    if n == 0 then none else some s!"<span class=\"chip c-{cls}\">{n} {if n == 1 then one else more}</span>"
  let chips := chips ++ (if system == 0 then [] else [s!"<span class=\"chip c-system\">{system} System</span>"])
  let counts := "<p class=\"counts\">" ++
    (if chips.isEmpty then "<span class=\"chip c-none\">no entries</span>" else " ".intercalate chips) ++ "</p>"
  let summary := s!"<p class=\"dim\">{entries.length} entries: {system} from System, {entries.length-system} from the page; {errors} errors." ++
    (if shown.length < entries.length then s!" The last {shown.length} are shown." else "") ++ "</p>"
  let others := tabs.zipIdx.filterMap fun (t,i) =>
    if toString (i+1) == tab then none
    else some ("<a href=\"foafnaut://console/" ++ toString (i+1) ++ "\">" ++ toString (i+1) ++ ": " ++
      escape (let t' := str t "title"; if t'.isEmpty then str t "url" else t') ++ "</a>")
  let nativeView := request.field? "nativeView" == some (.bool true)
  let tabLabel := if nativeView then "" else "Tab " ++ escape tab ++ ": "
  let body := "<div class=\"top\"><h1>Console</h1><p>" ++ tabLabel ++
    escape (if pageTitle.isEmpty then "(no title)" else pageTitle) ++
    "</p><p class=\"url\">" ++ escape (str request "url") ++ "</p></div>" ++ counts ++
    "<div class=\"list\">" ++ summary ++
    (if shown.isEmpty then "<p class=\"empty\">Nothing was logged for this page.</p>" else String.join (shown.map entryHTML)) ++ "</div>" ++
    (if others.isEmpty then "" else "<p class=\"tabs\">The console of another tab: " ++ " · ".intercalate others ++ "</p>") ++
    "<p class=\"dim foot\">System entries say what this browser skipped or refused on the page, and fetches that failed. " ++
    "Page entries are what the page's scripts wrote." ++
    (if nativeView then "" else " Reload this tab to see new entries.") ++ "</p></main></body></html>"
  return (head ++ body, title)

/-- State for the console of one displayed document. The native host retains this state
as JSON, and only this reducer decides visibility and which entries to keep. -/
structure State where
  openView : Bool := false
  entries : List JSON.Json := []
  deriving Inhabited

def State.toggle (s : State) : State := {s with openView := !s.openView}

def lastEntries (entries : List α) : List α := entries.drop (entries.length - maxEntries)

theorem lastEntries_bounded (entries : List α) : (lastEntries entries).length ≤ maxEntries := by
  simp only [lastEntries, List.length_drop]
  omega

private def array (j : JSON.Json) (key : String) : List JSON.Json :=
  match j.field? key with | some (.array es) => es | _ => []

private def boundedText (s : String) : String := (s.take 2048).toString

private def pageEntry (severity : String) (item : JSON.Json) : Option JSON.Json :=
  match item with
  | .string message => some (.object [("source",.string "page"),("severity",.string severity),
      ("message",.string (boundedText message))])
  | _ => none

private def systemEntry (item : JSON.Json) : JSON.Json :=
  let optional := ["feature", "where", "action"].filterMap fun key =>
    match item.field? key with
    | some (.string value) => some (key, JSON.Json.string (boundedText value))
    | _ => none
  .object ([("source", .string "System"),
    ("severity", .string (boundedText (str item "severity" "warning"))),
    ("message", .string (boundedText (str item "message")))] ++ optional)

private abbrev DiagnosticKey := Option String × Option String × String
private abbrev DiagnosticBatch := Std.HashSet DiagnosticKey × List JSON.Json

private def diagnosticKey (entry : JSON.Json) : DiagnosticKey :=
  let field := fun key => match entry.field? key with
    | some (.string value) => some value
    | _ => none
  (field "feature", field "where", str entry "message")

private def addDiagnostic (batch : DiagnosticBatch) (diagnostic : JSON.Json) : DiagnosticBatch :=
  let (keys, entries) := batch
  let entry := systemEntry diagnostic
  let key := diagnosticKey entry
  if keys.contains key then batch else (keys.insert key, entry :: entries)

/-- Resource invariant.
Says: one incoming diagnostic adds at most one entry to the reversed batch.
Does not say: the hash lookup has a constant wall-clock or allocation cost. -/
private theorem addDiagnostic_length_le (batch : DiagnosticBatch) (diagnostic : JSON.Json) :
    (addDiagnostic batch diagnostic).2.length ≤ batch.2.length + 1 := by
  rcases batch with ⟨keys, entries⟩
  dsimp only [addDiagnostic]
  split <;> simp

/-- Resource invariant.
Says: the diagnostic fold adds no more entries than the input list contains.
Does not say: the host limits the encoded input before parsing or enforces a time budget. -/
private theorem diagnosticFold_length_le (diagnostics : List JSON.Json) (batch : DiagnosticBatch) :
    (diagnostics.foldl addDiagnostic batch).2.length ≤ batch.2.length + diagnostics.length := by
  induction diagnostics generalizing batch with
  | nil => simp
  | cons diagnostic diagnostics ih =>
    have one := addDiagnostic_length_le batch diagnostic
    have rest := ih (addDiagnostic batch diagnostic)
    simp only [List.foldl_cons, List.length_cons]
    omega

/-- Port of `native_console.ts`'s System diagnostic key. Prior entries and incoming diagnostics
are bounded by `lastEntries` at the native reducer. Only System entries seed the set; page
logs remain independent. With no incoming diagnostics this does not inspect previous entries.
Deduplication covers the retained window and this batch, not evicted document history. -/
def freshDiagnostics (previous diagnostics : List JSON.Json) : List JSON.Json :=
  match diagnostics with
  | [] => []
  | _ =>
    let prior := previous.foldl (fun (keys : Std.HashSet DiagnosticKey) entry =>
      if str entry "source" == "System" then keys.insert (diagnosticKey entry) else keys) {}
    let (_, fresh) := diagnostics.foldl addDiagnostic (prior, [])
    fresh.reverse

/-- Resource invariant.
Says: no incoming diagnostics returns no entries, independently of the prior Console state.
Does not say: the surrounding host performs no other work for an empty script turn. -/
theorem freshDiagnostics_no_incoming (previous : List JSON.Json) :
    freshDiagnostics previous [] = [] := rfl

/-- Resource invariant.
Says: deduplicating diagnostics never increases their number.
Does not say: all historical diagnostics remain remembered after native retention evicts them. -/
theorem freshDiagnostics_length_le (previous diagnostics : List JSON.Json) :
    (freshDiagnostics previous diagnostics).length ≤ diagnostics.length := by
  cases diagnostics with
  | nil => simp [freshDiagnostics]
  | cons diagnostic diagnostics =>
    unfold freshDiagnostics
    simp only [List.length_reverse]
    apply Nat.le_trans (diagnosticFold_length_le _ _)
    simp

/-- Convert the filesystem result into a System diagnostic. Only this reducer chooses
the message and severity. The host supplies the destination name and the raw error. -/
def downloadEntry (name url : String) (failure : Option String) : JSON.Json :=
  let (severity, message) := match failure with
    | none => ("info", s!"Saved {name}")
    | some reason => ("error", s!"Could not save {name}: {reason}")
  .object [("source", .string "System"), ("severity", .string severity),
    ("message", .string (boundedText message)), ("feature", .string "download"),
    ("where", .string (boundedText url))]

theorem downloadEntry_severity (name url : String) (failure : Option String) :
    (downloadEntry name url failure).field? "severity" =
      some (.string (if failure.isSome then "error" else "info")) := by
  cases failure <;> rfl

private def entriesOf (previous : List JSON.Json) (request : JSON.Json) : List JSON.Json :=
  let logs := (lastEntries (array request "logs")).filterMap (pageEntry "log")
  let errors := (lastEntries (array request "errors")).filterMap (pageEntry "error")
  let diagnostics := freshDiagnostics previous (lastEntries (array request "diagnostics"))
  logs ++ errors ++ diagnostics

def State.record (s : State) (entries : List JSON.Json) : State :=
  {s with entries := lastEntries (s.entries ++ entries)}

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
theorem State.record_bounded (s : State) (entries : List JSON.Json) :
    (s.record entries).entries.length ≤ maxEntries :=
  lastEntries_bounded (s.entries ++ entries)

theorem State.toggle_twice (s : State) : s.toggle.toggle = s := by
  cases s
  simp [State.toggle]

theorem State.record_visibility (s : State) (entries : List JSON.Json) :
    (s.record entries).openView = s.openView := by
  unfold State.record
  rfl

private def stateOf (request : JSON.Json) : State :=
  let j := (request.field? "state").getD .null
  {openView := j.field? "open" == some (.bool true), entries := lastEntries (array j "entries")}

private def pageFields (request : JSON.Json) : List (String × JSON.Json) :=
  let (source,title) := page request
  [("source",.string source),("title",.string title)]

/-- The original `consolePage` request renders directly. The native actions read and
return token state and emit a source only when the console is visible. -/
def answer (request : JSON.Json) : String :=
  let s := stateOf request
  let action := str request "action"
  let next := match action with
    | "record" => some (s.record (entriesOf s.entries request))
    | "download" =>
      let failure := request.field? "failure"
      match failure with
      | some .null => some (s.record [downloadEntry (str request "name") (str request "downloadURL") none])
      | some (.string reason) =>
        some (s.record [downloadEntry (str request "name") (str request "downloadURL") (some reason)])
      | _ => some s
    | "toggle" => some s.toggle
    | "open" => some {s with openView := true}
    | _ => none
  let fields := match next with
    | none => pageFields request
    | some s =>
      let state : JSON.Json := .object [("open",.bool s.openView),("entries",.array s.entries)]
      [("state",state)] ++ if s.openView then pageFields (.object [
        ("entries",.array s.entries), ("nativeView",.bool true),
        ("title",.string (str request "title")), ("url",.string (str request "url"))]) else []
  (JSON.Json.object fields).toString

#print axioms State.record_bounded
#print axioms State.toggle_twice
#print axioms State.record_visibility
#print axioms downloadEntry_severity
#print axioms freshDiagnostics_no_incoming
#print axioms freshDiagnostics_length_le

-- System diagnostics are kept once, in first-occurrence order. Page events do not seed the key set.
#guard let warning : JSON.Json := .object [("feature", .string "module"),
    ("where", .string "a.js"), ("message", .string "skipped")]
  let other : JSON.Json := .object [("feature", .string "module"),
    ("where", .string "b.js"), ("message", .string "skipped")]
  freshDiagnostics [systemEntry warning] [warning, other, other] == [systemEntry other]
#guard let a : JSON.Json := .object [("message", .string "first")]
  let b : JSON.Json := .object [("message", .string "second")]
  freshDiagnostics [] [a, b, a] == [systemEntry a, systemEntry b]
#guard let warning : JSON.Json := .object [("message", .string "repeat")]
  let pageLog : JSON.Json := .object [("source", .string "page"), ("message", .string "repeat")]
  freshDiagnostics [pageLog] [warning] == [systemEntry warning]
#guard (entriesOf [] (.object [("logs", .array [.string "repeat", .string "repeat"]),
  ("errors", .array [.string "repeat", .string "repeat"])])).length == 4

-- Undefined optional keys and empty strings stay distinct, as in the TypeScript tuple key.
#guard let absent : JSON.Json := .object [("message", .string "skipped")]
  let emptyFeature : JSON.Json := .object [("feature", .string ""), ("message", .string "skipped")]
  let emptyWhere : JSON.Json := .object [("where", .string ""), ("message", .string "skipped")]
  (freshDiagnostics [] [absent, emptyFeature, emptyWhere, absent]).length == 3 &&
    (systemEntry absent).field? "feature" == none &&
    (systemEntry absent).field? "severity" == some (.string "warning")
#guard let warning : JSON.Json := .object [("message", .string "skipped"), ("severity", .string "warning")]
  let changedSeverity : JSON.Json := .object [("message", .string "skipped"),
    ("severity", .string "error"), ("action", .string "ignored")]
  freshDiagnostics [] [warning, changedSeverity] == [systemEntry warning]

-- Different document states deduplicate independently; replay the public reducer's returned state.
#guard let diagnostic : JSON.Json := .object [("message", .string "same"), ("where", .string "a<b.js")]
  let first := answer (.object [("action", .string "record"), ("diagnostics", .array [diagnostic])])
  match JSON.parseJson first with
  | .error _ => false
  | .ok recorded =>
    let state := (recorded.field? "state").getD .null
    let repeated := answer (.object [("action", .string "record"), ("state", state),
      ("diagnostics", .array [diagnostic, diagnostic])])
    let separate := answer (.object [("action", .string "record"), ("diagnostics", .array [diagnostic])])
    first == repeated && separate == first

#guard let source := answer (.object [("action", .string "download"), ("name", .string "a<b.bin"),
    ("downloadURL", .string "https://example.org/file"), ("failure", .null),
    ("state", .object [("open", .bool true)])])
  (source.splitOn "Saved a&lt;b.bin").length == 2 && (source.splitOn "System info").length == 2
#guard let source := answer (.object [("action", .string "download"), ("name", .string "a.bin"),
    ("failure", .string "disk & directory"), ("state", .object [("open", .bool true)])])
  (source.splitOn "Could not save a.bin: disk &amp; directory").length == 2 &&
    (source.splitOn "System error").length == 2
#guard answer (.object [("action", .string "download")]) ==
  answer (.object [("action", .string "record")])

#guard (page (.object [])).1.startsWith "<!doctype html>"
#guard ((page (.object [("entries",.array [.object [("source",.string "System"),("severity",.string "warning"),
  ("message",.string "unsupported JavaScript module script"),("feature",.string "module script")]])])).1.splitOn
  "System warning").length == 2
#guard level "\u0001warn\u0001careful" == some ("warn","careful") && level "plain" == none
#guard ((page (.object [("entries",.array [.object [("source",.string "page"),("severity",.string "log"),
  ("message",.string "\u0001warn\u0001careful")]])])).1.splitOn "entry warning").length == 2
#guard escape "<a href=\"x\">&" == "&lt;a href=&quot;x&quot;&gt;&amp;"
-- Counts per level: one chip for each level with entries, coloured by its class.
#guard let src := (page (.object [("entries",.array [.object [("source",.string "page"),("message",.string "\u0001error\u0001bad")],
  .object [("source",.string "page"),("message",.string "\u0001error\u0001worse")],
  .object [("source",.string "page"),("message",.string "\u0001info\u0001note")],
  .object [("source",.string "System"),("severity",.string "warning"),("message",.string "skipped")]])])).1
  (src.splitOn "chip c-error\">2 errors").length == 2 && (src.splitOn "chip c-info\">1 info").length == 2 &&
  (src.splitOn "chip c-warning\">1 warning<").length == 2 && (src.splitOn "chip c-system\">1 System").length == 2 &&
  (src.splitOn "c-log").length == 2 && (src.splitOn "entry info").length == 2
#guard ((page (.object [])).1.splitOn "no entries").length == 2
#guard ((page (.object [("entries",.array [.object [("message",.string "a\nb<c")]])])).1.splitOn "a<br>b&lt;c").length == 2
#guard severityClass "info" == "info" && severityClass "debug" == "debug" && severityClass "trace" == "log"

#guard let source := answer (.object [("action",.string "record"),("state",.object [("open",.bool true)]),
    ("logs",.array [.string "\u0001warn\u0001<tag>"]),("errors",.array [.string "thrown"]),
    ("diagnostics",.array [.object [("message",.string "module skipped"),("severity",.string "warning")]])])
  (source.splitOn "&lt;tag&gt;").length == 2 && (source.splitOn "thrown").length == 3 &&
    (source.splitOn "module skipped").length == 3 && (source.splitOn "System warning").length == 2
#guard ((answer (.object [("action",.string "record"),("errors",.array [.string "stored"])])).splitOn
  "<!doctype html>").length == 1

end WebConsole
