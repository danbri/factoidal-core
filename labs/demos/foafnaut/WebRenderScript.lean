import WebRender
import WebRuntimeSettings
import L4Factoidal.JSON.Parser
import L4Factoidal.JSON.Serialize
import L4Factoidal.WasmVM.Hosts.Dom

/-! Scripting boundary: Lean owns the arena, script discovery and mutations.
The separate QuickJS heap receives element handles and emits typed commands.
This is a bounded MVP binding, not a full WebIDL or DOM event implementation.
DOM semantics come from DOM.Arena, WHATWG DOM §4.4 and §4.9. -/
namespace WebRenderScript
open L4Factoidal

/-- The text of the first HTML `title` element, with white space collapsed. -/
def documentTitle (dom : DOM.Dom) : String := Id.run do
  for id in dom.treeOrder 0 do
    let n := dom.get id
    if DOM.Dom.isHtmlElement n "title" then
      let text := n.kids.foldl (fun acc kid =>
        let child := dom.get kid
        if child.type == .text then acc ++ child.data else acc) ""
      let spaced := text.replace "\t" " " |>.replace "\n" " " |>.replace "\r" " "
      return " ".intercalate ((spaced.splitOn " ").filter (· != ""))
  return ""

private def field (value : JSON.Json) (name : String) : Except String JSON.Json :=
  match value.field? name with
  | some result => .ok result
  | none => .error s!"script command: missing {name}"

private def string (value : JSON.Json) : Except String String := do
  let .string value := value | throw "script command: expected string"
  -- the bound of `Hosts.Dom.maxString` (16 MiB; it was 64 KiB until 2026-11-23)
  if value.utf8ByteSize > 16777216 then throw "script command: string exceeds 16MiB"
  return value

private def nodeId (value : JSON.Json) : Except String Nat := do
  let .number raw := value | throw "script command: nodeId must be an integer"
  let some id := raw.toNat? | throw "script command: nodeId must be a natural integer"
  if id > 1048576 then throw "script command: nodeId exceeds bound"
  return id

/-- The JSON form of a command of `WasmVM.Hosts.Dom.Command`, the typed commands of page
scripts (QuickJS in WasmVM, `WebScripts`). The keys of each form are exactly these. -/
def commandJson : L4Factoidal.WasmVM.Hosts.Dom.Command → JSON.Json
  | .setTextContent n v => .object [("op",.string "setTextContent"),("nodeId",num n),("value",.string v)]
  | .setAttribute n k v => .object [("op",.string "setAttribute"),("nodeId",num n),("name",.string k),("value",.string v)]
  | .createElement k n => .object [("op",.string "createElement"),("name",.string k),("nodeId",num n)]
  | .appendChild p c => .object [("op",.string "appendChild"),("parent",num p),("nodeId",num c)]
  | .removeAttribute n k => .object [("op",.string "removeAttribute"),("nodeId",num n),("name",.string k)]
  | .createNode k d n => .object [("op",.string "createNode"),("kind",num k),("data",.string d),("nodeId",num n)]
  | .createElementNS ns q n => .object [("op",.string "createElementNS"),("namespace",.string ns),("name",.string q),("nodeId",num n)]
  | .insertBefore p c b => .object [("op",.string "insertBefore"),("parent",num p),("nodeId",num c),
      ("before",match b with | some k => num k | none => .null)]
  | .removeChild p c => .object [("op",.string "removeChild"),("parent",num p),("nodeId",num c)]
  | .replaceChild p n c => .object [("op",.string "replaceChild"),("parent",num p),("nodeId",num n),("child",num c)]
  | .cloneNode n d r => .object [("op",.string "cloneNode"),("source",num n),("deep",.bool d),("nodeId",num r)]
  | .normalize n => .object [("op",.string "normalize"),("nodeId",num n)]
  | .setAttributeNS n ns q v => .object [("op",.string "setAttributeNS"),("nodeId",num n),("namespace",.string ns),("name",.string q),("value",.string v)]
  | .removeAttributeNS n ns l => .object [("op",.string "removeAttributeNS"),("nodeId",num n),("namespace",.string ns),("name",.string l)]
  | .adoptNode n doc => .object [("op",.string "adoptNode"),("nodeId",num n),("document",num doc)]
  | .importNode n doc deep r => .object [("op",.string "importNode"),("source",num n),("document",num doc),("deep",.bool deep),("nodeId",num r)]
  | .setChecked n v => .object [("op",.string "setChecked"),("nodeId",num n),("value",.bool v)]
  | .setSelected n v => .object [("op",.string "setSelected"),("nodeId",num n),("value",.bool v)]
  | .resetForm n => .object [("op",.string "resetForm"),("nodeId",num n)]
  | .setValue n v => .object [("op",.string "setValue"),("nodeId",num n),("value",match v with | some s => .string s | none => .null)]
  | .setStates n v => .object [("op",.string "setStates"),("nodeId",num n),("states",num v)]
  | .setImageSize n v => .object [("op",.string "setImageSize"),("nodeId",num n),
      ("size",match v with | some (w,h) => .array [num w,num h] | none => .null)]
  | .registerProperty n e => .object [("op",.string "registerProperty"),("name",.string n),("entry",.string e)]
  | .replaceData n o k v => .object [("op",.string "replaceData"),("nodeId",num n),("offset",num o),("count",num k),("value",.string v)]
  | .splitText n o r => .object [("op",.string "splitText"),("source",num n),("offset",num o),("nodeId",num r)]
  | .frameDocument el src xml r => .object [("op",.string "frameDocument"),("frame",num el),("source",.string src),("xml",.bool xml),("nodeId",num r)]
  | .attachShadow h f r => .object [("op",.string "attachShadow"),("host",num h),("flags",num f),("nodeId",num r)]
  | .assignSlot sl ns => .object [("op",.string "assignSlot"),("nodeId",num sl),("nodes",.array (ns.toList.map num))]
where num (n : Nat) : JSON.Json := .number (toString n)

private def commandOf (command : JSON.Json) : Except String L4Factoidal.WasmVM.Hosts.Dom.Command := do
  let .object fields := command | throw "script command: expected object"
  let keys := fields.map Prod.fst
  if keys.eraseDups.length != keys.length then throw "script command: duplicate key"
  let operation ← field command "op" >>= string
  let exactly := fun (names : List String) =>
    if keys.length == names.length + 1 && names.all keys.contains then Except.ok () else .error "script command: unexpected field"
  let node := fun (name : String) => field command name >>= nodeId
  let str := fun (name : String) => field command name >>= string
  let attrName := fun (name : String) => do
    let v ← str name
    if v.utf8ByteSize > 256 then throw "script command: attribute name exceeds bound"
    return v
  match operation with
  | "setTextContent" => exactly ["nodeId","value"]; return .setTextContent (← node "nodeId") (← str "value")
  | "setAttribute" => exactly ["nodeId","name","value"]; return .setAttribute (← node "nodeId") (← attrName "name") (← str "value")
  | "removeAttribute" => exactly ["nodeId","name"]; return .removeAttribute (← node "nodeId") (← attrName "name")
  | "createElement" => exactly ["name","nodeId"]; return .createElement (← attrName "name") (← node "nodeId")
  | "createElementNS" => exactly ["namespace","name","nodeId"]; return .createElementNS (← str "namespace") (← attrName "name") (← node "nodeId")
  | "setAttributeNS" => exactly ["nodeId","namespace","name","value"]; return .setAttributeNS (← node "nodeId") (← str "namespace") (← attrName "name") (← str "value")
  | "removeAttributeNS" => exactly ["nodeId","namespace","name"]; return .removeAttributeNS (← node "nodeId") (← str "namespace") (← attrName "name")
  | "setChecked" =>
    exactly ["nodeId","value"]
    let v ← match ← field command "value" with
      | .bool b => pure b
      | _ => throw "script command: value must be a boolean"
    return .setChecked (← node "nodeId") v
  | "setSelected" =>
    exactly ["nodeId","value"]
    let v ← match ← field command "value" with
      | .bool b => pure b
      | _ => throw "script command: value must be a boolean"
    return .setSelected (← node "nodeId") v
  | "resetForm" => exactly ["nodeId"]; return .resetForm (← node "nodeId")
  | "setValue" =>
    exactly ["nodeId","value"]
    let v ← match ← field command "value" with
      | .string s => pure (some s)
      | .null => pure none
      | _ => throw "script command: value must be a string or null"
    return .setValue (← node "nodeId") v
  | "registerProperty" => exactly ["name","entry"]; return .registerProperty (← str "name") (← str "entry")
  | "setStates" =>
    exactly ["nodeId","states"]
    let states ← node "states"
    if states ≥ L4Factoidal.WasmVM.Hosts.Dom.elementStateLimit then
      throw "script command: states exceed bound"
    return .setStates (← node "nodeId") states
  | "setImageSize" =>
    exactly ["nodeId","size"]
    let size ← match ← field command "size" with
      | .array [w,h] => pure (some (← nodeId w, ← nodeId h))
      | .null => pure none
      | _ => throw "script command: size must be two numbers or null"
    return .setImageSize (← node "nodeId") size
  | "adoptNode" => exactly ["nodeId","document"]; return .adoptNode (← node "nodeId") (← node "document")
  | "importNode" =>
    exactly ["source","document","deep","nodeId"]
    let deep ← match ← field command "deep" with
      | .bool b => pure b
      | _ => throw "script command: deep must be a boolean"
    return .importNode (← node "source") (← node "document") deep (← node "nodeId")
  | "createNode" => exactly ["kind","data","nodeId"]; return .createNode (← node "kind") (← str "data") (← node "nodeId")
  | "appendChild" => exactly ["parent","nodeId"]; return .appendChild (← node "parent") (← node "nodeId")
  | "insertBefore" =>
    exactly ["parent","nodeId","before"]
    let before ← match ← field command "before" with
      | .null => pure none
      | other => some <$> nodeId other
    return .insertBefore (← node "parent") (← node "nodeId") before
  | "removeChild" => exactly ["parent","nodeId"]; return .removeChild (← node "parent") (← node "nodeId")
  | "replaceChild" => exactly ["parent","nodeId","child"]; return .replaceChild (← node "parent") (← node "nodeId") (← node "child")
  | "cloneNode" =>
    exactly ["source","deep","nodeId"]
    let deep ← match ← field command "deep" with
      | .bool b => pure b
      | _ => throw "script command: deep must be a boolean"
    return .cloneNode (← node "source") deep (← node "nodeId")
  | "normalize" => exactly ["nodeId"]; return .normalize (← node "nodeId")
  | "replaceData" =>
    exactly ["nodeId","offset","count","value"]
    return .replaceData (← node "nodeId") (← field command "offset" >>= nodeId) (← field command "count" >>= nodeId) (← str "value")
  | "frameDocument" =>
    exactly ["frame","source","xml","nodeId"]
    let .string src ← field command "source" | throw "script command: source must be a string"
    if src.utf8ByteSize > 1048576 then throw "script command: frame document exceeds 1MiB"
    let xml ← match ← field command "xml" with
      | .bool b => pure b
      | _ => throw "script command: xml must be a boolean"
    return .frameDocument (← node "frame") src xml (← node "nodeId")
  | "splitText" => exactly ["source","offset","nodeId"]; return .splitText (← node "source") (← field command "offset" >>= nodeId) (← node "nodeId")
  | "attachShadow" =>
    exactly ["host","flags","nodeId"]
    let flags ← node "flags"
    if flags ≥ 64 then throw "script command: shadow flags exceed bound"
    return .attachShadow (← node "host") flags (← node "nodeId")
  | "assignSlot" =>
    exactly ["nodeId","nodes"]
    let .array items ← field command "nodes" | throw "script command: nodes must be an array"
    if items.length > 65536 then throw "script command: nodes exceed bound"
    return .assignSlot (← node "nodeId") (← items.toArray.mapM nodeId)
  | _ => throw "script command: unsupported operation"

/-- One command: its JSON form read, then the arena operation the script ran
(`WasmVM.Hosts.Dom.Command.apply`). -/
private def applyCommand (dom : DOM.Dom) (command : JSON.Json) : Except String DOM.Dom := do
  (← commandOf command).apply dom

/-- A rejected batch returns no arena. Callers retain their old DOM. The MVP
replays the cumulative list over the original parsed document in each request.
Node IDs remain those of the arena; no host HTML source editing occurs. -/
def applyCommands (dom : DOM.Dom) (commands : JSON.Json) : Except String DOM.Dom := do
  let .array commands := commands | throw "script commands: expected array"
  -- The bound of the session that made the list (`Hosts.Dom.maxCommands`): a list within the
  -- session's budget is never refused here.
  if commands.length > L4Factoidal.WasmVM.Hosts.Dom.maxCommands then
    throw s!"script commands: maximum {L4Factoidal.WasmVM.Hosts.Dom.maxCommands} commands in history"
  let mut current := dom
  for command in commands do
    current ← applyCommand current command
    if current.size > 1048576 then throw "script commands: arena exceeds node budget"
  return current

private def stateRoundTrip (states : Nat) : Option Nat :=
  let dom : DOM.Dom := {nodes := #[{type := .element}]}
  ((applyCommand dom (commandJson (.setStates 0 states))).toOption).map fun d => (d.get 0).states

#guard stateRoundTrip 56 == some 56
-- bit 64: the modal dialog that blocks its document (DOM.Focus.blockingDialog)
#guard stateRoundTrip 66 == some 66
-- bit 128: an open select picker (DOM.FormControls.pickerBit)
#guard stateRoundTrip 130 == some 130
-- bit 256: a form control's user validity (issue 1545); the bound is `elementStateLimit`, 512
#guard stateRoundTrip 386 == some 386
#guard stateRoundTrip 512 == none

private def attrValue (node : DOM.Node) (name : String) : String :=
  ((node.attrs.find? (fun attr => attr.ns.isNone && attr.lname == name)).map (·.value)).getD ""

private def scriptKind (node : DOM.Node) : String :=
  let kind := (attrValue node "type").trimAscii.toString.toLower
  if kind == "module" then "module"
  else if ["","text/javascript","application/javascript","text/ecmascript","application/ecmascript"].contains kind then "classic"
  else "data"

/-- A `script` element: HTML's, or SVG's, which is processed as HTML's is (SVG 2 §16.2). -/
def isScriptElement (node : DOM.Node) : Bool :=
  node.type == .element && node.lname == "script" && (node.ns == some DOM.htmlNS || node.ns == some DOM.svgNS)

/-- The URL a script element names: `src` in HTML; in SVG `href`, else `xlink:href`
(SVG 2 §16.2: `href` wins when both are there). Empty for an inline script. -/
def scriptSrc (node : DOM.Node) : String :=
  if node.ns == some DOM.svgNS then
    let own := attrValue node "href"
    if !own.isEmpty then own
    else ((node.attrs.find? (fun attr => attr.ns == some DOM.xlinkNS && attr.lname == "href")).map (·.value)).getD ""
  else attrValue node "src"

/-- The script elements in tree order. A render needs these, not the whole snapshot. -/
def scriptRecords (dom : DOM.Dom) : List JSON.Json := Id.run do
  let mut scripts : List JSON.Json := []
  for id in dom.treeOrder 0 do
    let node := dom.get id
    if isScriptElement node then
      scripts := .object ([
        ("nodeId",.number (toString id)),
        ("source",.string ((dom.textContent id).getD "")),
        ("src",.string (scriptSrc node)),
        ("kind",.string (scriptKind node)),
        ("type",.string (attrValue node "type"))] ++
        -- a classic script with `nomodule` is not run where module scripts are (HTML §4.12.1)
        (if node.attrs.any (fun a => a.ns.isNone && a.lname == "nomodule") then [("nomodule",.bool true)] else []))
        :: scripts
  return scripts.reverse

/-- Only connected element handles are projected. Text is computed by Lean's
DOM textContent operation. Scripts remain inert until a host explicitly opts
in and submits their source to a separate engine. -/
def snapshot (dom : DOM.Dom) : JSON.Json := Id.run do
  let mut nodes : List JSON.Json := []
  for id in dom.treeOrder 0 do
    let node := dom.get id
    if node.type == .element then
      let attrs := node.attrs.toList.filter (fun attr => attr.ns.isNone)
      nodes := .object [
        ("id",.number (toString id)), ("tagName",.string node.lname),
        ("attributes",.object (attrs.map fun attr => (attr.qname,.string attr.value))),
        ("textContent",.string ((dom.textContent id).getD "")),
        -- The parent element, for the event path of DOM §2.9; null at the root element.
        ("parent",match node.parent with
          | some p => if (dom.get p).type == .element then .number (toString p) else .null
          | none => .null)] :: nodes
  return .object [("schema",.string "factoidal-script-dom-v1"),
    ("nodes",.array nodes.reverse),("scripts",.array (scriptRecords dom))]

def snapshotJSON (dom : DOM.Dom) : String := (snapshot dom).toString

/-! ### The page script setting

Which engine runs a page's classic scripts: BubblePopJS, the JavaScript engine written in
Lean (`L4Factoidal.JS`, run by `WasmVM.Hosts.LeanJS`), QuickJS-NG in WasmVM
(`WasmVM.Hosts.Page`), or none. The settings page links each choice
(`foafnaut://scripts/bubblepop`, `/quickjs`, `/none`, a `scripts` command of `WebShell.link`);
the host keeps the value in its browser state (`WebState.Settings.scripts`) and asks Lean
what it means (ops `scriptSetting`, `scriptPlan`, `scriptChoices`). VerifiedJS is not a
choice: it cannot run the script fixtures (issue 1252). -/

/-- The engines and their names, in the order of the settings page. -/
def engines : List (String × String) := WebRuntimeSettings.engines

/-- The chrome marker of an engine that runs a page's scripts. -/
def engineMarker (setting : String) : String :=
  if setting == "bubblepop" then "JS BUBBLEPOP" else if setting == "quickjs" then "JS QUICKJS-NG" else "JS " ++ setting.toUpper

/-- The default engine of a host: BubblePopJS, whatever the host says it is (the window, the
Hub, the engine's WebAssembly build, a test runner). QuickJS-NG runs a page only when the
setting names it. (Until 2026-11-14 the names "hub" and "wasm" gave QuickJS-NG; every host
asked as "native", so no host took that branch.) -/
def defaultEngine (host : String) : String := WebRuntimeSettings.defaultEngine host

/-- Kind: policy theorem (script engine default). Says: no host name changes the default
engine: it is BubblePopJS for every host. Does not say: that a host asks Lean for the default
(`plan`), nor that a saved setting is not "quickjs". -/
theorem defaultEngine_eq (host : String) : defaultEngine host = "bubblepop" := rfl

def engineName (setting : String) : String := ((engines.find? (·.1 == setting)).map (·.2)).getD setting

/-- A setting from a link or a command (`foafnaut://scripts/bubblepop`, `:scripts none`). -/
def setting? (value : String) : Option String := WebRuntimeSettings.setting? value

/-- What a page with `scripts` classic scripts does under `setting` on `host` (an empty
or unknown setting is the host's default). `unavailable` is the host's reason why the
engine can not start here, and `failure` the reason why a started engine stopped; either
makes a refusal that names the reason. `marker` is drawn in the chrome
(`WebShell.Shell.script`); `notice` is a line at the top of the page. -/
structure Plan where
  engine : String
  run : Bool
  marker : String
  notice : String
  deriving Repr, BEq

/-- An author-capable runtime need is separate from its script-element count.
Forms can need a runtime without author sources, but retain the selected engine,
None and unavailable decisions. Source-admitted input-only plans remain separate. -/
def planNeeded (setting : String) (needed : Bool) (host : String := "native")
    (unavailable failure : String := "") : Plan :=
  let setting := (setting? setting).getD (defaultEngine host)
  let name := engineName setting
  if !needed then ⟨setting,false,"",""⟩
  else if setting == "none" then ⟨setting,false,"JS OFF",""⟩
  else if !failure.isEmpty then
    ⟨setting,false,"JS STOPPED",s!"Page scripts stopped ({name}): {failure}"⟩
  else if !unavailable.isEmpty then
    ⟨setting,false,"JS REFUSED",s!"Page scripts refused ({name}): {unavailable}"⟩
  else ⟨setting,true,engineMarker setting,""⟩

def plan (setting : String) (scripts : Nat) (host : String := "native")
    (unavailable failure : String := "") : Plan :=
  planNeeded setting (scripts != 0) host unavailable failure

def documentPlan (setting : String) (scripts : Nat) (formInput : Bool)
    (host : String := "native") (unavailable failure : String := "") : Plan :=
  planNeeded setting (scripts != 0 || formInput) host unavailable failure

/-- Kind: policy invariant.
Says: canonical None never requests an author-capable session, including a form
hint with no script count or a stale count.
Does not say: that a host obeys the plan, or grant input-only source admission. -/
theorem documentPlan_none (setting host unavailable failure : String)
    (scripts : Nat) (formInput : Bool) (selected : setting? setting = some "none") :
    (documentPlan setting scripts formInput host unavailable failure).run = false := by
  cases needed : (scripts != 0 || formInput) <;>
    simp [documentPlan, planNeeded, selected, needed]

/-- Kind: selection invariant.
Says: every plan retains its selected canonical engine, whether it starts or
refuses; a form-only request cannot silently select BubblePopJS instead.
Does not say: that the selected engine exists in a native host. -/
theorem documentPlan_selected (setting engine host unavailable failure : String)
    (scripts : Nat) (formInput : Bool) (selected : setting? setting = some engine) :
    (documentPlan setting scripts formInput host unavailable failure).engine = engine := by
  simp only [documentPlan, planNeeded, selected, Option.getD]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split <;> rfl

/-- Kind: availability invariant.
Says: a nonempty unavailable reason cannot produce an author-capable start.
Does not say: that the host capability receipt or reason describes its real I/O. -/
theorem documentPlan_unavailable (setting host unavailable failure : String)
    (scripts : Nat) (formInput : Bool) (missing : unavailable.isEmpty = false) :
    (documentPlan setting scripts formInput host unavailable failure).run = false := by
  cases needed : (scripts != 0 || formInput) <;>
    cases disabled : ((setting? setting).getD (defaultEngine host) == "none") <;>
    cases stopped : failure.isEmpty <;>
    simp [documentPlan, planNeeded, missing, needed, disabled, stopped]

/-- The native caller may supply the actual `scriptSession info` answer. Missing
capability is reported in Lean, with no host-selected fallback or invented UI
wording. AOT sessions require a host exchange that this native starter does not
provide. Legacy callers without this optional receipt retain their own checks. -/
def nativeUnavailable (setting host : String) (availability : Option JSON.Json) : String :=
  let selected := (setting? setting).getD (defaultEngine host)
  if selected == "none" then "" else
  match availability with
  | none => ""
  | some info =>
    let engines := match info.field? "engines" with
      | some (.array values) => values
      | _ => []
    if !engines.contains (.string selected) then "the selected engine is not available in this build"
    else if selected == "quickjs" && info.field? "module" != some (.bool true) then
      "the QuickJS guest module is not loaded"
    else if selected == "quickjs" && info.field? "aotLoaded" == some (.bool true) then
      "this native starter does not provide the external QuickJS AOT host"
    else ""

#print axioms documentPlan_none
#print axioms documentPlan_selected
#print axioms documentPlan_unavailable

/-- The built-in input dispatcher, used only by source-admitted input-only plans. -/
def formInputPlan : Plan := ⟨"bubblepop", true, "", ""⟩


/-- A node whose ordinary input handling cannot introduce page script. Use the same
script classifier as `scriptSources`; data blocks remain data. Inert template contents
are checked too by `inputOnlyAllowed`'s scan of all arena nodes. -/
private def inputOnlyNode (node : DOM.Node) : Bool :=
  !(isScriptElement node && ["classic", "module"].contains (scriptKind node)) &&
  !(node.type == .element && node.attrs.any fun attr =>
    attr.ns.isNone && attr.lname.length > 2 && attr.lname.startsWith "on" &&
      (attr.lname.drop 2).all Char.isAlpha)

/-- Admission for the narrow default-input session. A frame-bearing page is declined,
not stripped of its frames: `WebScripts.leanTurn` can create sandboxed srcdoc realms
independently of `Page.Limits.frames`. General script-disabled pages need their own policy. -/
def inputOnlyAllowed (dom : DOM.Dom) : Bool :=
  dom.nodes.all inputOnlyNode && !dom.nodes.any L4Factoidal.WasmVM.Hosts.Dom.frameOwner

/-- Kind: admission invariant.
Says: an admitted input-only DOM has no node with a loader-recognised executable script
or an event-handler attribute under the conservative node predicate.
Does not say: arbitrary future host commands cannot introduce executable content. -/
theorem inputOnlyAllowed_nodes (dom : DOM.Dom) (h : inputOnlyAllowed dom = true) :
    dom.nodes.all inputOnlyNode = true := by
  simp only [inputOnlyAllowed, Bool.and_eq_true] at h
  exact h.1

/-- Kind: admission invariant.
Says: an admitted input-only DOM contains no frame owner that a turn could start.
Does not say: input-only sessions implement nested browsing contexts. -/
theorem inputOnlyAllowed_noFrames (dom : DOM.Dom) (h : inputOnlyAllowed dom = true) :
    dom.nodes.any L4Factoidal.WasmVM.Hosts.Dom.frameOwner = false := by
  cases frames : dom.nodes.any L4Factoidal.WasmVM.Hosts.Dom.frameOwner <;>
    simp_all [inputOnlyAllowed]

/-- Raw window events that may first need default page input. A primary non-link
press matches Deno's lazy start. A page key also admits keyboard-only focus; chrome
consumes its own keys before this operation. Flags retain the existing native ABI. -/
def inputSessionEvent (kind flags : Nat) (presentedLink : Bool) : Bool :=
  (kind == 2 && flags / 65536 % 4 == 0 && !presentedLink) || [5, 9, 16].contains kind

/-- The default-input session starts only when an actual input event needs it and
Lean admits the parsed document. This is a session decision, not a script-count override. -/
def defaultInputPlan (dom : DOM.Dom) (kind flags : Nat) (presentedLink : Bool) : Option Plan :=
  if inputSessionEvent kind flags presentedLink && inputOnlyAllowed dom then some formInputPlan else none

/-- Kind: admission invariant.
Says: an ineligible event yields no input plan, independently of the DOM. The event
predicate is the first branch, before the admission scan.
Does not say: the host avoids making a request or parsing a document for that event. -/
theorem defaultInputPlan_ineligible (dom : DOM.Dom) (kind flags : Nat) (link : Bool)
    (h : inputSessionEvent kind flags link = false) :
    defaultInputPlan dom kind flags link = none := by
  simp [defaultInputPlan, h]

/-- Kind: admission invariant.
Says: a positive lazy-input plan admits the actual parsed DOM.
Does not say: the host starts the returned plan or replays the triggering event. -/
theorem defaultInputPlan_admitted (dom : DOM.Dom) (kind flags : Nat) (link : Bool) (p : Plan)
    (h : defaultInputPlan dom kind flags link = some p) : inputOnlyAllowed dom = true := by
  cases allowed : inputOnlyAllowed dom <;> simp [defaultInputPlan, allowed] at *

/-- Kind: bookkeeping invariant.
Says: every positive default-input decision returns the existing input plan.
Does not say: a normal scripted start has been granted permission by this decision. -/
theorem defaultInputPlan_input (dom : DOM.Dom) (kind flags : Nat) (link : Bool) (p : Plan)
    (h : defaultInputPlan dom kind flags link = some p) : p = formInputPlan := by
  unfold defaultInputPlan at h
  split at h <;> simp_all

/-- Kind: admission invariant.
Says: a press on a link in the presented frame never starts a default-input session.
Does not say: the host's hit token names the frame that was actually presented. -/
theorem defaultInputPlan_link (dom : DOM.Dom) (flags : Nat) :
    defaultInputPlan dom 2 flags true = none := by
  simp [defaultInputPlan, inputSessionEvent]

/-- Wire contract: starting a DOM session is separate from running page scripts.
`inputOnly` must accompany the subsequent start; `WebScripts.inputOnlyDocument` validates it. -/
def inputOnlyPlanJSON (startSession : Bool) : JSON.Json :=
  .object [("startSession", .bool startSession),
    ("engine", .string formInputPlan.engine), ("inputOnly", .bool true), ("runPageScripts", .bool false)]

def defaultInputPlanJSON (dom : DOM.Dom) (kind flags : Nat) (presentedLink : Bool) : JSON.Json :=
  inputOnlyPlanJSON (defaultInputPlan dom kind flags presentedLink).isSome

/-- The initial CSS animation engine, not a declaration hint, supplies `hasAnimation`.
A static document keeps no session. A positive plan uses the same initial-source
admission as default input; general scripting-off documents remain separate. -/
def cssSessionPlan (dom : DOM.Dom) (hasAnimation : Bool) : Option Plan :=
  if hasAnimation && inputOnlyAllowed dom then some formInputPlan else none

/-- Kind: admission/cost identity.
Says: with no initial CSS animation, no session is requested and the DOM admission
predicate is not needed by this branch.
Does not say: the caller's CSS discovery or document parsing has zero cost. -/
theorem cssSessionPlan_static (dom : DOM.Dom) : cssSessionPlan dom false = none := rfl

/-- Kind: admission invariant.
Says: a positive CSS session decision admits the actual DOM under the input-only predicate.
Does not say: the host supplied all loaded stylesheets or used the current viewport. -/
theorem cssSessionPlan_admitted (dom : DOM.Dom) (hasAnimation : Bool) (p : Plan)
    (h : cssSessionPlan dom hasAnimation = some p) : inputOnlyAllowed dom = true := by
  cases allowed : inputOnlyAllowed dom <;> simp [cssSessionPlan, allowed] at *

/-- Kind: admission invariant.
Says: a positive decision requires a positive initial-animation result.
Does not say: an animation currently moves; paused/delayed/fill effects also need state. -/
theorem cssSessionPlan_animation (dom : DOM.Dom) (hasAnimation : Bool) (p : Plan)
    (h : cssSessionPlan dom hasAnimation = some p) : hasAnimation = true := by
  cases hasAnimation <;> simp_all [cssSessionPlan]

/-- Kind: bookkeeping invariant.
Says: CSS-only startup uses the existing built-in default session plan.
Does not say: this decision permits author script sources to execute. -/
theorem cssSessionPlan_input (dom : DOM.Dom) (hasAnimation : Bool) (p : Plan)
    (h : cssSessionPlan dom hasAnimation = some p) : p = formInputPlan := by
  unfold cssSessionPlan at h
  split at h <;> simp_all

#print axioms cssSessionPlan_static
#print axioms cssSessionPlan_admitted
#print axioms cssSessionPlan_animation
#print axioms cssSessionPlan_input

#print axioms inputOnlyAllowed_nodes
#print axioms inputOnlyAllowed_noFrames
#print axioms defaultInputPlan_ineligible
#print axioms defaultInputPlan_admitted
#print axioms defaultInputPlan_input
#print axioms defaultInputPlan_link

#guard inputOnlyAllowed (DOM.parseHtmlDocument "<input><textarea></textarea><div contenteditable></div>")
#guard inputOnlyAllowed (DOM.parseHtmlDocument "<script type=application/json>{}</script><input>")
#guard !(inputOnlyAllowed (DOM.parseHtmlDocument "<script>1</script><input>"))
#guard !(inputOnlyAllowed (DOM.parseHtmlDocument "<script type=' '>1</script><input>"))
#guard !(inputOnlyAllowed (DOM.parseHtmlDocument "<script type=module>1</script><input>"))
#guard !(inputOnlyAllowed (DOM.parseHtmlDocument "<input onfocus='f()'>"))
#guard !(inputOnlyAllowed (DOM.parseHtmlDocument "<svg onload='f()'></svg>"))
#guard !(inputOnlyAllowed (DOM.parseHtmlDocument "<iframe sandbox=allow-scripts srcdoc='&lt;script>1&lt;/script>'></iframe><input>"))
#guard !(inputOnlyAllowed (DOM.parseHtmlDocument "<template><script>1</script></template><input>"))
#guard inputSessionEvent 2 0 false && !(inputSessionEvent 2 0 true)
#guard !(inputSessionEvent 2 65536 false) && !(inputSessionEvent 2 131072 false)
#guard [5, 9, 16].all fun kind => inputSessionEvent kind 0 false
#guard [0, 1, 3, 4, 6, 8, 14, 17, 18].all fun kind => !(inputSessionEvent kind 0 false)
#guard (defaultInputPlan (DOM.parseHtmlDocument "<textarea></textarea>") 2 0 false).isSome
#guard (defaultInputPlan (DOM.parseHtmlDocument "<script>1</script><input>") 2 0 false).isNone
#guard (defaultInputPlanJSON (DOM.parseHtmlDocument "<input>") 2 0 false).field? "runPageScripts" == some (.bool false)
#guard (defaultInputPlanJSON (DOM.parseHtmlDocument "<input>") 2 0 true).field? "startSession" == some (.bool false)

/-- An explicit browser decision to keep the document visible with author scripts
skipped is distinct from the old raw `scripting:false` strict-refusal profile. -/
def Plan.render (p : Plan) : JSON.Json :=
  if p.engine == "none" || !p.notice.isEmpty then
    .object [("scripting",.bool false),("scriptDisposition",.string "skipped"),
      ("scriptNotice",.string p.notice)]
  else .object [("scripting",.bool true)]

def Plan.diagnostics (p : Plan) : JSON.Json :=
  .array (if p.notice.isEmpty then [] else [.object [
    ("source",.string "System"),("severity",.string "warning"),
    ("feature",.string "page scripts"),("action",.string "scripts not run"),
    ("message",.string p.notice)]])

def Plan.json (p : Plan) : JSON.Json :=
  .object [("engine",.string p.engine),("name",.string (engineName p.engine)),("run",.bool p.run),
    ("marker",.string p.marker),("notice",.string p.notice),
    ("diagnostics",p.diagnostics),("render",p.render)]

/-- The rows of the settings page for the setting: one large link for each engine, the
current one ticked (the boxes of the classic UI row). A host puts them in place of the
part of `settings.html` between the comments `foafnaut:scripts` and `/foafnaut:scripts`. -/
def choicesHTML (setting : String) (host : String := "native") : String :=
  let current := (setting? setting).getD (defaultEngine host)
  -- One-of-N: radio rows (`WebRuntimeSettings.radioHTML`; owner, 2026-12-07). The chosen row's
  -- mark is filled: an empty block inside an inline-block is not painted yet
  -- (https://github.com/danbri/factoidal-core/issues/369).
  let row := fun (e : String × String) =>
    let note := if e.1 == defaultEngine host then " (default here)" else ""
    ({id := e.1, label := e.2 ++ note, href := s!"foafnaut://scripts/{e.1}"} : WebRuntimeSettings.Choice)
  WebRuntimeSettings.radioHTML "Page script engine" current (engines.map row)

/-- A notice at the top of the body, as the page's first element. It is made after the
script commands, so it takes no node id that a script holds. -/
def withNotice (dom : DOM.Dom) (notice : String) : DOM.Dom := Id.run do
  if notice.isEmpty then return dom
  let some body := (dom.treeOrder 0).toList.find? (fun id => DOM.Dom.isHtmlElement (dom.get id) "body") | return dom
  let (d,result) := dom.createElement 0 "p"
  let .ok p := result | return dom
  let (d,_) := d.setAttribute p "style"
    "margin:0 0 8px 0;padding:6px 8px;background:#fff3cd;color:#5c3c00;border:1px solid #c89b2c;font-size:13px;line-height:18px"
  let d := d.setTextContent p (String.ofList (notice.toList.take 512))
  let (d,_) := d.insertBefore body p (d.get body).kids[0]?
  return d
end WebRenderScript
