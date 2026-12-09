/-
L4Factoidal.WasmVM.Hosts.LeanJSModules: the module scripts of a document and their module
graph, fetched before any script of the page runs (record:
docs/designissues/2026-11-13-module-scripts.md).

HTML §8.1.4 (fetching scripts) and §4.12.1 (the script element), decided here; the host only
makes the requests it is told to make:

* A module script is `<script type="module">`, inline or with `src` (resolved against the
  document's base URL).
* Every module is fetched in CORS mode (`Net.PageFetch.Transfer`, the same rules as a page's
  `fetch`: policy, preflight, CORS check, redirects, DNS pin). Credentials are never sent;
  `crossorigin="use-credentials"` only makes the CORS check the credentialed one.
* A response is a module only when its status is ok (200 to 299) and its MIME type is a
  JavaScript MIME type (`isJavaScriptMime`); its body is decoded as UTF-8 (BOM sniffed).
* The module map is per document: a URL is fetched once, and a module that two scripts import
  is one module. Its key is the request URL; the module's base URL is the response URL.
* A module specifier is resolved by the document's import map (`HTML.ImportMap.Global.resolve`,
  https://github.com/danbri/factoidal-core/issues/1582): its scopes and imports, else a URL
  (`/`, `./`, `../` relative to the module, or absolute); a bare specifier that no rule maps is
  a TypeError. The start-up loader uses the import map of the document's parsed inline
  `importmap` scripts, in tree order (`staticImportMap`).
* Fetching uses the sync answers of a start (`netSync`): the requests are made one at a time
  in a fixed order, and the start is made again with each answer; no script runs until the
  whole graph is there, so nothing runs twice.

What a module script then does (`outcome`): a failed fetch anywhere in its graph fires
`error` at the element; a parse error or an unresolvable specifier is reported at the
window (SyntaxError, TypeError); otherwise its graph is linked and evaluated
(`JS.runModuleGraph`), after the classic scripts, in document order.
-/
import L4Factoidal.JS.Modules
import L4Factoidal.Net.Xhr
import L4Factoidal.WHATWG.Encoding.Core
import L4Factoidal.DOM.Arena
import L4Factoidal.HTML.ImportMap
import L4Factoidal.HTML.ScriptType

namespace L4Factoidal.WasmVM.Hosts.LeanJSModules
open L4Factoidal
open L4Factoidal.Net.PageFetch

/-- The JavaScript MIME type essences (MIME Sniffing §4.6). -/
def javaScriptMimes : List String :=
  ["application/ecmascript", "application/javascript", "application/x-ecmascript",
   "application/x-javascript", "text/ecmascript", "text/javascript", "text/javascript1.0",
   "text/javascript1.1", "text/javascript1.2", "text/javascript1.3", "text/javascript1.4",
   "text/javascript1.5", "text/jscript", "text/livescript", "text/x-ecmascript",
   "text/x-javascript"]

/-- A `Content-Type` value names a JavaScript MIME type. -/
def isJavaScriptMime (contentType : String) : Bool :=
  javaScriptMimes.contains (Net.Xhr.mimeEssence contentType)

/-- What a response is as a module: its text, or why it is not one (HTML §8.1.4.2 "fetch a
single module script", steps on the response). -/
def moduleText (r : Response) : Except String String :=
  if r.status < 200 || r.status > 299 then .error s!"status {r.status}"
  else match headerGet r.headers "content-type" with
    | some ct => if isJavaScriptMime ct then .ok (WHATWG.Encoding.decode r.body .utf_8)
                 else .error s!"MIME type {Net.Xhr.mimeEssence ct} is not JavaScript"
    | none => .error "no MIME type"

/-- A module specifier resolved against a base URL (HTML §8.1.5.2, with no import map). -/
def resolveSpecifier (spec base : String) : Option String :=
  if spec.startsWith "/" || spec.startsWith "./" || spec.startsWith "../" then
    (WHATWG.URL.parseUrl spec (some base)).map (·.serialize)
  else (WHATWG.URL.parseUrl spec none).map (·.serialize)

/-- What a URL of the module map holds. -/
inductive Entry where
  /-- A module, at this index of the graph. -/
  | node (i : Nat)
  | failed (why : String)
  | parseError (msg : String)
  deriving Inhabited, BEq, Repr

/-- A request of a module: the module map's entry, or a specifier that is not a URL. -/
inductive Child where
  | entry (e : Entry)
  | unresolved (spec : String) (msg : String)
  deriving Inhabited, BEq, Repr

/-- What a module script does. -/
inductive Outcome where
  /-- Link and evaluate the graph from this module; `external`: fire `load` after. -/
  | run (root : Nat) (external : Bool)
  /-- Fire `error` at the element. -/
  | fetchError
  /-- Report this error at the window: a SyntaxError (`isSyntax`) or a TypeError. -/
  | rethrow (isSyntax : Bool) (msg : String)
  deriving Inhabited, BEq, Repr

/-- A module fetched and parsed by an earlier attempt of the same start: the request (URL,
credentials, and the number of answers used before it), the number used after it, and what it
gave: why the fetch failed, or the parse of the text (an error, or the module). The start is
made again after each answer (`WebScripts`, `syncCache`), and each attempt reads the same
answers in the same order, so the fetches before the new answer give the same results: kept
here, they are not decoded and parsed again (BBC News, 130 modules: 79 s of the engine's time
in attempts, n² in the number of modules). -/
structure Fetched where
  url : String
  credentials : Bool
  usedBefore : Nat
  usedAfter : Nat
  result : Except String (Except String JS.ModNode)
  deriving Inhabited

/-- The module graph of a document, as fetched so far. -/
structure Loader where
  page : Page
  answers : Array Answer
  used : Nat := 0
  /-- The request the host is to make next; set once, when an answer is missing. -/
  wanted : Option Wire := none
  map : Array (String × Entry) := #[]
  graph : JS.ModGraph := #[]
  /-- The requests of each module of the graph, by graph index. -/
  kids : Array (Array (String × Child)) := #[]
  /-- The modules fetched and parsed, by this attempt and the attempts before (`Fetched`). -/
  memo : Array Fetched := #[]
  /-- The referrer and referrer policy of every module request (Fetch §2.2.5; HTML "fetch a
  single module script" takes them from the fetch options): `""` names none. -/
  referrer : String := ""
  policy : Net.ReferrerPolicy.Policy := .default
  /-- The import map that resolves the specifiers, and its resolved module set. -/
  imap : HTML.ImportMap.Global := {}
  deriving Inhabited

/-- Follow a transfer through the answers: the response, why it failed, or `none` when the
next answer is not there yet (`wanted` set). -/
def fetchSteps : Nat → Loader → Step → Loader × Option (Except String Response)
  | 0, l, _ => (l, some (.error "too many steps"))
  | n + 1, l, step =>
    match step with
    | .fail why => (l, some (.error why))
    | .deliver _ r => (l, some (.ok r))
    | .send t w =>
      match l.answers[l.used]? with
      | none => ({ l with wanted := some w }, none)
      | some a => fetchSteps n { l with used := l.used + 1 } (onAnswer t a)

/-- The first request of a module fetch: `GET` in CORS mode (`credentials` only for the CORS
check of `crossorigin="use-credentials"`). -/
def moduleTransfer (p : Page) (url : String) (credentials : Bool) (referrer : String := "")
    (referrerPolicy : Net.ReferrerPolicy.Policy := .default) : Transfer :=
  { id := 0, page := p, method := "GET", url, headers := [("Accept", "*/*")], body := none, credentials,
    referrer, referrerPolicy, destination := "script" }

/-- Fetch `url` as a module: its response URL and text, why it failed, or `none` (waiting). -/
def fetchModule (l : Loader) (url : String) (credentials : Bool) : Loader × Option (Except String (String × String)) :=
  match fetchSteps 64 l (plan (moduleTransfer l.page url credentials l.referrer l.policy)) with
  | (l, none) => (l, none)
  | (l, some (.error why)) => (l, some (.error why))
  | (l, some (.ok r)) => (l, some ((moduleText r).map fun t => (if r.url.isEmpty then url else r.url, t)))

/-- A parsed module in the graph (or its parse error), with no requests followed yet. -/
def addParsed (l : Loader) (parsed : Except String JS.ModNode) : Loader × Entry :=
  match parsed with
  | .error e => (l, .parseError e)
  | .ok node =>
    let i := l.graph.size
    ({ l with graph := l.graph.push node, kids := l.kids.push #[] }, .node i)

/-- The parse of module text `text` at `url`. -/
def parseAt (url text : String) : Except String JS.ModNode :=
  (JS.parseModule text).map (JS.ModNode.ofSyntax url)

/-- A parsed module in the graph, with no requests followed yet. -/
def addModule (l : Loader) (url text : String) : Loader × Entry :=
  addParsed l (parseAt url text)

/-- Fetch and parse `url` (`fetchModule`, `parseAt`), or take what an earlier attempt kept for the
same request at the same point of the answers (`Fetched`). -/
def fetchParsed (l : Loader) (url : String) (cred : Bool) :
    Loader × Option (Except String (Except String JS.ModNode)) :=
  match l.memo.find? (fun f => f.url == url && f.credentials == cred && f.usedBefore == l.used) with
  | some f => ({ l with used := f.usedAfter }, some f.result)
  | none =>
    let before := l.used
    match fetchModule l url cred with
    | (l, none) => (l, none)
    | (l, some r) =>
      let res := r.map fun (final, text) => parseAt final text
      ({ l with memo := l.memo.push { url, credentials := cred, usedBefore := before, usedAfter := l.used, result := res } }, some res)

/-- Kind: equivalence. Says: with nothing kept for the request, `fetchParsed` answers what
`fetchModule` and `parseAt` answer, and moves through the answers as `fetchModule` does. Does
not say that a kept entry is right: that holds when each entry was made by this function on the
same page and the same answers before `usedAfter`, which `WebScripts` keeps by holding the memo
only between the attempts of one start (it is cleared with `syncCache`); that is not proved. -/
theorem fetchParsed_miss (l : Loader) (url : String) (cred : Bool)
    (h : l.memo.find? (fun f => f.url == url && f.credentials == cred && f.usedBefore == l.used) = none) :
    (fetchParsed l url cred).2 = (fetchModule l url cred).2.map (·.map fun (final, text) => parseAt final text) ∧
    (fetchParsed l url cred).1.used = (fetchModule l url cred).1.used := by
  unfold fetchParsed
  rw [h]
  simp only []
  cases fetchModule l url cred with
  | mk l' r => cases r <;> simp

/-- Record request `spec` of module `i` as `c` (a module also becomes a dependency). -/
def addKid (l : Loader) (i : Nat) (spec : String) (c : Child) : Loader :=
  let l := { l with kids := l.kids.modify i (·.push (spec, c)) }
  match c with
  | .entry (.node j) => { l with graph := l.graph.modify i fun m => { m with deps := m.deps.push (spec, j) } }
  | _ => l

mutual
/-- Fetch the graph from `url` (HTML "fetch a module script graph", in a fixed order): the
module map's entry for it, or `none` while an answer is missing. A URL already in the map is
not fetched again (a cycle ends there). -/
def visit : Nat → Loader → String → Bool → Loader × Option Entry
  | 0, l, _, _ => (l, some (.failed "module graph too deep"))
  | n + 1, l, url, cred =>
    match l.map.find? (·.1 == url) with
    | some (_, e) => (l, some e)
    | none =>
      match fetchParsed l url cred with
      | (l, none) => (l, none)
      | (l, some (.error why)) => ({ l with map := l.map.push (url, .failed why) }, some (.failed why))
      | (l, some (.ok parsed)) =>
        let (l, e) := addParsed l parsed
        let l := { l with map := l.map.push (url, e) }
        match e with
        | .node i =>
          match visitKids n l i ((l.graph[i]?.map (·.syn.requests.toList)).getD []) cred with
          | (l, true) => (l, some e)
          | (l, false) => (l, none)
        | _ => (l, some e)

/-- Fetch the requests of module `i` in order; `false` while an answer is missing. -/
def visitKids : Nat → Loader → Nat → List String → Bool → Loader × Bool
  | 0, l, _, _, _ => (l, true)
  | _ + 1, l, _, [], _ => (l, true)
  | n + 1, l, i, spec :: rest, cred =>
    let base := (l.graph[i]?.map (·.url)).getD ""
    match l.imap.resolve base spec with
    | (.error msg, _) => visitKids n (addKid l i spec (.unresolved spec msg)) i rest cred
    | (.ok u, imap) =>
      let l := { l with imap }
      match visit n l u cred with
      | (l, none) => (l, false)
      | (l, some e) => visitKids n (addKid l i spec (.entry e)) i rest cred
end

/-- The outcome of a module script whose graph starts at `root` (HTML "fetch a module script
graph" and "find the first parse error"): a failed fetch anywhere is the `error` event; then
the first parse error or unresolvable specifier, depth first, is reported. -/
def outcome (l : Loader) (root : Entry) (external : Bool) : Outcome :=
  match root with
  | .failed _ => .fetchError
  | .parseError m => .rethrow true m
  | .node r =>
    let reach := JS.evalOrder l.graph r
    let kids := reach.flatMap fun i => ((l.kids[i]?).getD #[]).toList.map (·.2)
    if kids.any (fun c => match c with | .entry (.failed _) => true | _ => false) then .fetchError else
    let firstErr := (reach.reverse.flatMap fun i => ((l.kids[i]?).getD #[]).toList).findSome? fun (_, c) =>
      match c with
      | .entry (.parseError m) => some (Outcome.rethrow true m)
      | .unresolved _ msg => some (.rethrow false msg)
      | _ => none
    firstErr.getD (.run r external)

/-- A module script element: its node, its URL (an external script) or its text (inline), and
whether its fetches use the credentialed CORS check. -/
structure Script where
  node : Nat
  src : Option String
  source : String
  credentials : Bool
  deriving Inhabited

private def attrOf (n : DOM.Node) (name : String) : Option String :=
  (n.attrs.find? (fun a => a.ns.isNone && a.lname == name)).map (·.value)

/-- The `type` of a script element names a module script. -/
def isModuleType (n : DOM.Node) : Bool :=
  match attrOf n "type" with
  | some t => !t.isEmpty && HTML.ScriptType.kindOfTypeString t == .module
  | none => false

/-- The document's base URL: the first `base` element with `href`, resolved against the
document's URL (HTML §2.4.1, frozen base URL). -/
def baseOf (dom : DOM.Dom) (url : String) : String := Id.run do
  for id in dom.treeOrder 0 do
    let n := dom.get id
    if DOM.Dom.isHtmlElement n "base" then
      if let some h := attrOf n "href" then
        return ((WHATWG.URL.parseUrl h (some url)).map (·.serialize)).getD url
  return url

/-- What a script element of the document is (`HTML.ScriptType.kind`: its `type`, and the
`language` of an HTML script). -/
def kindOf (n : DOM.Node) : HTML.ScriptType.Kind :=
  HTML.ScriptType.kind (attrOf n "type") (if n.ns == some DOM.htmlNS then attrOf n "language" else none)

/-- An inline `importmap` script element with text (one with `src` fires `error`; one with no
text is not prepared). -/
def isInlineImportMap (dom : DOM.Dom) (id : Nat) : Bool :=
  let n := dom.get id
  DOM.Dom.isHtmlElement n "script" && kindOf n == .importmap && (attrOf n "src").isNone &&
    !((dom.textContent id).getD "").isEmpty

/-- The import map of the document's parsed inline `importmap` scripts, registered in tree order
(HTML "register an import map"; a map with an error to rethrow is skipped: the session reports
it, `LeanJS.Session.registerImportMaps`). -/
def staticImportMap (dom : DOM.Dom) (base : String) (blocked : Array Nat := #[]) : HTML.ImportMap.Global := Id.run do
  let mut g : HTML.ImportMap.Global := {}
  for id in dom.treeOrder 0 do
    if isInlineImportMap dom id && !blocked.contains id then
      g := (g.register ((dom.textContent id).getD "") base).1
  return g

/-- The inline `importmap` script elements of the document and their text, in tree order (for
the Content Security Policy check of inline scripts, `HTML.CspSource.filterScripts`). -/
def importMapSources (dom : DOM.Dom) : Array (Nat × String) :=
  (dom.treeOrder 0).filterMap fun id =>
    if isInlineImportMap dom id then some (id, (dom.textContent id).getD "") else none

/-- The module script elements of the document, in tree order. -/
def scriptsOf (dom : DOM.Dom) : Array Script := Id.run do
  let mut out := #[]
  for id in dom.treeOrder 0 do
    let n := dom.get id
    if DOM.Dom.isHtmlElement n "script" && isModuleType n then
      let cred := ((attrOf n "crossorigin").map (·.trimAscii.toString.toLower)) == some "use-credentials"
      out := out.push { node := id, src := attrOf n "src", source := (dom.textContent id).getD "", credentials := cred }
  return out

/-- The module scripts of a document and their graph: what each does. -/
structure Loaded where
  graph : JS.ModGraph := #[]
  scripts : Array (Nat × Outcome) := #[]
  /-- The sync answers the fetches used (the ones after are a script's `XMLHttpRequest`s). -/
  used : Nat := 0
  /-- The specifiers that the graphs resolved (the resolved module set of the document). -/
  resolved : Array HTML.ImportMap.Record := #[]
  deriving Inhabited

/-- Load the module scripts of a document: `.error w` asks the host for request `w` (the
start is made again with its answer), `.ok` has every graph. With the modules that earlier
attempts of the same start fetched and parsed (`memo`, `Fetched`), and those of this attempt
after them, for the next. A document with no module
script makes no request and reads nothing but its tree. -/
def load (dom : DOM.Dom) (docUrl : String) (page : Page) (answers : Array Answer)
    (memo : Array Fetched := #[]) (blockedMaps : Array Nat := #[]) : Except Wire Loaded × Array Fetched := Id.run do
  let scripts := scriptsOf dom
  if scripts.isEmpty then return (.ok {}, memo)
  let base := baseOf dom docUrl
  let imap0 := staticImportMap dom base blockedMaps
  let mut l : Loader := { page, answers, memo, imap := imap0 }
  let mut out : Array (Nat × Outcome) := #[]
  for sc in scripts do
    match sc.src with
    | some src =>
      match resolveSpecifier' src base with
      | none => out := out.push (sc.node, .fetchError)
      | some url =>
        let (l', e) := visit 4096 l url sc.credentials
        l := l'
        match e with
        | none => return (.error (l.wanted.getD (moduleTransfer page url sc.credentials).mainWire), l.memo)
        | some e => out := out.push (sc.node, outcome l e true)
    | none =>
      let (l', e) := addModule l base sc.source
      l := l'
      match e with
      | .node i =>
        let (l', ok) := visitKids 4096 l i ((l.graph[i]?.map (·.syn.requests.toList)).getD []) sc.credentials
        l := l'
        if !ok then return (.error (l.wanted.getD (moduleTransfer page base sc.credentials).mainWire), l.memo)
        out := out.push (sc.node, outcome l e false)
      | e => out := out.push (sc.node, outcome l e false)
  let fresh := l.imap.resolved.extract imap0.resolved.size l.imap.resolved.size
  return (.ok { graph := l.graph, scripts := out, used := l.used, resolved := fresh }, l.memo)
where
  /-- The `src` of a script element: any URL, relative to the document's base URL. -/
  resolveSpecifier' (src base : String) : Option String :=
    if src.isEmpty then none else (WHATWG.URL.parseUrl src (some base)).map (·.serialize)

/-! ## Modules loaded while the page runs: `import()` and the module scripts of frames

HTML §8.1.5.5 HostLoadImportedModule for a script or module referrer, and "fetch an external
module script graph" / "fetch an inline module script graph" for a frame's module scripts
(https://github.com/danbri/factoidal-core/issues/1170). The requests are not sync: each one is
an element request of the page (destination `script`, CORS mode, `Net.PageFetch` decides every
hop, as for a classic script), made when the session asks for it, and its answer comes in a
later task. A graph is evaluated when every module it needs has an answer. The module map
(`Dyn.l`) is the document's for the whole session: a module that two imports name is one module,
evaluated once. -/

/-- A module request's answer as the loader keeps it: why the fetch failed, or the parse of its
text (an error, or the module), by request URL. -/
structure DynFetched where
  url : String
  result : Except String (Except String JS.ModNode)
  deriving Inhabited

/-- What a run-time module load is for. -/
inductive DynTarget where
  /-- The graph from this URL (`import()`, an external module script). -/
  | url (u : String)
  /-- An inline module script: its base URL and its text. -/
  | inline (base src : String)
  deriving Inhabited, BEq, Repr

/-- A run-time module load: an `import()` call (its promise) or a module script element of a
frame (its node). `root`: set once the graph is there and its evaluation has started (an async
module still evaluating is run again at the next turn). -/
structure DynJob where
  target : DynTarget
  promise : Option Nat := none
  node : Option Nat := none
  credentials : Bool := false
  root : Option Nat := none
  /-- A worklet's `addModule` (HTML §11.3 "fetch a worklet script graph"): the prelude's
  number for its promise. The graph is fetched and parsed, never evaluated in the page's realm
  (`LeanJS.Session.finishJob`). -/
  worklet : Option Nat := none
  /-- The document whose import map resolves the graph's specifiers (its root node). -/
  doc : Nat := 0
  deriving Inhabited

/-- The run-time module loader of a session. -/
structure Dyn where
  /-- The module map and the graph of every module loaded so far (`answers` unused). -/
  l : Loader := { page := Page.ofUrl "", answers := #[] }
  lives : JS.ModLives := #[]
  fetched : Array DynFetched := #[]
  /-- Request URLs asked of the page, with no answer yet. -/
  requested : Array String := #[]
  jobs : Array DynJob := #[]
  deriving Inhabited

/-- The most module graphs waiting at once, and the most requests one session makes. -/
def maxDynJobs : Nat := 4096
def maxDynFetches : Nat := 4096

mutual
/-- `visit` with the answers that came (`fetched`): the module map's entry for `url`, or `none`
while an answer is missing; the URLs with no answer are added to `want`. A URL already in the map
is not visited again. -/
def visitD : Nat → Array DynFetched → Loader × Array String → String → (Loader × Array String) × Option Entry
  | 0, _, lw, _ => (lw, some (.failed "module graph too deep"))
  | n + 1, f, (l, w), url =>
    match l.map.find? (·.1 == url) with
    | some (_, e) => ((l, w), some e)
    | none =>
      match f.find? (·.url == url) with
      | none => ((l, if w.contains url then w else w.push url), none)
      | some d =>
        match d.result with
        | .error why => (({ l with map := l.map.push (url, .failed why) }, w), some (.failed why))
        | .ok parsed =>
          let (l, e) := addParsed l parsed
          let l := { l with map := l.map.push (url, e) }
          match e with
          | .node i =>
            match visitKidsD n f (l, w) i ((l.graph[i]?.map (·.syn.requests.toList)).getD []) with
            | (lw, true) => (lw, some e)
            | (lw, false) => (lw, none)
          | _ => ((l, w), some e)

/-- The requests of module `i` in order; `false` when an answer is missing (the requests after
it are still visited, so every missing URL of the graph is asked for at once). -/
def visitKidsD : Nat → Array DynFetched → Loader × Array String → Nat → List String → (Loader × Array String) × Bool
  | 0, _, lw, _, _ => (lw, true)
  | _ + 1, _, lw, _, [] => (lw, true)
  | n + 1, f, (l, w), i, spec :: rest =>
    let base := (l.graph[i]?.map (·.url)).getD ""
    match l.imap.resolve base spec with
    | (.error msg, _) => visitKidsD n f (addKid l i spec (.unresolved spec msg), w) i rest
    | (.ok u, imap) =>
      let l := { l with imap }
      match visitD n f (l, w) u with
      | (lw, none) => ((visitKidsD n f lw i rest).1, false)
      | ((l, w), some e) => visitKidsD n f (addKid l i spec (.entry e), w) i rest
end

/-- Try to have the graph of a job (`visitD` from the committed loader): the loader with it and
the root's entry, or the URLs that have no answer yet (the committed loader is then kept as it
was: a module whose requests are not all there is not in the map). -/
def Dyn.attempt (d : Dyn) (t : DynTarget) : Except (Array String) (Loader × Entry) :=
  match t with
  | .url u =>
    match visitD 4096 d.fetched (d.l, #[]) u with
    | ((l, w), some e) => if w.isEmpty then .ok (l, e) else .error w
    | ((_, w), none) => .error w
  | .inline base src =>
    let (l, e) := addModule d.l base src
    match e with
    | .node i =>
      match visitKidsD 4096 d.fetched (l, #[]) i ((l.graph[i]?.map (·.syn.requests.toList)).getD []) with
      | ((l, w), true) => if w.isEmpty then .ok (l, e) else .error w
      | ((_, w), false) => .error w
    | e => .ok (l, e)

/-- A module request URL's answer (`moduleText`, `parseAt` at the response URL), from the
response the page's element request got (`none`: a network error, or no network). -/
def dynAnswer (url : String) (r : Option Response) : DynFetched :=
  match r with
  | none => { url, result := .error "network error" }
  | some r =>
    { url, result := (moduleText r).map fun t => parseAt (if r.url.isEmpty then url else r.url) t }

/-! ## Theorems -/

/-- Kind: security property. Says: a response is never a module unless its status is ok and its
`Content-Type` names a JavaScript MIME type (HTML §8.1.4.2: a style sheet, an image or a JSON
file served cross-site is not run as script). Does not say: what the MIME type of a response
is; the server sends it. -/
theorem moduleText_ok (r : Response) (t : String) (h : moduleText r = .ok t) :
    200 ≤ r.status ∧ r.status ≤ 299 ∧ ∃ ct, headerGet r.headers "content-type" = some ct ∧ isJavaScriptMime ct = true := by
  unfold moduleText at h
  by_cases hs : r.status < 200 || r.status > 299
  · simp [hs] at h
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hs
    refine ⟨hs.1, hs.2, ?_⟩
    cases hc : headerGet r.headers "content-type" with
    | none => simp [hc] at h
    | some ct =>
      by_cases hj : isJavaScriptMime ct = true
      · exact ⟨ct, rfl, hj⟩
      · simp [hc, hj] at h

/-- Kind: invariant. Says: a document with no module script asks the host for nothing and
uses no answer, and keeps the modules it was given. Does not say: anything about its classic scripts. -/
theorem load_none (dom : DOM.Dom) (url : String) (p : Page) (a : Array Answer) (m : Array Fetched) (h : scriptsOf dom = #[]) :
    load dom url p a m = (.ok {}, m) := by
  simp [load, h]

/-- Kind: security property. Says: an answer becomes a module only when the response's status is
ok and its `Content-Type` names a JavaScript MIME type (as for a module script, `moduleText_ok`).
Does not say: anything about the request; `Net.PageFetch` decides that. -/
theorem dynAnswer_module (url : String) (r : Response) (m : JS.ModNode)
    (h : (dynAnswer url (some r)).result = .ok (.ok m)) :
    200 ≤ r.status ∧ r.status ≤ 299 ∧ ∃ ct, headerGet r.headers "content-type" = some ct ∧ isJavaScriptMime ct = true := by
  unfold dynAnswer at h
  cases ht : moduleText r with
  | error e => simp [ht, Except.map] at h
  | ok t => exact moduleText_ok r t ht

end L4Factoidal.WasmVM.Hosts.LeanJSModules
