import WebState
import L4Factoidal.LWS.Client.Machine
import L4Factoidal.Net.Addr
import L4Factoidal.WHATWG.URL.Parser
import L4Factoidal.Risk

/-! The bookmarks and history of the browser in a remote LWS pod
(https://github.com/danbri/factoidal-core/issues/1500; owner, 2026-12-07: "Bookmarks/history should
be in lws pods which could be remote"; goal of the same day: "performant stable mobile foafnaut
browsers on ios and android (with remote LWS pods for bookmarks, history etc.)").

`WebState.PodCopy` is the device's copy of the pod and decides when to read it and when to send
changes (`PodCopy.due`). This module is the sync: a list of LWS operations, each run by the
project's LWS client (`L4Factoidal.LWS.Client.Machine`, `start` and `step`), each request of the
client carried by the host as one wire of the browser's network code (a DNS lookup, then one
HTTP exchange through the socket and TLS code of page loads). Lean builds every request and reads
every answer; the host moves bytes.

* `load`: list `<pod>foafnaut/bookmarks/` and `<pod>foafnaut/history/`, read `<pod>foafnaut/feeds.jsonld` (the list of feeds of the new tab page, `WebFeeds`), then read each bookmark
  and the newest `historyDays` days of history.
* `flush`: each queued resource is written with a precondition: `If-Match` with the entity tag
  the device knows, else `If-None-Match: *` (create only). A 412 reads the pod's copy, merges it
  with the change (`WebState.merge`: union of visits, last writer of a bookmark) and writes the
  merge with the new tag, twice at most.

Feature-combination invariants (https://github.com/danbri/factoidal/issues/1120) that this client
touches, each proved below or checked by a `#guard`:
* every wire's URL is under the pod address (`emitWire_under`), so the access token goes to no
  other origin, and to no path of the pod's origin outside the pod address;
* every wire's URL is `https`, or `http` to a host of the local network (`emitWire_transport`);
* no redirect is followed: the host's HTTP code does not follow one, and the LWS client ends a
  read or a write on a 3xx as a failure (`#guard` below), so a redirect cannot carry the token to
  another URL. The token is in the client's session as a token for the pod's root only
  (`TokenEntry.covers`), and `Session.requireHttps` is on for an https pod.

The access token is in the sync state that the host gives back at each step (in memory only); it
is never in an answer's `done` member, in the pod copy, or in a log line of the host. -/
namespace WebPod
open L4Factoidal
open L4Factoidal.JSON (Json)
open L4Factoidal.LWS.Client

/-! ## No signature primitive -/

/-- The pod client signs nothing and verifies nothing: it sends the bearer token that the person
gave in Settings. An operation that would need a signature fails. The engine library links no
HACL\* unit through this client (`Authz/KeysCore.lean`). -/
def noCrypto : Authz.Crypto :=
  { verifiers := { es256 := fun _ _ _ => false, rs256 := fun _ _ _ _ => false, eddsa := fun _ _ _ => false }
    es256Sign := fun _ _ _ => none, es256Public := fun _ => none
    eddsaSign := fun _ _ => ByteArray.empty, eddsaPublic := fun _ => none, p256Decompress := fun _ => none }

/-! ## Where a request may go -/

/-- The URL is under the pod address. `pod` ends in `/` (`WebState.podAddress`), so this is a
path-segment boundary. -/
def under (pod url : String) : Bool := !pod.isEmpty && pod.endsWith "/" && url.startsWith pod

/-- `https`, or `http` to a host of the local network (`WebState.privateHost`). -/
def transportOk (url : String) : Bool :=
  match WebState.originOf url with
  | some (origin, host) => origin.startsWith "https://" || (origin.startsWith "http://" && WebState.privateHost host)
  | none => false

/-- One wire of the browser's network code (`Net.PageFetch.Wire` as JSON): a DNS lookup of the
URL's host (`resolve`), or one HTTP exchange with the address to connect to (`""`: the URL's
host is an IP literal). -/
structure PodWire where
  id : Nat
  method : String
  url : String
  headers : List (String × String) := []
  body : ByteArray := ByteArray.empty
  resolve : Bool := false
  address : String := ""
  port : Nat := 0

def PodWire.json (w : PodWire) : Json :=
  .object ([("id", natJson w.id), ("method", .string w.method), ("url", .string w.url),
    ("headers", headersJson w.headers), ("resolve", .bool w.resolve)] ++
    (if w.body.size == 0 then [] else [("bodyBase64", .string (LWS.Base64.encode w.body))]) ++
    (if w.address.isEmpty then [] else [("address", .string w.address), ("port", natJson w.port)]))

/-- Every wire leaves through here, and this check is its last step. -/
def emitWire (pod : String) (w : PodWire) : Option PodWire :=
  if under pod w.url && transportOk w.url then some w else none

/-- Kind: authority. Says: a wire that the sync gives the host is under the pod address, so a
request that carries the access token goes to the pod and nowhere else. Does not say: that the
host connected to the address that DNS gave for the pod's name (it is the host's resolver). -/
theorem emitWire_under (pod : String) (w w' : PodWire) (h : emitWire pod w = some w') :
    under pod w'.url = true ∧ w' = w := by
  unfold emitWire at h
  split at h
  · rename_i ok
    cases h
    simp only [Bool.and_eq_true] at ok
    exact ⟨ok.1, rfl⟩
  · cases h

/-- Kind: authority. Says: a wire is `https`, or `http` to a host of the local network. -/
theorem emitWire_transport (pod : String) (w w' : PodWire) (h : emitWire pod w = some w') :
    transportOk w'.url = true := by
  unfold emitWire at h
  split at h
  · rename_i ok
    cases h
    simp only [Bool.and_eq_true] at ok
    exact ok.2
  · cases h

/-- The host of a URL and its port (the scheme's default when it has none), and whether the host
is an IP literal (no lookup then). -/
def endpointOf (url : String) : Option (String × Nat × Bool) := do
  let u ← WHATWG.URL.parseUrl url
  let host := u.hostname
  if host.isEmpty then none
  let port := u.port.getD ((WHATWG.URL.defaultPort u.scheme).getD 0)
  return (host, port, (Net.addr? host).isSome)

#guard under "https://pod.example/me/" "https://pod.example/me/foafnaut/bookmarks/a.jsonld"
#guard !under "https://pod.example/me/" "https://pod.example/other/x"
#guard !under "https://pod.example/me/" "https://pod.example.evil/me/x"
#guard !under "https://pod.example/me/" "https://pod.example/mex"
#guard transportOk "https://pod.example/x" && transportOk "http://192.168.1.20:3000/x" &&
  transportOk "http://127.0.0.1:9/x" && !transportOk "http://pod.example/x"
#guard endpointOf "http://127.0.0.1:3000/a" == some ("127.0.0.1", 3000, true)
#guard endpointOf "https://pod.example/a" == some ("pod.example", 443, false)
#guard (emitWire "https://pod.example/me/" { id := 1, method := "GET", url := "https://evil.example/me/" }).isNone

/-! ## The operations of a sync -/

/-- One LWS operation of a sync. `read` with `ours`: merge the pod's copy with this text, then
write the merge (after a 412). `tries`: writes after a 412 so far. -/
inductive Task where
  | list (dir : String)
  | read (path : String) (ours : Option String) (tries : Nat)
  | write (path body etag : String) (tries : Nat)
  deriving Inhabited, Repr

def Task.json : Task → Json
  | .list dir => .object [("list", .string dir)]
  | .read path ours tries => .object ([("read", .string path), ("tries", natJson tries)] ++
      (ours.map fun o => [("ours", Json.string o)]).getD [])
  | .write path body etag tries => .object [("write", .string path), ("body", .string body),
      ("etag", .string etag), ("tries", natJson tries)]

def Task.ofJson (j : Json) : Option Task :=
  match j.getString? "list", j.getString? "read", j.getString? "write" with
  | some dir, _, _ => some (.list dir)
  | _, some path, _ => some (.read path (j.getString? "ours") (jNat j "tries"))
  | _, _, some path => some (.write path (jStr j "body") (jStr j "etag") (jNat j "tries"))
  | _, _, _ => none

/-- Days of history read by a `load`, newest first. -/
def historyDays : Nat := 31
/-- Bookmarks read by a `load`, at most. -/
def maxBookmarks : Nat := 2000
/-- Wires of one sync, at most: the sync ends with what it has after that. -/
def maxWires : Nat := 20000
/-- Writes of one resource after a 412, at most. -/
def maxTries : Nat := 2

/-- The LWS operation of a task (`Op` of the client, as JSON). -/
def Task.op (pod : String) : Task → Json
  | .list dir => .object [("kind", .string "list"), ("url", .string (pod ++ (dir.drop 1).toString))]
  | .read path _ _ => .object [("kind", .string "read"), ("url", .string (pod ++ (path.drop 1).toString)),
      ("accept", .string WebState.mediaType)]
  | .write path body etag _ => .object ([("kind", .string "update"),
      ("url", .string (pod ++ (path.drop 1).toString)), ("body", .string body),
      ("mediaType", .string WebState.mediaType)] ++
      (if etag.isEmpty then [("precondition", .string "ifNoneMatchStar")]
       else [("precondition", .string "ifMatch"), ("tag", .string etag)]))

/-- The client's session: the token for the pod's root only, and https only for an https pod. -/
def session (pod token : String) : Session :=
  { tokens := if token.isEmpty then [] else [{ storage := pod, root := pod, token }]
    requireHttps := pod.startsWith "https://" }

/-! ## The sync state between steps -/

structure Sync where
  pod : String
  token : String := ""
  job : String := ""
  tasks : List Task := []
  current : Option Task := none
  /-- The LWS client's state for `current`. -/
  client : Json := .null
  /-- The client's request that waits for the DNS lookup of its host. -/
  waiting : Option Req := none
  nextId : Nat := 1
  wires : Nat := 0
  got : List WebState.PodEntry := []
  /-- The first fact that made the pod not reachable, else "". -/
  problem : String := ""
  /-- Operations that failed but did not stop the sync (a 404, a refused merge). -/
  skipped : Nat := 0

private def entryJson (e : WebState.PodEntry) : Json :=
  .object [("path", .string e.path), ("body", .string e.body), ("etag", .string e.etag)]

def Sync.json (s : Sync) : Json :=
  .object ([("pod", .string s.pod), ("token", .string s.token), ("job", .string s.job),
    ("tasks", .array (s.tasks.map Task.json)), ("client", s.client),
    ("nextId", natJson s.nextId), ("wires", natJson s.wires),
    ("got", .array (s.got.map entryJson)), ("problem", .string s.problem),
    ("skipped", natJson s.skipped)] ++
    (s.current.map fun t => [("current", t.json)]).getD [] ++
    (s.waiting.map fun r => [("waiting", reqJson r)]).getD [])

def Sync.ofJson (j : Json) : Sync :=
  { pod := jStr j "pod", token := jStr j "token", job := jStr j "job",
    tasks := ((j.getArray? "tasks").getD []).filterMap Task.ofJson
    current := (j.field? "current").bind Task.ofJson
    client := jAny j "client"
    waiting := match j.field? "waiting" with | some r@(.object _) => some (reqOfJson r) | _ => none
    nextId := jNat j "nextId" 1, wires := jNat j "wires"
    got := ((j.getArray? "got").getD []).map fun e =>
      { path := jStr e "path", body := jStr e "body", etag := jStr e "etag" }
    problem := jStr j "problem", skipped := jNat j "skipped" }

/-- What a step gives the host. -/
inductive Out where
  /-- Carry this wire and give the reply to `reply`. -/
  | wire (s : Sync) (w : PodWire)
  /-- The sync ended: the copy takes `result` (`PodCopy.settle`). -/
  | done (result : Json)

/-- The result of a sync, for `PodCopy.settle`: what the pod has now, and the fact about the pod.
No token. -/
def Sync.result (s : Sync) : Json :=
  .object [("job", .string s.job), ("got", .array (s.got.map entryJson)),
    ("reach", .string (if s.problem.isEmpty then "reachable" else s.problem)),
    ("loaded", .bool (s.job == "load" && s.problem.isEmpty)), ("skipped", natJson s.skipped)]

/-- The reason a failed client operation gives Settings: `HTTP <status>`, or the transport's. -/
def problemOf (err : Json) : String :=
  match jStr err "code" with
  | "status" => s!"HTTP {jNat err "status"}"
  -- A 401 that the client could not answer: no login it can do (a typed token only), or the
  -- token was refused.
  | "unauthorized" => "HTTP 401: the pod asks for a login" ++
      (if jNat err "status" == 401 && (err.getString? "reason").isSome then "; it refused the access token" else "")
  | "transport" => "no connection: " ++ jStr err "message" "transport error"
  | "refused" => jStr err "reason"
  | code => code ++ (match err.getString? "reason" with | some r => ": " ++ r | none => "")

/-- The paths that a listing names: members directly in `dir`, of the kind of `dir`, under the
pod address. -/
def membersIn (pod dir : String) (done : Json) : List String :=
  let base := pod ++ (dir.drop 1).toString
  ((done.getArray? "items").getD []).filterMap fun item =>
    match item with
    | .string id =>
      if !id.startsWith base then none else
      let name := (id.drop base.length).toString
      let path := dir ++ name
      if name.isEmpty || name.contains '/' || !WebState.podKind path then none else some path
    | _ => none

/-- The tasks that a listing adds: every bookmark (at most `maxBookmarks`), the newest
`historyDays` days. -/
def readsOf (pod dir : String) (done : Json) : List Task :=
  let paths := membersIn pod dir done
  let paths := if dir == WebState.historyDir then
      ((paths.mergeSort fun a b => decide (b ≤ a)).take historyDays)
    else paths.take maxBookmarks
  paths.map fun p => .read p none 0

/-! ## Steps -/

/-- A failure that is a fact about the pod ends the sync: the rest waits for the next try. -/
def Sync.stop (s : Sync) (err : Json) : Sync :=
  { s with tasks := [], problem := if s.problem.isEmpty then problemOf err else s.problem }

/-- The task's result. -/
def Sync.finished (s : Sync) (res : Json) : Sync :=
  -- The `ETag` field of the answer (field names in any case, RFC 9110 §5.1).
  let header := ((jHeaders res "headers").find? (fun (n, _) => n.toLower == "etag")).map (·.2)
  let etag := jStr (jAny res "report") "etag" (header.getD "")
  match s.current with
  | some (.list dir) => { s with tasks := s.tasks ++ readsOf s.pod dir res }
  | some (.read path ours tries) =>
    let text := jStr (jAny (jAny res "report") "body") "text" (jStr res "body")
    let got := s.got ++ [({ path := path, body := text, etag := etag } : WebState.PodEntry)]
    match ours with
    | none => { s with got := got }
    | some mine =>
      -- After a 412: the merge of this device's change and the pod's copy goes to the pod.
      let merged := WebState.merge path mine text
      if merged == text then { s with got := got }
      else { s with got := got, tasks := .write path merged etag tries :: s.tasks }
  | some (.write path body _ _) =>
    { s with got := s.got ++ [({ path := path, body := body, etag := etag } : WebState.PodEntry)] }
  | none => s

/-- What one action of the LWS client gives: a wire for the host, or a state that goes on with
the next task. -/
inductive Next where
  | out (o : Out)
  | next (s : Sync)

/-- One action of the LWS client. -/
def onAction (s : Sync) : Action → Next
  | .fetch r =>
    if s.wires ≥ maxWires then .out (.done { s with problem := "the sync made too many requests" }.result) else
    match endpointOf r.url with
    | none => .next (s.stop (.object [("code", .string "refused"), ("reason", .string "the pod address has no host")]))
    | some (_, _, literal) =>
      let id := s.nextId
      let w : PodWire := if literal then
          { id := id, method := r.method, url := r.url, headers := r.headers, body := r.body }
        else { id := id, method := "", url := r.url, resolve := true }
      match emitWire s.pod w with
      | none => .next (s.stop (.object [("code", .string "refused"),
          ("reason", .string ("refused: " ++ r.url ++ " is not under the pod address, or is not https"))]))
      | some w =>
        .out (.wire { s with
          nextId := id + 1, wires := s.wires + 1, waiting := if literal then none else some r } w)
  | .done res => .next (s.finished res)
  | .fail err =>
    let status := jNat err "status"
    match s.current with
    | some (.write path body _ tries) =>
      if status == 412 && tries < maxTries then
        .next { s with tasks := .read path (some body) (tries + 1) :: s.tasks }
      else .next (s.stop err)
    | some (.list _) | some (.read _ none _) =>
      -- A container or a resource that is not there is no problem.
      if status == 404 then .next s else .next (s.stop err)
    | _ => .next (s.stop err)

/-- Starts the next task, or ends the sync. Each round takes a task off the list or ends, and
`fuel` bounds the rounds (the tasks of a sync plus `maxWires`). -/
def nextTask : Nat → Sync → Out
  | 0, s => .done s.result
  | fuel + 1, s =>
    match s.tasks with
    | [] => .done { s with current := none, client := .null }.result
    | t :: rest =>
      let s := { s with tasks := rest, current := some t, waiting := none }
      match opOfJson (t.op s.pod) with
      | .error why => nextTask fuel { s with
          skipped := s.skipped + 1, problem := if s.problem.isEmpty then why else s.problem }
      | .ok op =>
        let (cs, action) := start noCrypto op (session s.pod s.token)
        match onAction { s with client := stateJson cs } action with
        | .out o => o
        | .next s => nextTask fuel s

/-- Starts a sync: `job` is `load` or `flush` (`PodCopy.due`). -/
def begin (copy : WebState.PodCopy) (job token : String) : Out :=
  let tasks := if job == "load" then [Task.list WebState.bookmarksDir, Task.list WebState.historyDir,
      Task.read WebState.feedsPath none 0]
    else (copy.entries.filter (·.queued)).map fun e => Task.write e.path e.body e.etag 0
  let s : Sync := { pod := copy.pod, token := token, job := job, tasks := tasks }
  nextTask (tasks.length + maxWires) s

private def resume (fuel : Nat) : Next → Out
  | .out o => o
  | .next s => nextTask fuel s

/-- The host's reply to the last wire: `{addresses}` for a DNS lookup; `{status, statusText,
headers, bodyBase64}` for an exchange (status 0: the exchange failed; `error`: the host's fact). -/
def reply (s : Sync) (r : Json) : Out :=
  let fuel := s.tasks.length + maxWires
  match stateOfJson s.client with
  | .error why => .done { s with problem := "invalid sync state: " ++ why }.result
  | .ok cs =>
  match s.waiting with
  | some req =>
    -- The DNS answer: the exchange goes to the first address.
    let addresses := ((r.getArray? "addresses").getD []).filterMap fun a =>
      match a with | .string t => some t | _ => none
    match addresses with
    | [] =>
      let (cs, action) := step noCrypto cs (.transportError "the pod's name has no address")
      resume fuel (onAction { s with client := stateJson cs, waiting := none } action)
    | address :: _ =>
      match endpointOf req.url with
      | none => .done { s with problem := "the pod address has no host" }.result
      | some (_, port, _) =>
        let w : PodWire := {
          id := s.nextId, method := req.method, url := req.url, headers := req.headers
          body := req.body, address := address, port := port }
        match emitWire s.pod w with
        | none => .done { s with problem := "refused: not under the pod address" }.result
        | some w => .wire { s with nextId := s.nextId + 1, wires := s.wires + 1, waiting := none } w
  | none =>
    let event : Event := if jNat r "status" == 0 then
        .transportError (jStr r "error" "no connection")
      else .response (respOfJson r)
    let (cs, action) := step noCrypto cs event
    resume fuel (onAction { s with client := stateJson cs } action)

def Out.json : Out → Json
  | .wire s w => .object [("sync", s.json), ("wire", w.json)]
  | .done result => .object [("done", result)]

/-! ## Where the token is kept -/

/-- Where the host keeps the pod's access token. iOS and the macOS desktop: the Keychain. Android:
a file in the app's private storage; the Linux desktop: a file of the browser profile directory
(mode 0600). Both files are a risk (`Risk.podTokenInPlainFile`): the Android host has no Keystore
code and the Linux desktop has no keyring code yet
(https://github.com/danbri/factoidal-core/issues/1504). -/
inductive TokenStore where
  | keychain
  | plainFile (accepted : Risk.Accepted .podTokenInPlainFile)

/-- The store of a platform. Android: the coordinator's choice under the owner goal of 2026-12-07
(`CLAUDE.md`, "Goal: mobile Foafnaut browsers on iOS and Android, with LWS pods"); the token form
of Settings says where the token is kept before the person saves one, so saving it is the
person's choice. -/
def tokenStore (platform : String) : TokenStore :=
  -- Another platform gets `keychain`: a host with no keychain then refuses to keep the token,
  -- so no plain file is written for a platform that this list does not name.
  if platform == "android" || platform == "linux" then .plainFile (Risk.dangerouslyAccept .podTokenInPlainFile)
  else .keychain

def TokenStore.name : TokenStore → String
  | .keychain => "keychain"
  | .plainFile _ => "file"

/-! ## Ops -/

def ops : List String := ["podSync", "podDue", "podSettle", "podTokenStore"]

private def num (n : Nat) : Json := .number (toString n)

/-- The fact about the pod after a sync that the browser did not make because the host is in Tor
mode (`podSync` with `tor: true`). The host's carrier of pod syncs has no Tor route, so a sync in
Tor mode is not made: a direct request would show the person's IP address to the pod
(https://github.com/danbri/factoidal-core/issues/1524). The copy keeps its queued changes
(`PodCopy.settle` counts it as a failure). -/
def torRefused : String := "not made while Tor is on"

/-- The result of a sync in Tor mode: nothing read or written. -/
def torResult (job : String) : Json :=
  .object [("job", .string job), ("got", .array []), ("reach", .string torRefused),
    ("loaded", .bool false), ("skipped", natJson 0)]

/-- One step of `podSync`: in Tor mode (`tor`) the sync ends with `torResult` and no wire;
else `begin` or `reply`. -/
def stepOut (tor : Bool) (request : Json) : Except String Out :=
  match jStr request "action" with
  | "begin" =>
    let copy := WebState.PodCopy.ofText (jStr request "pod")
    let job := jStr request "job"
    if tor then .ok (.done (torResult job)) else
    if copy.pod.isEmpty then .error "podSync: no pod address" else
    if job != "load" && job != "flush" then .error "podSync: the job is load or flush" else
    .ok (begin copy job (jStr request "token"))
  | "reply" =>
    if tor then .ok (.done (torResult (jStr (jAny request "sync") "job"))) else
    .ok (reply (Sync.ofJson (jAny request "sync")) (jAny request "reply"))
  | _ => .error "podSync: the action is begin or reply"

/-- Kind: privacy invariant. Says: while the host is in Tor mode, no step of `podSync` gives a
wire: the answer is a `done` result or an error. Does not say: that the host sends `tor: true`
when its Tor setting is on (the host is tested), or anything about page loads. -/
theorem stepOut_tor_no_wire (request : Json) (s : Sync) (w : PodWire) :
    stepOut true request ≠ .ok (.wire s w) := by
  unfold stepOut
  split <;> simp

#print axioms stepOut_tor_no_wire

/-- `podSync`: `{action:"begin", pod, job, token}` or `{action:"reply", sync, reply}`, each with
`tor` (the host's Tor mode; absent is direct mode). The answer
is `{sync, wire}` (carry the wire, then `reply` with the same `sync`) or `{done}`.
`podDue`: `{pod, now}` gives `{job, waitMs}`. `podSettle`: `{pod, result, now}` gives `{pod}`.
`podTokenStore`: `{platform}` gives `{store}` (`keychain` or `file`). -/
def op (name : String) (request : Json) : Except String (Option String) := do
  if name == "podSync" then
    let out ← stepOut (request.field? "tor" == some (.bool true)) request
    return some out.json.toString
  if name == "podDue" then
    let (job, wait) := (WebState.PodCopy.ofText (jStr request "pod")).due (jNat request "now")
    return some (Json.object [("job", .string job), ("waitMs", num wait)]).toString
  if name == "podSettle" then
    let copy := WebState.PodCopy.ofText (jStr request "pod")
    let result := jAny request "result"
    let got := ((result.getArray? "got").getD []).map fun e =>
      ({ path := jStr e "path", body := jStr e "body", etag := jStr e "etag" } : WebState.PodEntry)
    let next := copy.settle got (jStr result "reach") (result.field? "loaded" == some (.bool true)) (jNat request "now")
    return some (Json.object [("pod", .string next.text), ("reach", .string next.reach),
      ("queued", num next.queuedCount)]).toString
  if name == "podTokenStore" then
    return some (Json.object [("store", .string (tokenStore (jStr request "platform")).name)]).toString
  return none

/-! ## Checks with a pod that answers in Lean -/

private def resp (status : Nat) (headers : List (String × String)) (body : String := "") : Json :=
  .object [("status", num status), ("headers", headersJson headers),
    ("bodyBase64", .string (LWS.Base64.encode body.toUTF8))]

private def wireOf (o : Out) : Option (Sync × Json) :=
  match o with | .wire s w => some (s, w.json) | .done _ => none

-- A flush to a pod on an IP address: one PUT, If-None-Match: *, the token, then done.
#guard
  let copy : WebState.PodCopy := { pod := "http://127.0.0.1:3000/me/", loaded := true }
  let path := WebState.bookmarkPath "https://a.test/"
  let copy := (copy.record path "{\"@type\":\"BookmarkAction\"}" 1).toOption.getD copy
  match wireOf (begin copy "flush" "tok") with
  | some (s, w) =>
    jStr w "method" == "PUT" && jStr w "url" == "http://127.0.0.1:3000/me" ++ path &&
      (jHeaders w "headers").lookup "Authorization" == some "Bearer tok" &&
      (jHeaders w "headers").lookup "If-None-Match" == some "*" &&
      match reply s (resp 201 [("ETag", "\"e1\"")]) with
      | .done r => jStr r "reach" == "reachable" &&
          ((r.getArray? "got").getD []).map (jStr · "etag") == ["\"e1\""] &&
          !(r.toString.contains "tok\"")
      | _ => false
  | none => false

-- A name is looked up first; the exchange goes to the address that the lookup gave.
#guard
  let copy : WebState.PodCopy := { pod := "https://pod.example/me/", loaded := true }
  let copy := (copy.record (WebState.bookmarkPath "u") "{}" 1).toOption.getD copy
  match wireOf (begin copy "flush" "") with
  | some (s, w) =>
    w.getBool? "resolve" == some true && jStr w "method" == "" &&
      match wireOf (reply s (.object [("addresses", .array [.string "203.0.113.5"])])) with
      | some (_, w2) => jStr w2 "address" == "203.0.113.5" && jNat w2 "port" == 443 &&
          jStr w2 "method" == "PUT" && (jHeaders w2 "headers").lookup "Authorization" == none
      | none => false
  | none => false

#guard problemOf (.object [("code", .string "unauthorized"), ("status", .number "401")]) ==
  "HTTP 401: the pod asks for a login"

-- Tor mode: begin and reply end the sync with no wire; the copy then shows the reason.
#guard
  let copy : WebState.PodCopy := { pod := "https://pod.example/me/", loaded := true }
  let copy := (copy.record (WebState.bookmarkPath "u") "{}" 1).toOption.getD copy
  let req := fun (tor : Bool) => Json.object [("action", .string "begin"), ("pod", .string copy.text),
    ("job", .string "flush"), ("token", .string "tok"), ("tor", .bool tor)]
  (match op "podSync" (req true) with
   | .ok (some text) => !text.contains "\"wire\"" && text.contains torRefused && !text.contains "tok\""
   | _ => false) &&
  (match op "podSync" (req false) with
   | .ok (some text) => text.contains "\"wire\""
   | _ => false) &&
  (match stepOut true (.object [("action", .string "reply"), ("sync", (Sync.json { pod := copy.pod, job := "flush" })),
      ("reply", .object [("addresses", .array [.string "203.0.113.5"])])]) with
   | .ok (.done r) => jStr r "reach" == torRefused
   | _ => false) &&
  (copy.settle [] torRefused false 5).queuedCount == 1

-- A redirect is not followed: the write ends, the pod is not reachable, no wire to the target.
#guard
  let copy : WebState.PodCopy := { pod := "http://127.0.0.1:3000/me/", loaded := true }
  let copy := (copy.record (WebState.bookmarkPath "u") "{}" 1).toOption.getD copy
  match wireOf (begin copy "flush" "tok") with
  | some (s, _) =>
    match reply s (resp 307 [("Location", "https://evil.example/steal")]) with
    | .done r => jStr r "reach" == "HTTP 307" && ((r.getArray? "got").getD []).isEmpty
    | .wire _ _ => false
  | none => false

-- A 412 reads the pod's copy, merges, and writes the merge with the pod's tag.
#guard
  let pod := "http://127.0.0.1:3000/me/"
  let path := WebState.historyPath 0
  let ours := (WebState.historyDoc "1970-01-01" ["{\"a\":1}"]).toString
  let theirs := (WebState.historyDoc "1970-01-01" ["{\"b\":2}"]).toString
  let copy : WebState.PodCopy := { pod, loaded := true }
  let copy := (copy.record path ours 1).toOption.getD copy
  match wireOf (begin copy "flush" "") with
  | some (s, _) =>
    match wireOf (reply s (resp 412 [])) with
    | some (s, w) =>
      jStr w "method" == "GET" &&
      match wireOf (reply s (resp 200 [("Content-Type", "application/ld+json"), ("ETag", "\"t2\"")] theirs)) with
      | some (s, w) =>
        jStr w "method" == "PUT" && (jHeaders w "headers").lookup "If-Match" == some "\"t2\"" &&
          (String.fromUTF8? (LWS.Base64.decode? (jStr w "bodyBase64") |>.getD ByteArray.empty)) ==
            some (WebState.merge path ours theirs) &&
          match reply s (resp 204 [("ETag", "\"t3\"")]) with
          | .done r => jStr r "reach" == "reachable"
          | _ => false
      | none => false
    | none => false
  | none => false

-- A load lists both containers, reads the list of feeds, and reads the members that are bookmarks or days.
#guard
  let pod := "http://127.0.0.1:3000/me/"
  match wireOf (begin { pod } "load" "") with
  | some (s, w) =>
    jStr w "url" == pod ++ "foafnaut/bookmarks/" &&
    let listing := "{\"items\":[{\"id\":\"" ++ pod ++ "foafnaut/bookmarks/abc.jsonld\",\"type\":\"DataResource\"}," ++
      "{\"id\":\"" ++ pod ++ "foafnaut/bookmarks/sub/\",\"type\":\"Container\"}]}"
    match wireOf (reply s (resp 200 [("Content-Type", "application/lws+json")] listing)) with
    | some (s, w) =>
      -- The history container is missing: no problem.
      jStr w "url" == pod ++ "foafnaut/history/" &&
      match wireOf (reply s (resp 404 [])) with
      | some (s, w) =>
        -- The list of feeds is missing too: no problem.
        jStr w "url" == pod ++ "foafnaut/feeds.jsonld" &&
        match wireOf (reply s (resp 404 [])) with
        | some (s, w) => jStr w "url" == pod ++ "foafnaut/bookmarks/abc.jsonld" &&
          match reply s (resp 200 [("Content-Type", "application/ld+json"), ("ETag", "\"b\"")] "{}") with
          | .done r => r.field? "loaded" == some (.bool true) &&
              ((r.getArray? "got").getD []).map (jStr · "path") == ["/foafnaut/bookmarks/abc.jsonld"]
          | _ => false
        | none => false
      | none => false
    | none => false
  | none => false

#guard (tokenStore "ios").name == "keychain" && (tokenStore "android").name == "file"
#guard (tokenStore "macos").name == "keychain" && (tokenStore "linux").name == "file" &&
  (tokenStore "").name == "keychain"

#print axioms emitWire_under
#print axioms emitWire_transport

end WebPod
