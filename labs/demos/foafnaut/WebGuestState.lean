import WebState
import WebLegacyProfile
import Wasm.Ops.NativeGuestClient

/-! The privileged browser-state adapter to the private LWS client.
It supplies the existing browser-state plans to the same typed client
used with an LWS server. There is no request from a page and no listener. -/

namespace WebGuestState
open L4Factoidal
open L4Factoidal.JSON
open L4Factoidal.LWS
open NativeGuestClient (Profile Completed)
open Client.PrivateLoopback (base)

private def urlOf (path : String) : String :=
  base ++ (path.drop 1).toString

/-- Accept only direct data-resource members named by the browser state model.
The private transport supplies the exact logical origin. -/
def listedPath (parent url : String) : Option String := do
  let path ← Client.PrivateLoopback.target? url
  if (path.startsWith parent && WebState.kindOf path != .other &&
      !((path.drop parent.length).toString.contains '/')) then some path else none

/-- Safety theorem.
Says: A listing entry at another authority cannot become a profile path.
Does not say: Which listing has been supplied by the storage host. -/
theorem listedPath_rejects_other_authority (parent url : String)
    (h : (Syntax.parseIri url).authority ≠ some Client.PrivateLoopback.authority) :
    listedPath parent url = none := by
  simp [listedPath, Client.PrivateLoopback.target?, h]

#print axioms listedPath_rejects_other_authority

#guard listedPath WebState.root (urlOf WebState.settingsPath) == some WebState.settingsPath
#guard listedPath WebState.root (urlOf (WebState.bookmarkPath "https://example.org/")) == none
#guard listedPath WebState.bookmarksDir (urlOf "/foafnaut/bookmarks/../settings.jsonld") == none

private def status (report : Json) : Option Nat :=
  report.field? "status" >>= fun
    | .number n => n.toNat?
    | _ => none

private def operation (profile : Profile) (seconds : Nat) (op : Client.Op)
    (allowNotFound : Bool := false) : IO (Option Completed) := do
  match ← NativeGuestClient.run profile op seconds with
  | .done value => return some value
  | .failed report =>
    if allowNotFound && status report == some 404 then return none
    throw (IO.userError s!"Guest {op.kind} refused ({(status report).getD 0})")

private def read (profile : Profile) (seconds : Nat) (path : String) : IO (Option HTTP.Response) := do
  unless WebState.kindOf path != .other do throw (IO.userError "unknown browser state resource")
  let some result ← operation profile seconds { kind := "read", url := urlOf path } true |
    return none
  let some response := result.resource | throw (IO.userError "Guest resource response missing")
  return some response

private def utf8Body (response : HTTP.Response) : IO String := do
  unless response.content.size ≤ WebState.profileMaxBytes do
    throw (IO.userError "Guest profile resource exceeds its byte limit")
  let some body := String.fromUTF8? response.content | throw (IO.userError "Guest resource is not UTF-8")
  return body

/-- Load only the model's direct resources. LWS follows pagination through
its ordinary client; the profile checks its own retained byte and item limits. -/
def resources (profile : Profile) (seconds : Nat) : IO (List (String × String)) := do
  let mut found := []
  let mut total := 0
  let mut count := 0
  let mut seen : Std.HashSet String := {}
  for parent in WebState.containers do
    let some result ← operation profile seconds { kind := "list", url := urlOf parent } true |
      continue
    let some members := result.report.getArray? "members" |
      throw (IO.userError "Guest profile listing has no members")
    for member in members do
      unless member.getString? "type" == some "DataResource" do continue
      let some path := (member.getString? "id").bind (listedPath parent) | continue
      if seen.contains path then continue
      if count ≥ 4096 then throw (IO.userError "Guest profile exceeds its resource limit")
      seen := seen.insert path
      count := count + 1
      let some response ← read profile seconds path | continue
      total := total + response.content.size
      if total > WebState.profileMaxBytes then
        throw (IO.userError "Guest profile exceeds its byte limit")
      let body ← utf8Body response
      found := (path, body) :: found
  return found.reverse

private def get (j : Json) (key : String) : IO String := do
  let some value := j.getString? key | throw (IO.userError s!"Guest plan lacks {key}")
  return value

private def ensureParent (profile : Profile) (seconds : Nat) (container : Json) : IO Unit := do
  let url ← get container "url"
  if (← operation profile seconds { kind := "head", url } true).isSome then return
  let parent ← get container "parent"
  let slug ← get container "slug"
  let some result ← operation profile seconds { kind := "create", url := parent, slug, container := true } |
    throw (IO.userError "Guest container was not created")
  unless result.report.getString? "location" == some url do
    throw (IO.userError "Guest created a different container")

private def create (profile : Profile) (seconds : Nat) (plan : Json) (bytes : ByteArray) : IO Unit := do
  let some containers := plan.getArray? "containers" | throw (IO.userError "Guest plan has no containers")
  for container in containers do ensureParent profile seconds container
  let url ← get plan "url"
  let parent ← get plan "parent"
  let slug ← get plan "slug"
  let some result ← operation profile seconds {
    kind := "create", url := parent, slug, mediaType := WebState.mediaType, body := bytes } |
    throw (IO.userError "Guest profile resource was not created")
  unless result.report.getString? "location" == some url do
    throw (IO.userError "Guest created a different profile resource")

private def plan (operation : String) (request : Json) (current : Option String) : IO Json := do
  let .object fields := request | throw (IO.userError "invalid browser state request")
  let fields := fields.filter (fun (key, _) => key != "base" && key != "current")
  let fields := ("base", Json.string base) :: fields
  let fields := current.elim fields (fun body => ("current", Json.string body) :: fields)
  match WebState.op operation (.object fields) with
  | .ok (some plan) =>
    let some json := parseJson? plan | throw (IO.userError "invalid browser state plan")
    return json
  | .ok none => throw (IO.userError "unknown browser state operation")
  | .error error => throw (IO.userError error)

private def store (profile : Profile) (seconds : Nat) (path body : String)
    (old : Option HTTP.Response) : IO Unit := do
  let bytes := body.toUTF8
  unless bytes.size ≤ WebState.profileMaxBytes do
    throw (IO.userError "Guest profile resource exceeds its byte limit")
  match old with
  | none => create profile seconds (WebState.writePlan base path) bytes
  | some previous =>
    if previous.content == bytes then return
    let some (_, tag) := previous.headers.find? (fun pair => pair.1 == "etag") |
      throw (IO.userError "Guest resource has no ETag")
    discard <| operation profile seconds {
      kind := "update", url := urlOf path, body := bytes, mediaType := WebState.mediaType,
      precondition := "ifMatch", tag, retry412 := 0 }

/-- Apply a normal browser-state write. The profile owns the file lease;
an unexpected 412 returns a failure to the caller for explicit reread. -/
def record (profile : Profile) (seconds : Nat) (op : String) (request : Json) : IO Unit := do
  unless ["stateVisit", "stateBookmark", "stateUnbookmark", "stateSettings", "stateSession"].contains op do
    throw (IO.userError "unsupported Guest browser state operation")
  let first ← plan op request none
  if first.getBool? "skip" == some true then return
  let path ← get first "path"
  let old ← read profile seconds path
  let current ← old.mapM utf8Body
  let write ← plan op request current
  unless write.getString? "path" == some path && write.getString? "url" == some (urlOf path) do
    throw (IO.userError "Guest browser state plan changed its resource")
  let body ← get write "body"
  store profile seconds path body old

/-- Page generation and profile reads use the same existing WebState op.
Neither the logical storage address nor its credentials reach the page. -/
def render (profile : Profile) (seconds : Nat) (page : String) : IO String := do
  let rows ← resources profile seconds
  let inputs := rows.map fun (path, body) =>
    Json.object [("path", .string path), ("body", .string body)]
  let request := Json.object [("page", .string page),
    ("resources", .array inputs), ("localProfile", .bool true)]
  match WebState.op "statePage" request with
  | .ok (some answer) => return answer
  | .ok none => throw (IO.userError "Guest browser state page is unavailable")
  | .error error => throw (IO.userError error)

private def checked : Except String α → IO α
  | .ok value => pure value
  | .error error => throw (IO.userError error)

/-- Native-only export. The C bridge builds these closures from a live, leased
host table. Nothing in the page-facing renderer constructs that table. -/
@[export web_guest_state_open_lean]
def openNative (read : String → Nat → IO (Option ByteArray))
    (apply : Array NativeGuestPod.CallbackRow → ByteArray → IO Unit)
    (entropy : Nat → IO ByteArray) (seeds : ByteArray) (seconds : UInt64) : IO Profile := do
  unless seeds.size == 160 do throw (IO.userError "Guest seed region has the wrong size")
  let material ← checked (NativeGuestPod.newGuestMaterial (seeds.extract 0 64) (seeds.extract 64 96))
  let issuer ← checked (NativeGuestClient.newIssuerKeys (seeds.extract 96 160) seconds.toNat)
  let host : NativeGuestPod.FileHost :=
    { read, apply := fun plan => apply (plan.ops.map NativeGuestPod.callbackRow) plan.bytes, entropy }
  NativeGuestClient.openProfile host material issuer seconds.toNat

private def readNative (profile : Profile) (seconds : Nat) : IO String := do
  let rows ← resources profile seconds
  let entries := rows.map fun (path, body) => Json.object [("path", .string path), ("body", .string body)]
  let some response ← checked (WebState.op "stateRead" (.object
    [("resources", .array entries)])) |
    throw (IO.userError "Guest state read is unavailable")
  return response

private def profileObject (request : Json) (rows : List (String × String)) : IO Json := do
  let .object fields := request | throw (IO.userError "Guest transaction must be an object")
  let fields := fields.filter (fun (key, _) => key != "snapshot")
  let input := Json.object (("snapshot", .string (WebState.profileSnapshot rows)) :: fields)
  let response ← checked (WebState.profileTransaction input)
  let some answer := parseJson? response | throw (IO.userError "invalid Guest profile response")
  return answer

private def plannedWrite (answer : Json) : IO (Option (String × String)) := do
  let some snapshot := answer.getString? "snapshot" | return none
  let rows ← checked (WebState.readProfile snapshot)
  match rows with
  | [row] => return some row
  | _ => throw (IO.userError "Guest transaction did not choose one resource")

/-- Use the original profile transaction to select a write path and decide the
new body. The Guest lease is exclusive; the write still uses the read ETag. -/
def transact (profile : Profile) (seconds : Nat) (request : Json) : IO String := do
  let action := (request.getString? "action").getD ""
  let page := (request.getString? "page").getD ""
  if action == "show" then return ← render profile seconds page
  if action == "read" then
    return (← profileObject request (← resources profile seconds)).toString
  if action == "desktopSettingsRead" || action == "themeRead" then
    let setting ← read profile seconds WebState.settingsPath
    let rows ← match setting with
      | none => pure []
      | some response => do return [(WebState.settingsPath, ← utf8Body response)]
    return (← profileObject request rows).toString
  let first ← profileObject request []
  let some (path, _) ← plannedWrite first | return first.toString
  let old ← read profile seconds path
  let current ← match old with
    | none => pure []
    | some response => do return [(path, ← utf8Body response)]
  let answer ← profileObject request current
  let some snapshot := answer.getString? "snapshot" |
    throw (IO.userError "Guest transaction lost its planned write")
  let rows ← checked (WebState.readProfile snapshot)
  let some body := rows.lookup path | throw (IO.userError "Guest transaction changed its resource")
  unless rows.length == 1 do throw (IO.userError "Guest transaction added an unexpected resource")
  store profile seconds path body old
  let .object fields := answer | throw (IO.userError "invalid Guest profile transaction response")
  let fields := fields.filter (fun (key, _) => !["snapshot", "source", "title"].contains key)
  if page.isEmpty then return (Json.object fields).toString
  let shown ← render profile seconds page
  let some (.object pageFields) := parseJson? shown | throw (IO.userError "invalid Guest page response")
  return (Json.object (fields ++ pageFields)).toString

/-- The existing snapshot grammar validates every path and body before the
first mutation. Writes are individually durable. Repeating an interrupted
import merges again; this never deletes or rewrites the source snapshot. -/
@[export web_guest_state_import_lean]
def importNative (profile : Profile) (source : String) (seconds : UInt64) : IO Unit := do
  let rows ← checked (WebState.readProfile source)
  for (path, incoming) in rows do
    let old ← read profile seconds.toNat path
    let body ← match old with
      | none => pure incoming
      | some response => do return WebState.merge path incoming (← utf8Body response)
    store profile seconds.toNat path body old

/-- Import an explicitly opened offline Deno pod into the sealed Guest
profile. The caller leases the source read-only, checks its generation
before writes, and excludes active legacy writers. Every destination write
uses the ordinary private LWS operation and its checked precondition. -/
def importDeno (profile : Profile) (seconds : Nat)
    (readSource : String → Nat → IO (Option ByteArray)) (checkSource : IO Unit)
    (key : Option String) : IO Nat := do
  let exported ← WebLegacyProfile.readOffline readSource key
  let current ← resources profile seconds
  let rows ← checked (WebLegacyProfile.planGuestImport exported current)
  checkSource
  for (path, body) in rows do
    let old ← read profile seconds path
    store profile seconds path body old
  return rows.length

/-- The old writer exclusively creates the same file before opening its
storage. Its normal live-holder rule refuses to open the directory while
the importing process owns that file. -/
@[export web_guest_state_import_deno_lean]
def importDenoNative (profile : Profile) (takeLease : String → String → IO Unit)
    (readSource : String → Nat → IO (Option ByteArray)) (checkSource : IO Unit)
    (key : Option String) (host token : String) (pid seconds : UInt64) : IO UInt64 := do
  unless pid > 0 && !host.isEmpty && !token.isEmpty do
    throw (IO.userError "legacy profile lease has invalid process identity")
  let claim : DirLock.Holder := {
    pid := pid.toNat, command := "foafnaut-import-legacy-pod",
    started := WebState.isoOf (1000 * seconds.toNat), host, token }
  takeLease DirLock.lockFile (DirLock.contentsOf claim)
  return (← importDeno profile seconds.toNat readSource checkSource key).toUInt64

/-- The private C call exposes only browser-state operations. It cannot
accept a raw LWS method, authority, token or host callback from JSON. -/
@[export web_guest_state_call_lean]
def callNative (profile : Profile) (input : String) (seconds milliseconds : UInt64) : IO String := do
  let some request := parseJson? input | throw (IO.userError "invalid Guest state request")
  let .object fields := request | throw (IO.userError "Guest state request must be an object")
  if (fields.map Prod.fst).eraseDups.length != fields.length then
    throw (IO.userError "duplicate Guest state request field")
  let op := (request.getString? "op").getD ""
  if op == "stateRead" then return ← readNative profile seconds.toNat
  if op == "statePage" then return ← render profile seconds.toNat ((request.getString? "page").getD "")
  if op == "stateSnapshot" then
    let rows ← resources profile seconds.toNat
    let snapshot := WebState.profileSnapshot rows
    unless snapshot.utf8ByteSize ≤ WebState.profileMaxBytes do
      throw (IO.userError "Guest profile snapshot exceeds its byte limit")
    return (Json.object [("snapshot", .string snapshot)]).toString
  let fields := fields.filter (fun (key, _) => key != "now")
  let stamped := Json.object (("now", .number (toString milliseconds.toNat)) :: fields)
  if op == "stateProfile" then return ← transact profile seconds.toNat stamped
  record profile seconds.toNat op stamped
  return "{}"

@[export web_guest_state_close_lean]
def closeNative (profile : Profile) : IO Unit :=
  NativeGuestClient.close profile

end WebGuestState
