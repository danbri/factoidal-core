/-
Wasm.Ops.Lws — LWS storage handles: open a storage, step requests through
it, close it.

  lwsOpen(configJson)
    -> {"ok":true,"handle":"lws1","root":"/"} | {"ok":false,"error":"…"}
  lwsStep(handle, requestJson)
    -> {"ok":true,"response":{"status":N,"headers":[[n,v],…],"body":"…"}}
  lwsClose(handle)
    -> {"ok":true}
  lwsDelivered(handle, {id, status, now?})
    -> {"ok":true,"changed":B,"retry"?:{"delivery":{…},"after":SECONDS}}
  lwsFlush(handle, {now?})
    -> {"ok":true,"changed":B,"deliveries"?:[…],"wake"?:SECONDS}
  lwsEgress(handle, {url, addresses})
    -> {"ok":true,"host":H,"address":A} | {"ok":true,"refused":"…"}

Every delivery (webhook inbox, access-request and grant inbox, controller
inbox) passes `lwsEgress` just before the host makes it (issue 1126). A
delivery document carries `resolve: H` when its URL host is a name: the host
resolves `H` then, passes every address, and connects to the address the
answer names, or reports `{id, status: 0, refused: true}` to `lwsDelivered`
(`Notifications.egressOf`, `Notifications.deliveries_pinned`).

`lwsStep` may answer `{"ok":true,"resolve":{"host":H}}`: the engine needs
the addresses of a webhook inbox host (`Notifications.resolveNeeded?`,
issue 915). The host resolves `H` and steps the request again with the
member `resolved: [{host, addresses}]`; Lean decides what they mean
(`InboxGuard.loops`). An answer may carry `"wake": SECONDS`: deliveries
wait for a rate-limit window (`Notifications.nextWake`), and the host calls
`lwsFlush` after that many seconds.

A storage kept in files (`"storage": "files"`, issue 918) starts with
`lwsLoad` and writes with `lwsPersist`. Stage 2: `lwsStep` may answer
`{"ok":true,"read":[PATH,…]}`, the body files the step needs
(`Bodies.bodiesNeeded`); the host passes them to `lwsRead`
(`Files.readBodies` checks them) and steps the same request again.

A request document may carry `random` (base64, at least 16 bytes from the
host's random source): the name of an ANTICIPATORY AND UNSTABLE search
results resource, when the configuration says `"searchResults": true`
(`L4Factoidal.LWS.SearchResults`, issue 922).

`lwsStep` also answers `"deliveries":[{id,url,headers,body},…]` when the
step causes notifications (`L4Factoidal.LWS.Notifications`): the host POSTs
each one exactly as given and reports the status to `lwsDelivered`.

The JSON contract is `docs/lws-solid-conformance.md` § "wasm ABI"; the Node
hosts under `npm/factoidal/lws/` code against that section.

State lives HERE, in `Wasm/*`, exactly as `Wasm/Ops/Handles.lean` and
`Wasm/Ops/StoreHandles.lean` hold theirs: the protocol modules under
`L4Factoidal/LWS/` stay pure, and `L4Factoidal.LWS.Operations.step` is a
total function from a request and a state to a response and a state. This
module holds the state in an `IO.Ref`, so the operations are reachable only
through `L4Wasm.callIO`.

The clock is part of the state, not a call into a real clock. `lwsOpen`
takes `now` (seconds since the Unix epoch) and every mutation advances it by
one second; a request document may carry its own `now` to set it, which is
what a host with a real clock does.
-/
import Std.Data.HashMap
import Wasm.Ops.Support
import L4Factoidal.LWS.Operations
import L4Factoidal.LWS.Snapshot
import L4Factoidal.LWS.SnapshotSeal
import L4Factoidal.LWS.Authorization
import L4Factoidal.LWS.Notifications
import L4Factoidal.LWS.Search
import L4Factoidal.LWS.AccessGrants
import L4Factoidal.LWS.SearchResults
import L4Factoidal.LWS.MerkleHttp
import L4Factoidal.LWS.MoveRedirect
import L4Factoidal.LWS.FileLayout
import L4Factoidal.LWS.Cors
import L4Factoidal.LWS.Handler
import L4Factoidal.HTTP.LocalGuard
import L4Factoidal.LWS.DirLock
import L4Factoidal.LWS.RootAclInstall
import L4Factoidal.LWS.NoLockout
import L4Factoidal.JOSE.Base64Url
import L4Factoidal.Crypto.P256Native
import L4Factoidal.Crypto.RsaNative
import L4Factoidal.Crypto.Ed25519

namespace L4Wasm.Ops

open L4Factoidal.JSON
open L4Factoidal.LWS
open L4Factoidal.HTTP (Request Response)

/-! ## Reading the JSON contract -/

/-- The content of a request document as bytes, or `none` for text in
`body`. See `requestOfJson`. -/
def requestBytes (j : Json) (blob : Option ByteArray) : Except String (Option ByteArray) :=
  match blob, j.getString? "bodyBase64" with
  | some b, none =>
      if (j.field? "body").isSome then
        .error "request: a request with a byte region carries no \"body\" member"
      else .ok (some b)
  | some _, some _ =>
      .error "request: a request with a byte region carries no \"bodyBase64\" member"
  | none, some t =>
      match Base64.decode? t with
      | some b => .ok (some b)
      | none => .error "request: member \"bodyBase64\" is not base64"
  | none, none => .ok none

/-- Decode a request document: `{method, target, headers, body}`, with the
optional `now` and `agent` overrides. Header names are lower-cased on the
way in, which is what `HTTP.Request.header?` expects.

The content is bytes (https://github.com/danbri/factoidal/issues/889):
`blob`, when the request came through the byte-region entry
(`L4Wasm.callBlobIO`), IS the content, and the document must then carry no
`body` or `bodyBase64`; otherwise `bodyBase64` (RFC 4648 §4) carries content
that is not UTF-8, and `body` carries text. -/
def requestOfJson (j : Json) (blob : Option ByteArray := none) :
    Except String (Request × Option Nat × Option String) := do
  let method ← match j.getString? "method" with
    | some m => .ok m
    | none   => .error "request: member \"method\" is required"
  let target ← match j.getString? "target" with
    | some t => .ok t
    | none   => .error "request: member \"target\" is required"
  let headers : List (String × String) :=
    match j.getArray? "headers" with
    | none => []
    | some items => items.filterMap (fun it =>
        match it with
        | .array [.string n, .string v] => some (n.toLower, v)
        | _ => none)
  let body := (j.getString? "body").getD ""
  let bytes ← requestBytes j blob
  let now : Option Nat :=
    match j.field? "now" with
    | some (.number s) => s.toNat?
    | _ => none
  let agent := j.getString? "agent"
  .ok ({ method, path := target, queryStr := "", headers, body, bytes }, now, agent)

/-- Encode a response document: `{status, headers, body}`.

With `blobOut := true` (the byte-region entry) the content leaves as the out
region and the document carries `bodyBytes`, its length. Otherwise content
that is UTF-8 is the string `body`, and content that is not is `bodyBase64`
(RFC 4648 §4), so no byte is altered on the way out. -/
def jsonOfResponse (r : Response) (blobOut : Bool := false) : Json :=
  let content := r.content
  .object ([ ("status", .number (toString r.status))
           , ("headers", .array (r.headers.map (fun (n, v) =>
               Json.array [.string n, .string v]))) ] ++
    (if blobOut then [("bodyBytes", .number (toString content.size))]
     else match String.fromUTF8? content with
       | some t => [("body", .string t)]
       | none => [("bodyBase64", .string (Base64.encode content))]))

/-- Decode the handle configuration. Every member is optional. -/
structure OpenConfig where
  cfg : Config := {}
  now : Nat := 0
  /-- The ACL document of the storage root, written at open time.

  Web Access Control §3.2: "Root container ACL resources MUST have
  representations. The ACL resource of the root container MUST include an
  Authorization allowing the acl:Control access privilege." A storage cannot
  bootstrap that itself under enforcement — the request that would write the
  root ACL is the first request the root ACL would authorize — so it is a
  PROVISIONING input, given by the host when the storage is created. -/
  rootAcl : Option String := none
  /-- A storage written by `lwsSnapshot` earlier, to continue from. Its
  paths are checked by `L4Factoidal.LWS.memStateOfJson`. -/
  snapshot : Option MemState := none
  /-- The authorization configuration (`L4Factoidal.LWS.Authorization`).
  The default enforces authorization with no trusted issuer; the
  development mode is the explicit `"insecureNoAuth": true`. -/
  authz : Authorization.AuthzConfig := {}
  /-- Does the storage offer notifications (LWS §Notifications)? On unless
  the configuration says `"notifications": false`. -/
  notifications : Bool := true
  /-- Does the storage let a client move a resource by changing its `up`
  link (LWS §Moving Resources, `L4Factoidal.LWS.Move`)? On unless the
  configuration says `"moves": false` or `"moves": "off"`
  (`movesOfJson`). -/
  moves : Bool := true
  /-- Does the storage offer the Type Index and Type Search services
  (lws10-index, `L4Factoidal.LWS.Search`)? On unless the configuration says
  `"typeIndex": false`. -/
  typeIndex : Bool := true
  /-- Does the storage offer access requests and grants (LWS §Access
  Requests and Grants, `L4Factoidal.LWS.AccessGrants`)? On unless the
  configuration says `"accessGrants": false`. -/
  accessGrants : Bool := true
  /-- Random bytes from the host (`entropy`, base64), read once at open:
  the seed of the notification signing key when the snapshot holds none,
  and of the run tag of activity identifiers. -/
  entropy : Option ByteArray := none
  /-- The subscriptions and the signing key of a snapshot written earlier. -/
  notif : Option Notifications.NotifState := none
  signingKey : Option ByteArray := none
  /-- ANTICIPATORY AND UNSTABLE (issue 922): does a QUERY answer of the type
  search name a search results resource with `Content-Location`? Off unless
  the configuration says `"searchResults": true`; `searchResultsTtl` and
  `searchResultsMax` set its lifetime and the number kept. -/
  searchResults : Bool := false
  searchResultsTtl : Nat := 600
  searchResultsMax : Nat := 100
  /-- The search results records of a snapshot written earlier. -/
  results : Option SearchResults.ResultsState := none
  /-- Merkle hashes (issue 919): `Repr-Digest` on resources and a Merkle
  root per container (`L4Factoidal.LWS.MerkleHttp`). Off unless the
  configuration says `"merkle": true`. -/
  merkle : Bool := false
  /-- The 32-byte storage key (configuration member `storageKey`, which the
  host fills from the environment variable `FACTOIDAL_LWS_KEY`). With a key
  the snapshot is sealed (`L4Factoidal.LWS.SnapshotSeal`); with none it is
  clear text, as before https://github.com/danbri/factoidal/issues/921. -/
  storageKey : Option ByteArray := none
  /-- The redirect table of a snapshot written earlier (issue 914). -/
  moved : List (String × String) := []
  /-- Where the storage is kept (https://github.com/danbri/factoidal/issues/918):
  `false` for the one snapshot document (`"storage": "snapshot"`, the
  default), `true` for the files of `L4Factoidal.LWS.FileLayout`
  (`"storage": "files"`): the host then reads the files `lwsOpen` names and
  passes them to `lwsLoad`, and calls `lwsPersist` after a change. -/
  files : Bool := false
  redirectsMax : Nat := 256
  /-- The `Host` and `Origin` guard of a storage with no authorization
  (`insecureNoAuth`, https://github.com/danbri/factoidal/issues/1124);
  `none` under authorization. -/
  guard : Option L4Factoidal.HTTP.LocalGuard.LocalGuard := none
  /-- Did LWS write the snapshot document (`lwsWrittenDoc`)? A Solid handle
  refuses such a storage (`solidRefusesLws`). -/
  snapshotLws : Bool := false
  /-- A handle opened for the operator (`"operator": true`): the offline
  recovery of `factoidal lws-acl-reset` (`lwsAclReset`,
  `L4Factoidal.LWS.NoLockout.reset`). It opens only an existing storage and
  answers no request. -/
  operator : Bool := false
deriving Inhabited

/-- The other state of a storage, besides its resources: what the snapshot
document (and the metadata file of a storage kept in files) holds in the
members `moved`, `searchResults`, `access` and `notifications`. -/
structure SideState where
  moved : List (String × String) := []
  results : Option SearchResults.ResultsState := none
  access : AccessPolicy.AccessState := {}
  notif : Option Notifications.NotifState := none
  signingKey : Option ByteArray := none

/-- Read the other state from a snapshot document or a metadata file. `ms`
is the storage it belongs to (the redirect table is checked against it). -/
def sideOfDoc (baseIri : String) (authz : Authorization.AuthzConfig) (redirectsMax : Nat)
    (ms : MemState) (sj : Json) : Except String SideState := do
  let moved ← match sj.field? "moved" with
    | none | some .null => .ok []
    | some mj => MoveRedirect.stateOfJson MemStore ms redirectsMax mj
  let results ← match sj.field? "searchResults" with
    | none | some .null => .ok none
    | some rj => (SearchResults.stateOfJson rj).map some
  -- The access requests and grants, read again as documents
  -- (`AccessPolicy.stateOfJson`), into the policy.
  let access ← match sj.field? "access" with
    | none | some .null => .ok {}
    | some aj =>
        let c : Config := { baseIri }
        AccessPolicy.stateOfJson baseIri (AccessGrants.storageIris c authz) aj
  let (notif, signingKey) ← match sj.field? "notifications" with
    | none | some .null => .ok (none, none)
    | some nj => do
        let ns ← Notifications.notifStateOfJson nj
        let key := (nj.getString? "signingKey").bind Base64.decode?
        .ok (some ns, key.filter (·.size == 32))
  .ok { moved, results, access, notif, signingKey }

/-- The configuration member `moves`: absent, `true` or `"all"` (data
resources and containers move), `"data"` (data resources only:
`Config.moveContainers` false), `false` or `"off"` (no moves). The result is
(`moves`, `moveContainers`); another value is refused. -/
def movesOfJson : Option Json → Except String (Bool × Bool)
  | none | some (.bool true) | some (.string "all") => .ok (true, true)
  | some (.string "data") => .ok (true, false)
  | some (.bool false) | some (.string "off") => .ok (false, true)
  | some _ => .error "config: \"moves\" is true, false, \"all\", \"data\" or \"off\""

#guard (movesOfJson none).toOption == some (true, true)
#guard (movesOfJson (some (.string "data"))).toOption == some (true, false)
#guard (movesOfJson (some (.bool false))).toOption == some (false, true)
#guard (movesOfJson (some (.string "off"))).toOption == some (false, true)
#guard (movesOfJson (some (.string "containers"))).toOption.isNone

/-- A Boolean configuration member: `dflt` when absent, its value when a
Boolean, refused otherwise. -/
def boolOfJson (key : String) (dflt : Bool) : Option Json → Except String Bool
  | none => .ok dflt
  | some (.bool b) => .ok b
  | some _ => .error s!"config: \"{key}\" is true or false"

/-- The `Host` and `Origin` guard of a storage (`OpenConfig.guard`). -/
def guardOfConfig (insecure : Bool) (j : Json) (baseIri : String) (listenAddress : Option String)
    (localAddresses : List String) (cors : L4Factoidal.HTTP.Cors.Policy) :
    Except String (Option L4Factoidal.HTTP.LocalGuard.LocalGuard) :=
  let given := (j.field? "allowHosts").isSome || (j.field? "allowOrigins").isSome
  if !insecure then
    if given then .error ("config: \"allowHosts\" and \"allowOrigins\" are options of a storage " ++
      "with no authorization (\"insecureNoAuth\"); under authorization the token decides")
    else .ok none
  else
    let bindHost := (j.field? "listen").bind (fun lj => lj.getString? "host")
    let addrs := listenAddress.toList ++ localAddresses
    let gj : Json := .object ((bindHost.map (fun h => [("host", Json.string h)])).getD [] ++
      [("addresses", .array (addrs.map Json.string))] ++
      ((j.field? "allowHosts").map (fun v => [("allowHosts", v)])).getD [] ++
      ((j.field? "allowOrigins").map (fun v => [("allowOrigins", v)])).getD [])
    let corsOrigins := match cors with
      | .allow os => os
      | _ => []
    (L4Factoidal.HTTP.LocalGuard.ofJson gj (L4Factoidal.HTTP.LocalGuard.iriHost? baseIri).toList
      corsOrigins).map some

/-- A snapshot document LWS wrote: `lwsSnapshot` always adds the members
`notifications` and `access` (`sideMembersOf`); `solidSnapshot` adds neither. -/
def lwsWrittenDoc (sj : Json) : Bool :=
  (sj.field? "notifications").isSome || (sj.field? "access").isSome

/-- A directory listing that holds a storage LWS keeps in files
(`Files.metaPath`, `Files.journalPath`). -/
def lwsFilesListed (names : List String) : Bool :=
  names.contains Files.metaPath || names.contains Files.journalPath

#guard lwsWrittenDoc (.object [("format", .string "x"), ("access", .object [])])
#guard !lwsWrittenDoc (snapshotJson { entries := [], clock := 0 })
#guard lwsFilesListed ["bodies", "lws-files.json"]
#guard !lwsFilesListed ["lws-state.json", "lws.lock"]

def openConfigOfJson (text : String) : Except String OpenConfig :=
  if text.trim == "" then .ok {}
  else match parseJson text with
    | .error e => .error s!"config: {toString e}"
    | .ok j => do
        let baseIri := (j.getString? "baseIri").getD "http://localhost/"
        let owner := j.getString? "owner"
        let agent := j.getString? "agent"
        let now := match j.field? "now" with
          | some (.number s) => (s.toNat?).getD 0
          | _ => 0
        let insecure := j.field? "insecureNoAuth" == some (.bool true)
        let operator := j.field? "operator" == some (.bool true)
        -- A component principal (issue 1238): an in-process storage with no
        -- listener; the host names the agent, WAC decides.
        let principal := j.getString? "principal"
        let authz ← match j.field? "auth", insecure, principal with
          | some _, true, _ =>
              .error "config: \"auth\" and \"insecureNoAuth\" are exclusive"
          | _, true, some _ | some _, _, some _ =>
              .error "config: \"principal\" is exclusive with \"auth\" and \"insecureNoAuth\""
          | none, false, some p =>
              if p.isEmpty then .error "config: \"principal\" must not be empty"
              else .ok { principal := some p }
          | none, true, none => .ok { insecureNoAuth := true }
          | none, false, none => .ok {}
          | some aj, false, none => Authorization.authzConfigOfJson aj now
        -- Encryption at rest (issue 921): the key is checked first, then
        -- the document the host read is opened and authenticated before any
        -- of it is used (`Seal.openSnapshot`). With no key and a clear-text
        -- document, `snapDoc` is that document unchanged.
        let storageKey ← match j.getString? "storageKey" with
          | none => .ok none
          | some t => (Seal.parseStorageKey t).map some
        let snapDoc ← Seal.openSnapshot Seal.hacl storageKey
          (match j.field? "snapshot" with
           | none | some .null => none
           | some sj => some sj)
        -- Where the storage is kept (issue 918).
        let files ← match j.field? "storage" with
          | none | some (.string "snapshot") => .ok false
          | some (.string "files") => .ok true
          | some _ => .error "config: \"storage\" is \"snapshot\" or \"files\""
        if files && snapDoc.isSome then
          .error "config: a storage kept in files (\"storage\": \"files\") is read with lwsLoad, not from \"snapshot\"" else
        let snapshot ← match snapDoc with
          | none => .ok none
          | some sj => (memStateOfJson sj).map some
        -- Under authorization, a configured owner with no provisioned root
        -- ACL gets the owner's root ACL (`Authorization.ownerRootAcl`).
        let rootAcl ← match j.getString? "rootAcl", owner with
          | some body, _ => .ok (some body)
          | none, none => .ok none
          | none, some o =>
              if authz.insecureNoAuth then .ok none
              else match Authorization.ownerRootAcl baseIri o with
                | some body => .ok (some body)
                | none => .error "config: \"owner\" and \"baseIri\" must be IRIs with no space, <, >, \", {, }, |, ^, ` or \\"
        -- The pagination threshold and page size (LWS §Pagination); default 100.
        -- The largest content of one write (issue 1240; default 16 MiB).
        let maxBody := match j.field? "maxBody" with
          | some (.number s) => (s.toNat?).getD (16 * 1024 * 1024)
          | _ => 16 * 1024 * 1024
        let pageSize := match j.field? "pageSize" with
          | some (.number s) => (s.toNat?).getD 100
          | _ => 100
        let notifications := j.field? "notifications" != some (.bool false)
        let (moves, moveContainers) ← movesOfJson (j.field? "moves")
        let linksetPut ← boolOfJson "linksetPut" true (j.field? "linksetPut")
        let paginateAlways ← boolOfJson "paginateAlways" false (j.field? "paginateAlways")
        let typeIndex := j.field? "typeIndex" != some (.bool false)
        let accessGrants := j.field? "accessGrants" != some (.bool false)
        let searchResults := j.field? "searchResults" == some (.bool true)
        let merkle := j.field? "merkle" == some (.bool true)
        let natOr (k : String) (d : Nat) : Nat := match j.field? k with
          | some (.number s) => (s.toNat?).getD d
          | _ => d
        let searchResultsTtl := natOr "searchResultsTtl" 600
        let searchResultsMax := natOr "searchResultsMax" 100
        -- Moved resources (issue 914): the redirect table and its bound.
        let redirectsMax := natOr "redirectsMax" 256
        -- The webhook delivery rate (issue 915); 0 turns the limit off.
        let deliveryLimit := natOr "deliveryLimit" 10
        let deliveryWindow := natOr "deliveryWindow" 60
        -- The limit per destination and the private-address opt-in
        -- (issue 1126, `Notifications.admitDest`, `Net.Egress`).
        let deliveryDestLimit := natOr "deliveryDestLimit" 10
        let allowPrivateFetch := j.field? "allowPrivateFetch" == some (.bool true)
        -- CORS (issue 923): absent or true echoes the request Origin, false
        -- turns it off, a list names the origins (`Cors.policyOfJson`).
        -- With `insecureNoAuth`, absent is off and echo is refused
        -- (`Cors.policyFor`, `Cors.insecure_no_echo`, issue 1124).
        let cors ← Cors.policyFor insecure (j.field? "cors")
        -- What the host bound (issue 915): `listen: {address, port, addresses}`.
        let (listenAddress, listenPort, localAddresses) := match j.field? "listen" with
          | some lj =>
              (lj.getString? "address",
               (match lj.field? "port" with
                | some (.number s) => s.toNat?
                | _ => none),
               ((lj.getArray? "addresses").getD []).filterMap (fun (a : Json) => match a with
                 | .string t => some t
                 | _ => none))
          | none => (none, none, [])
        -- The `Host` and `Origin` guard (issue 1124): on every storage with
        -- no authorization. Its names: the loopback names, what the host
        -- bound (`listen.host`, `listen.address`, `listen.addresses`), the
        -- host of `baseIri`, and `allowHosts`; its origins: `allowOrigins`
        -- and the CORS list. Under authorization the two members are refused.
        let guard ← guardOfConfig insecure j baseIri listenAddress localAddresses cors
        -- The storage controller's inbox (issue 920).
        let controllerInbox ← match j.field? "controllerInbox" with
          | none | some .null => .ok none
          | some (.string u) =>
              if (Notifications.urlParts? u).isSome then .ok (some u)
              else .error "config: \"controllerInbox\" is an http or https URL"
          | some _ => .error "config: \"controllerInbox\" is an http or https URL"
        let entropy ← match j.getString? "entropy" with
          | none => .ok none
          | some t => match Base64.decode? t with
            | some b => if b.size ≥ 16 then .ok (some b)
                        else .error "config: \"entropy\" holds fewer than 16 bytes"
            | none => .error "config: \"entropy\" is not base64"
        -- The other state of a snapshot written earlier.
        let side ← match snapDoc, snapshot with
          | some sj, some ms => sideOfDoc baseIri authz redirectsMax ms sj
          | _, _ => .ok {}
        let authz := { authz with access := side.access }
        let (moved, results, notif, signingKey) := (side.moved, side.results, side.notif, side.signingKey)
        .ok { cfg := { baseIri, owner, agent, maxBody, pageSize, moveContainers, linksetPut, paginateAlways,
                       redirectsMax, deliveryLimit, deliveryWindow, deliveryDestLimit,
                       allowPrivateFetch, listenAddress, listenPort,
                       localAddresses, controllerInbox, cors },
              moved,
              now, rootAcl, snapshot, authz,
              notifications, moves, typeIndex, accessGrants, entropy, notif, signingKey,
              searchResults, searchResultsTtl, searchResultsMax, results, storageKey, merkle,
              files, redirectsMax, guard, snapshotLws := (snapDoc.map lwsWrittenDoc).getD false,
              operator }

/-- The JWS verifiers over the vendored HACL* primitives (P-256 ECDSA,
RSA PKCS#1 v1.5, Ed25519): `skills/crypto-policy`. -/
def lwsVerifiers : L4Factoidal.JOSE.Verifiers :=
  { es256 := fun pubXY msg sig => L4Factoidal.Crypto.P256.p256VerifySha256 pubXY msg sig
    rs256 := fun n e sig msg =>
      L4Factoidal.JOSE.Pkcs1.rs256Verify L4Factoidal.Crypto.Rsa.rsaPublicOp n e sig msg
    eddsa := fun pk msg sig => L4Factoidal.Crypto.Ed25519.verify pk msg sig }

/-! ## The handle table -/

/-- One open storage: its configuration and its state. -/
structure OpenStorage where
  cfg : Config
  /-- The storage: the reference store, the Merkle hashes when they are on
  (`LwsBackend`), and the type index. -/
  mem : IxState LwsBackend
  authz : Authorization.AuthzConfig := {}
  notif : Notifications.NotifState := {}
  /-- The 32-byte Ed25519 secret key that signs webhook deliveries. -/
  signingKey : Option ByteArray := none
  /-- The search results records (ANTICIPATORY AND UNSTABLE, issue 922). -/
  results : SearchResults.ResultsState := {}
  /-- The storage key: `lwsSnapshot` seals the snapshot under it. -/
  storageKey : Option ByteArray := none
  /-- (previous path, current path) of moved resources
  (`L4Factoidal.LWS.MoveRedirect`, issue 914). -/
  moved : List (String × String) := []
  /-- A storage kept in files (issue 918): what the handle knows of its
  files. `none` for the snapshot mode. -/
  files : Option Files.FilesState := none
  /-- A storage kept in files (issue 918, stage 2): the paths whose body
  files were read for the step in flight (`lwsRead`); their bytes leave
  memory after the step (`Files.unhydrate`). -/
  hydrated : List String := []
  /-- The body files the last `lwsStep` answer named (`read`), with the
  paths and stubs they belong to (`Bodies.bodiesNeeded`). -/
  reads : List (String × BodyStub) := []
  /-- The `Host` and `Origin` guard (`OpenConfig.guard`). -/
  guard : Option L4Factoidal.HTTP.LocalGuard.LocalGuard := none
  /-- Opened for the operator (`OpenConfig.operator`): `lwsAclReset` only. -/
  operator : Bool := false

/-- The signer of a storage: Ed25519 (RFC 8032) through the vendored HACL*
code, under the verification method its storage description publishes. -/
def OpenStorage.signer (o : OpenStorage) : Option Notifications.Signer :=
  match o.signingKey, o.cfg.notificationKeyX with
  | some sk, some x =>
      some { keyId := notificationKeyId o.cfg.baseIri x
             sign := fun m => L4Factoidal.Crypto.Ed25519.sign sk m }
  | _, _ => none

initialize lwsCounter : IO.Ref Nat ← IO.mkRef 0
/-- The open storages. `private`: no module outside this file can name the
table, so the ops of this file (`lwsOpRole`) are the only code of the engine
that reads or changes a storage handle (`L4Factoidal.LWS.AccessTheorems`). -/
private initialize lwsTable : IO.Ref (Std.HashMap String OpenStorage) ← IO.mkRef ∅

def unknownLwsHandle (h : String) : String :=
  errJson s!"unknown LWS handle: {h}"

/-- A new storage holds only its root container, stamped with the opening
clock. Solid Protocol §4.1: "Servers MUST provide one or more storages"; one
handle is one storage. -/
def initialStorage (now : Nat) (rootAcl : Option String := none) : MemState :=
  { entries :=
      { path := rootPath, kind := .storageRoot,
        contentType := "text/turtle", body := ByteArray.empty, mtime := now } ::
      (match rootAcl with
       | none => []
       | some body =>
           [{ path := aclPathOf rootPath, kind := .metadataResource,
              contentType := "text/turtle", body := textBytes body, mtime := now }])
  , clock := now + 1 }

/-- The storage of a handle, from its configuration and its resources. -/
def buildStorage (oc : OpenConfig) (ms : MemState) : OpenStorage :=
  let seeded (tag : String) : Option ByteArray :=
    oc.entropy.map (fun e => L4Factoidal.Crypto.sha256 (tag.toUTF8 ++ e))
  -- The signing key: the snapshot's, or one derived from the host's
  -- entropy; with neither, deliveries are not signed (a SHOULD).
  let signingKey := if oc.notifications then
      oc.signingKey.orElse (fun _ => seeded "lws-notification-signing-key:") else none
  let keyX := signingKey.bind (fun sk =>
    let pk := L4Factoidal.Crypto.Ed25519.secretToPublic sk
    if pk.size == 32 then some (L4Factoidal.JOSE.Base64Url.encode pk) else none)
  let run := ((seeded "lws-activity-run:").map (fun d =>
    L4Factoidal.Crypto.bytesToHex (d.extract 0 8))).getD ""
  let notif := { (oc.notif.getD {}) with run }
  { guard := oc.guard, operator := oc.operator,
    cfg := { oc.cfg with notifications := oc.notifications, notificationKeyX := keyX,
                          moves := oc.moves, typeIndex := oc.typeIndex,
                          accessGrants := oc.accessGrants,
                          searchResults := oc.searchResults,
                          searchResultsTtl := oc.searchResultsTtl,
                          searchResultsMax := oc.searchResultsMax },
    -- The type index and the Merkle hashes are built from the
    -- entries in one pass each (`TypeIndex.rebuildEntries`,
    -- `Merkle.rebuild`), then kept by the store.
    mem := IxState.ofMerkle oc.cfg.baseIri
      (if oc.merkle then some Merkle.haclHasher else none) ms,
    authz := oc.authz, notif, signingKey, results := oc.results.getD {},
    storageKey := oc.storageKey, moved := oc.moved }

/-- The root ACL of an EXISTING storage (`L4Factoidal.LWS.RootAclInstall`):
with authorization on and a root ACL given (`rootAcl`, or the owner's), a
storage with no root ACL resource gets the given one as `/.acl`, before it
answers any request; an existing root ACL is kept; no other resource
changes. The write goes through the store a handle runs, so its journal
records it and a storage kept in files writes it with the next persist. -/
def installRootAcl (oc : OpenConfig) (o : OpenStorage) : OpenStorage × RootAclInstall.Outcome :=
  let (mem, out) := RootAclInstall.install (IndexedStore LwsBackend lwsBackendLaws)
    oc.authz.insecureNoAuth oc.rootAcl o.mem
  ({ o with mem }, out)

/-- The members of the open (or the end of the load) that tell the host
what `installRootAcl` did: `changed` (persist now) after an install, and
`rootAclNotice`, the words to print on standard error. -/
def rootAclMembers (out : RootAclInstall.Outcome) : List (String × Json) :=
  (if out == .installed then [("changed", .bool true)] else []) ++
  (match RootAclInstall.notice out with
   | some t => [("rootAclNotice", .string t)]
   | none => [])

/-- The other state of a storage as document members: the notification
state with the signing key, the access state, and the search results and the
redirect table when there are any. The snapshot (`lwsSnapshot`) and the
metadata file of a storage kept in files carry the same members. -/
def sideMembersOf (baseIri : String) (notifState : Notifications.NotifState)
    (signingKey : Option ByteArray) (authz : Authorization.AuthzConfig)
    (results : SearchResults.ResultsState) (moved : List (String × String)) : List (String × Json) :=
  let notif : Json := match Notifications.notifStateJson notifState, signingKey with
    | .object fs, some sk => .object (fs ++ [("signingKey", .string (Base64.encode sk))])
    | other, _ => other
  [("notifications", notif), ("access", AccessPolicy.stateJson baseIri authz.access)] ++
  (if results.records.isEmpty then []
   else [("searchResults", SearchResults.stateJson results)]) ++
  (if moved.isEmpty then [] else [("moved", MoveRedirect.stateJson moved)])

def sideMembers (o : OpenStorage) : List (String × Json) :=
  sideMembersOf o.cfg.baseIri o.notif o.signingKey o.authz o.results o.moved

/-- A storage kept in files while its files are read (issue 918). -/
inductive LoadPhase where
  /-- `lwsOpen` named the control files. -/
  | control
  /-- The metadata named the body files. -/
  | bodies (c : Files.Control)

structure Loading where
  oc : OpenConfig
  phase : LoadPhase

private initialize lwsLoading : IO.Ref (Std.HashMap String Loading) ← IO.mkRef ∅

/-- The refusal of an operator open of a directory that holds no storage:
the operator command never makes a storage. -/
def operatorNoStorage : String :=
  "lws-acl-reset: refused: this directory holds no LWS storage; nothing was written"

/-- The control files a start of a storage kept in files reads. -/
def controlFiles : List String := [Files.metaPath, Files.journalPath, Files.snapshotPath]

def readJson (names : List String) : Json := .array (names.map Json.string)

def lwsOpen (configJson : String) : IO String := do
  match openConfigOfJson configJson with
  | .error e => pure (errJson e)
  | .ok oc =>
      let n ← lwsCounter.modifyGet fun n => (n + 1, n + 1)
      let h := s!"lws{n}"
      if oc.files then
        -- A storage kept in files: the host reads the files named here and
        -- passes them to `lwsLoad`; the handle serves no step before that.
        lwsLoading.modify (·.insert h { oc, phase := .control })
        pure (okWith [("handle", .string h), ("root", .string rootPath),
                      ("load", .object [("read", readJson controlFiles)])])
      else
        match oc.snapshot with
        | none =>
            if oc.operator then pure (errJson operatorNoStorage) else
            -- A new storage: the root ACL, when given, is part of it.
            lwsTable.modify (·.insert h (buildStorage oc (initialStorage oc.now oc.rootAcl)))
            pure (okWith [("handle", .string h), ("root", .string rootPath)])
        | some ms =>
            -- An existing storage: the root ACL is installed only when it has none.
            let (o, out) := installRootAcl oc (buildStorage oc ms)
            lwsTable.modify (·.insert h o)
            pure (okWith ([("handle", .string h), ("root", .string rootPath)] ++ rootAclMembers out))

/-- The files of a `lwsLoad` document: `files: [{path, present, length}]`,
the bytes one after the other in the byte region. -/
def loadedFiles (j : Json) (blob : ByteArray) : Except String (Std.HashMap String (Option ByteArray)) := do
  let items := (j.getArray? "files").getD []
  let (m, off) ← items.foldlM (fun (m, off) (it : Json) => do
      let path ← (it.getString? "path").elim (.error "load: a file has no \"path\"") .ok
      if it.field? "present" == some (.bool false) then .ok (m.insert path none, off) else
      let len ← (match it.field? "length" with
        | some (.number t) => t.toNat?
        | _ => none).elim (.error s!"load: file {path} has no \"length\"") .ok
      if off + len > blob.size then .error s!"load: file {path} runs past the byte region" else
      .ok (m.insert path (some (blob.extract off (off + len))), off + len))
    ((∅ : Std.HashMap String (Option ByteArray)), 0)
  if off != blob.size then .error "load: the byte region holds more bytes than the files" else
  .ok m

def seedOf (j : Json) : Except String ByteArray :=
  match j.getString? "seed" with
  | none => .error "the host must pass \"seed\", 32 random bytes (base64)"
  | some t => match Base64.decode? t with
    | some b => if b.size ≥ 16 then .ok b else .error "\"seed\" holds fewer than 16 bytes"
    | none => .error "\"seed\" is not base64"

def planAnswer (extra : List (String × Json)) (pl : Files.Plan) : String × ByteArray :=
  (okWith (extra ++ [("plan", pl.json), ("bytes", .number (toString pl.bytes.size))]), pl.bytes)

/-- The Merkle hasher of a configuration: HACL* SHA-256 when the option is on. -/
def hasherOf (oc : OpenConfig) : Option L4Factoidal.Storage.BlockMerkle.Hasher :=
  if oc.merkle then some Merkle.haclHasher else none

/-- Install a storage kept in files, read from `ms` and its other state, and
answer the plan of the start (`Files.startPlan`). The storage is built from
the entries the plan gives: every body in its body file, only the stubs in
memory (issue 918, stage 2). -/
def finishLoad (h : String) (oc : OpenConfig) (seed : ByteArray) (ms : MemState) (side : SideState)
    (c? : Option Files.Control) (hadSnapshot : Bool) (refreshed : Bool := false) :
    IO (String × ByteArray) := do
  let oc := { oc with moved := side.moved, results := side.results, notif := side.notif,
                      signingKey := side.signingKey, authz := { oc.authz with access := side.access } }
  -- The other state as `buildStorage` makes it (the signing key, the run
  -- tag), from a storage with no entries: the members read no resource.
  let o0 := buildStorage oc { entries := [], clock := ms.clock }
  match Files.startPlan Seal.hacl oc.storageKey seed oc.cfg.baseIri (hasherOf oc) ms (sideMembers o0)
      c? hadSnapshot refreshed with
  | .error e =>
      lwsLoading.modify (·.erase h)
      pure (errJson e, ByteArray.empty)
  | .ok (fs, pl, ms') =>
      -- An existing storage (from files or migrated from a snapshot) gets
      -- the root ACL only when it has none (`installRootAcl`); a new one
      -- has it from `initialStorage`.
      let isNew := c?.isNone && !hadSnapshot
      let (o, out) := if isNew then ({ buildStorage oc ms' with files := some fs }, RootAclInstall.Outcome.none)
        else installRootAcl oc { buildStorage oc ms' with files := some fs }
      lwsTable.modify (·.insert h o)
      lwsLoading.modify (·.erase h)
      pure (planAnswer ([("ready", .bool true), ("handle", .string h), ("root", .string rootPath)] ++
        rootAclMembers out) pl)

/-- `lwsLoad(handle, {files, seed})` with the bytes of the files in the byte
region: the files `lwsOpen` or the previous `lwsLoad` named. Answers the next
files to read (`load: {read: [...]}`), or `ready: true` with the plan of the
start (`plan`, its bytes in the out region), after which the handle serves
steps. An error ends the start; the handle is gone. -/
def lwsLoad (h docJson : String) (blob : ByteArray) : IO (String × ByteArray) := do
  let noBytes (s : String) : String × ByteArray := (s, ByteArray.empty)
  match (← lwsLoading.get)[h]? with
  | none => pure (noBytes (errJson s!"unknown LWS handle to load: {h}"))
  | some ld =>
      let fail (e : String) : IO (String × ByteArray) := do
        lwsLoading.modify (·.erase h)
        pure (noBytes (errJson e))
      match parseJson docJson with
      | .error e => fail s!"load: {toString e}"
      | .ok j =>
      match loadedFiles j blob, seedOf j with
      | .error e, _ => fail e
      | _, .error e => fail s!"load: {e}"
      | .ok files, .ok seed =>
      let got (p : String) : Option ByteArray := (files[p]?).getD none
      let oc := ld.oc
      let cfgBase := oc.cfg.baseIri
      match ld.phase with
      | .control =>
          match Files.readControl Seal.hacl oc.storageKey (got Files.metaPath)
              (got Files.journalPath) (got Files.snapshotPath) with
          | .error e => fail e
          | .ok .fresh =>
              if oc.operator then fail operatorNoStorage else
              finishLoad h oc seed (initialStorage oc.now oc.rootAcl) {} none false
          | .ok (.migrate doc) =>
              -- Migration from the snapshot of the default mode: read it as
              -- `lwsOpen` reads it (sealed or clear, checked).
              let read : Except String (MemState × SideState) := do
                let inner ← Seal.openSnapshot Seal.hacl oc.storageKey (some doc)
                let sj ← inner.elim (.error "snapshot: no document") .ok
                let ms ← memStateOfJson sj
                let side ← sideOfDoc cfgBase oc.authz oc.redirectsMax ms sj
                .ok (ms, side)
              match read with
              | .error e => fail e
              | .ok (ms, side) => finishLoad h oc seed ms side none true
          | .ok (.files c) =>
              -- Stage 2: only the body files whose facts the metadata lacks
              -- (`Files.needsRead`); usually none.
              let names := Files.bodiesToRead cfgBase oc.merkle c
              if names.isEmpty then
                match Files.entriesOf Seal.hacl oc.storageKey cfgBase (hasherOf oc) c {} with
                | .error e => fail e
                | .ok (ms, refreshed) =>
                    match sideOfDoc cfgBase oc.authz oc.redirectsMax ms (.object c.side) with
                    | .error e => fail e
                    | .ok side => finishLoad h oc seed ms side (some c) false refreshed
              else
                lwsLoading.modify (·.insert h { ld with phase := .bodies c })
                pure (noBytes (okWith [("load", .object [("read", readJson names)])]))
      | .bodies c =>
          let bodies : Std.HashMap String ByteArray :=
            files.fold (fun m k v => match v with
              | some b => m.insert k b
              | none => m) {}
          match Files.entriesOf Seal.hacl oc.storageKey cfgBase (hasherOf oc) c bodies with
          | .error e => fail e
          | .ok (ms, refreshed) =>
              match sideOfDoc cfgBase oc.authz oc.redirectsMax ms (.object c.side) with
              | .error e => fail e
              | .ok side => finishLoad h oc seed ms side (some c) false refreshed

/-- `lwsPersist(handle, {seed})`: the write plan of the changes since the last
persist of a storage kept in files (`Files.persist`): `plan`, its bytes in the
out region. The host performs it before it answers the request. -/
def lwsPersist (h optsJson : String) : IO (String × ByteArray) := do
  let noBytes (s : String) : String × ByteArray := (s, ByteArray.empty)
  let parsed : Except String ByteArray := match parseJson optsJson with
    | .error e => .error s!"persist: {toString e}"
    | .ok j => (seedOf j).mapError (fun e => s!"persist: {e}")
  match parsed with
  | .error e => pure (noBytes (errJson e))
  | .ok seed =>
  -- The storage is taken out of the table and taken apart while its files
  -- state is updated, so the body reference table is not shared and is
  -- updated in place (skills/lean4-performance: a value named in a later
  -- branch is alive during the call).
  match ← lwsTable.modifyGet (fun t => (t[h]?, t.erase h)) with
  | none => pure (noBytes (unknownLwsHandle h))
  | some ⟨cfg, mem, authz, notif, signingKey, results, storageKey, moved, files, hydrated, reads, guard, operator⟩ =>
      match files with
      | none =>
          lwsTable.modify (·.insert h
            ⟨cfg, mem, authz, notif, signingKey, results, storageKey, moved, none, hydrated, reads, guard, operator⟩)
          pure (noBytes (errJson "lwsPersist: this storage is not kept in files (\"storage\": \"files\")"))
      | some fs =>
          let side := sideMembersOf cfg.baseIri notif signingKey authz results moved
          -- `mem` is used once, so the persist updates it in place where it can.
          match Files.persist Seal.hacl storageKey seed fs mem side with
          | .error e =>
              -- Fail-stop: the handle is closed, and the files hold the
              -- storage as of the last persist (as after a crash).
              pure (noBytes (errJson s!"{e}; the storage is closed"))
          | .ok (fs', pl, mem') =>
              lwsTable.modify (·.insert h
                ⟨cfg, mem', authz, notif, signingKey, results, storageKey, moved, some fs', hydrated, reads, guard, operator⟩)
              pure (planAnswer [] pl)

/-- A delivery request as the host receives it: POST `body` to `url` with
exactly `headers`, after `lwsEgress` named the address. `resolve` is the
name to resolve first, when the URL host is not an IP literal. -/
def deliveryJson (d : Notifications.Delivery) : Json :=
  .object ([ ("id", .string d.id), ("url", .string d.url)
           , ("headers", .array (d.headers.map (fun (n, v) => Json.array [.string n, .string v])))
           , ("body", .string d.body) ] ++
           (match L4Factoidal.Net.toResolve? d.url with
            | some h => [("resolve", .string h)]
            | none => []))

/-- The request member `resolved`: `[{host, addresses: [...]}]`, the host's
answer to a `resolve`. Members of another shape are dropped. -/
def resolvedOfJson (j : Json) : List (String × List String) :=
  ((j.getArray? "resolved").getD []).filterMap (fun it =>
    match it.getString? "host", it.getArray? "addresses" with
    | some h, some xs => some (h.toLower, xs.filterMap (fun x => match x with
        | .string t => some t
        | _ => none))
    | _, _ => none)

/-- The `wake` member: seconds until deliveries that wait for a rate-limit
window may go (`Notifications.nextWake`), when any wait. -/
def wakeMember (now : Nat) (cfg : Config) (ns : Notifications.NotifState) : List (String × Json) :=
  match Notifications.nextWake now cfg.rate ns with
  | some t => [("wake", .number (toString t))]
  | none => []

/-- One LWS step. `blob` is the content when the request came through the
byte-region entry; the answer is then the envelope and the response content
as the out region (`jsonOfResponse … true`). -/
def lwsStepWith (h requestJson : String) (blob : Option ByteArray) :
    IO (String × ByteArray) := do
  let blobOut := blob.isSome
  let noBytes (s : String) : String × ByteArray := (s, ByteArray.empty)
  match (← lwsTable.get)[h]? with
  | none => pure (noBytes (unknownLwsHandle h))
  | some open_ =>
      if open_.operator then
        pure (noBytes (errJson "an operator handle (\"operator\": true) answers no request")) else
      match parseJson requestJson with
      | .error e => pure (noBytes (errJson s!"request: {toString e}"))
      | .ok j =>
          match requestOfJson j blob with
          | .error e => pure (noBytes (errJson e))
          | .ok (r, now?, agent?) => do
              -- Every decision is `Handler.step`, the LWS request handler
              -- (`L4Factoidal.LWS.Handler`); `L4Factoidal.LWS.AccessTheorems`
              -- proves that it reads or changes the storage only after
              -- `Authorization.decide`. This op keeps the handle table.
              let env : Handler.Env :=
                { cfg := open_.cfg, signer := open_.signer, guard := open_.guard
                  files := open_.files.isSome }
              let st : Handler.State :=
                { mem := open_.mem, authz := open_.authz, notif := open_.notif
                  results := open_.results, moved := open_.moved }
              let x : Handler.Extra :=
                { now?, agent?, resolved := resolvedOfJson j
                  rand := (j.getString? "random").bind Base64.decode? }
              let answer (resp : Response) (extra : List (String × Json)) : String × ByteArray :=
                (okWith ([ ("response", jsonOfResponse resp blobOut) ] ++ extra),
                 if blobOut then resp.content else ByteArray.empty)
              let fetchAnswer (issuer url : String) : String × ByteArray :=
                noBytes (okWith [("fetch", .object [("issuer", .string issuer), ("url", .string url)])])
              match Handler.step lwsVerifiers env st r x with
              | .early resp => pure (answer resp [("changed", .bool false)])
              | .read need =>
                  -- A storage kept in files (issue 918, stage 2): the host
                  -- reads these body files, passes them to `lwsRead`, and
                  -- steps the same request again.
                  lwsTable.modify (·.insert h { open_ with reads := need })
                  pure (noBytes (okWith [("read", .array (need.map (fun x => .string (Files.bodyName x.2.file))))]))
              | .resolve host => pure (noBytes (okWith [("resolve", .object [("host", .string host)])]))
              | .fetch issuer url => pure (fetchAnswer issuer url)
              | .redirect resp => pure (answer resp [("changed", .bool false)])
              | .results resp rs' =>
                  lwsTable.modify (·.insert h { open_ with results := rs' })
                  pure (answer resp [("changed", .bool (rs'.revision != open_.results.revision))])
              | .served resp st' changed ds =>
                  -- A snapshot storage keeps no journal: forget the touched
                  -- paths now. A storage kept in files forgets them in
                  -- `lwsPersist`, after it wrote their record. The bytes read
                  -- for the step leave memory again at every path the step did
                  -- not change (`Files.unhydrate`).
                  let memK := if open_.files.isSome then Files.unhydrate st'.mem open_.hydrated
                    else st'.mem.resetJournal
                  lwsTable.modify (·.insert h
                    { open_ with mem := memK, notif := st'.notif, authz := st'.authz,
                                 moved := st'.moved, hydrated := [], reads := [] })
                  -- A host that persists writes `lwsSnapshot` when `changed`.
                  let cfg := Handler.effectiveCfg open_.cfg open_.authz x
                  let now := now?.getD (Handler.clocked open_.mem now?).mem.clock
                  pure (answer resp ([("changed", .bool changed)] ++
                    (if ds.isEmpty then [] else [("deliveries", .array (ds.map deliveryJson))]) ++
                    wakeMember now cfg st'.notif))

/-- `lwsDelivered(handle, {id, status, now})`: the host's report of one
delivery attempt (status 0 when no answer came). Lean decides what it
means (`Notifications.deliveryResult`): done, a retry after some seconds,
or a failure that may deactivate the subscription. -/
def lwsDelivered (h docJson : String) : IO String := do
  match (← lwsTable.get)[h]? with
  | none => pure (unknownLwsHandle h)
  | some open_ =>
      match parseJson docJson with
      | .error e => pure (errJson s!"delivered: {toString e}")
      | .ok j =>
          match j.getString? "id" with
          | none => pure (errJson "delivered: member \"id\" is required")
          | some id =>
              let num (k : String) (d : Nat) : Nat := match j.field? k with
                | some (.number s) => (s.toNat?).getD d
                | _ => d
              let status := num "status" 0
              let now := num "now" open_.mem.mem.clock
              let refused := j.field? "refused" == some (.bool true)
              let (ns', retry) :=
                Notifications.deliveryResult open_.signer now id status open_.notif refused
              lwsTable.modify (·.insert h { open_ with notif := ns' })
              pure (okWith ([("changed", .bool (ns'.revision != open_.notif.revision))] ++
                (match retry with
                 | some (d, after) => [("retry", .object [ ("delivery", deliveryJson d)
                                                        , ("after", .number (toString after)) ])]
                 | none => [])))

/-- `lwsFlush(handle, {now})`: the host's call after the seconds a `wake`
named. Lean decides which waiting activities may go now
(`Notifications.flush`, one batched envelope per subscription) and when to
wake again. -/
def lwsFlush (h docJson : String) : IO String := do
  match (← lwsTable.get)[h]? with
  | none => pure (unknownLwsHandle h)
  | some open_ =>
      let now : Nat := match parseJson docJson with
        | .ok j => (match j.field? "now" with
            | some (.number s) => (s.toNat?).getD open_.mem.mem.clock
            | _ => open_.mem.mem.clock)
        | .error _ => open_.mem.mem.clock
      let (ns', ds) := Notifications.flush open_.cfg.baseIri open_.signer now open_.cfg.rate open_.notif
      lwsTable.modify (·.insert h { open_ with notif := ns' })
      pure (okWith ([("changed", .bool (ns'.revision != open_.notif.revision))] ++
        (if ds.isEmpty then [] else [("deliveries", .array (ds.map deliveryJson))]) ++
        wakeMember now open_.cfg ns'))

/-- `lwsEgress(handle, {url, addresses})`: the decision for one delivery,
just before the host makes it (issue 1126). `addresses` is what the host's
resolver gave for the URL's name now (not read for an IP literal). The
answer names the address to connect to, or the refusal
(`Notifications.egressOf`). Reads no resource. -/
def lwsEgress (h docJson : String) : IO String := do
  match (← lwsTable.get)[h]? with
  | none => pure (unknownLwsHandle h)
  | some open_ =>
      match parseJson docJson with
      | .error e => pure (errJson s!"egress: {toString e}")
      | .ok j =>
          match j.getString? "url" with
          | none => pure (errJson "egress: member \"url\" is required")
          | some url =>
              let addresses := ((j.getArray? "addresses").getD []).filterMap (fun x => match x with
                | .string t => some t
                | _ => none)
              match Notifications.egressOf open_.cfg url addresses with
              | .ok (host, a) => pure (okWith [("host", .string host), ("address", .string a)])
              | .error w => pure (okWith [("refused", .string w)])

/-- `lwsAclReset(handle, {acl})`: the offline operator recovery
(`factoidal lws-acl-reset`). Only on a handle opened with `"operator": true`
(which answers no request and opened an existing storage under the
storage directory lock the host took first, `lwsDirLock`). Lean decides
(`L4Factoidal.LWS.NoLockout.reset`): `acl` becomes the root ACL resource
`/.acl`, written through the store the handle runs, so its journal records the
write and the host persists it on `changed`; no other resource changes
(`reset_other_paths`); an `acl` that gives no agent `acl:Control` on the root is
refused (`reset_refuses`). Answers `changed: true` and `notice`, the words the
host prints on standard error. -/
def lwsAclReset (h docJson : String) : IO String := do
  match (← lwsTable.get)[h]? with
  | none => pure (unknownLwsHandle h)
  | some open_ =>
      if !open_.operator then
        pure (errJson "lwsAclReset: only a handle opened for the operator (\"operator\": true) is reset")
      else match parseJson docJson with
      | .error e => pure (errJson s!"lwsAclReset: {toString e}")
      | .ok j =>
          match j.getString? "acl" with
          | none => pure (errJson "lwsAclReset: member \"acl\" (the Turtle of the new root ACL) is required")
          | some body =>
              match NoLockout.reset (IndexedStore LwsBackend lwsBackendLaws)
                  L4Factoidal.Solid.Server.aclGraphOf open_.cfg.baseIri body open_.mem with
              | .error e => pure (errJson e)
              | .ok mem' =>
                  lwsTable.modify (·.insert h { open_ with mem := mem' })
                  pure (okWith [("changed", .bool true), ("notice", .string NoLockout.resetNotice)])

/-- `lwsStep(handle, requestJson)` through the string entry: the content
travels in the document (`body` or `bodyBase64`). -/
def lwsStep (h requestJson : String) : IO String := do
  return (← lwsStepWith h requestJson none).1

/-- `lwsFetched(handle, {issuer, url, status, body, now})`: the host's
answer to a `fetch` from `lwsStep`. Lean decides what the document means
(`Authorization.installFetched`); the result names the next URL to fetch,
or says the keys are installed and the request can be stepped again. -/
def lwsFetched (h docJson : String) : IO String := do
  match (← lwsTable.get)[h]? with
  | none => pure (unknownLwsHandle h)
  | some open_ =>
      match parseJson docJson with
      | .error e => pure (errJson s!"fetched: {toString e}")
      | .ok j =>
          match j.getString? "issuer", j.getString? "url" with
          | some issuer, some url =>
              let status := match j.field? "status" with
                | some (.number s) => (s.toNat?).getD 0
                | _ => 0
              let now := match j.field? "now" with
                | some (.number s) => (s.toNat?).getD open_.mem.mem.clock
                | _ => open_.mem.mem.clock
              let (authz', outcome) := Authorization.installFetched open_.authz issuer url
                status ((j.getString? "body").getD "") now
              lwsTable.modify (·.insert h { open_ with authz := authz' })
              pure <| match outcome with
                | .next u => okWith [("fetch", .object [("issuer", .string issuer),
                                                       ("url", .string u)])]
                | .installed n => okWith [("installed", .number (toString n))]
                | .refused why => okWith [("refused", .string why)]
          | _, _ => pure (errJson "fetched: members \"issuer\" and \"url\" are required")

/-- `lwsRead(handle, {files: [{path, present, length}]})` with the bytes of
the files in the byte region: the body files the last `lwsStep` answer named
(`read`). Lean checks each one (`Files.readBodies`: the seal, the length, the
FNV-1a digest, the SHA-256 when recorded) and puts the bytes into their
entries for the next step of the same request. A file that is missing or does
not match answers an error; the storage is unchanged. -/
def lwsRead (h docJson : String) (blob : ByteArray) : IO (String × ByteArray) := do
  let noBytes (s : String) : String × ByteArray := (s, ByteArray.empty)
  match (← lwsTable.get)[h]? with
  | none => pure (noBytes (unknownLwsHandle h))
  | some open_ =>
      match parseJson docJson with
      | .error e => pure (noBytes (errJson s!"read: {toString e}"))
      | .ok j =>
          match loadedFiles j blob with
          | .error e => pure (noBytes (errJson e))
          | .ok files =>
              match Files.readBodies Seal.hacl open_.storageKey open_.mem open_.reads files with
              | .error e => pure (noBytes (errJson e))
              | .ok (mem', done) =>
                  lwsTable.modify (·.insert h
                    { open_ with mem := mem', hydrated := done ++ open_.hydrated, reads := [] })
                  pure (noBytes (okWith [("read", .number (toString done.length))]))

def lwsClose (h : String) : IO String := do
  let open_ ← lwsTable.modifyGet fun table => (table.contains h, table.erase h)
  let loading ← lwsLoading.modifyGet fun table => (table.contains h, table.erase h)
  pure (if open_ || loading then okWith [] else unknownLwsHandle h)

/-- The answer of `lwsSnapshot` and `solidSnapshot`: the snapshot document,
sealed under the storage key when the handle has one
(`Seal.sealSnapshot`). `optsJson` is the host's optional second argument,
`{"nonce":"<base64>"}`: 12 bytes from the host's random source, new for
every write. With no key the nonce is not used and the document is the
clear-text snapshot, as before. -/
def snapshotAnswer (key? : Option ByteArray) (optsJson : String) (doc : Json) : String :=
  let nonce? : Except String (Option ByteArray) :=
    if optsJson.trimAscii.toString == "" then .ok none
    else match parseJson optsJson with
      | .error e => .error s!"snapshot options: {toString e}"
      | .ok oj => match oj.getString? "nonce" with
        | none => .ok none
        | some t => match Base64.decode? t with
          | some b => .ok (some b)
          | none => .error "snapshot options: \"nonce\" is not base64"
  match nonce? with
  | .error e => errJson e
  | .ok n => match Seal.sealSnapshot Seal.hacl key? n doc with
    | .ok d => okWith [("snapshot", d)]
    | .error e => errJson e

/-- `lwsSnapshot(handle[, optionsJson])` -> `{"ok":true,"snapshot":{…}}`, the
durable form of the storage (`L4Factoidal.LWS.Snapshot`), sealed when the
handle has a storage key (`snapshotAnswer`). -/
def lwsSnapshot (h : String) (optsJson : String := "") : IO String := do
  match (← lwsTable.get)[h]? with
  | none => pure (unknownLwsHandle h)
  | some open_ =>
      if open_.files.isSome then
        pure (errJson "lwsSnapshot: this storage is kept in files (\"storage\": \"files\"); its bodies are in the body files, not in memory")
      else
      -- The other state rides in the snapshot as more members, which
      -- `memStateOfJson` does not read (`sideMembers`).
      let snap := match snapshotJson open_.mem.mem.toMem with
        | .object fs => Json.object (fs ++ sideMembers open_)
        | other => other
      pure (snapshotAnswer open_.storageKey optsJson snap)

/-! ## One writing process per storage directory; the encryption notice

Issue https://github.com/danbri/factoidal/issues/1135. Pure ops: the host
carries the exclusive create, the liveness probe and the removal; the
decision is `L4Factoidal.LWS.DirLock.decide`. -/

/-- The holder of a lock request document: `pid`, `command`, `started`,
`host`, `token`. -/
def lockHolderOfJson (j : Json) : Except String DirLock.Holder := do
  let pid ← match j.field? "pid" with
    | some (.number s) => (s.toNat?).elim (.error "lwsDirLock: \"pid\" is a natural number") .ok
    | _ => .error "lwsDirLock: \"pid\" is a natural number"
  let str (k : String) : Except String String :=
    (j.getString? k).elim (.error s!"lwsDirLock: \"{k}\" is a string") .ok
  let command ← str "command"
  let started ← str "started"
  let host ← str "host"
  let token ← str "token"
  if token.length < 16 then .error "lwsDirLock: \"token\" has at least 16 characters (random text of the process)"
  else pure { pid, command, started, host, token }

/-- `lwsDirLock({dir, pid, command, started, host, token, present?, alive?})`:
what a start does with the lock file of its storage directory.

    {"ok":true,"action":"create","file":F,"contents":C}
    {"ok":true,"action":"probe","pid":N}
    {"ok":true,"action":"refuse","message":M}
    {"ok":true,"action":"replace","file":F,"contents":C,"warning":W}

`present` is the text of the lock file when the exclusive create found one;
`alive` the result of the liveness probe of the `probe` answer. -/
def lwsDirLock (requestJson : String) : String :=
  match parseJson requestJson with
  | .error e => errJson s!"lwsDirLock: {toString e}"
  | .ok j =>
      match lockHolderOfJson j with
      | .error e => errJson e
      | .ok self =>
          let req : DirLock.Request :=
            { dir := (j.getString? "dir").getD ".", self
              present := j.getString? "present", alive := j.getBool? "alive" }
          match DirLock.decide req with
          | .create f c => okWith [("action", .string "create"), ("file", .string f), ("contents", .string c)]
          | .probe pid => okWith [("action", .string "probe"), ("pid", .number (toString pid))]
          | .refuse m => okWith [("action", .string "refuse"), ("message", .string m)]
          | .replace f c w => okWith [("action", .string "replace"), ("file", .string f),
                                      ("contents", .string c), ("warning", .string w)]

/-- `lwsAtRestNotice({dir, storageKey?})`: the start notice about encryption
at rest, `{"ok":true,"sealed":B,"keyId"?:K,"notice":N}`. A key text that is
not a storage key is refused with the same message as `lwsOpen`. -/
def lwsAtRestNotice (requestJson : String) : String :=
  match parseJson requestJson with
  | .error e => errJson s!"lwsAtRestNotice: {toString e}"
  | .ok j =>
      match DirLock.noticeOf ((j.getString? "dir").getD ".") (j.getString? "storageKey") with
      | .error e => errJson e
      | .ok (notice, kid?) =>
          okWith ([("sealed", .bool kid?.isSome)] ++
                  (kid?.map (fun k => [("keyId", Json.string k)])).getD [] ++
                  [("notice", .string notice)])

/-- `lwsStorageKeyNew({random})`: a new storage key from 32 random bytes of
the host (base64), `{"ok":true,"key":HEX64,"keyId":K}`. -/
def lwsStorageKeyNew (requestJson : String) : String :=
  match parseJson requestJson with
  | .error e => errJson s!"lwsStorageKeyNew: {toString e}"
  | .ok j =>
      match (j.getString? "random").bind L4Factoidal.LWS.Base64.decode? with
      | none => errJson "lwsStorageKeyNew: \"random\" is base64 of 32 random bytes"
      | some random =>
          match DirLock.newStorageKey random with
          | .error e => errJson e
          | .ok (key, kid) => okWith [("key", .string key), ("keyId", .string kid)]

/-- The op names this module serves. -/
def lwsOpNames : List String :=
  ["lwsOpen", "lwsStep", "lwsClose", "lwsSnapshot", "lwsFetched", "lwsDelivered", "lwsFlush",
   "lwsEgress", "lwsLoad", "lwsPersist", "lwsRead", "lwsDirLock", "lwsAtRestNotice", "lwsStorageKeyNew",
   "lwsAclReset"]

/-- What an op of this file does with a storage handle (owner requirement
for 0.21.0: only LWS code reads or changes the data of an LWS storage;
`L4Factoidal.LWS.AccessTheorems`). The handle table is `private` to this
file, so these ops are the only code of the engine that reaches a handle. -/
inductive LwsOpRole where
  /-- Answers a request with resource content: `Handler.step`, which asks
  `Authorization.decide` first (`lws_data_only_through_authorized_step`). -/
  | serve
  /-- Moves the durable form of the storage between the handle and the
  host's files (sealed under the storage key, `FACTOIDAL_LWS_KEY`, when the
  configuration has one). The host that stores the storage gets it. -/
  | persist
  /-- Changes the delivery state of notifications that routing already
  authorized (`Notifications.routed_authorized`); reads no resource. -/
  | deliver
  /-- Installs the keys of an authorization server; reads no resource. -/
  | issuerKeys
  /-- Replaces the root ACL resource of a handle opened for the operator,
  which answers no request (`lwsAclReset`, `NoLockout.reset`): only `/.acl`
  changes, and only to a root ACL that gives some agent `acl:Control` on the
  root. -/
  | operator
  /-- Forgets the handle. -/
  | close
  /-- Takes no handle and reads no storage. -/
  | noStorage
deriving DecidableEq, Repr

/-- The role of each op of this file. -/
def lwsOpRole : String → Option LwsOpRole
  | "lwsStep" => some .serve
  | "lwsOpen" | "lwsLoad" | "lwsRead" | "lwsPersist" | "lwsSnapshot" => some .persist
  | "lwsDelivered" | "lwsFlush" | "lwsEgress" => some .deliver
  | "lwsFetched" => some .issuerKeys
  | "lwsClose" => some .close
  | "lwsAclReset" => some .operator
  | "lwsDirLock" | "lwsAtRestNotice" | "lwsStorageKeyNew" => some .noStorage
  | _ => none

/-- Every op of this file has a role. -/
theorem lws_ops_classified : ∀ o ∈ lwsOpNames, (lwsOpRole o).isSome := by
  simp [lwsOpNames, lwsOpRole]

/-- **`lwsStep` is the only op that answers a request with resource content.** -/
theorem lws_only_lwsStep_serves : ∀ o ∈ lwsOpNames, lwsOpRole o = some .serve → o = "lwsStep" := by
  simp [lwsOpNames, lwsOpRole]

/-- The LWS and Solid ops that also take and give a byte region: the
request content in, the response content out. -/
def lwsBlobIoOpNames : List String := ["lwsStep", "solidStep", "lwsLoad", "lwsPersist", "lwsRead"]

end L4Wasm.Ops
