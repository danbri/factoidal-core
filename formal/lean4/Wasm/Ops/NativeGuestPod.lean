import Wasm.Ops.LwsClient

/-! Native-only LWS file lifecycle. The caller leases an OS-private pod
directory for the lifetime of the handle and implements file effects.
Nothing here starts a listener or resolves an address. Wire transports
and the token-issuer lifecycle remain separate. -/

namespace L4Factoidal.LWS.NativeGuestPod

open L4Factoidal.JSON
open L4Wasm.Ops (lwsOpen lwsLoad lwsStepWith lwsRead lwsPersist lwsClose)

structure GuestMaterial where
  identity : Client.NewAgent
  storageKey : String

/-- Identifying the default Guest account and securing its data are
separate. Its key material comes from independent OS entropy. -/
def newGuestMaterial (identityEntropy storageEntropy : ByteArray) : Except String GuestMaterial := do
  unless identityEntropy.size == 64 do throw "guest pod: expected 64 identity entropy bytes"
  let (storageKey, _) ← DirLock.newStorageKey storageEntropy
  let some identity := Client.newAgent L4Factoidal.Authz.hacl .eddsa identityEntropy |
    throw "guest pod: cannot generate the guest identity"
  return { identity, storageKey }

/-- The configured private token issuer's public data. Nothing from
a request can set it. -/
structure Issuer where
  iri : String
  jwks : Json

structure FileHost where
  /-- Read beneath the leased directory and enforce this byte cap while
  reading. `none` means absent. Other failures throw. -/
  read : (path : String) → (maxBytes : Nat) → IO (Option ByteArray)
  /-- Apply the LWS plan in order, preserving its crash-recovery
  semantics. Return only once the requested durability is achieved. -/
  apply : Files.Plan → IO Unit
  entropy : (bytes : Nat) → IO ByteArray

/-- The native callback ABI's closed file-plan row. -/
abbrev CallbackRow := String × String × Nat × Nat × Nat

def callbackRow : Files.FileOp → CallbackRow
  | .write path temp offset length => (path, temp, 1, offset, length)
  | .append path offset length => (path, "", 2, offset, length)
  | .remove path => (path, "", 3, 0, 0)
  | .rename source destination => (source, destination, 4, 0, 0)

private inductive Phase
  | ready
  | busy
  | closed

structure Pod where
  private mk ::
  private handle : String
  private files : FileHost
  private phase : IO.Ref Phase

private def fromResult : Except String α → IO α
  | .ok value => pure value
  | .error error => throw (IO.userError error)

private def reply (text : String) : Except String Json := do
  let some j := parseJson? text | throw "guest pod: invalid LWS reply"
  unless j.getBool? "ok" == some true do
    throw ((j.getString? "error").getD "guest pod: LWS operation failed")
  return j

private def str (j : Json) (key : String) : Except String String :=
  (j.getString? key).elim (.error s!"guest pod: missing {key}") .ok

private def nat (j : Json) (key : String) : Except String Nat :=
  ((j.field? key).bind fun
    | .number s => s.toNat?
    | _ => none).elim (.error s!"guest pod: invalid {key}") .ok

private def number (n : Nat) : Json := .number (toString n)

private def strings (j : Json) (field : String) : Except String (List String) := do
  let some xs := j.getArray? field | throw s!"guest pod: missing {field}"
  xs.mapM (fun
    | .string s => .ok s
    | _ => .error "guest pod: invalid read path")

private def requireSeed (host : FileHost) : IO Json := do
  let seed ← host.entropy 32
  unless seed.size == 32 do throw (IO.userError "guest pod: expected 32 fresh entropy bytes")
  return .string (Base64.encode seed)

private def readLimit : Nat := 64 * 1024 * 1024

private def readBatch (host : FileHost) (paths : List String) : IO (List Json × ByteArray) := do
  let (rev, blob) ← paths.foldlM (fun (acc, blob) path => do
    let bytes? ← host.read path (readLimit - blob.size)
    let item fields := Json.object (("path", .string path) :: fields)
    match bytes? with
    | none => return (item [("present", .bool false)] :: acc, blob)
    | some bytes =>
      unless blob.size + bytes.size ≤ readLimit do
        throw (IO.userError "guest pod: file read batch exceeds its limit")
      return (item [("length", number bytes.size)] :: acc, blob ++ bytes))
    (([] : List Json), ByteArray.empty)
  return (rev.reverse, blob)

private def checkedOps (j : Json) (blob : ByteArray) : Except String (Array Files.FileOp) := do
  let some ops := j.getArray? "plan" | throw "guest pod: file plan missing"
  unless (← nat j "bytes") == blob.size do throw "guest pod: file plan byte count differs"
  let (typed, last) ← ops.foldlM (fun (result, off) op => do
    let tag ← str op "op"
    if tag == "write" || tag == "append" then
      let path ← str op "path"
      let offset ← nat op "offset"
      let length ← nat op "length"
      unless offset == off && off + length ≤ blob.size do
        throw "guest pod: file plan byte range differs"
      let next ← if tag == "write" then pure (.write path (← str op "temp") off length)
        else pure (.append path off length)
      return (result.push next, off + length)
    if tag == "remove" then return (result.push (.remove (← str op "path")), off)
    if tag == "rename" then return (result.push (.rename (← str op "from") (← str op "to")), off)
    throw "guest pod: unknown file effect") ((#[] : Array Files.FileOp), 0)
  unless last == blob.size do throw "guest pod: file plan has unused bytes"
  return typed

/-- Decode the existing plan envelope and verify that its write/append
ranges consume the complete byte region in order. -/
def checkedPlan (j : Json) (blob : ByteArray) : Except String Files.Plan :=
  (checkedOps j blob).map (fun ops => { ops, bytes := blob })

/-- The checked plan keeps the original binary region for the writer. -/
theorem checkedPlan_keeps_bytes {j : Json} {blob : ByteArray} {plan : Files.Plan}
    (h : checkedPlan j blob = .ok plan) : plan.bytes = blob := by
  cases hx : checkedOps j blob with
  | error _ => simp [checkedPlan, hx, Except.map] at h
  | ok ops =>
    simp [checkedPlan, hx, Except.map] at h
    cases h
    rfl

private def applyPlan (host : FileHost) (j : Json) (blob : ByteArray) : IO Unit := do
  let plan ← fromResult (checkedPlan j blob)
  unless plan.ops.isEmpty do host.apply plan

private def persist (host : FileHost) (handle : String) : IO Unit := do
  let seed ← requireSeed host
  let (answer, blob) ← lwsPersist handle (Json.object [("seed", seed)]).toString
  applyPlan host (← fromResult (reply answer)) blob

private def feedLoad (host : FileHost) (handle : String) (j : Json) : IO (Json × ByteArray) := do
  let some load := j.field? "load" | throw (IO.userError "guest pod: missing load request")
  let paths ← fromResult (strings load "read")
  let (files, bytes) ← readBatch host paths
  let seed ← requireSeed host
  let (answer, blob) ← lwsLoad handle (Json.object [("files", .array files), ("seed", seed)]).toString bytes
  return (← fromResult (reply answer), blob)

/-- Open a sealed file-backed pod behind an already leased private
directory. Fallible reads or startup writes close the underlying handle.
Existing metadata must authenticate under the supplied storage key. -/
def openPod (host : FileHost) (owner baseIri : String) (issuer : Issuer) (storageKey : String)
    (now : Nat) : IO Pod := do
  discard <| fromResult (Seal.parseStorageKey storageKey)
  let authorization := Json.object [("issuers", .array [
    .object [("issuer", .string issuer.iri), ("jwks", issuer.jwks)]])]
  let config := Json.object [("baseIri", .string baseIri), ("owner", .string owner),
    ("auth", authorization), ("storage", .string "files"), ("storageKey", .string storageKey),
    ("notifications", .bool false), ("accessGrants", .bool false), ("now", number now)]
  let opened ← fromResult (reply (← lwsOpen config.toString))
  let handle ← fromResult (str opened "handle")
  try
    let (one, bytes) ← feedLoad host handle opened
    let (ready, bytes) ← if one.getBool? "ready" == some true then pure (one, bytes)
      else feedLoad host handle one
    unless ready.getBool? "ready" == some true do
      throw (IO.userError "guest pod: LWS load did not finish")
    applyPlan host ready bytes
    if ready.getBool? "changed" == some true then persist host handle
    return ⟨handle, host, ← IO.mkRef .ready⟩
  catch error =>
    discard <| lwsClose handle
    throw error

inductive Step where
  | response (response : HTTP.Response)
  | issuerKeys (issuer url : String)

private def stepWire (pod : Pod) (metadata : Json) (body : ByteArray) : IO (Json × ByteArray) := do
  let (answer, bytes) ← lwsStepWith pod.handle metadata.toString (some body)
  return (← fromResult (reply answer), bytes)

private def runStep (pod : Pod) (r : HTTP.Request) (now : Nat) : IO Step := do
  let target := if r.queryStr.isEmpty then r.path else r.path ++ "?" ++ r.queryStr
  let metadata := Json.object [("method", .string r.method), ("target", .string target),
    ("headers", .array (r.headers.map fun (n, v) => .array [.string n, .string v])), ("now", number now)]
  let (first, bytes) ← stepWire pod metadata r.content
  let (final, bytes) ← if (first.field? "read").isSome then do
    let paths ← fromResult (strings first "read")
    let (files, bytes) ← readBatch pod.files paths
    let envelope := Json.object [("files", .array files)]
    let (loaded, _) ← lwsRead pod.handle envelope.toString bytes
    discard <| fromResult (reply loaded)
    stepWire pod metadata r.content
    else pure (first, bytes)
  if let some fetch := final.field? "fetch" then
    return .issuerKeys (← fromResult (str fetch "issuer")) (← fromResult (str fetch "url"))
  let some response := final.field? "response" | throw (IO.userError "guest pod: response missing")
  let status ← fromResult (nat response "status")
  let some hs := response.getArray? "headers" | throw (IO.userError "guest pod: response headers missing")
  let headers ← fromResult (hs.mapM fun
    | .array [.string n, .string v] => .ok (n, v)
    | _ => .error "guest pod: invalid response header")
  let length ← fromResult (nat response "bodyBytes")
  unless length == bytes.size do throw (IO.userError "guest pod: response size differs")
  if final.getBool? "changed" == some true then persist pod.files pod.handle
  return .response { status, headers, body := "", bytes := some bytes }

/-- Serve one private request. A changed reply is returned only after the
file host acknowledges the persistence plan. A failed read, decode or
write closes the in-memory handle. A caller must reopen the durable pod. -/
def step (pod : Pod) (request : HTTP.Request) (now : Nat) : IO Step := do
  let acquired ← pod.phase.modifyGet fun
    | .ready => (true, .busy)
    | phase => (false, phase)
  unless acquired do throw (IO.userError "guest pod: busy or closed")
  try
    let response ← runStep pod request now
    pod.phase.set .ready
    return response
  catch error =>
    discard <| lwsClose pod.handle
    pod.phase.set .closed
    throw error

def close (pod : Pod) : IO Unit := do
  let previous ← pod.phase.modifyGet fun
    | .busy => (.busy, .busy)
    | phase => (phase, .closed)
  match previous with
  | .busy => throw (IO.userError "guest pod: busy")
  | .ready => discard <| lwsClose pod.handle
  | .closed => pure ()

#print axioms checkedPlan_keeps_bytes

end L4Factoidal.LWS.NativeGuestPod
