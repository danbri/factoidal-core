import Wasm.Ops.NativeGuestClient

/-! A synthetic native LWS client transcript. It begins with an empty
client session and no token. File effects run in memory. -/

open L4Factoidal
open L4Factoidal.JSON
open L4Factoidal.LWS
open L4Factoidal.LWS.NativeGuestClient
open L4Factoidal.LWS.Client.PrivateLoopback (base)

private def assertIO (condition : Bool) (reason : String) : IO Unit :=
  unless condition do throw (IO.userError reason)

private def checked : Except String α → IO α
  | .ok value => pure value
  | .error error => throw (IO.userError error)

private def rejected (action : IO α) : IO Bool := do
  try
    discard action
    return false
  catch _ =>
    return true

private def seed (n : Nat) (v : UInt8) : ByteArray := ByteArray.mk (Array.replicate n v)

private def memoryHost (files : IO.Ref (Std.HashMap String ByteArray))
    (random : IO.Ref UInt8) : NativeGuestPod.FileHost where
  read path cap := do
    let raw := (← files.get)[path]?
    assertIO ((raw.map ByteArray.size).getD 0 ≤ cap) "unexpected fixture cap"
    return raw
  entropy n := do
    let nonce ← random.modifyGet fun nonce => (nonce, nonce + 1)
    return seed n nonce
  apply plan := files.modify fun snapshot =>
    plan.ops.foldl (fun disk effect =>
      match effect with
      | .write path _ off len => disk.insert path (plan.bytes.extract off (off + len))
      | .append path off len =>
        disk.insert path ((disk[path]?.getD ByteArray.empty) ++ plan.bytes.extract off (off + len))
      | .remove path => disk.erase path
      | .rename src dst =>
        match disk[src]? with
        | some bytes => (disk.erase src).insert dst bytes
        | none => disk) snapshot

private def done (profile : Profile) (op : Client.Op) (now : Nat := 100) : IO Completed := do
  match ← run profile op now with
  | .done result => pure result
  | .failed error => throw (IO.userError s!"{op.kind}: {error.toString}")

private def reply (profile : Profile) (op : Client.Op) (now : Nat := 100) : IO HTTP.Response := do
  let result ← done profile op now
  let some wire := result.resource | throw (IO.userError "main pod response absent")
  return wire

private def status (j : Json) : Option Nat :=
  match j.field? "status" with
  | some (.number s) => s.toNat?
  | _ => none

private def refused (profile : Profile) (op : Client.Op) (expected : Nat) : IO Unit := do
  match ← run profile op 100 with
  | .done _ => throw (IO.userError "expected refusal")
  | .failed error => assertIO (status error == some expected) s!"unexpected response {error.toString}"

private def make (profile : Profile) (parent slug relative : String) (container : Bool)
    (body : ByteArray := ByteArray.empty) : IO Unit := do
  let answer ← done profile {
    kind := "create", url := base ++ parent, slug, container
    mediaType := if container then "" else "application/ld+json", body }
  assertIO (answer.report.getString? "location" == some (base ++ relative)) "LWS chose another path"

private def tag (wire : HTTP.Response) : IO String := do
  let some (_, value) := wire.headers.find? (·.1 == "etag") | throw (IO.userError "ETag absent")
  return value

def main : IO Unit := do
  let disk ← IO.mkRef ({} : Std.HashMap String ByteArray)
  let nonce ← IO.mkRef 99
  let host := memoryHost disk nonce
  let guest ← checked (NativeGuestPod.newGuestMaterial (seed 64 13) (seed 32 15))
  let otherIdentity ← checked (NativeGuestPod.newGuestMaterial (seed 64 14) (seed 32 16))
  let issuer ← checked (newIssuerKeys (seed 64 17) 100)
  let profile ← openProfile host guest issuer 100
  let before ← nonce.get
  assertIO (← rejected (run profile { kind := "read", url := "https://example.org/" } 100))
    "outbound profile operation accepted"
  assertIO (← rejected (run profile { kind := "read", url := base ++ ".well-known/lws-token" } 100))
    "explicit issuer operation accepted"
  assertIO ((← nonce.get) == before) "rejected operation reached the driver"
  -- Creation is protected by WAC. The empty session must discover the
  -- mounted issuer, exchange a self-issued credential and retry it.
  make profile "" "foafnaut" "foafnaut/" true
  make profile "foafnaut/" "bookmarks" "foafnaut/bookmarks/" true
  make profile "foafnaut/" "history" "foafnaut/history/" true
  let old := "{ \"title\": \"café\" }\n".toUTF8
  let newer := "{\"title\":\"saved\"}\n".toUTF8
  let history := "{ \"items\": [ \"visit\" ] }\n".toUTF8
  let markPath := "foafnaut/bookmarks/f33684e4e7dffbe0.jsonld"
  let visitPath := "foafnaut/history/2023-11-15.jsonld"
  make profile "foafnaut/bookmarks/" "f33684e4e7dffbe0.jsonld" markPath false old
  make profile "foafnaut/history/" "2023-11-15.jsonld" visitPath false history
  let bookmark : Client.Op := { kind := "read", url := base ++ markPath }
  let visits : Client.Op := { kind := "read", url := base ++ visitPath }
  let first ← reply profile bookmark
  assertIO (first.status == 200 && first.content == old) "bookmark bytes changed"
  assertIO ((← reply profile visits).content == history) "history bytes changed"
  let originalTag ← tag first
  let replace : Client.Op := {
    kind := "update", url := bookmark.url, body := newer, mediaType := "application/ld+json"
    precondition := "ifMatch", tag := originalTag }
  assertIO ((← reply profile replace).status == 204) "conditional write failed"
  refused profile replace 412
  let current ← reply profile bookmark
  let newerTag ← tag current
  assertIO (current.content == newer && newerTag != originalTag) "updated bytes or ETag differ"
  let listed ← done profile { kind := "list", url := base ++ "foafnaut/bookmarks/" }
  let some members := listed.report.getArray? "members" | throw (IO.userError "list membership absent")
  assertIO (members.any (fun member => member.getString? "id" == some bookmark.url)) "bookmark not listed"
  close profile
  let other ← openProfile host {guest with identity := otherIdentity.identity} issuer 100
  refused other bookmark 403
  close other
  let reopened ← openProfile host guest issuer 500
  let saved ← reply reopened bookmark 500
  assertIO (saved.content == newer && (← tag saved) == newerTag) "sealed reopen altered the bookmark"
  assertIO ((← reply reopened visits 500).content == history) "sealed reopen altered history"
  close reopened
  IO.println "native guest client: issuer exchange, bookmark/history, ETag and sealed reopen passed"
