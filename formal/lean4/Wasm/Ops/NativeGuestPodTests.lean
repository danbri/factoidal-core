import Wasm.Ops.NativeGuestPod
import L4Factoidal.Authz.Server

/-! Synthetic encrypted pod lifecycle and failure replay. No filesystem
or network access is used by the profile itself. -/

open L4Factoidal
open L4Factoidal.JSON
open L4Factoidal.LWS
open L4Factoidal.LWS.NativeGuestPod

private def bytes (n : Nat) (v : UInt8) : ByteArray := ByteArray.mk (Array.replicate n v)

private def assertIO (test : Bool) (text : String) : IO Unit :=
  unless test do throw (IO.userError text)

private def checked : Except String α → IO α
  | .ok value => pure value
  | .error error => throw (IO.userError error)

private def rejected (operation : IO α) : IO Bool := do
  try
    discard operation
    return false
  catch _ =>
    return true

private def profileFileHost (disk : IO.Ref (Std.HashMap String ByteArray)) (fail : IO.Ref Bool)
    (seed : IO.Ref UInt8) : FileHost where
  entropy n := do
    let v ← seed.modifyGet fun v => (v, v + 1)
    return bytes n v
  read path cap := do
    let found := (← disk.get)[path]?
    assertIO ((found.map ByteArray.size).getD 0 ≤ cap) "test file exceeds cap"
    return found
  apply plan := do
    assertIO (!(← fail.get)) "synthetic file apply failure"
    disk.modify fun snapshot => plan.ops.foldl (fun files op =>
      match op with
      | .write path _ off len => files.insert path (plan.bytes.extract off (off + len))
      | .append path off len => files.insert path
          ((files[path]?.getD ByteArray.empty) ++ plan.bytes.extract off (off + len))
      | .remove path => files.erase path
      | .rename src dst =>
        match files[src]? with
        | some value => (files.erase src).insert dst value
        | none => files) snapshot

private def base : String := "https://foafnaut-guest.invalid/"
private def issuer : String := "https://foafnaut-guest.invalid"

private def req (method path : String) (headers : List (String × String) := [])
    (body : ByteArray := ByteArray.empty) : HTTP.Request :=
  { method, path, queryStr := "", headers, bytes := some body }

private def response (pod : Pod) (r : HTTP.Request) (now : Nat) : IO HTTP.Response := do
  match ← step pod r now with
  | .response reply => pure reply
  | .issuerKeys _ _ => throw (IO.userError "fixture unexpectedly asked for issuer keys")

private def addAuth (token : String) (r : HTTP.Request) : HTTP.Request :=
  { r with headers := ("authorization", "Bearer " ++ token) :: r.headers }

private def token (keys : Authz.KeyStore) (agent : String) : IO String :=
  let audience := Authorization.storageIri { baseIri := base } {}
  checked (Authz.issueToken Authz.hacl { issuer, alg := .eddsa } keys 100 (bytes 112 65) agent agent audience)

private def sealedDisk (disk : Std.HashMap String ByteArray) : Bool :=
  let meta? := disk[Files.metaPath]?.bind (fun b => (String.fromUTF8? b).bind parseJson?)
  meta?.any Seal.isSealed

private def checkLoadingCancel : IO Unit := do
  let opened ← L4Wasm.Ops.lwsOpen "{\"storage\":\"files\"}"
  let some handle := (parseJson? opened).bind (·.getString? "handle") |
    throw (IO.userError "fixture loading handle absent")
  let first ← L4Wasm.Ops.lwsClose handle
  assertIO ((parseJson? first).bind (·.getBool? "ok") == some true) "loading handle was not closed"
  let second ← L4Wasm.Ops.lwsClose handle
  assertIO ((parseJson? second).bind (·.getBool? "ok") == some false) "loading handle still exists"

private def envelope (plan : Files.Plan) : Json :=
  .object [("plan", plan.json), ("bytes", .number (toString plan.bytes.size))]

private def examplePlan : Files.Plan :=
  ({} : Files.Plan).write "x" "x.tmp" (bytes 2 1) |>.append "y" (bytes 1 2)

#guard (checkedPlan (envelope examplePlan) examplePlan.bytes).toOption.map (·.ops) == some examplePlan.ops
#guard !(checkedPlan (envelope examplePlan) (bytes 2 1)).isOk
#guard !(checkedPlan (envelope {examplePlan with ops := #[.write "x" "x.tmp" 1 2]}) examplePlan.bytes).isOk

def main : IO Unit := do
  checkLoadingCancel
  let material ← checked (newGuestMaterial (bytes 64 9) (bytes 32 17))
  let different ← checked (newGuestMaterial (bytes 64 10) (bytes 32 18))
  let some authKey := Authz.mkKey Authz.hacl .eddsa (bytes 32 29) 100 |
    throw (IO.userError "fixture issuer key failed")
  let keys : Authz.KeyStore := { keys := [authKey] }
  let trusted : Issuer := { iri := issuer, jwks := Authz.jwksJson keys 100 300 }
  let good ← token keys material.identity.agent
  let wrong ← token keys different.identity.agent
  let disk ← IO.mkRef ({} : Std.HashMap String ByteArray)
  let fail ← IO.mkRef false
  let seed ← IO.mkRef 1
  let host := profileFileHost disk fail seed
  let openFixture := openPod host material.identity.agent base trusted material.storageKey 100
  let pod ← openFixture
  assertIO (sealedDisk (← disk.get)) "fresh storage was not sealed"
  let get := req "GET" "/saved.jsonld"
  let payload := "{ \"title\": \"café\" }".toUTF8
  let post := req "POST" "/" [("slug", "saved.jsonld"), ("content-type", "application/ld+json")] payload
  assertIO ((← response pod post 100).status == 401) "unauthenticated write accepted"
  assertIO ((← response pod (addAuth wrong post) 100).status == 403) "different agent write accepted"
  assertIO ((← response pod (addAuth good post) 100).status == 201) "creation failed"
  let first ← response pod (addAuth good get) 100
  assertIO (first.status == 200 && first.content == payload) "read did not retain bytes"
  let some (_, etag) := first.headers.find? (fun h => h.1 == "etag") |
    throw (IO.userError "fixture resource did not report ETag")
  let updated := "{ \"title\": \"later\" }".toUTF8
  let put := req "PUT" "/saved.jsonld" [("if-match", etag), ("content-type", "application/ld+json")] updated
  assertIO ((← response pod (addAuth good put) 100).status == 204) "conditional update failed"
  assertIO ((← response pod (addAuth good put) 100).status == 412) "stale condition accepted"
  close pod
  assertIO (← rejected (response pod get 100)) "closed handle accepted a request"
  assertIO (← rejected (openPod host material.identity.agent base trusted different.storageKey 100))
    "different storage key admitted"
  let again ← openFixture
  let backed ← response again (addAuth good get) 100
  assertIO (backed.status == 200 && backed.content == updated) "reopen lost durable update"
  fail.set true
  let newPost := req "POST" "/" [("slug", "later.jsonld"), ("content-type", "application/ld+json")] payload
  assertIO (← rejected (response again (addAuth good newPost) 100)) "apply failure exposed success"
  assertIO (← rejected (response again (addAuth good get) 100)) "apply failure did not close handle"
  fail.set false
  let recovered ← openFixture
  assertIO ((← response recovered (addAuth good (req "GET" "/later.jsonld")) 100).status == 404)
    "failed write survived reopening"
  assertIO ((← response recovered (addAuth good get) 100).content == updated)
    "failed write damaged prior generation"
  close recovered
  IO.println "native guest pod: authorised sealed lifecycle, ETag, reopen and failure recovery passed"
