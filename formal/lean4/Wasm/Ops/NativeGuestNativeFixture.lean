import Wasm.Ops.NativeGuestClient

/-! The foreign entry points belong to the separate native test plugin. -/
namespace NativeGuestFixture

open L4Factoidal


open L4Factoidal.LWS
open L4Factoidal.LWS.NativeGuestClient
open L4Factoidal.LWS.Client.PrivateLoopback (base)

private opaque Capability : Type := Unit
private def unavailable : IO α := throw (IO.userError "native Guest fixture plugin unavailable")

@[extern "guest_fixture_open"]
private opaque openGuest (path : String) : IO Capability := unavailable

@[extern "guest_fixture_close"]
private opaque closeGuest (owner : @& Capability) : IO Unit := unavailable

@[extern "guest_fixture_seeds"]
private opaque guestSeeds (owner : @& Capability) : IO ByteArray := unavailable

@[extern "guest_fixture_read"]
private opaque guestRead (owner : @& Capability) (path : @& String) (limit : @& Nat) :
    IO (Option ByteArray) := unavailable

private abbrev Row := String × String × Nat × Nat × Nat

@[extern "guest_fixture_apply"]
private opaque guestApply (owner : @& Capability) (effects : @& Array Row) (bytes : @& ByteArray) :
    IO Unit := unavailable

@[extern "guest_fixture_entropy"]
private opaque guestEntropy (owner : @& Capability) (length : @& Nat) : IO ByteArray := unavailable

private def effect : Files.FileOp → Row
  | .write path temp offset length => (path, temp, 1, offset, length)
  | .append path offset length => (path, "", 2, offset, length)
  | .remove path => (path, "", 3, 0, 0)
  | .rename source destination => (source, destination, 4, 0, 0)

private def fileHost (owner : Capability) : NativeGuestPod.FileHost where
  read := guestRead owner
  apply plan := guestApply owner (plan.ops.map effect) plan.bytes
  entropy := guestEntropy owner

private def checked : Except String α → IO α
  | .ok value => pure value
  | .error error => throw (IO.userError error)

private def expect (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def done (profile : Profile) (op : Client.Op) : IO Completed := do
  match ← run profile op 100 with
  | .done result => return result
  | .failed error => throw (IO.userError s!"{op.kind}: {error.toString}")

private def response (profile : Profile) (op : Client.Op) : IO HTTP.Response := do
  let result ← done profile op
  let some reply := result.resource | throw (IO.userError "missing Guest resource response")
  return reply

private def etag (reply : HTTP.Response) : IO String := do
  let some (_, tag) := reply.headers.find? (·.1 == "etag") |
    throw (IO.userError "missing Guest resource ETag")
  return tag

private def withProfile (path : String) (useProfile : Profile → IO α) : IO α := do
  let owner ← openGuest path
  let result ← try
    let keys ← guestSeeds owner
    expect (keys.size == 160) "wrong Guest seed region"
    let material ← checked (NativeGuestPod.newGuestMaterial (keys.extract 0 64) (keys.extract 64 96))
    let issuer ← checked (newIssuerKeys (keys.extract 96 160) 100)
    let profile ← openProfile (fileHost owner) material issuer 100
    try useProfile profile
    finally close profile
  finally closeGuest owner
  let rejected ← try
    discard <| guestEntropy owner 1
    pure false
  catch _ => pure true
  expect rejected "a closed Guest capability still accepted a callback"
  return result

private def bookmark := base ++ "foafnaut/bookmarks/f33684e4e7dffbe0.jsonld"
private def body := "{ \"title\": \"café\" }\n".toUTF8

def runFixture (root : String) : IO Unit := do
  let savedTag ← withProfile root fun profile => do
    discard <| done profile { kind := "create", url := base, slug := "foafnaut", container := true }
    discard <| done profile {
      kind := "create", url := base ++ "foafnaut/", slug := "bookmarks", container := true }
    discard <| done profile {
      kind := "create", url := base ++ "foafnaut/bookmarks/", slug := "f33684e4e7dffbe0.jsonld"
      mediaType := "application/ld+json", body }
    let reply ← response profile { kind := "read", url := bookmark }
    expect (reply.status == 200 && reply.content == body) "Guest bookmark changed before close"
    etag reply
  withProfile root fun profile => do
    let reply ← response profile { kind := "read", url := bookmark }
    expect (reply.status == 200 && reply.content == body) "sealed Guest bookmark did not reopen"
    expect ((← etag reply) == savedTag) "sealed Guest bookmark ETag changed on reopen"
  IO.println "native Guest fixture: typed bookmark, sealed reopen, capability retirement passed"

end NativeGuestFixture

def main : List String → IO Unit
  | [root] => NativeGuestFixture.runFixture root
  | _ => throw (IO.userError "expected one synthetic Guest fixture directory")
