import Wasm.Ops.NativeGuestPod
import L4Factoidal.LWS.Client.PrivateLoopback
import L4Factoidal.Authz.Mount

/-! The built-in profile's private LWS client, issuer and file-backed pod.
No listener or network transport is installed. This entry is for
privileged browser profile operations on an already leased directory. -/

namespace L4Factoidal.LWS.NativeGuestClient

open L4Factoidal.JSON
open Client (Op Req Resp ClientState Session Action)
open Client.PrivateLoopback (base)
open NativeGuestPod (FileHost GuestMaterial)

/-- One stable issuer key store, provisioned from separate OS entropy
and kept by the host alongside the private profile. -/
def newIssuerKeys (entropy : ByteArray) (now : Nat) : Except String Authz.KeyStore := do
  unless entropy.size == 64 do throw "guest issuer: expected 64 fresh entropy bytes"
  let candidates := [entropy.extract 0 32, entropy.extract 32 64]
  let some key := Authz.mkKeyFirst Authz.hacl .eddsa now candidates |
    throw "guest issuer: the signing primitive rejected both keys"
  return { keys := [key] }

private inductive Phase
  | ready (session : Session)
  | busy
  | closed

structure Profile where
  private mk ::
  private pod : NativeGuestPod.Pod
  private authConfig : Authz.AuthzConfig
  private authState : Authz.AuthzState
  private entropy : Nat → IO ByteArray
  private phase : IO.Ref Phase

/-- Open the profile with its owner, storage key and stable private
issuer keys. The authority is shared with the checked client adapter. -/
def openProfile (host : FileHost) (material : GuestMaterial) (keys : Authz.KeyStore) (now : Nat) :
    IO Profile := do
  let some current := keys.current? | throw (IO.userError "guest issuer: no current key")
  let audience := Authorization.storageIri { baseIri := base } {}
  let config := Authz.mountedOn { issuer := "", alg := current.alg } base audience
  let issuer : NativeGuestPod.Issuer :=
    { iri := config.issuer, jwks := Authz.jwksJson keys now config.grace }
  let pod ← NativeGuestPod.openPod host material.identity.agent base issuer material.storageKey now
  let phase ← IO.mkRef (.ready { selfIssued := some material.identity.key, requireHttps := true })
  return ⟨pod, config, { keys }, host.entropy, phase⟩

private def fresh (profile : Profile) (n : Nat) : IO ByteArray := do
  let bytes ← profile.entropy n
  unless bytes.size == n do throw (IO.userError "guest client: entropy length differs")
  return bytes

/-- Bind a request to the private transport before choosing the mounted
issuer or pod. The issuer's existing form parser accepts UTF-8 text;
resource requests keep their untouched byte representation. -/
private def route (profile : Profile) (request : Req) (now : Nat) : IO (HTTP.Response × Bool) := do
  let some input := Client.PrivateLoopback.request request |
    throw (IO.userError "guest client: request leaves the private origin")
  if Authz.owns profile.authConfig input.path then
    let path := (input.path.splitOn "?").headD input.path
    let some form := String.fromUTF8? input.content |
      throw (IO.userError "guest issuer: form is not UTF-8")
    let request := { input with path, body := form }
    let random ← fresh profile 112
    let (answer, _, changed) := Authz.step Authz.hacl profile.authConfig profile.authState now random request
    unless !changed do throw (IO.userError "guest issuer: unexpected key rotation")
    match answer with
    | .respond response => return (response, false)
    | .need _ => throw (IO.userError "guest issuer: external dependency refused")
  else
    match ← NativeGuestPod.step profile.pod input now with
    | .response response => return (response, true)
    | .issuerKeys _ _ => throw (IO.userError "guest pod: preconfigured issuer keys did not suffice")

/-- The normal Lean client report and the exact final resource response
when the result is from a main pod request. Issuer replies never cross
this boundary. -/
structure Completed where
  report : Json
  resource : Option HTTP.Response

inductive Result where
  | done (value : Completed)
  | failed (error : Json)

private def drive (profile : Profile) (now : Nat) :
    Nat → ClientState → Action → Option HTTP.Response → IO (Session × Result)
  | _, state, .done result, resource => pure (state.session, .done { report := result, resource })
  | _, state, .fail error, _ => pure (state.session, .failed error)
  | 0, _, .fetch _, _ => throw (IO.userError "guest client: request limit reached")
  | fuel + 1, state, .fetch request, _ => do
    -- Draw the client input before invoking the storage operation, so an
    -- entropy failure cannot turn a committed write into a failed result.
    let random ← fresh profile 112
    let (wire, isPod) ← route profile request now
    let (next, action) :=
      Client.step Authz.hacl state (.response (Client.PrivateLoopback.response wire now random))
    let resource := match state.phase with
      | .main => if isPod then some wire else none
      | _ => none
    drive profile now fuel next action resource

/-- Browser profile calls use the ordinary LWS resource and container
operations. The client still decides every discovery and token step. -/
def profileOperation (kind : String) : Bool :=
  ["head", "read", "list", "create", "update", "delete"].contains kind

theorem profileOperation_refuses_raw : profileOperation "raw" = false := rfl

/-- A profile edit must be conditional on the exact strong ETag the
caller read. A 412 returns to the caller for a fresh read and merge. -/
def conditionalEdit (op : Op) : Bool :=
  if op.kind == "update" || op.kind == "delete" then
    op.precondition == "ifMatch" && op.retry412 == 0 && op.tag != "*" && op.tag.startsWith "\"" &&
      Client.entityTagList? op.tag == some [op.tag]
  else true

theorem conditionalEdit_refuses_wildcard :
    conditionalEdit { kind := "update", precondition := "ifMatch", tag := "*" } = false := by
  simp [conditionalEdit]

/-- Execute one operation through the Lean client and private transport.
Transport exceptions close the profile handle. A normal LWS refusal is
returned with the structured status and preserves the usable session. -/
def run (profile : Profile) (operation : Op) (now : Nat) : IO Result := do
  unless profileOperation operation.kind do throw (IO.userError "guest client: unsupported profile operation")
  unless conditionalEdit operation do throw (IO.userError "guest client: write requires its read ETag")
  let some target := Client.PrivateLoopback.target? operation.url |
    throw (IO.userError "guest client: resource is outside the private origin")
  if Authz.owns profile.authConfig target then
    throw (IO.userError "guest client: issuer is not a profile resource")
  let ready ← profile.phase.modifyGet fun
    | .ready session => (some session, .busy)
    | phase => (none, phase)
  let some session := ready | throw (IO.userError "guest client: busy or closed")
  try
    let (initial, action) := Client.start Authz.hacl operation session
    let (session, result) ← drive profile now initial.fuel initial action none
    profile.phase.set (.ready session)
    return result
  catch error =>
    NativeGuestPod.close profile.pod
    profile.phase.set .closed
    throw error

def close (profile : Profile) : IO Unit := do
  let old ← profile.phase.modifyGet fun
    | .busy => (.busy, .busy)
    | previous => (previous, .closed)
  match old with
  | .busy => throw (IO.userError "guest client: busy")
  | .ready _ => NativeGuestPod.close profile.pod
  | .closed => pure ()

#print axioms profileOperation_refuses_raw
#print axioms conditionalEdit_refuses_wildcard

end L4Factoidal.LWS.NativeGuestClient
