/-
Wasm.Ops.Wag: the local Workload Identity Provider
(`L4Factoidal/Authz/WorkloadIdp.lean`, https://github.com/danbri/factoidal-core/issues/1590).
One op with no state: the host keeps the key file.

  wagIdp({"action":"keygen","entropy":B64(64),"now"?,"storageKey"?,"nonce"?})
    -> {"ok":true,"keys":DOC,"kid":K}
  wagIdp({"action":"registration","keys":DOC,"issuer":I,"now"?,"claims"?,"storageKey"?})
    -> {"ok":true,"registration":{"issuer","jwks","claims"?},"jwks":SET,"kid":K}
  wagIdp({"action":"sign","keys":DOC,"issuer":I,"sub":S,"aud":A,"now":N,"life"?,
          "claims"?,"random":B64(80),"storageKey"?})
    -> {"ok":true,"assertion":JWT,"agent":URI,"exp":N}

`keys` is the key file document (format `factoidal-authz-keys-1`), clear or
sealed under `storageKey` (the `FACTOIDAL_LWS_KEY` text) as the
authorization server's key file is. `registration` is the member of the
authorization server's `workloadIssuers` (`--workload-issuer FILE`) for this
provider. `claims` is an object of strings.

EXPERIMENTAL UNDER-REVIEWED CODE - USE WITH CARE - DO NOT CREATE PUBLIC
SERVICES USING THIS WITHOUT CAREFUL INDEPENDENT EXPERT REVIEW.
-/
import Wasm.Ops.Authz
import L4Factoidal.Authz.WorkloadIdp

namespace L4Wasm.Ops

open L4Factoidal.JSON
open L4Factoidal.Authz
open L4Factoidal.Authz.WorkloadIdp

private def wagNat? (j : Json) (k : String) : Option Nat :=
  match j.field? k with
  | some (.number s) => s.toNat?
  | _ => none

private def wagBytes? (j : Json) (k : String) : Option ByteArray :=
  (j.getString? k).bind L4Factoidal.LWS.Base64.decode?

private def wagClaims? (j : Json) : Except String (List (String × String)) :=
  match j.field? "claims" with
  | none => .ok []
  | some (.object cs) => cs.mapM fun (k, v) => match v with
      | .string s => .ok (k, s)
      | _ => .error s!"wag: claim {k} must be a string"
  | some _ => .error "wag: claims must be an object of strings"

private def wagKeys? (j : Json) (key? : Option ByteArray) : Except String KeyStore := do
  let doc? ← L4Factoidal.LWS.Seal.openSnapshot L4Factoidal.LWS.Seal.hacl key? (j.field? "keys")
  let some d := doc? | throw "wag: member \"keys\" (the key file) is required"
  let ks ← keyStoreOfDoc hacl d
  if ks.current?.isNone then throw "wag: the key file holds no current key"
  pure ks

def wagIdpOf (j : Json) : Except String Json := do
  let key? ← storageKeyOf? (j.getString? "storageKey")
  let now := (wagNat? j "now").getD 0
  match j.getString? "action" with
  | some "keygen" =>
      let some e := wagBytes? j "entropy"
        | throw "wag: keygen needs \"entropy\" (base64, 64 bytes from the host)"
      if e.size < 64 then throw "wag: entropy must be at least 64 bytes"
      let some k := mkKeyFirst hacl .es256 now [e.extract 0 32, e.extract 32 64]
        | throw "wag: the primitive refused both key candidates"
      let doc ← L4Factoidal.LWS.Seal.sealSnapshot L4Factoidal.LWS.Seal.hacl key?
        (wagBytes? j "nonce") (keysDoc { keys := [k] })
      pure (.object [("ok", .bool true), ("keys", doc), ("kid", .string k.kid)])
  | some "registration" =>
      let ks ← wagKeys? j key?
      let some iss := j.getString? "issuer" | throw "wag: member \"issuer\" is required"
      if !issuerTextOk true iss then
        throw "wag: issuer must be an http or https IRI with no query, fragment or space"
      let claims ← wagClaims? j
      pure (.object [ ("ok", .bool true), ("registration", registrationJson ks iss now claims)
                    , ("jwks", jwksJson ks now 0)
                    , ("kid", .string ((ks.current?.map (·.kid)).getD "")) ])
  | some "sign" =>
      let ks ← wagKeys? j key?
      let some iss := j.getString? "issuer" | throw "wag: member \"issuer\" is required"
      let some sub := j.getString? "sub" | throw "wag: member \"sub\" is required"
      let some aud := j.getString? "aud" | throw "wag: member \"aud\" is required"
      let some n := wagNat? j "now" | throw "wag: member \"now\" is required"
      let claims ← wagClaims? j
      let r : AssertionRequest :=
        { issuer := iss, sub, aud, now := n, life := (wagNat? j "life").getD defaultLife, claims }
      let rnd := (wagBytes? j "random").getD ByteArray.empty
      let t ← signAssertion hacl ks r rnd
      pure (.object [ ("ok", .bool true), ("assertion", .string t)
                    , ("agent", .string (agentUri iss sub))
                    , ("exp", .number (toString (n + r.life))) ])
  | some a => throw s!"wag: unknown action {a} (keygen, registration, sign)"
  | none => throw "wag: member \"action\" is required"

def wagIdp (optsJson : String) : IO String := do
  match parseJson optsJson with
  | .error e => pure (errJson s!"wag: not JSON: {toString e}")
  | .ok j =>
      match wagIdpOf j with
      | .ok r => pure (toStringCompact r)
      | .error e => pure (errJson e)

def wagOpNames : List String := ["wagIdp"]

end L4Wasm.Ops
