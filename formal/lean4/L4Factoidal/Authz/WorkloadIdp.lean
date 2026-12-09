/-
L4Factoidal.Authz.WorkloadIdp: a small local Workload Identity Provider for
the Workload Authorization Grant (WAG). It signs WAG assertions for the tools
of one person (for example the Qwen bookmark enricher on the Mac), so that
each tool gets an access token as itself from `authz-serve` and the pod gives
it only what a grant of the controller gives to its agent URI.

Specification: the IETF Internet-Draft "OAuth 2.0 Workload Authorization
Grant", revision 02 (https://datatracker.ietf.org/doc/html/draft-carleton-workload-authz-grant),
a profile of RFC 7523 section 2.1. Tracking:
https://github.com/danbri/factoidal-core/issues/1590. Design records:
`docs/designissues/2026-12-09-pod-access-for-tools.md`,
`docs/designissues/2026-12-08-agent-identity-and-delegation-in-the-browser.md`.

EXPERIMENTAL UNDER-REVIEWED CODE - USE WITH CARE - DO NOT CREATE PUBLIC
SERVICES USING THIS WITHOUT CAREFUL INDEPENDENT EXPERT REVIEW.

## What it does

* The key: one P-256 key (ES256), made from host random bytes by the
  `Crypto` primitive (HACL\* in `hacl`). The key file has the format of the
  authorization server's key file (`keysDoc`), so the host seals it in the
  same way. No signature code is in this module (`skills/crypto-policy`).
* The JWK Set: the public key with its RFC 7638 `kid`. The operator of
  `authz-serve` puts it in the registration (`WorkloadKeys.jwks`), so the
  authorization server makes no fetch for it.
* An assertion: header `alg` `ES256`, `typ` `oauth-wag+jwt`, `kid`; claims
  `iss` (this provider), `sub` (the tool name), `aud` (exactly the issuer
  identifier of the authorization server), `iat`, `exp` (`iat` + life, life 1
  to `maxAssertionLife` seconds, default 120), `jti` (16 random bytes, hex),
  and string claims that the registration requires (for example a tenant).
* The self-check: before it answers, `signAssertion` gives its own assertion
  to the authorization server's `validateAssertion`, with a registration
  made from its own published JWK Set and an empty list of used assertions.
  The assertion is returned only when that check gives the agent URI
  (`signAssertion_valid`). The check holds BECAUSE OF THIS RUN-TIME TEST,
  as for `issueToken`.

## Not here

* Proof of possession: a WAG assertion of draft -02 is a bearer assertion. A
  copy can be used once by the one who copied it, until `exp`
  (https://github.com/danbri/factoidal-core/issues/1535).
* Authentication of the tool to this provider: whoever can run the command
  and read the key file can sign for any `sub`. This is a provider for the
  tools of the person who holds the key file, on one machine.
-/
import L4Factoidal.Authz.Workload

namespace L4Factoidal.Authz.WorkloadIdp

open L4Factoidal.JSON
open L4Factoidal.JOSE
open L4Factoidal.Authz

/-- The default life of an assertion, in seconds. The authorization server
accepts at most `maxAssertionLife`. -/
def defaultLife : Nat := 120

/-- What the host asks the provider to sign. -/
structure AssertionRequest where
  /-- The provider's issuer identifier (`iss`). -/
  issuer : String
  /-- The tool name (`sub`). -/
  sub : String
  /-- The issuer identifier of the authorization server (`aud`). -/
  aud : String
  now : Nat
  life : Nat := defaultLife
  /-- String claims that the registration of this provider requires. -/
  claims : List (String × String) := []
  deriving Repr, BEq, DecidableEq

/-- The checks of a request before any signature is made. `http` issuers are
permitted (a local test); the authorization server decides, by its fetch
policy, whether it accepts the registration. -/
def requestOk (r : AssertionRequest) : Except String Unit := do
  if !issuerTextOk true r.issuer then
    throw "wag: issuer must be an http or https IRI with no query, fragment or space"
  if !issuerTextOk true r.aud then
    throw "wag: aud must be the http or https issuer identifier of the authorization server"
  if r.sub.isEmpty then throw "wag: sub (the tool name) must not be empty"
  if r.life == 0 || r.life > maxAssertionLife then
    throw s!"wag: life must be 1 to {maxAssertionLife} seconds"
  match r.claims.find? (fun kv => reservedClaims.contains kv.1) with
  | some kv => throw s!"wag: claim {kv.1} is set by the provider, not by the request"
  | none => pure ()

/-- The registration that the authorization server needs for this provider:
its issuer, its published JWK Set and the required claims. -/
def registrationOf (ks : KeyStore) (r : AssertionRequest) : WorkloadIssuer :=
  { issuer := r.issuer, keys := .jwks (jwksText ks r.now 0), claims := r.claims }

/-- The registration as JSON, in the form `authz-serve --workload-issuer`
reads (`workloadIssuerOf`). -/
def registrationJson (ks : KeyStore) (issuer : String) (now : Nat)
    (claims : List (String × String)) : Json :=
  .object ([ ("issuer", .string issuer), ("jwks", jwksJson ks now 0) ] ++
    (if claims.isEmpty then [] else [("claims", .object (claims.map fun kv => (kv.1, .string kv.2)))]))

def header (k : KeyRec) : Json :=
  .object [ ("alg", .string k.alg.name), ("typ", .string "oauth-wag+jwt"), ("kid", .string k.kid) ]

def payload (r : AssertionRequest) (jti : String) : Json :=
  .object ([ ("iss", .string r.issuer), ("sub", .string r.sub), ("aud", .array [.string r.aud])
           , ("iat", .number (toString r.now)), ("exp", .number (toString (r.now + r.life)))
           , ("jti", .string jti) ] ++ r.claims.map fun kv => (kv.1, .string kv.2))

/-- The context in which the provider checks its own assertion: the
authorization server named by `aud`, at the time of the request. No fetch:
the keys are in the registration. -/
def checkCtx (C : Crypto) (r : AssertionRequest) : Ctx :=
  { C, issuer := r.aud, now := r.now }

/-- The self-check of every assertion (module header). -/
def selfCheck (C : Crypto) (ks : KeyStore) (r : AssertionRequest) (t : String) : Bool :=
  decide (validateAssertion (checkCtx C r) [registrationOf ks r] [] t = .valid (agentUri r.issuer r.sub))

/-- The signed assertion before the self-check. `rnd`: bytes 0..64 two
ECDSA nonce candidates, 64..80 the `jti`. -/
def signRaw (C : Crypto) (ks : KeyStore) (r : AssertionRequest) (rnd : ByteArray) :
    Except String String :=
  match requestOk r with
  | .error e => .error e
  | .ok () =>
      match ks.current? with
      | none => .error "wag: the key file holds no current key"
      | some k =>
          if rnd.size < 80 then .error "wag: random must be at least 80 bytes" else
          let jti := L4Factoidal.Crypto.bytesToHex (rnd.extract 64 80)
          let h64 := Base64Url.encode (toStringCompact (header k)).toUTF8
          let p64 := Base64Url.encode (toStringCompact (payload r jti)).toUTF8
          let input := (h64 ++ "." ++ p64).toUTF8
          let sig? : Option ByteArray := match k.alg with
            | .es256 => match C.es256Sign k.secret input (rnd.extract 0 32) with
              | some s => some s
              | none => C.es256Sign k.secret input (rnd.extract 32 64)
            | .eddsa => some (C.eddsaSign k.secret input)
          match sig? with
          | none => .error "wag: the signing primitive refused both nonce candidates"
          | some sig => .ok (h64 ++ "." ++ p64 ++ "." ++ Base64Url.encode sig)

/-- Sign one assertion: `signRaw`, then the self-check (module header). -/
def signAssertion (C : Crypto) (ks : KeyStore) (r : AssertionRequest) (rnd : ByteArray) :
    Except String String :=
  match signRaw C ks r rnd with
  | .error e => .error e
  | .ok t => if selfCheck C ks r t then .ok t else .error "wag: the assertion failed its own check"

/-! ## Theorems -/

/-- An assertion that `signAssertion` returns is accepted by the
authorization server's `validateAssertion`, for the registration of this
provider and an empty used list, and gives the agent URI of `iss` and `sub`.
Says: the provider and the authorization server agree on the format. Does
not say: that another authorization server accepts it, or that the
signature primitive is correct (the run-time check rests on `C.verifiers`). -/
theorem signAssertion_valid {C : Crypto} {ks : KeyStore} {r : AssertionRequest}
    {rnd : ByteArray} {t : String} (h : signAssertion C ks r rnd = .ok t) :
    validateAssertion (checkCtx C r) [registrationOf ks r] [] t = .valid (agentUri r.issuer r.sub) := by
  unfold signAssertion at h
  split at h
  · cases h
  · split at h
    · rename_i hc
      cases h
      unfold selfCheck at hc
      exact of_decide_eq_true hc
    · cases h

/-- No assertion is signed for a request that `requestOk` refuses. -/
theorem signAssertion_requestOk {C : Crypto} {ks : KeyStore} {r : AssertionRequest}
    {rnd : ByteArray} {t : String} (h : signAssertion C ks r rnd = .ok t) :
    requestOk r = .ok () := by
  unfold signAssertion at h
  split at h
  · cases h
  · rename_i t' hraw
    unfold signRaw at hraw
    split at hraw
    · cases hraw
    · assumption

end L4Factoidal.Authz.WorkloadIdp
