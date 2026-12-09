/-
L4Factoidal.Authz.WorkloadIdpTests: `#guard`s of the local Workload Identity
Provider (`Authz/WorkloadIdp.lean`, https://github.com/danbri/factoidal-core/issues/1590)
against the authorization server's token endpoint (`Authz/Server.lean`),
with the stub primitives of `Authz/Tests.lean`.
-/
import L4Factoidal.Authz.WorkloadIdp
import L4Factoidal.Authz.Tests

namespace L4Factoidal.Authz.WorkloadIdpTests

open L4Factoidal.JSON
open L4Factoidal.JOSE
open L4Factoidal.Authz
open L4Factoidal.Authz.WorkloadIdp
open L4Factoidal.Authz.Tests

def idp : String := "http://127.0.0.1:4100/wip"
def idpKeys : KeyStore := { keys := [(mkKey stub .es256 (bytesOf 32 3) now).get!] }
/-- 80 "random" bytes: nonces 0..64, jti 64..80. -/
def rnd80 (b : UInt8 := 5) : ByteArray := bytesOf 80 b

def req (sub : String := "qwen-enricher") (life : Nat := 120) (at_ : Nat := now)
    (claims : List (String × String) := []) : AssertionRequest :=
  { issuer := idp, sub, aud := asIssuer, now := at_, life, claims }

def sign (r : AssertionRequest) (b : UInt8 := 5) : Except String String :=
  signAssertion stub idpKeys r (rnd80 b)

-- The registration that the provider prints is read by the server's parser.
def idpRegs : List WorkloadIssuer :=
  (workloadIssuersOf true [registrationJson idpKeys idp now []]).toOption.getD []
#guard idpRegs.length == 1
def icfg : AuthzConfig := { cfg with workloadIssuers := idpRegs }

def assertionOf (r : AssertionRequest) (b : UInt8 := 5) : String := (sign r b).toOption.getD ""

-- A signed assertion has the WAG header and claims.
#guard (sign (req)).toBool
#guard (headerKid? (assertionOf (req))) == some (idpKeys.current?.get!.kid)
#guard ((parseJwt (assertionOf (req))).toOption.map (·.header.getString? "typ")) == some (some "oauth-wag+jwt")
#guard ((claimsOf? (assertionOf (req))).bind (·.getString? "sub")) == some "qwen-enricher"
#guard ((claimsOf? (assertionOf (req))).bind (·.getString? "iss")) == some idp

-- The token endpoint gives a token whose subject is the agent URI of the tool.
def qwenUri : String := agentUri idp "qwen-enricher"
#guard qwenUri == "http://127.0.0.1:4100/wip#workload:qwen-enricher"
#guard (match run (wagForm (assertionOf (req))) (c := icfg) with
        | .issued _ _ s _ res => s == qwenUri && res == storage
        | _ => false)

-- One assertion gives one token; a second assertion (new jti) gives another.
def istep (st : AuthzState) (a : String) : StepResult × AuthzState × Bool :=
  step stub icfg st now rnd (tokenReq (form (wagForm a)))
#guard statusOf (istep st0 (assertionOf (req))) == 200
#guard statusOf (istep (istep st0 (assertionOf (req))).2.1 (assertionOf (req))) == 400
#guard statusOf (istep (istep st0 (assertionOf (req))).2.1 (assertionOf (req) 6)) == 200

-- An expired assertion is refused (iat 600 s ago, life 120, leeway 60).
#guard errorOf (run (wagForm (assertionOf (req (at_ := now - 600)))) (c := icfg)) == some "invalid_grant"
-- An assertion for another authorization server is refused.
#guard errorOf (run (wagForm (assertionOf { req with aud := "https://other.example" })) (c := icfg)) ==
  some "invalid_grant"
-- A provider that is not registered is refused.
#guard errorOf (run (wagForm (assertionOf (req))) (c := wcfg)) == some "invalid_grant"

-- Requests that the provider refuses: no signature is made.
#guard !(sign (req (life := 0))).toBool
#guard !(sign (req (life := maxAssertionLife + 1))).toBool
#guard (sign (req (life := maxAssertionLife))).toBool
#guard !(sign (req (sub := ""))).toBool
#guard !(sign (req (claims := [("aud", "x")]))).toBool
#guard !(sign { req with issuer := "ftp://x" }).toBool
#guard !(signAssertion stub idpKeys (req) (bytesOf 79 5)).toBool
#guard !(signAssertion stub {} (req) (rnd80)).toBool

-- A required claim (a tenant) is in the assertion and in the registration.
def tcfg : AuthzConfig :=
  { cfg with workloadIssuers :=
      (workloadIssuersOf true [registrationJson idpKeys idp now [("tenant", "danbri")]]).toOption.getD [] }
#guard (run (wagForm (assertionOf (req (claims := [("tenant", "danbri")])))) (c := tcfg)).isIssued
#guard errorOf (run (wagForm (assertionOf (req))) (c := tcfg)) == some "invalid_grant"

end L4Factoidal.Authz.WorkloadIdpTests
