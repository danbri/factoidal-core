/-
L4Factoidal.Authz.Workload: the Workload Authorization Grant (WAG) of the
authorization server: an agent of another platform (for example a Claude
Managed Agent) gets an access token as itself.

Specification: the IETF Internet-Draft "OAuth 2.0 Workload Authorization
Grant", revision 02, a profile of RFC 7523 section 2.1 (JWT bearer grant).
It is a draft and can change. Design record:
`docs/designissues/2026-12-08-agent-identity-and-delegation-in-the-browser.md`,
section 6. Tutorial: `docs/web/hub/agent-grants-tutorial.md`.

EXPERIMENTAL UNDER-REVIEWED CODE - USE WITH CARE - DO NOT CREATE PUBLIC
SERVICES USING THIS WITHOUT CAREFUL INDEPENDENT EXPERT REVIEW.

## What is accepted

* Off unless the operator registers an issuer (`WorkloadIssuer`). Keys come
  from the registration (a JWK Set, a JWK Set URL, or the issuer's discovery
  document), never from the assertion.
* Header `typ` is `oauth-wag+jwt`. A JWT of another kind is refused.
* Claims `iss`, `sub`, `aud`, `exp`, `iat`, `jti` are required. `aud` is
  exactly this server's issuer identifier. `exp - iat` is at most
  `maxAssertionLife` seconds.
* Each claim that the registration requires has the registered value. This is
  the tenant check for an issuer that several customers share.
* An assertion (`iss`, `jti`) gives one token. The list of used assertions is
  in memory: a restart empties it, and two server processes do not share it.
* A scope in the request or in the assertion is refused (`invalid_scope`). The
  access tokens of this server have no scope, so a token could permit more than
  the requested scope.
* `nickname` is never read. `client_id` of the request is never read.

## What the token permits

The token's subject is the agent URI (`agentUri`), made from `iss` and `sub`.
It is never a person. This server gives no permission on a resource: the
storage permits only what a grant of its controller gives to that URI.

## Not here

Proof of possession: the draft leaves it open, so an assertion or a token that
is copied can be used by the one who copied it
(https://github.com/danbri/factoidal-core/issues/1535).
-/
import L4Factoidal.Authz.SubjectToken

namespace L4Factoidal.Authz

open L4Factoidal.JSON
open L4Factoidal.JOSE

def jwtBearerGrant : String := "urn:ietf:params:oauth:grant-type:jwt-bearer"
def wagProfile : String := "urn:ietf:params:oauth:grant-profile:wag"

/-! ## Registration -/

/-- Where the keys of a registered issuer come from. -/
inductive WorkloadKeys where
  /-- A JWK Set that the operator wrote into the registration (its text). -/
  | jwks (text : String)
  | jwksUri (url : String)
  /-- `<issuer>/.well-known/openid-configuration`, then its `jwks_uri`. -/
  | discovery
  deriving Repr, BEq, DecidableEq

/-- A platform whose agents may get tokens as themselves. -/
structure WorkloadIssuer where
  issuer : String
  keys : WorkloadKeys := .discovery
  /-- Claims an assertion must have, with their exact string values. -/
  claims : List (String × String) := []
  deriving Repr, BEq, DecidableEq

/-- An issuer identifier: `https` (`http` only when the fetch policy permits
it), no query, no fragment, no space. -/
def issuerTextOk (allowHttp : Bool) (iss : String) : Bool :=
  (iss.startsWith "https://" || (allowHttp && iss.startsWith "http://")) &&
    iss.toList.all (fun c => c != '#' && c != '?' && c != ' ')

/-- Claims a registration may not require: `nickname` is display text (the
draft: never in an authorization decision); the others have their own check. -/
def reservedClaims : List String := ["nickname", "iss", "sub", "aud", "exp", "iat", "nbf", "jti", "scope"]

/-- One member of a registration's `claims`. -/
def requiredClaimOf (issuer : String) (kv : String × Json) : Except String (String × String) :=
  if reservedClaims.contains kv.1 then
    .error s!"workload issuer {issuer}: the claim {kv.1} cannot be in claims"
  else match kv.2 with
    | .string s => .ok (kv.1, s)
    | _ => .error s!"workload issuer {issuer}: the claim {kv.1} must be a string"

/-- One registration, from JSON: `issuer`, then at most one of `jwks` (a JWK
Set) and `jwks_uri`, then `claims` (an object of strings). Another member is
an error, so a misspelt `claims` does not remove the tenant check. -/
def workloadIssuerOf (allowHttp : Bool) (j : Json) : Except String WorkloadIssuer := do
  let .object members := j | throw "a workload issuer must be a JSON object"
  for (k, _) in members do
    if !["issuer", "jwks", "jwks_uri", "claims"].contains k then
      throw s!"workload issuer: unknown member \"{k}\""
  let some issuer := j.getString? "issuer" | throw "workload issuer: member \"issuer\" is required"
  if !issuerTextOk allowHttp issuer then
    throw s!"workload issuer {issuer}: must be an https URL with no query and no fragment"
  let keys ← match j.field? "jwks", j.field? "jwks_uri" with
    | some _, some _ => throw s!"workload issuer {issuer}: give jwks or jwks_uri, not both"
    | some set, none =>
        let text := toStringCompact set
        match jwkSetKeys text with
        | some (_ :: _) => pure (WorkloadKeys.jwks text)
        | _ => throw s!"workload issuer {issuer}: jwks has no usable public key"
    | none, some (.string u) => pure (.jwksUri u)
    | none, some _ => throw s!"workload issuer {issuer}: jwks_uri must be a string"
    | none, none => pure .discovery
  let claims ← match j.field? "claims" with
    | none => pure []
    | some (.object cs) => cs.mapM (requiredClaimOf issuer)
    | some _ => throw s!"workload issuer {issuer}: claims must be an object"
  pure { issuer, keys, claims }

/-- The registrations; one issuer is registered once (the draft: at most one
registration may match an assertion). -/
def workloadIssuersOf (allowHttp : Bool) (js : List Json) : Except String (List WorkloadIssuer) := do
  let l ← js.mapM (workloadIssuerOf allowHttp)
  if decide (l.map (·.issuer)).Nodup then pure l
  else throw "a workload issuer is registered more than once"

/-! ## The agent URI -/

/-- Bytes written as themselves: ASCII letters, digits and `-._~:/@`, which
RFC 3986 section 3.5 permits in a fragment. -/
def plainByte (b : UInt8) : Bool :=
  let n := b.toNat
  (48 ≤ n && n ≤ 58) || (64 ≤ n && n ≤ 90) || (97 ≤ n && n ≤ 122) ||
    n == 45 || n == 46 || n == 47 || n == 95 || n == 126

def hexChar (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (55 + n)
def hexVal (c : Char) : Nat := if c.toNat < 65 then c.toNat - 48 else c.toNat - 55

def encByte (b : UInt8) : List Char :=
  if plainByte b then [Char.ofNat b.toNat] else ['%', hexChar (b.toNat / 16), hexChar (b.toNat % 16)]

def encBytes (l : List UInt8) : List Char := l.flatMap encByte

/-- The inverse of `encBytes`; only the proof uses it. -/
noncomputable def decBytes : List Char → List UInt8
  | '%' :: a :: b :: rest => UInt8.ofNat (hexVal a * 16 + hexVal b) :: decBytes rest
  | c :: rest => UInt8.ofNat c.toNat :: decBytes rest
  | [] => []

/-- The URI of an agent: the issuer, `#workload:`, and the percent-encoded
`sub`. A grant of the storage controller names this URI as its assignee. -/
def agentUri (iss sub : String) : String :=
  iss ++ String.ofList ('#' :: ("workload:".toList ++ encBytes sub.toUTF8.data.toList))

/-! ## Used assertions -/

/-- An assertion that gave a token; kept until `until_`. -/
structure UsedAssertion where
  issuer : String
  jti : String
  until_ : Nat
  deriving Repr, BEq, DecidableEq

/-- The most used assertions kept. At the limit the grant is refused, so a
full list never permits a replay. -/
def maxUsedAssertions : Nat := 4096

def isUsed (used : List UsedAssertion) (iss jti : String) : Bool :=
  used.any fun u => u.issuer == iss && u.jti == jti

def pruneUsed (now : Nat) (used : List UsedAssertion) : List UsedAssertion :=
  used.filter fun u => decide (now < u.until_)

/-! ## The assertion -/

/-- The longest `exp - iat` accepted, seconds. -/
def maxAssertionLife : Nat := 600

/-- RFC 7515 section 4.1.9: a media type; `application/` may be omitted. -/
def isWagTyp (t : String) : Bool :=
  t.toLower == "oauth-wag+jwt" || t.toLower == "application/oauth-wag+jwt"

/-- An OAuth error: the code and its description. -/
abbrev OAuthError := String × String

/-- What the claims of an assertion say, before its signature is checked. -/
structure Assertion where
  reg : WorkloadIssuer
  sub : String
  jti : String
  exp : Nat
  deriving Repr, BEq, DecidableEq

def requiredClaimsOk (reg : WorkloadIssuer) (c : Json) : Bool :=
  reg.claims.all fun (k, v) => c.getString? k == some v

/-- Every check of an assertion except its signature and its replay. -/
def assertionClaims (ctx : Ctx) (regs : List WorkloadIssuer) (p : Parsed) :
    Except OAuthError Assertion :=
  let bad (w : String) : Except OAuthError Assertion := .error ("invalid_grant", w)
  if !((p.header.getString? "typ").any isWagTyp) then
    bad "the assertion's typ is not oauth-wag+jwt (the agent platform must change this)"
  else match p.claims.getString? "iss", p.claims.getString? "sub", p.claims.getString? "jti",
      numClaim? p.claims "exp", numClaim? p.claims "iat" with
  | some iss, some sub, some jti, some e, some i =>
      match regs.find? (fun r => r.issuer == iss) with
      | none => bad "this server does not trust the assertion's issuer (the administrator of this authorization server can register it)"
      | some reg =>
          if sub.isEmpty || jti.isEmpty then bad "sub and jti must not be empty"
          else if !requiredClaimsOk reg p.claims then
            bad "the assertion does not have the claim values that this server's registration of the issuer requires"
          else if (p.claims.field? "aud").bind audience? != some [ctx.issuer] then
            bad "aud must be exactly this authorization server's issuer identifier"
          else if e - i > maxAssertionLife then
            bad s!"the assertion is valid for more than {maxAssertionLife} seconds"
          else match timesOk ctx p.claims with
            | .error w => bad w
            | .ok () =>
                match p.claims.field? "scope" with
                | none => .ok { reg, sub, jti, exp := e.toNat }
                | some (.string "") => .ok { reg, sub, jti, exp := e.toNat }
                | some _ => .error ("invalid_scope", "this server has no scopes: the storage controller's grants decide access")
  | _, _, _, _, _ => bad "iss, sub, aud, exp, iat and jti are required"

/-- The key `kid` of the JWK Set at `url`; an unknown `kid` fetches the set
again, at most once a second. -/
def jwksUrlKey (ctx : Ctx) (url : String) (kid : Option String) : KeyFound :=
  match lookup ctx.policy ctx.fs ctx.now url "application/json" with
  | .need n => .need n
  | .refused w => .refused w
  | .doc t =>
      match (jwkSetKeys t).map (keysForKid kid) with
      | none => .refused "the issuer's JWK Set does not parse"
      | some (k :: _) => .key k
      | some [] =>
          match lookup ctx.policy ctx.fs ctx.now url "application/json" (some 1) with
          | .need n => .need n
          | _ => .refused s!"the issuer publishes no key {kid.getD "(none)"}"

/-- The key for an assertion of a registered issuer. Its inputs are the
registration and `kid`: no key and no URL comes from the assertion. -/
def workloadKey (ctx : Ctx) (reg : WorkloadIssuer) (kid : Option String) : KeyFound :=
  match reg.keys with
  | .jwks text =>
      match (jwkSetKeys text).map (keysForKid kid) with
      | some (k :: _) => .key k
      | _ => .refused "the registration of the issuer has no such key"
  | .jwksUri url => jwksUrlKey ctx url kid
  | .discovery =>
      match lookup ctx.policy ctx.fs ctx.now (discoveryUrl reg.issuer) "application/json" with
      | .need n => .need n
      | .refused w => .refused w
      | .doc dt =>
          match parseJson? dt with
          | none => .refused "the issuer's discovery document is not JSON"
          | some disc =>
              if disc.getString? "issuer" != some reg.issuer then
                .refused "the issuer's discovery document names another issuer"
              else match disc.getString? "jwks_uri" with
                | none => .refused "the issuer's discovery document has no jwks_uri"
                | some ju => jwksUrlKey ctx ju kid

inductive WorkloadResult where
  /-- The agent URI. -/
  | valid (agent : String)
  | refused (e : OAuthError)
  | need (n : Need)
  deriving Repr, BEq, DecidableEq

/-- Claims, replay, key, signature, in this order. -/
def validateAssertion (ctx : Ctx) (regs : List WorkloadIssuer) (used : List UsedAssertion)
    (token : String) : WorkloadResult :=
  match parseJwt token with
  | .error w => .refused ("invalid_grant", w)
  | .ok p =>
      match assertionClaims ctx regs p with
      | .error e => .refused e
      | .ok a =>
          if isUsed used a.reg.issuer a.jti then
            .refused ("invalid_grant", "this assertion was used before (same iss and jti)")
          else if maxUsedAssertions ≤ (pruneUsed ctx.now used).length then
            .refused ("temporarily_unavailable", "too many assertions in a short time; try again later")
          else
            let uri := agentUri a.reg.issuer a.sub
            match withKey ctx p (workloadKey ctx a.reg (p.header.getString? "kid")) uri uri with
            | .valid s _ => .valid s
            | .refused w => .refused ("invalid_grant", w)
            | .need n => .need n

/-- The list after `token` gave an access token. -/
def noteUsed (ctx : Ctx) (regs : List WorkloadIssuer) (used : List UsedAssertion) (token : String) :
    List UsedAssertion :=
  match parseJwt token with
  | .error _ => used
  | .ok p =>
      match assertionClaims ctx regs p with
      | .error _ => used
      | .ok a => { issuer := a.reg.issuer, jti := a.jti, until_ := a.exp + ctx.leeway } ::
          pruneUsed ctx.now used

/-! ## Theorems -/

set_option maxRecDepth 20000 in
theorem byte_dec_enc : ∀ n : Fin 256,
    (plainByte (UInt8.ofNat n) = true →
      (Char.ofNat (UInt8.ofNat n).toNat ≠ '%' ∧
        UInt8.ofNat (Char.ofNat (UInt8.ofNat n).toNat).toNat = UInt8.ofNat n)) ∧
    UInt8.ofNat (hexVal (hexChar ((UInt8.ofNat n).toNat / 16)) * 16 +
      hexVal (hexChar ((UInt8.ofNat n).toNat % 16))) = UInt8.ofNat n := by
  decide

theorem decBytes_encByte (b : UInt8) (rest : List Char) :
    decBytes (encByte b ++ rest) = b :: decBytes rest := by
  have h := byte_dec_enc ⟨b.toNat, b.toNat_lt⟩
  simp only [UInt8.ofNat_toNat] at h
  unfold encByte
  split
  · rename_i hp
    obtain ⟨hne, he⟩ := h.1 hp
    simp only [List.cons_append, List.nil_append]
    rw [decBytes]
    · rw [he]
    · intro a b' r hc _
      exact hne hc
  · simp only [List.cons_append, List.nil_append, decBytes]
    rw [h.2]

theorem decBytes_encBytes (l : List UInt8) : decBytes (encBytes l) = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
      show decBytes (encByte b ++ encBytes l) = b :: l
      rw [decBytes_encByte, ih]

theorem split_at_hash : ∀ {a b x y : List Char}, '#' ∉ a → '#' ∉ b →
    a ++ '#' :: x = b ++ '#' :: y → a = b ∧ x = y
  | [], [], _, _, _, _, h => by simpa using h
  | [], c :: b, _, _, _, hb, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (by simp [← h.1]) hb
  | c :: a, [], _, _, ha, _, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (by simp [h.1]) ha
  | c :: a, d :: b, _, _, ha, hb, h => by
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := split_at_hash (fun m => ha (List.mem_cons_of_mem _ m))
        (fun m => hb (List.mem_cons_of_mem _ m)) h.2
      exact ⟨by rw [h.1, h1], h2⟩

/-- **Two agents never share a URI.**

Says: for issuers with no `#` (`issuerTextOk`), equal agent URIs come from equal
`iss` and equal `sub`. So a grant for an agent of one platform never reaches an
agent of another platform that has the same `sub`.

Does not say: that a platform gives each agent its own `sub`, or that no other
credential type of this server can name the same URI. -/
theorem agentUri_injective {i1 i2 s1 s2 : String}
    (h1 : '#' ∉ i1.toList) (h2 : '#' ∉ i2.toList) (h : agentUri i1 s1 = agentUri i2 s2) :
    i1 = i2 ∧ s1 = s2 := by
  have hl := congrArg String.toList h
  simp only [agentUri, String.toList_append, String.toList_ofList] at hl
  obtain ⟨ha, hb⟩ := split_at_hash h1 h2 hl
  refine ⟨String.toList_inj.mp ha, ?_⟩
  have hc := congrArg decBytes (List.append_cancel_left hb)
  rw [decBytes_encBytes, decBytes_encBytes] at hc
  have hd : s1.toUTF8 = s2.toUTF8 := by
    apply ByteArray.ext
    exact Array.toList_inj.mp hc
  exact String.toByteArray_inj.mp hd

theorem issuerTextOk_no_hash {b : Bool} {iss : String} (h : issuerTextOk b iss = true) :
    '#' ∉ iss.toList := by
  intro hm
  simp only [issuerTextOk, Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 _ hm
  simp at this

/-- What `assertionClaims` established about the registration. -/
theorem assertionClaims_registered {ctx : Ctx} {regs : List WorkloadIssuer} {p : Parsed}
    {a : Assertion} (h : assertionClaims ctx regs p = .ok a) :
    a.reg ∈ regs ∧ p.claims.getString? "iss" = some a.reg.issuer ∧
      requiredClaimsOk a.reg p.claims = true ∧
      (p.claims.field? "aud").bind audience? = some [ctx.issuer] := by
  unfold assertionClaims at h
  simp only at h
  split at h
  · cases h
  · split at h
    · rename_i iss sub jti e i hiss _ _ _ _
      split at h
      · cases h
      · rename_i reg hf
        have hm := List.mem_of_find?_eq_some hf
        have he := List.find?_some hf
        simp only [beq_iff_eq] at he
        split at h
        · cases h
        · split at h
          · cases h
          · rename_i hreq
            split at h
            · cases h
            · rename_i haud
              have hr : requiredClaimsOk reg p.claims = true := by simpa using hreq
              have ha : (p.claims.field? "aud").bind audience? = some [ctx.issuer] := by
                simpa using haud
              split at h
              · cases h
              · split at h
                · cases h
                · split at h
                  · cases h; exact ⟨hm, by rw [hiss, he], hr, ha⟩
                  · cases h; exact ⟨hm, by rw [hiss, he], hr, ha⟩
                  · cases h
    · cases h

/-- **A workload grant succeeds only for a registered issuer's signature.**

Says: when `validateAssertion` answers `valid`, the issuer is registered, the
assertion verified under the key that `workloadKey` found from that
registration, its audience is this server only, the registration's required
claims have their values, the (`iss`, `jti`) pair was not in the used list, and
the result is the agent URI of that issuer and `sub`.

Does not say: that the platform protects its keys, or that the signature
algorithm is secure. It holds for every `Crypto` record. -/
theorem validateAssertion_valid {ctx : Ctx} {regs : List WorkloadIssuer}
    {used : List UsedAssertion} {token agent : String}
    (h : validateAssertion ctx regs used token = .valid agent) :
    ∃ p a k, parseJwt token = .ok p ∧ assertionClaims ctx regs p = .ok a ∧ a.reg ∈ regs ∧
      p.claims.getString? "iss" = some a.reg.issuer ∧ requiredClaimsOk a.reg p.claims = true ∧
      (p.claims.field? "aud").bind audience? = some [ctx.issuer] ∧
      isUsed used a.reg.issuer a.jti = false ∧
      workloadKey ctx a.reg (p.header.getString? "kid") = .key k ∧
      verifyCompact ctx.C.verifiers k p.token = .verified ∧
      agent = agentUri a.reg.issuer a.sub := by
  unfold validateAssertion at h
  split at h
  · cases h
  · rename_i p hp
    split at h
    · cases h
    · rename_i a ha
      split at h
      · cases h
      · rename_i hu
        split at h
        · cases h
        · simp only at h
          split at h
          · rename_i s c hw
            cases h
            obtain ⟨k, hk, hv, hs, _⟩ := withKey_valid hw
            obtain ⟨h1, h2, h3, h4⟩ := assertionClaims_registered ha
            exact ⟨p, a, k, hp, ha, h1, h2, h3, h4, by simpa using hu, hk, hv, hs⟩
          · cases h
          · cases h

/-- With no registered issuer, no assertion is accepted. -/
theorem validateAssertion_none (ctx : Ctx) (used : List UsedAssertion) (token agent : String) :
    validateAssertion ctx [] used token ≠ .valid agent := by
  intro h
  obtain ⟨_, _, _, _, _, hm, _⟩ := validateAssertion_valid h
  cases hm

/-- The registration and `jti` that the claims give depend on the time only
through acceptance: two accepted readings of one assertion agree. -/
theorem assertionClaims_jti {ctx : Ctx} {regs : List WorkloadIssuer} {p : Parsed} {a : Assertion}
    (h : assertionClaims ctx regs p = .ok a) : p.claims.getString? "jti" = some a.jti := by
  unfold assertionClaims at h
  simp only at h
  repeat' split at h
  all_goals first | cases h; assumption | cases h

/-- **An assertion gives one token.**

Says: after `noteUsed` recorded an accepted assertion, the same token is not
accepted with the new list, at any time and for any document cache.

Does not say: that the list survives a restart, or that two server processes
share it. `noteUsed_keeps` says when an entry leaves the list. -/
theorem validateAssertion_replay {ctx ctx' : Ctx} {regs : List WorkloadIssuer}
    {used : List UsedAssertion} {token agent : String}
    (h : validateAssertion ctx regs used token = .valid agent) (agent' : String) :
    validateAssertion ctx' regs (noteUsed ctx regs used token) token ≠ .valid agent' := by
  intro h'
  obtain ⟨p, a, _, hp, ha, _, hi, _⟩ := validateAssertion_valid h
  obtain ⟨p', a', _, hp', ha', _, hi', _, _, hu, _⟩ := validateAssertion_valid h'
  rw [hp] at hp'
  cases hp'
  have e1 : a.reg.issuer = a'.reg.issuer := by rw [hi] at hi'; exact Option.some.inj hi'
  have e2 : a.jti = a'.jti := by
    have := assertionClaims_jti ha
    rw [assertionClaims_jti ha'] at this
    exact (Option.some.inj this).symm
  simp [noteUsed, hp, ha, isUsed, e1, e2] at hu

/-- An entry stays in the list until its time, which is the assertion's `exp`
plus the leeway; from then on `timesOk` refuses the assertion. -/
theorem noteUsed_keeps {ctx : Ctx} {regs : List WorkloadIssuer} {used : List UsedAssertion}
    {token : String} {u : UsedAssertion} (hu : u ∈ used) (ht : ctx.now < u.until_) :
    u ∈ noteUsed ctx regs used token := by
  unfold noteUsed
  split
  · exact hu
  · split
    · exact hu
    · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hu, by simpa using ht⟩)

end L4Factoidal.Authz
