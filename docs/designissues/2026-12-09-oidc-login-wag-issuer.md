# A login service that issues WAG assertions for a person's agents (2026-12-09)

Status: design only. Nothing is deployed. Tracking:
https://github.com/danbri/factoidal-core/issues/1590.

Owner, 2026-12-09, verbatim: "yes but keep WAG firmly in sights. We could run something on fly.dev
that lets people login with OIDC and also does itself WAG ...?"

Earlier records: `2026-12-09-pod-access-for-tools.md` (stages A to C),
`2026-12-08-agent-identity-and-delegation-in-the-browser.md` (WAG draft -02, sections 2, 6 and 8).
Specification: draft-carleton-workload-authz-grant revision 02
(https://datatracker.ietf.org/doc/html/draft-carleton-workload-authz-grant), an individual
Internet-Draft. It can change.

EXPERIMENTAL UNDER-REVIEWED CODE - USE WITH CARE - DO NOT CREATE PUBLIC SERVICES USING THIS WITHOUT
CAREFUL INDEPENDENT EXPERT REVIEW.

## 1. Summary

1. The service is a Workload Identity Provider (WIP) in the sense of the draft, with one tenant for
   each person. A person logs in with OpenID Connect (Google or GitHub), registers agents, and each
   agent gets short WAG assertions from the service.
2. A pod's authorization server (`authz-serve`) registers the service once as a workload issuer,
   with the person's tenant as a required claim. The pod's controller then grants paths to each
   agent URI, as in stage A.
3. Stage A (`factoidal wag-idp`, `L4Factoidal/Authz/WorkloadIdp.lean`) is the same provider with
   one tenant, on one machine, with no login. The service adds login, tenants, agent credentials and
   revocation; the assertion format and the self-check stay the same.
4. It stays private (an allow-list of logins) until an independent expert review.

## 2. Actors

| actor | what it is | what it holds |
| --- | --- | --- |
| person | the owner of a pod and of agents | a Google or GitHub account |
| login provider | Google (OpenID Connect) or GitHub (OAuth 2.0; GitHub has no OpenID Connect ID token for users) | the person's account |
| WIP service | the new service, on Fly | one ES256 signing key for each key generation; the tenant table; the agent table |
| agent | a program of the person (the Qwen enricher on the Mac, a Claude Managed Agent, a CI job) | an agent credential issued by the WIP service |
| authorization server | `authz-serve` of a pod | the WIP registration (issuer, keys or `jwks_uri`, required `tenant`) |
| storage | `lws-serve` | access grants that name agent URIs |

## 3. Flows

### 3.1 Login and tenant

1. The person opens the service and logs in with Google (authorization code flow with PKCE, ID
   token validated against Google's discovery document) or GitHub (OAuth 2.0 code flow, then
   `GET /user` for the numeric account id).
2. The service maps the login to a tenant: `tenant = "google:" + sub` or `"github:" + id`. The
   numeric GitHub id and the Google `sub` do not change when the person changes a name or an email,
   so a login name is never the tenant.
3. Allow-list: only logins in the operator's list get a tenant (section 8).

### 3.2 Agent registration

1. The person names an agent (`qwen-enricher`). The service makes the agent record:
   `(tenant, agent name, credential, created, revoked)`.
2. The agent credential is one of:
   - a public key that the agent made (preferred): the agent proves possession with a signed
     request to the service (a self-issued JWT, as the CID suite of `authz-serve` reads), so the
     service holds no secret of the agent;
   - a random client secret, shown once (for an agent that cannot keep a key).
3. The agent's WAG `sub` is the agent name, unique in the tenant. The service refuses a second
   live agent with the same name in one tenant.

### 3.3 Assertion

1. The agent asks the service for an assertion: `POST /assert` with its credential and `aud` (the
   issuer identifier of the authorization server it will use).
2. The service signs (header `alg` `ES256`, `typ` `oauth-wag+jwt`, `kid`; claims `iss` = the
   service, `sub` = agent name, `tenant` = the person's tenant, `aud` = exactly the requested
   authorization server, `iat`, `exp` = `iat` + 120, `jti` = 16 random bytes). It answers only after
   the self-check of `signAssertion` (the authorization server's own `validateAssertion` accepts it).
3. The agent sends it to the authorization server's token endpoint (`grant_type`
   `urn:ietf:params:oauth:grant-type:jwt-bearer`, `resource` = the storage) and gets an access token
   of at most 300 s whose subject is the agent URI.

### 3.4 Registration of the service at a pod

The pod's operator writes one registration for each person whose agents may use the pod:

```json
{"issuer": "https://wip.example.fly.dev", "claims": {"tenant": "github:12345"}}
```

With no `jwks`, `authz-serve` reads `ISSUER/.well-known/openid-configuration` and then
`jwks_uri` (`WorkloadKeys.discovery`), through the egress decision (`Net/Egress.lean`). The draft
allows one registration for each issuer, so a pod that admits agents of two people of the same
service needs a change: a registration that lists several tenants. That is a small change in
`Workload.lean` (`claims` with a set of permitted values for one claim); it is not made yet.

The agent URI is `ISSUER#workload:` + the percent-encoded `sub`. Two tenants can have agents with
the same name, so the agent URI must also hold the tenant. Two choices:

- (a) `sub` = `tenant/agent` (for example `github:12345/qwen-enricher`). No change in
  `authz-serve`. The agent URI holds the tenant.
- (b) `sub` = agent name, and `authz-serve` adds the tenant to the agent URI. A change in
  `agentUri` and its injectivity theorem.

Proposal: (a). It keeps `agentUri_injective` as it is and makes the URI that a grant names
unambiguous for any reader.

## 4. Revocation and lifetime

| what is revoked | how | when it takes effect |
| --- | --- | --- |
| one agent | the person marks it revoked in the service | the next assertion request (at most 120 s of assertion life, then at most 300 s of access token life) |
| the agent's access to one pod | the pod's controller removes the grant | the next request to the storage |
| a person's tenant at a pod | the pod's operator removes the registration | restart of `authz-serve` |
| a service signing key | rotation: a new key signs, the old key stays in the JWK Set for 120 s + leeway | the next fetch of the JWK Set by each authorization server (at most once a second for an unknown `kid`) |
| the whole service | the pod's operator removes every registration of the service | restart of `authz-serve` |

Assertion life: 120 s by default (`defaultLife`), never more than 600 s (`maxAssertionLife`).
An access token lives at most 300 s (lws10-core).

## 5. The bearer assertion risk of draft -02, and what limits it

Draft -02 defines no proof of possession: an assertion is a bearer assertion. Whoever copies it can
use it. The access token is also a bearer token. Open issue with an expected failure:
https://github.com/danbri/factoidal-core/issues/1535.

What limits a copy:

1. `aud` names one authorization server exactly; another server refuses it.
2. One use: `authz-serve` records (`iss`, `jti`) and refuses a second use until `exp` + leeway. The
   list is in memory, so a restart empties it, and two `authz-serve` processes do not share it.
3. Life of 120 s, and an access token of 300 s with one audience (the storage).
4. The grant decides what the token reaches: a copied qwen-enricher token reads bookmarks and
   history and writes only in `/foafnaut/enrichment/qwen/`.
5. TLS on every hop (Fly terminates HTTPS; the pod is behind HTTPS).

What does not limit a copy: a copy used before the agent uses the original is accepted, and the
agent's own request is then refused. A token stolen from the agent's memory is usable for its life.

The agent credential (section 3.2) is a stronger secret than an assertion: it can make assertions
for as long as it is not revoked. A public key credential with the private key in the OS keychain
limits this; a client secret does not.

## 6. Invariants of https://github.com/danbri/factoidal/issues/1120 that the service touches

The gate of section 5 of `2026-10-28-feature-combination-safety.md`, for the new surface:

1. Kind: a new server (login, agent registration, assertion endpoint) and a new issuer at existing
   authorization servers. No change of the token endpoint.
2. Principals: the person (by the login provider), the agent (by its credential). An assertion is
   given only for an agent of the logged-in person's tenant, to that agent.
3. Access decision: none at the service. The storage decides from grants.
4. Credentials: receives login codes and agent credentials; gives assertions of 120 s. The service
   signing key and the tenant table are the secrets. The key is in the Fly secret store or a sealed
   file (`FACTOIDAL_LWS_KEY`), never in the image or the repository.
5. Outbound requests: the login providers' discovery, token and user endpoints, through the egress
   decision. An agent supplies no URL; `aud` is checked as an issuer identifier and never fetched.
6. Browser reach: the login pages use a session cookie (`Secure`, `HttpOnly`, `SameSite=Lax`) and
   a CSRF token on each form. The assertion endpoint takes no cookie: a page cannot get an
   assertion with the person's session (I7, credentials not reachable by a page of another origin).
7. Limits: assertion requests for each agent and for each tenant; failed agent credentials limited
   by default, with a `--dangerously-` option to turn the limit off (owner rule of 2026-10-28).
8. Records: an audit log of logins, agent changes and assertions issued (tenant, agent, `aud`,
   `jti`, time), never an assertion or a token.
9. Invariants: I5 (no fetch of a private address: the egress decision), I7 (no credential reachable
   from a page). The open-proxy invariant: the service fetches only the login providers' fixed URLs.
10. Default off: a pod admits the service only when its operator registers it.

## 7. Why it stays private until review

The experimental code notice applies: "DO NOT CREATE PUBLIC SERVICES USING THIS WITHOUT CAREFUL
INDEPENDENT EXPERT REVIEW." A WIP that anyone can log in to is a public service that signs
identities other servers trust. So:

- The service admits only the logins in the operator's allow-list (a Fly secret: a list of
  `google:SUB` and `github:ID`).
- No pod other than the owner's registers it.
- Before the list is opened: an independent review of the login flows, the agent credential, the
  key storage and rotation, the rate limits, and the bearer risk of section 5.

## 8. Comparison: Claude Managed Agents or Claude Tag as the issuer

| point | our WIP service | Claude Managed Agents / Claude Tag as the WIP |
| --- | --- | --- |
| who runs the issuer | the owner, on Fly | Anthropic |
| which agents | any program of the person (local tools, CI jobs, other platforms' agents through their own credential) | agents that run on that platform only |
| tenant claim | we define it (`tenant`) | the platform's; section 8 of the 2026-12-08 record has the claims a Claude Managed Agent sends (`tenant` and `nickname` in the tutorial's sample) |
| assertion life | 120 s (ours) | 45 s (the article's figure, not verified) |
| keys | ours, rotated by us | the platform's JWK Set by discovery |
| authorization server change | none (stage A path) | none: `authz-serve --workload-issuer` already accepts a registered platform (2026-12-08) |
| cost | a service to run, review and keep secure | none; the trust is in the platform |
| login for people | needed (this record) | the platform's own |

Recommendation: register the platform issuers (Claude Managed Agents, and others that support WAG)
directly at `authz-serve` for agents that run there; build our own WIP service only for agents that
run on the person's machines or in CI and have no platform issuer. Stage A (`factoidal wag-idp`)
already covers one machine. The service of this record is the step for more machines and more
people, and it waits for the review of section 7.

## 9. CI and Fly workload tokens

Measured with recorded token shapes (`tests/authz/wag-pod.mjs`, section 7 of the test): GitHub
Actions (`https://token.actions.githubusercontent.com`) and Fly.io (`https://oidc.fly.io/<org>`)
workload tokens are refused by `authz-serve` today in both paths:

- As OpenID Connect subject tokens: refused, the token has no `azp`. Also, `sub`
  (`repo:OWNER/REPO:ref:...`, `ORG:APP:MACHINE`) is not a URL whose document names the provider,
  which the lws10-core OpenID Connect suite requires. These are workload tokens, not tokens of a
  person, so this suite is the wrong path for them.
- As WAG assertions: refused, `typ` is `JWT`, not `oauth-wag+jwt`. Every other check passes for the
  GitHub shape when the caller sets `aud` to the authorization server (both platforms let the
  caller choose `aud`; both tokens carry `jti`; GitHub's example lives 300 s, Fly's example 600 s,
  and Fly's page says 15 minutes, which is above `maxAssertionLife`).

Changes that each would need (proposals, expected failures in the test):

- GitHub Actions: a registration option that accepts `typ` `JWT` for that issuer only, with a
  required `repository` (or `repository_id`, which does not change on a rename) claim. The agent URI
  from `sub` is stable for a repository and a branch or environment.
- Fly.io: the same `typ` option, a required `org_name` (or `org_id`) claim, and a registration
  option that takes the agent name from claims other than `sub` (`org_name:app_name`), because `sub`
  holds the machine name, which changes with each machine. A Fly token of 15 minutes would also need
  the registration to permit a longer life, or Fly's token request to give a shorter one.

Source of the shapes: https://docs.github.com/en/actions/reference/security/oidc and
https://docs.fly.io/security/openid-connect (read 2026-12-09).
