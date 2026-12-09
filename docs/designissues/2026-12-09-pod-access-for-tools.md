# Pod access for tools and agents: one credential per tool, path-scoped grants (2026-12-09)

Owner, 2026-12-09, verbatim: "we want to explore Anthropic WAG for giving agents access to a POD.
https://claude.com/resources/articles/workload-authorization-grant ... I have some qwen demo code
for enriching bookmarks, but I don't want to keep sharing the same token to all these tools. We
might want to give a tool access to read some of the pod but only write in its dedicated
subfolder." And: "also our LWS infrastructure only has handwavy plan for auth in general".

Earlier record: `2026-12-08-agent-identity-and-delegation-in-the-browser.md` (what WAG is, draft
-02, and where it fits). This record says where to start for the pod.

## 1. What exists

- The Fly pod (`deploy/foafos-xmpp/README.md`) accepts one bearer token, the Fly secret
  `POD_TOKEN`. Every holder has the owner's full access. The phones, the desktop and the Qwen
  enrichment demo all use it.
- `authz-serve` (`skills/authz-server`): an OAuth 2.0 authorization server with RFC 8693 token
  exchange. Subject tokens: OpenID Connect, CID (`https` and `did:key` subjects), SAML 2.0, and,
  off by default, the Workload Authorization Grant (`L4Factoidal/Authz/Workload.lean`, draft -02).
  Its access tokens carry no scope; the token's subject is an agent URI or a person.
- LWS access requests and access grants (`L4Factoidal/LWS/AccessGrants.lean`,
  https://github.com/danbri/factoidal/issues/913, closed): the controller of a storage grants a
  subject access modes on a resource or a container. Correction, 2026-12-09
  (https://github.com/danbri/factoidal-core/issues/1590): this line said "a container and its
  members". The code did not do that: "A grant on a container does not reach its members"
  (`LWS/AccessPolicy.lean`). Stage A below adds a target that does.
- Web Access Control in the Solid server (`L4Factoidal/Solid/Server/`).

So the parts are there. The Fly pod does not use them: it has no authorization server and no
grants, only the shared token.

## 2. Gaps

1. No record says how a pod is set up with an authorization server and grants, as a whole.
2. The Fly pod runs in shared-token mode.
3. A tool has no identity of its own to present.
4. Revoking one tool means changing the token for every device and tool.

## 3. Where to start

Stage A, a credential for each local tool (no WAG needed). A tool on the Mac (the Qwen enricher)
makes its own key pair and presents a self-issued `did:key` CID subject token to `authz-serve`
(RFC 8693). The pod's owner adds an access grant for that `did:key` subject: Read on
`/foafnaut/bookmarks/` and `/foafnaut/history/`, Read and Write on `/foafnaut/enrichment/qwen/`.
Revoking the tool removes its grant; other tools and devices keep working.

Stage B, the devices. Each phone and the desktop gets a subject of its own (a `did:key` kept in
the OS keychain), with a grant on `/foafnaut/`. The shared `POD_TOKEN` becomes the owner's
administration credential only.

Stage C, agents of other platforms. A Claude Managed Agent or a Claude Tag agent presents a WAG
assertion; `authz-serve` maps `iss` and `sub` to an agent URI (already implemented, off by
default), and the owner grants that URI paths as in stage A. WAG is a bearer assertion with no
proof of possession in draft -02, and it is an individual draft: it stays opt-in.

## 4. Checks

- A test pod with `authz-serve` and access grants on: the Qwen tool reads bookmarks, writes in its
  folder, and gets 403 on a write elsewhere and after its grant is removed.
- The invariants of https://github.com/danbri/factoidal/issues/1120 (feature-combination safety)
  for the new combination of grants and the pod.
- The experimental code notice applies; the Fly pod stays test data.

## 5. Stage A as built (2026-12-09, https://github.com/danbri/factoidal-core/issues/1590)

The owner chose WAG for stage A ("keep WAG firmly in sights"), not the self-issued `did:key` of
section 3. Both work with `authz-serve`; WAG gives each tool a name (`sub`) under one issuer that
the operator registers once.

- `factoidal wag-idp DIR --issuer IRI` (`L4Factoidal/Authz/WorkloadIdp.lean`, op `wagIdp`): a local
  Workload Identity Provider. One ES256 key (HACL\* through the `Crypto` record), a registration
  for `authz-serve --workload-issuer` with the JWK Set in it (no fetch), and `--sign SUB --aud IRI`
  for one assertion of 120 s. Each assertion passes the authorization server's own
  `validateAssertion` before it is printed (`signAssertion_valid`).
- LWS grant target `https://danbri.github.io/factoidal/ns/lws-ext#ContainerAndMembers`
  (`Matcher.containerAndMembers`): the container and every path below it. Not an LWS term; theorems
  `reaches_exact` (the draft's matchers name one path) and `reaches_members`.
- Test: `node tests/authz/wag-pod.mjs` (qwen-enricher reads bookmarks and history, writes only in
  `/foafnaut/enrichment/qwen/`, reuse, expiry and revocation refused). `#guard`s:
  `Authz/WorkloadIdpTests.lean`, `LWS/AccessGrantsTests.lean`.
- Stage B (a login service on Fly that issues assertions for each person's agents): design only,
  `2026-12-09-oidc-login-wag-issuer.md`. Its section 9 has the result for GitHub Actions and Fly.io
  workload tokens.

Results, 2026-12-09 (wasm built in a cloud session with `L4_WASM_CLOSURE_ONLY=1`):
`tests/authz/wag-pod.mjs` 25 pass, 0 fail, 2 xfail, 0 skipped (out of 27); the two expected
failures are the GitHub Actions and Fly.io tokens with `typ` `JWT`. No regression:
`tests/authz/server.mjs` 49 pass, 0 fail (out of 49); `tests/authz/e2e.mjs` 7 pass, 0 fail, 1 xfail
(out of 8); `tests/authz/mounted.mjs` 6 pass, 0 fail (out of 6); `tests/authz/workload-tutorial.mjs`
17 pass, 0 fail, 2 xfail (out of 19); `tests/lws/authorization.mjs` 29 pass, 0 fail (out of 29);
`tests/lws/draft-binding.mjs` 84 pass, 0 fail (out of 84); `tests/lws/server.mjs` 8 pass, 0 fail
(out of 8). `lake build l4wasm L4Factoidal.Authz.WorkloadIdpTests L4Factoidal.LWS.AccessGrantsTests`
passes. Not done: the Fly pod still runs with the shared `POD_TOKEN`; nothing was deployed.
