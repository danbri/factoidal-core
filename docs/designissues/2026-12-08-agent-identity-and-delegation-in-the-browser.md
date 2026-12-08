# Agent identity and delegation in the browser: WAG, WebMCP and Foafnaut (2026-12-08)

Status: research record with proposals by a Claude session. The owner asked for the review and for
this record. The owner has not decided the proposals of sections 5 and 6. No code changed.

Owner, 2026-12-08, verbatim: "investigate WAG -
https://claude.com/resources/articles/workload-authorization-grant - and talk through how it relates
to modern browser platforms as they engage with AI? What would/could/should a browser do with it? Are
Chrome or Safari or Firefox likely to?"

Related work, which this record adds to and does not replace:

- `docs/designissues/2026-10-28-passkeys-and-delegation.md`;
  https://github.com/danbri/factoidal/issues/1123 (passkeys and delegated access for agents and
  companies). It has the review of the OAuth drafts, AAuth and LWS grants, and the proposed order of work.
- https://github.com/danbri/factoidal/issues/1120 (safety of feature combinations).
- https://github.com/danbri/factoidal-core/issues/1522 (language model enrichment in a cloud LWS
  pod). Its stage 4 needs an access rule for a model agent.
- `formal/lean4/L4Factoidal/Planner/Kinds/WebMcp.lean` (a WebMCP tool as a planner capability).

All sources were read on 2026-12-08, partly through fetch summaries (section 7).

## 1. Summary

1. Workload Authorization Grant (WAG) gives a server-side agent an identity of its own at an OAuth
   authorization server. Access on behalf of a user is out of scope of the draft.
2. An agent in a browser usually acts with the user's session. WAG does not address that case.
3. No evidence was found that Chrome, Safari or Firefox will implement WAG.
4. The related browser work is the draft charter of the W3C Agentic Web Working Group (agent
   identity, agent delegation). Those two deliverables have no draft text.
5. Our own agents do not need WAG: `authz-serve` already accepts a self-issued CID or `did:key`
   subject token. WAG would let agents of other platforms in (section 6).
6. For Foafnaut the work is delegation: limited, revocable grants, decided in Lean (section 5).

## 2. What WAG is

Source: draft-carleton-workload-authz-grant-02, 2 November 2026, individual Internet-Draft,
Informational (https://datatracker.ietf.org/doc/html/draft-carleton-workload-authz-grant). Authors:
Paul Carleton (Anthropic), Nick Steele (OpenAI), Aaron Parecki (Okta), Arndt Schwenkschuster
(Defakto Security), Brian Campbell (Ping Identity). The draft calls itself exploratory.

1. An administrator of the authorization server registers the workload identity provider of an agent
   platform, once. This is not a client registration.
2. The platform creates an agent. Nothing is sent to the authorization server.
3. The agent sends a token request with grant type `urn:ietf:params:oauth:grant-type:jwt-bearer`
   (RFC 7523), the grant as `assertion`, and `resource` (recommended).
4. The server checks the issuer, the signature and the audience, applies its own policy and issues an
   access token. It accepts a `sub` that it has not seen before. It must not issue a refresh token.

The grant is a JWT with `typ` `oauth-wag+jwt` and the claims `iss`, `sub`, `aud`, `exp`, `iat`, `jti`;
`scope` and `nickname` are optional. `nickname` is for display and never for authorization.

Open points in revision 02: the grant is a bearer credential (proof of possession is an open issue),
and rejection of a repeated `jti` is not settled.

Adoption, from the article only (https://claude.com/resources/articles/workload-authorization-grant,
8 December 2026): Datadog and PostHog accept WAG in their MCP servers; Defakto supports it; Okta is
building support; public beta in Claude Tag, private beta in Claude Managed Agents. An experimental
MCP extension uses it:
https://github.com/modelcontextprotocol/ext-auth/blob/main/specification/experimental/workload-identity-federation.mdx

## 3. Three cases

1. **The agent acts as itself** (a scheduled job that reads a monitoring service). WAG fits.
2. **An agent acts for a named user through an API.** ID-JAG fits: OAuth working group draft,
   draft-ietf-oauth-identity-assertion-authz-grant-06. Its token names the user (`sub`), the client
   (`client_id`) and optionally the actor (`act`).
3. **An agent acts in the user's browser.** It uses the user's cookies. The site sees the user. The
   WebMCP draft (Community Group report, 8 December 2026,
   https://webmachinelearning.github.io/webmcp/, section 6.2) names this "Identity inheritance" and
   gives the site no identity for the calling agent.

In case 3 the site cannot give the agent less authority than the user, and cannot revoke the agent
without ending the user's session.

## 4. Browser vendors

**Chrome.** WebMCP origin trial from Chrome 149 (https://developer.chrome.com/docs/ai/webmcp).
Chrome's agent has sets of origins that it may read or act on, asks the user before sign-in with a
saved password, payments and messages, and gives the model no direct access to stored passwords
(https://blog.google/security/architecting-security-for-agentic/, 8 December 2025). Google signs some
`Google-Agent` requests with Web Bot Auth, "experimental"
(https://developers.google.com/crawling/docs/crawlers-fetchers/web-bot-auth). No evidence was found
that the agent inside Chrome signs its requests. Google Cloud has its own SPIFFE-based agent identity
(https://docs.cloud.google.com/gemini-enterprise-agent-platform/govern/agent-identity-overview).
Assessment: WAG in the browser is unlikely; WAG in Google's cloud services is possible.

**Safari.** WebKit's position on WebMCP is "oppose"
(https://github.com/WebKit/standards-positions/issues/670, June 2026). It states as invariants that an
agent acting for a user is assistive technology, that sites should not be told that a user relies on an
agent, and that the result must benefit users who have no agent. It puts agent-to-agent communication
out of scope. The MCP server in Safari 27 is a developer tool. Assessment: WAG is very unlikely.

**Firefox.** Mozilla's label on WebMCP is "neutral"
(https://github.com/mozilla/standards-positions/issues/1412). On 4 December 2026 a Mozilla engineer
proposed "positive", because generic tool calling is planned. Mozilla asks for tool access through
WebExtensions and WebDriver BiDi, so that agents of other makers can use it. Assessment: WAG is unlikely.

**W3C.** Draft charter of the Agentic Web Working Group
(https://w3c.github.io/charter-drafts/2026/agenticweb-wg.html), not approved. WebMCP is its starting
text. Tentative deliverables with no draft: Agent Identity (say that an agent acts for the user, and
disclose as little as possible) and Agent Delegation (limited, revocable authority; a user's
authenticated context in a remote session with no shared credentials). It defines no authorization
protocol and no token format. It names OAuth, Web Authentication, FedCM, Privacy Pass and the IETF Web
Bot Auth work as inputs.

The assessments are the session's inference from these sources. No vendor statement on WAG was searched for.

## 5. Proposal for Foafnaut

Rules for any agent that drives a Foafnaut tab (a built-in assistant, a WebDriver or BiDi client, a
WebMCP consumer):

1. **Two kinds of authority.** "The agent as itself" and "the agent for me" are different Lean types.
   No function makes the second from the first. The user interface shows which one is in use.
2. **A grant is data.** Origin, allowed actions, optional amount limit, end time, the agent it is for.
   One Lean function decides each agent action from the grants and the action.
3. **Default is refusal.** With no grant, the agent may not act on a site with the user's session.
4. **The person confirms some actions each time:** payment, message, deletion, sign-in, a new grant.
   Page content and model output cannot give the confirmation.
5. **Tokens stay in the host.** Page scripts and the model's context never get a token, a cookie or a
   password.
6. **No agent API for pages to request a WAG token.**
7. **No agent identifier is sent to sites by default.** An identifier for every site permits tracking,
   and permits a site to refuse people who use an agent as assistive technology. If the person chooses
   to disclose an agent, the identifier is different for each site.
8. **One list, with revocation.** Settings shows each grant and its last uses. A revoked grant permits
   nothing at the next action.

Theorem targets: an action that the decision permits has a grant that lists it; a revoked or expired
grant permits nothing; an action of rule 4 is never permitted by a grant alone. These are the browser
form of `grantsPermit_sound`, `grantsPermit_revoke` and `recordPermits_expired` in `LWS/AccessGrants.lean`.

Limit: these rules bind the browser's own agent path. A site still sees the user's session, so it
cannot apply the grant itself. That needs the W3C delegation work, or a site that accepts a separate
token for the agent. Our own LWS storage can be such a site, because its grants name the agent.

## 6. Proposal for the authorization server

`Authz/Server.lean` accepts one grant type, token exchange (RFC 8693).

- **Our own agents: no WAG.** The model agent of issue 1522 can have its own `did:key`, get a token
  from `authz-serve` with a self-issued subject token, and get an LWS grant from the storage controller.
- **Agents of other platforms** (for example a Claude agent that writes into a pod): WAG is a candidate.
  The operator lists the trusted issuers. Points for a design:
  - LWS grants name an `assignee` URI, and the WAG `sub` is an opaque string. The server needs an
    injective map from (`iss`, `sub`) to a URI. Two issuers with equal `sub` values must not give one assignee.
  - An agent seen for the first time gets no access until the controller makes a grant for it.
  - A fetch of issuer keys passes the `Egress` decision, and the number of agents for each issuer has a limit.
  - The issued token is for the agent as itself. It never has a person as `sub`.
- **Order.** Later than the steps in section 7 of the 2026-10-28 record (grant-use record, invariants,
  DPoP on the LWS path, WebAuthn). Start when proof of possession is settled in the draft, or when a
  concrete use needs it.

## 7. What was not verified

- The vendor and customer claims in the Anthropic article.
- Sections 6.3.4.2 to 6.4 of the WebMCP draft, and most of ID-JAG revision 06, were read only as summaries.
- The present status of Device Bound Session Credentials in Chrome.
- WebKit and Mozilla positions on Web Bot Auth: a search of both position repositories found none.
