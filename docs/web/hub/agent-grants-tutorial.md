---
title: Give an agent access to one file
description: Tutorial. An agent of another platform, for example a Claude Managed Agent, gets an access token as itself with a Workload Authorization Grant (WAG), and reads one file in a Linked Web Storage after the storage controller grants it. Runs on one computer.
layout: hub.njk
tests: tests/authz/workload-tutorial.mjs
---

# Give an agent access to one file

<p class="warning"><strong>⚠️ EXPERIMENTAL UNDER-REVIEWED CODE - USE WITH CARE - DO NOT CREATE PUBLIC SERVICES USING THIS WITHOUT CAREFUL INDEPENDENT EXPERT REVIEW.</strong> This covers the whole core
library and every command line tool, and in particular all protocol,
authentication and security code.</p>

[Hub](../) · [Servers](../servers/) · run it, what happens, the registration file, a real Claude agent, limits

In this tutorial an agent that runs on another platform reads one file in
your storage. The agent does not use your account, your password or your
token. It has an identity of its own, and you can remove its access at any time.

Three parties take part:

- **The agent platform** signs a short statement: "this is agent 1". The
  statement is a Workload Authorization Grant (WAG), an IETF draft.
- **The authorization server** (`factoidal authz-serve`) checks the statement
  and gives the agent an access token.
- **The storage** (`factoidal lws-serve`) lets the agent do only what you, the
  controller, granted.

## Run it

You need Node 20 or later and a checkout of the repository. The
`--workload-issuer` option is newer than npm version 0.42.0.

```
git clone https://github.com/danbri/factoidal-core
cd factoidal-core
tools/fetch-builds.sh --set web
node tests/authz/workload-tutorial.mjs
```

The program starts both servers on your computer, plays the agent platform,
and checks each step. It sends nothing to the Internet and removes its files
at the end.

## What happens

1. **You register the platform.** The file `platform.json` names its issuer:

   ```
   { "issuer": "https://platform.example/issuers/iss_demo",
     "claims": { "tenant": "my-team" } }
   ```

   ```
   factoidal authz-serve ./authz --resource http://127.0.0.1:3040/.well-known/lws-storage \
     --workload-issuer platform.json
   ```

2. **You start the storage.** It trusts that authorization server, and you are
   its controller:

   ```
   factoidal lws-serve ./store --port 3040 --issuer AUTHZ-ORIGIN --owner YOUR-DID
   ```

3. **The agent asks for a token.** The platform signs a JWT with the type
   `oauth-wag+jwt`, valid for 45 seconds. The agent sends it:

   ```
   POST /token
   grant_type=urn:ietf:params:oauth:grant-type:jwt-bearer
   resource=http://127.0.0.1:3040/.well-known/lws-storage
   assertion=<the signed JWT>
   ```

4. **The agent has a token, but no access.** The token names the agent by a
   URI: the issuer, then `#workload:`, then the platform's name for the agent.
   A read of `note.txt` is refused.

5. **You grant access.** Send this as `application/lws+json` to
   `/.well-known/lws-access-grants/` of the storage, with your own token:

   ```
   { "@context": ["https://www.w3.org/ns/lws/v1"],
     "type": ["AccessGrant"],
     "storage": "http://127.0.0.1:3040/.well-known/lws-storage",
     "access": [{
       "type": ["AccessPolicy"],
       "action": ["read"],
       "assignee": "https://platform.example/issuers/iss_demo#workload:AGENT-NAME",
       "target": { "type": "StorageResource", "value": ["http://127.0.0.1:3040/note.txt"] } }] }
   ```

   The agent can now read `note.txt`. It cannot write it, and another agent of
   the same platform cannot read it.

6. **You revoke the grant** with `DELETE` on the URL of the grant. The next
   read is refused, also with a token that has not expired.

The program also sends requests that must fail: the same JWT two times, another
tenant, an unknown issuer, a wrong key, another type of JWT, a JWT for another
server, a scope, and another resource.

## The registration file

| member | meaning |
| --- | --- |
| `issuer` | required: the exact `iss` value. An `https` URL with no query and no fragment |
| `jwks` | optional: the platform's public keys, as a JWK Set |
| `jwks_uri` | optional: the URL of the JWK Set |
| `claims` | optional: claims that each JWT must have, with their exact values |

With no `jwks` and no `jwks_uri`, the keys come from
`/.well-known/openid-configuration` below the issuer.

When customers of a platform share one issuer, `claims` must name your tenant.
Without it, agents of other customers get tokens too. They still have no access
without a grant.

`--workload-issuer` also works with `lws-serve --authz DIR`, which runs both
servers on one port.

## A real Claude agent

We have not tested this with a real Claude agent. Anthropic's page
[Accept workload authorization grants](https://platform.claude.com/docs/en/managed-agents/accept-workload-authorization-grants)
describes what Claude Managed Agents send. The server follows it. A test needs:

- access to the beta on the Anthropic side, and your issuer URL from it
  (`https://identity.anthropic.com/issuers/iss_...`) in `platform.json`;
- public HTTPS addresses for both servers. Read the notice at the top of this
  page first;
- a tool for the agent that sends requests to the storage, for example an MCP
  server whose metadata names this authorization server;
- no scope in the agent's configuration. This server refuses a scope.

Your own agents do not need WAG. Give an agent a `did:key` of its own and use
token exchange (see [Servers](../servers/)).

## Limits

- A token or a JWT that is copied can be used by the one who copied it, until
  it expires: 5 minutes for a token. There is no proof of possession yet.
- The list of used JWTs is in memory. After a restart, a JWT can be used again
  until it expires.
- WAG is a draft (revision 02) and can change.

Open work: <https://github.com/danbri/factoidal-core/issues/1535>.

## What is proved

In [`Authz/Workload.lean`](https://github.com/danbri/factoidal-core/blob/main/formal/lean4/L4Factoidal/Authz/Workload.lean)
and [`Authz/Theorems.lean`](https://github.com/danbri/factoidal-core/blob/main/formal/lean4/L4Factoidal/Authz/Theorems.lean):

- `validateAssertion_valid`: a JWT is accepted only from a registered issuer,
  with a signature that verifies under a key of that registration, for this
  server only, and with the required claims.
- `agentUri_injective`: two agents never share a URI.
- `tokenOutcome_workload_once`: the same request does not give a second token.

The theorems do not say that the platform protects its keys, that the
signature algorithm is secure, or that the JavaScript host is correct.
