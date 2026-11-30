# Native Guest LWS client and issuer

The private profile composes the existing Lean LWS client, mounted
authorisation handler and sealed LWS pod through typed in-process
requests. The reserved logical origin is
`https://foafnaut-guest.invalid/`. The client validates discovery,
exchanges the generated owner's self-issued did:key credential for a
resource-bound Bearer token, and uses the normal storage ACL. The
issuer keys are stable for the private profile. The storage starts
with their public JWK Set. Issuance and validation agree on the
well-known storage description as the audience, so the ordinary
initial 401 links to discovery rather than back to a protected root.

There is no webserver, HTTP or HTTPS listener, Unix listening socket,
DNS resolution or generic renderer RPC. The browser's private profile
handle is the only caller. Its host callbacks supply file effects and
entropy. The authorization handler is a Lean function call. Configured
network pods belong to a separate outbound client path.

The native seam exposes `openProfile`, `run` with a typed LWS client
operation, and `close`. Resource replies retain their original bytes
and ordered headers. Updates and deletes carry a single strong ETag from
the read. A stale write returns 412 to the caller, which can reread and
merge with WebState before submitting another update. The existing
client handles listing, token discovery and retry after authentication.

The Apple Silicon native fixture uses HACL and an in-memory file host.
It exercises the full token flow from an empty session, then creates
and lists bookmark/history containers, checks exact resource bytes
and stable ETags through a sealed reopen, and exercises 403 and 412
responses. The lifecycle and full exchange both pass under the macOS
test sandbox with networking explicitly denied. Two Lean theorems
check the raw-operation and wildcard precondition refusals. The
transport proof also covers other origins.

## Packaged acceptance

When connected to the native browser profile, run bookmark and history
create/read/update/reopen against a fresh explicit temporary profile.
Record the app process tree from startup, inspect TCP and Unix listening
descriptors and trace socket, bind, listen and accept operations across
the profile actions. Check that no listening endpoint appeared for the
Guest profile, including during issuer discovery or profile reopen.
Exercise a page trying to fetch the logical origin and a renderer request
trying to invoke the native profile interface. Both must fail before the
Guest handle receives an operation. Keep configured-pod network checks
separate and confirm they initiate outbound requests only.
