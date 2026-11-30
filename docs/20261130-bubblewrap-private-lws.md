# Private LWS backing for BubbleWrap

The built-in Guest/Guest store is local to the OS user. Its data belongs under
the existing Foafnaut application data directory, in a private
`bubblewrap/guest-pod` directory. On macOS this is under
`~/Library/Application Support/foafnaut`, and on Linux under
`${XDG_DATA_HOME:-$HOME/.local/share}/foafnaut`. Guest/Guest is the local
default account. Provision an installation-specific identity and storage
key. The account pair grants no access outside the private channel.

Use a private call boundary with a logical HTTPS origin and no TCP
listener. The LWS client issues its normal requests. The existing
authorization server handles discovery and token exchange and the LWS
handler checks the token and applies WAC. Retain the exact method, target,
header values, binary content, response status and headers. Run existing
file-layout and seal effects against the private directory. Give page
scripts no route to the privileged requests or the engine's persistence
operations. A request for an unmatched origin on the private channel is a
refusal.

Keep the existing WebState JSON-LD resource paths, history union and
bookmark tombstones. Fetch and write through the LWS client, which handles
containment and conditional requests. A concurrent 412 means re-read,
merge again in Lean and retry with the new ETag. Keep credentials and
endpoint selection separate from synced browser data.

Settings should offer **Built-in Guest pod** and a field for a different
LWS storage root. A configured endpoint goes through the LWS client and
Lean HTTP and TLS when it uses the network. Accept HTTPS for a remote
pod and explicit loopback for a local one. Authenticate the selected
endpoint independently. Identity-provider discovery and OIDC belong in
the later authentication flow.

The published 0.38.1 engine passed a synthetic private-dispatch probe.
The normal client and issuer completed 19 requests, including two
successful token exchanges. The owner created and read a bookmark,
updated it with If-Match and read it after reopening sealed storage.
An anonymous read returned 401 and a different authenticated agent
returned 403. The probe used no listening socket. It did not use an
installed profile.

`L4Factoidal.LWS.Client.PrivateLoopback` is the typed request and response
adapter. The next integration connects it to the native pod lifecycle,
a private credential store and the Settings control. The existing
BubbleWrap preview still uses the native profile snapshot.

Lean 4.33.1 checked `request_rejects_other_authority` and
`request_retains_payload` against the compiled LWS client. They use
`propext`, `Classical.choice` and `Quot.sound`. The guards also cover
scheme, user information, fragment, a lookalike authority and query
forwarding. Process and credential isolation remain integration checks.

`WebPodEndpoint` supplies the Settings reducer with a typed endpoint
selection. Blank chooses Guest. A configured HTTP endpoint must name
`127.0.0.1` or `localhost`, the local addresses accepted by the current
native route parser. The transport must still bind such a name to
loopback. Every discovery and token request must match the configured
origin. The current guard refuses cross-origin issuer discovery.
The two new policy theorems and the URL guards were checked with the
pinned Lean route parser.
