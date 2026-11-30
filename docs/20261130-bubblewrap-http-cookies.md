# Native HTTP cookie continuity

The signed preview's native HTTP path did not hold or update a cookie
jar. Foafnaut 0.38.1 already used Lean's `Net.Cookies` for HTTP
navigation. The native path now applies that model to both buffered
and streaming navigation, and to the existing credentialed element
resource requests. Rust carries the current jar as opaque text across
the browser's tabs and supplies the clock. Lean chooses the request
header and the response updates within the existing policy steps.

A navigation applies each ordered `Set-Cookie` field to the URL of
the hop that answered, before planning its redirect. The next wire
recomputes eligibility for its own URL. A return to the original site
retains the chain's cross-site judgement. DNS exchanges, preflights,
Tor wires and failed network responses do not get cookies from this
jar. Element requests use the existing credentials and CORS rules.
The current cookie model retains exact-host storage and the usual
path, expiry, Secure, HttpOnly and SameSite checks. Its per-host quota
now evicts a cookie of that host. The browser also bounds the number of
in-memory cookies.

The initial native request and DNS turn require no cookie state when
the jar is empty. The host uses the existing engine request for each
wire and makes no additional render or disk calls for the feature.
No full-renderer timings were measured for this checkpoint. The
session is in-memory only, and page-script cookie state remains
separate. The change does not establish that a live site's JavaScript
or traffic challenge is supported.

Focused Lean checks cover DNS isolation, the exact host and Secure
request properties, Tor bypass, redirect continuity, cross-site
return, downgrade, unrelated Domain, HttpOnly visibility, resource
credential modes and host-local eviction. A native test against a
matching renderer checks two interleaved tab responses and a
subsequent subresource request. The streaming download replay also
checks that the next request on the actual socket carries the
redirect's cookie. A focused compile and transcript of the actual
WebDocument bridge and WebScripts serializers passed. The two package
replays await the matching renderer. No live site or user profile is
required.

The Linux build from `d7a7194ebb14551b1d39d831030921f533876e19`
exposed a second copy of the script write step in
`ClientStorage.CookieStore`. That copy still evicted the oldest
cookie irrespective of host, which invalidated its refinement
theorem. Both script interfaces now use `Net.Cookies.storeFromScript`.
The Cookie Store API guard fills one host's quota and checks that the
next write retains another host's HttpOnly cookie. A focused 26-job
Lean build passed the Cookie Store API, cookie framing and native
navigation checks.
