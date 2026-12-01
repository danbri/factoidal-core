# External iframe admission in Lean

Checklist row #32 of Core issue #1233. The declaration in
`L4Factoidal.Net.FrameNavigation` models a load from an HTTP(S) tuple-origin
container. Its inputs are the engine's container URL, current origin, complete
ancestor chain and inherited sandbox flags, the iframe's policy attributes,
and a fresh opaque origin ID. It produces the existing PageFetch DNS and HTTP
wires and accepts an HTML or XHTML response only for its final approved URL.
The raw transport does not choose the document's origin or inspect its body.

Lean applies the container's effective `frame-src` and referrer policy. The
plan retains the container's mixed-content, DNS pin, address and Tor policy
on each hop. The iframe attribute, document meta and response field are
considered in that order for the initial referrer. Redirect response referrer
fields use PageFetch's existing policy.

The response's enforced `frame-ancestors` governs the complete chain and
supersedes XFO. Report-only policies and meta cannot supersede XFO. The
response combines the inherited, attribute and response sandbox flags before
selecting the final document origin. Its initial script filter uses the
response policy and each applicable CSP meta in parser order. The resulting
policy container and referrer policy can be built from the admitted
document's own DOM. [CSP frame ancestors](https://w3c.github.io/webappsec-csp/#directive-frame-ancestors),
[HTML X-Frame-Options](https://html.spec.whatwg.org/multipage/speculative-loading.html#the-x-frame-options-header).

## Verification and activation boundary

The Lean theorems establish that a permitted target satisfies the existing
egress rule, every ancestor of every enforced ancestor directive passed its
source list, and a response naming a different URL is refused. The executable
guards cover complete DNS and HTTP transcripts for deny and allow, nested and
opaque ancestors, redirect referrer changes, conflicting XFO, CSP precedence,
sandbox origin, MIME admission and header/meta script filtering.

The native `check-script-network.py HOST ENGINE --frames` oracle is ready
for a package that attaches remote frames. It requires same-origin DOM
access, cross-origin messaging without DOM access, successful CSP override
of XFO, quiet children denied by XFO or frame-ancestors, an absent referrer
after the iframe's `no-referrer`, and no network effect for a CSP-denied target
or redirect hop.

The declaration has no live callers. The remaining integration must bind
each transfer to a current session, iframe node and navigation generation,
cancel removed or replaced frames, and admit the final reply before decoding
and attaching body bytes. Same-origin frame scripts currently run in the
page realm. The runtime needs a frame-specific policy scope there, and every
cross-origin or sandboxed frame must receive its own origin and policy
container. Enable the host capability only after those paths consume the
admission, including for nested frames. Forms, frame credentials and other
response types remain later. The standalone declaration adds no work to the
current native runtime. Matched package replay and activation timings are
pending.
