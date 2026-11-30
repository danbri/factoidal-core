# Native HTTP/1.1 stream ABI

The native library now offers three HTTP entry points for BubbleWrap.
`web_http1_start` maps the engine's policy wire to a DNS effect or a
dial effect and the raw HTTP request. `web_http1_receive` accepts raw
bytes or a clean EOF and reports the next read limit or the final
response. `web_http1_free` releases a completed, refused or cancelled
exchange. The host frees the JSON and nonempty byte outputs with
`web_render_free`. Calls and final release stay on the already
initialised engine-session calling thread. The socket worker can move
bytes without accessing a Lean handle.

Lean builds the request target, Host, and typed headers. It returns
the DNS name or approved address and port, plus the URL authority name
for TLS. The C shim owns reference counts and buffer copies. It
checks the Lean-supplied read limit before copying a chunk. The host
gives transport errors back to the existing policy loop. A transport
error cannot be reported as clean EOF.

The request target must round-trip through the pinned HTTP codec
without changing the path or query bytes. The endpoint proof shows
that a wire with an accepted explicit pin uses that address and its
specified port. The transcript checks interleaved repeated Set-Cookie
headers and the order of other response fields. It also checks the exact
binary body in both directions. The status text is the phrase supplied
by the pinned Std status type.

The native build links the two generated Lean modules and the
small C shim with the existing toolchain libraries. Its secondary
hygiene proof applies the existing renderer ceilings, and its
transcript harness links against the produced shared library. The
common Wasm source walk and export list remain separate.
The native source witness records the generated modules, C ABI
and hygiene result.

On Apple Silicon, the focused 26-job Lean build passed, including 17
existing HTTP fixtures and two wire theorems. Both wire theorems use
only `propext`, `Classical.choice` and `Quot.sound`. The standalone
native C transcript passed with the pinned static libraries and again
with the repository's GMP-free runtime build. The focused executable
linked only libc++ and libSystem. The transcript covered DNS and pin
effects, binary POST, binary response, repeated headers, interleaved
exchanges, truncated EOF, bounds and lifetime. The existing hygiene
counter and ceilings passed on the new imported closure. The exact
renderer library, package size and controlled HTTPS replay remain to
be checked in an integrated candidate.

[BubbleWrap native host](https://github.com/danbri/factoidal-core/issues/1233) ·
[Lean HTTP/1.1 evaluation](20261130-foafnaut-lean-http1-adapter.md)
