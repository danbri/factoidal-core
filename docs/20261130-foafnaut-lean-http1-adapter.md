# Lean HTTP/1.1 byte adapter evaluation

The new `HttpClientH1` Lake target builds one direct HTTP/1.1 exchange
using `Std.Http.Protocol.H1.Machine .sending` in the pinned Lean 4.33.1
toolchain. Its three entry points are `start`, `receive` and `eof`.
The caller gives `start` a typed request head and a binary body and gets
the complete HTTP request image. Each non-empty read consumes a wire
budget before going to the codec. The decoder returns a pending value,
a final typed response and binary body, or a named failure. An empty
read preserves the pending exchange. EOF finishes the response or
reports truncation. The caller reports transport failures separately.

The caller supplies the origin-form target, Host and policy headers.
The adapter refuses caller-supplied framing and connection headers,
CONNECT and protocol upgrades. The codec writes the byte Content-Length
and Connection: close. The adapter returns the final response head
in its original field order, with repeated field values preserved.
It suppresses HEAD response bodies, accepts HTTP/1.0 and HTTP/1.1
response status lines, and requires the last chunk or fixed body length
before returning success. Close-delimited bodies complete on EOF.
The prototype closes after one response. The codec consumes trailers
internally and the adapter discards bytes after the completed message.

The evaluation target sits outside the native and Wasm browser closures.
The caller supplies the socket or TLS stream and authority. Separate
Lean policy modules own redirects and content decoding. The next
integration step is to map the Lean
navigation wire to the typed request head, including existing
User-Agent and header choices, and drive the adapter with socket or
verified TLS reads. Differential checks should compare decoded
binary bodies and ordered field values on the controlled fixture,
then measure peak memory and timing tails under realistic read
fragmentation. This evaluation changes no browser runtime path.

The source proves that an accepted byte charge consumes exactly the
count supplied and respects both input limits. The receive-boundary
theorems show that an over-limit chunk is refused before the codec
sees it. The proof starts after the caller has obtained the chunk.
Upstream recursion and the cost of repeated reads are separate
obligations. The adapter's pump has structural fuel. Upstream `Machine.step` calls upstream
partial `processRead` and `processWrite`. Upstream `Machine.pullBody`
calls upstream partial `pullNextChunk`. Evidence for the upstream
codec's HTTP semantics and resource use comes from tests. A production
import needs a separate trust and Wasm closure review.

The focused Lake build passed all 17 transcript guards with Lean
4.33.1, including repeated header order, fragmented binary chunking
and premature EOF. The `#print axioms` output lists `propext` for
`charge_exact`, and `propext`, `Classical.choice` and `Quot.sound`
for `receive_readLimit` and `receive_wireLimit`.

[BubbleWrap native host](https://github.com/danbri/factoidal-core/issues/1233) ·
[Lean transport and connection tracking](https://github.com/danbri/factoidal-core/issues/1031) ·
[Upstream pinned HTTP/1.1 codec](https://github.com/leanprover/lean4/blob/v4.33.1/src/Std/Http/Protocol/H1.lean)
