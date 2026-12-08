# HTTP/2 client in Lean: stage 1 (2026-12-07)

Tracking: https://github.com/danbri/factoidal-core/issues/1330 (HTTP/2, connection reuse and DNS
partitioning in Lean). Owner, 2026-12-07, verbatim: "Ideally we want as modern a version of HTTP as
possible. When you write just HTTP/1 recently I have been worried you planned only an onsolete
version."

## 1. What stage 1 is

The native browser (desktop and iPhone) can now speak HTTP/2 (RFC 9113) with HPACK (RFC 7541) on a
TLS connection where ALPN agrees `h2`. One request uses one connection. HTTP/1.1 stays for plain
`http`, for a peer with no ALPN or with `http/1.1`, and for the streaming navigation exchange of the
desktop host.

## 2. Modules

All under `formal/lean4/L4Factoidal/HTTP/`. Total functions; every pass over input-proportional
data is a loop or a tail call (no `partial def`).

- `H2/HuffmanTable.lean`, `H2/Huffman.lean`: the static Huffman code (RFC 7541 Appendix B), encode
  and decode, padding and EOS rules of §5.2. The build checks the Kraft equality of the table.
- `H2/HPACK.lean`: integers (§5.1), string literals (§5.2), the static and dynamic tables with
  eviction and size updates (§2.3, §4, §6.3), the decoder and the encoder.
- `H2/Frame.lean`: the frame header and the ten frame types of RFC 9113 §6, with the length, flag
  and stream-identifier rules; a reader that splits a buffer into frames.
- `H2/Client.lean`: one request per connection: preface, SETTINGS exchange and ACK, HEADERS with
  CONTINUATION, DATA with the connection and stream flow-control windows, PING, GOAWAY, RST_STREAM.
  It gives the `ClientH1.Response` record. Server push is off (SETTINGS_ENABLE_PUSH = 0).
- `ClientH2Wire.lean`: the C boundary: the codec choice from the ALPN fact and the HTTP/2 exchange
  over the same `TransferReply` record as HTTP/1.1.

## 3. How a request goes on the wire

1. `web_http1_start` (Lean) checks the policy wire and chooses the endpoint, as before.
2. The host opens TCP and TLS. For a complete exchange TLS offers `h2` and `http/1.1`; for the
   streaming navigation exchange it offers `http/1.1` only.
3. The host gives the agreed protocol to `web_http_codec`. Lean decides: `h2` gives HTTP/2;
   no ALPN or `http/1.1` gives HTTP/1.1; any other value is refused (`selectCodec_spec`).
4. For HTTP/2 the host calls `web_http2_start` with the same wire and writes its octets. Each
   `web_http2_receive` reply of state `needBytes` can carry octets (SETTINGS ACK, PING ACK,
   WINDOW_UPDATE, request DATA) that the host writes before its next read.

The Rust code moves bytes and reports the TLS fact. It makes no HTTP decision.

## 4. Evidence

- RFC 7541 Appendix C: the decoder reads all 16 blocks of C.2 to C.6 to the listed header lists
  and table states; the encoder writes the 14 blocks of C.2.1, C.2.4 and C.3 to C.6 octet for octet
  (`H2/HPACKTests.lean`).
- Frames and client exchanges against canned server transcripts (`H2/Tests.lean`), and the wire
  replies (`ClientH2Wire.lean`).
- Differential check against the Python `h2` library as a test oracle:
  `tests/http2/run-differential.sh` (request of 70,000 octets with flow control, response of
  40,000 octets in three DATA frames).
- Theorems (Lean core, axioms `propext`, `Classical.choice`, `Quot.sound` only):
  `HPACK.decodeInt_appendInt`, `HPACK.decodeString_appendString_never`, `HPACK.decode_bounded`
  (`H2/HPACKTheorems.lean`); `Client.credit_le_max`, `credit_none_iff`, `resize_le_max`,
  `resize_none_iff`, `sendable_le`, `sendable_within_windows`, `sendable_charge_nonneg`,
  `charge_some`, `charge_none_iff`, `responseFields_ok`, `responseFields_uppercase`,
  `requestStream_odd` (`H2/ClientTheorems.lean`); `Client.flush_nonneg` (`H2/Client.lean`);
  `ClientH2Wire.selectCodec_spec`; `H2.readHeader_headerOctets` (the 9-octet frame header that the
  encoder writes is read back with the same length, type, flags and stream identifier;
  `H2/FrameTheorems.lean`).

## 5. Open items

Each is checked by `#guard` today, not by a theorem:

- The Huffman round trip (all 256 octets and the RFC strings are checked).
- decode (encode fields) = fields for a fixed table state (Appendix C and a 40-field list).
- decode (encode frame) = frame for the payload of every frame type (a 14-frame round trip, every
  cut point; the header part is a theorem).
- The stream state relation of RFC 9113 §5.1 for the client step function.
- The CONTINUATION count bound (32 frames, `maxContinuationFrames`) as a theorem.

Not run in this session: `cargo check --target aarch64-apple-ios` (needs `xcrun`, a Mac tool),
and an end-to-end run of the packaged engine library against a TLS server that offers `h2`.

## 6. Next stages

1. Multiplexing: more than one stream on a connection. Stream identifiers 1, 3, 5, ... from one
   counter (a theorem: odd and strictly increasing); a stream table with the states of §5.1; a
   per-stream receive window; MAX_CONCURRENT_STREAMS from the peer.
2. Connection reuse (RFC 9113 §9.1.1): a pool keyed by origin and the network partition of the
   top-level site, so that one site's connection never carries another site's request; reuse
   only when the certificate covers the new origin. The Lean pool decides; the host keeps sockets.
3. Streaming HTTP/2 bodies for the navigation exchange, so that the desktop navigation offers `h2`.
4. HTTP/3 (RFC 9114) over QUIC (RFC 9000) with QPACK (RFC 9204): QUIC needs UDP sockets in the host
   and a QUIC transport (packet protection with the TLS 1.3 keys, loss recovery, congestion
   control). The decision about where QUIC lives (Lean, or a reviewed library under the crypto
   policy) is the owner's.

## 7. Relation to Settings (2026-12-08)

Owner, 2026-12-08, verbatim: "Note also we discussed implementing HTTP 2.x in Lean. Unclear how this
relates to what we have in Settings."

- The Settings group "HTTPS transport" chooses the TLS provider only (`Net.TlsSetting.Provider`:
  native rustls, wasm rustls, platform TLS, Lean TLS, Lean TLS library). TLS is the layer below
  HTTP.
- The HTTP version is not a setting. For each TLS connection the host offers `h2` and `http/1.1`
  by ALPN (`native-desktop/src/tls.rs`, offer `H2AndHttp11`), reports the agreed value, and Lean
  chooses the codec (`ClientH2Wire.selectCodec`): `h2` gives the Lean HTTP/2 client of section 2;
  no value or `http/1.1` gives the Lean HTTP/1.1 client. Plain `http` and the streaming navigation
  exchange use HTTP/1.1 (section 6, stage 3).
- So with the default provider (native rustls) a server that offers HTTP/2 gets HTTP/2 from Lean
  code; the TLS bytes come from rustls.
- The Settings labels state the HTTP version of each path (2026-12-08): native rustls reads "Lean HTTP/2 and HTTP/1.1, native rustls"; the other providers have no ALPN code and keep "Lean HTTP/1.1" or no HTTP text; a note under the group says HTTP/2 is used when the server agrees (ALPN).
- Gaps: Settings and the page information do not show which HTTP version a page used; there is no
  setting to turn HTTP/2 off for comparison runs; the Lean TLS providers have no ALPN test with
  `h2` in this record. Tracking: https://github.com/danbri/factoidal-core/issues/1330.
