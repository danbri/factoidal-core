# BubbleWrap native HTTPS integration

BubbleWrap browser navigation and subresources now send Lean's HTTP/1.1
request bytes through a bounded Rust socket worker and return HTTP response
bytes to the Lean codec. Lean interprets the URL, chooses DNS or a numeric
endpoint, serialises request headers, parses response framing and directs
redirects. Direct HTTP uses TCP. HTTPS wraps the exact same selected socket
with rustls 0.23.46 and ring 0.17.14, authenticating the Lean origin name
independently. The worker keeps sockets off the UI thread. A timed-out system
resolver can occupy the single worker, and the queue has one slot. A cancelled
queued request cannot dial. Tor wires remain outside this direct transport.

The native wrapper no longer depends on libcurl or the Rust URL crate. TLS
performs offline WebPKI chain, name and time verification against the local
system roots snapshot. ALPN offers HTTP/1.1, and it also permits servers that
omit ALPN. The client disables resumption. The trust snapshot does not include
revocation or Certificate Transparency policy. WebCrypto policy is outside
this browser TLS change.

The Apple Silicon loopback test server accepts only
TLS 1.3 AES-128-GCM-SHA256. Both the ALPN and no-ALPN client round trips assert
the negotiated suite and check binary bytes. This proves which suite the
fixture negotiated. A separate Apple Silicon C probe called the exact ring
0.17.14 compiled bitsliced and VPAES routines directly and checked the
FIPS 197 AES-128 and AES-256 known answers for both. The portable bitsliced
S-box uses fixed Boolean operations. VPAES uses vector-register permutations
and public constant loads. The optimised Apple Silicon probe linked the
fallback symbols, and the portable S-box disassembly had no conditional
branch. These checks cover the code and build examined here. They do not
establish general compiler-level or microarchitectural side-channel bounds.

A matching `libweb-render` is required for the ignored Rust package tests.
`packaged_engine_drives_https_and_returns_the_redirect` pins a loopback
connection for a separate certificate name, checks SNI and Host, returns a
302 with a binary body to the caller, and checks Tor and invalid endpoint
refusals. The fixture root is injected only by the test. The packaged test
is invoked with `FOAFNAUT_TEST_ENGINE=/absolute/path/to/libweb-render.dylib`
and `cargo test --locked packaged_engine_drives_https -- --ignored`.
