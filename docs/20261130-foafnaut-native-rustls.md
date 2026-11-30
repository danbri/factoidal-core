# Native rustls transport

The native adapter takes an already connected TCP socket and the server
identity supplied by the engine. It supplies authenticated bytes for the
HTTP/1.1 client. Rustls handles the TLS handshake and record layer with
ring. It offers HTTP/1.1 through ALPN and works with an HTTP/1.1 peer
that omits ALPN. The adapter disables resumption until the engine
provides a partition for it. The caller's absolute deadline applies to
the handshake and each socket operation.
[Desktop host issue](https://github.com/danbri/factoidal-core/issues/1233)

Rustls uses WebPKI with local trust anchors. On macOS,
`rustls-native-certs` loads TLS trust roots from the user, admin and
system keychains, with that precedence. On Linux it loads the local
system CA paths. Verification performs no online lookups for
intermediates or revocation. It checks the chain, validity period and
server name. The trust snapshot does not reproduce all macOS trust
evaluation rules. It has no revocation or Certificate Transparency
enforcement. The adapter rejects ambient `SSL_CERT_FILE` and
`SSL_CERT_DIR` overrides and requires a usable system trust store.
[rustls-native-certs](https://docs.rs/rustls-native-certs/0.8.5/rustls_native_certs/)

The local fixture verifies binary I/O, address and server identity
separation, ALPN, wrong-name and unknown-issuer refusal, and a handshake
deadline. Only the fixture's test configuration can install an
ephemeral trust anchor. The unknown-issuer case exercises the
production configuration. These are runtime checks. The adapter has no
browser caller in this change, so there are no before or after page
timings.
