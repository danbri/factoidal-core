# External code each path depends on (2026-11-27)

Owner, 2026-11-27, verbatim: "we don't want to be too tied to any of these, and the exposure to
external code needs to be clear and documented". Earlier the same day: "Seeing some use node, some
use deno, feels off." Plan: https://github.com/danbri/factoidal-core/issues/1176.

This record lists the code that is not ours (not Lean in `formal/lean4`, not our own host
adapters) on each path that moves bytes over a network, does TLS or does cryptography, with the
version measured on 2026-11-27 and what that code decides. Method: read of the host entry
points, `package.json`, `Cargo.lock`, `third_party/*/PROVENANCE.md` and the Deno v2.9.8 sources.
Limit: it is a first version. It covers network, TLS, crypto and the runtimes. It does not yet
cover parsers, media decoders, fonts or build tools; add them as rows when their paths are
audited, and treat any path missing here as not yet audited, not as having no exposure.

## Runtimes

| Runtime | Version measured | Its own TLS and crypto | Where we use it |
| --- | --- | --- | --- |
| Node | 22.23.5 (package floor `>=22.12`) | OpenSSL 3.5.9, V8 12.4 | `npx factoidal`, npm servers (LWS, Solid, WebDAV, authz, XMPP), npm tests, Ethereum RPC capture |
| Deno | 2.9.8 | rustls 0.23.40 with aws-lc-rs, Mozilla roots by default (`DENO_TLS_CA_STORE=system` for the OS store), V8 15.0 | Foafnaut desktop host, Tor worker, single-file executables |
| Browsers | any the user has | their own | npm `browser.js` entry, Hub pages |

Owner decisions: one host runtime (Deno) for what we run; `npx factoidal` keeps running under Node
("keep running - yes pls"); the npm library keeps working in Node and browsers. Code reaches a
runtime only through small adapters (pattern: `npm/factoidal/store-host/node.mjs` and `deno.mjs`,
which move bytes and decide nothing).

## Network and TLS paths

| Path | External code that does the work | What that code decides | What Lean decides |
| --- | --- | --- | --- |
| Foafnaut page loads (`native_html_document.ts`) | Deno `fetch`: hyper, rustls, aws-lc-rs, webpki | TLS versions and suites, certificate trust, HTTP framing, redirects below our policy | Which requests are allowed (`Net/PageFetch.lean`, `Net/Egress.lean`) |
| Foafnaut `wss:` (`native_net.ts`) | `Deno.connect`, `Deno.startTls` | As above for TLS | WebSocket rules (`Net/WebSocket.lean`) |
| Tor (`labs/demos/foafnaut/tor-wasm`) | Arti 2.8.0 and its 500 locked Rust packages (`Cargo.lock`), rustls 0.23 with ring, in our wasm module; Deno gives TCP only | The Tor protocol, path selection, relay crypto, directory checks | SOCKS5 admission (`Net/Socks5.lean`, 29 theorems) |
| npm servers and XMPP | Node `http`, `net`, `tls` (OpenSSL 3.5.9) | TLS and HTTP framing | Protocol state machines (LWS, Solid, WebDAV, XMPP STARTTLS) |
| Ethereum RPC capture (`evm-cleanroom/scripts/rpc`) | Node `https` (OpenSSL) | TLS, HTTP | Nothing in transport; Lean checks the saved replies |

## Runtime differences found (Node 22.23.5 against Deno 2.9.8, 2026-11-27)

- Deno's `node:tls` `createSecureContext` and `createServer` accept an invalid PEM; Node refuses
  it. The XMPP host now checks certificates and keys itself before listening (`checkTlsMaterial`
  in `npm/factoidal/xmpp/server.mjs`, with `node:crypto` `X509Certificate`, `createPrivateKey`
  and `checkPrivateKey`, which behave the same on both).
- Deno's `tls.connect({ socket })` over a corked TCP socket gives no handshake. Our server is not
  affected (checked with clients on both runtimes, header and ClientHello in one read: 1,586 bytes
  from Node's client, 240 from Deno's); the test client now writes through a stream instead.
- Test harnesses that start `process.execPath` with Node flags (`-e`, `--input-type`, `--test`)
  fail under Deno, whose `process.execPath` is the deno binary.

## Cryptography

| Use | Source | Version or pin |
| --- | --- | --- |
| Native hashes, signatures, AEAD, KDF, HPKE (`formal/lean4/ffi/hacl_*.c`) | HACL\* (F\*-verified C, Vale assembly for AES-GCM on x86-64) | commit `f557259007db9933442dde10aa995c1b00bd3446` (`third_party/hacl/PROVENANCE.md`) |
| Wasm hashes and Ed25519 (`third_party/hacl-wasm`) | HACL\* official wasm build | version in `third_party/hacl-wasm/PROVENANCE.md` |
| AES, PBKDF2 on JavaScript hosts (`npm/factoidal/lib/cipher-host.mjs`) | the host's WebCrypto (`globalThis.crypto.subtle`): OpenSSL in Node, aws-lc in Deno, the browser's own | per runtime above |
| Tor relay crypto | ring, curve25519-dalek, aes and others from `Cargo.lock` | locked versions |

## Test oracles (not on any run-time path)

Code in this section runs only in test tools. No Factoidal artifact (npm package, wasm, native
binary, Foafnaut host) links it or calls it. A difference between it and the Lean engine is a test
result, never an answer that a user gets.

| Oracle | External code, version measured 2026-12-09 | What it decides in the test | Where |
| --- | --- | --- | --- |
| Sophia differential (https://github.com/danbri/factoidal-core/issues/1563) | `sophia` 0.10.0 with `sophia_api`, `sophia_turtle`, `sophia_xml`, `sophia_c14n`, `sophia_isomorphism`, `sophia_inmem`, `sophia_iri`, `sophia_term`, `sophia_resource`, `sophia_bcp47`, `sophia_jsonld` (all 0.10.0, exact pins); under them `oxrdfxml` 0.2.5 (Sophia's RDF/XML parser is Oxigraph's), `oxiri` 0.2.11, `oxilangtag` 0.1.6, `json-ld` 0.15.1, `sha2` 0.11.3, `regex` 1.13.2; 132 packages in `tools/differential/sophia/Cargo.lock` | The second outcome for each W3C RDF syntax, RDF 1.2 canonical form and RDFC-1.0 test, and one of the two graph comparators | `tools/differential/sophia/`, run by `tools/sophia-differential.py` |

Command for the versions: `grep -A1 '^name' tools/differential/sophia/Cargo.lock`. The RDF/XML
column of the Sophia results measures `oxrdfxml`, not Sophia's own code. `sophia_jsonld` is built
but not yet run (JSON-LD is not in the first join; see the design record).

## Rules for keeping this true

- A change that adds a runtime call, a crate, an npm dependency or a vendored library adds or
  updates a row here in the same landing.
- A row says what the external code decides. When it decides a protocol or format question that
  Lean could decide, that is a candidate to move into Lean (iron rule 7), with an issue.
- Versions are measured, never copied from memory; each update gives the command or file read.
