---
name: crypto-policy
description: The project's cryptography sourcing policy — never write our own crypto primitives; adopt HACL* (the F*/Low*-verified library Mozilla ships inside NSS) to realize the hash/signature assume vals, in a fixed adoption order with a hard wasm compatibility gate. Use when touching any hash/signature/UUID assume val, when implementing VC Data Integrity proofs, when a wasm build crashes inside a digest function, or when someone proposes adding a crypto dependency.
---

# Crypto policy: HACL*, never hand-rolled

Owner directives (2026-07-04/05): "search for prior mozilla work we
can import. Dont roll our own crypto!" and, on issue #63's
disposition, "pursue HACL*". This skill is the durable record of
both.

## Why HACL*

HACL* is the verified crypto library written in F*/Low* (proofs of
memory safety, functional correctness against RFC specs, and
secret-independence) whose extracted C code Mozilla ships inside NSS.
For a project whose whole premise is "F* specs, extracted code,
correctness proven not asserted", it is the only crypto source that
matches our own standard — and it is literally written in our
language.

## Current state (2026-07-05) — HACL* is NOT yet in use

Every crypto-adjacent function is an `assume val` under iron rule #3,
tracked by issue #63, realized by
`formal/fstar/minimal_regrettable_glue_code_each_with_an_open_issue/63_regex_hash_uuid_stubs.sh`
using the stock OCaml `sha` / `digestif` opam packages:

- `RDF.Canonical.fst`: `hash_sha256`, `hash_sha384` (RDFC-1.0).
- `SPARQL11.Algebra.fst`: `hash_md5`, `hash_sha1`, `hash_sha256`,
  `hash_sha384`, `hash_sha512` (SPARQL 1.1 hash builtins).
- UUID generation (same patch).

VC Data Model stage 1 (2026-07-05) deliberately contains zero
signature/hash code; Data Integrity proofs (eddsa-rdfc-2022 etc.) are
the stage that forces real signature crypto — that stage MUST arrive
via HACL*, not a new opam dependency picked ad hoc.

## Adoption order (from the VC program plan, do not reorder silently)

1. **`hacl-star` opam bindings** — cleanest: F*-verified code behind
   an OCaml API; realizes the existing assume vals with a one-line
   patch change.
2. **Vendored HACL*-extracted C stubs** — if the opam package's
   footprint or build friction is prohibitive, vendor just the
   extracted C for the primitives we use (SHA-2 family first),
   with provenance + version recorded in `third_party/`.
3. **NSS FFI — last resort only** (heavyweight dependency, packaging
   pain), kept on the list because it is the Mozilla-shipped binary
   form of the same verified code.

Encoding layers (multibase, multihash, base58/base64url) are NOT
crypto — implement those in pure F* like any other codec.

## The wasm gate (hard requirement)

Every candidate realisation must pass the wasm_of_ocaml build and the
browser/wasm test suites before landing. History: a C-backed digestif
previously crashed under wasm (`wasm_stub_shims.py` still carries
identity shims for `caml_digestif_*` — SPARQL hash-builtin tests
crash on the wasm runtime today, a known gap noted in that script's
docstring). Candidate wasm paths, in preference order: HACL*'s own
official WebAssembly build (the `hacl-wasm` artifacts) wired in at
the npm-entry layer; or a pure-OCaml fallback digest for the wasm
target only, clearly labelled as the non-HACL* exception with its own
issue. A realisation that only works native is not done.

### Self-hosting the `hacl-wasm` bytes (reproduction status, 2026-07-08)

The wasm crypto path uses HACL\*'s official WebAssembly build. Today we
vendor the **prebuilt** `hacl-wasm@1.4.0` `.wasm` (companion commit
`3c303a8`) — verified sha256-identical to the npm tarball. A spike to
rebuild those bytes ourselves via `krml -backend wasm` landed a recipe,
not a self-built binary:

- Byte-identical rebuild is **blocked on the pinned toolchain**.
  `hacl-wasm@1.4.0`'s own `INFO.txt` pins F\* `e617752`, KaRaMeL
  `2cf2974`, Vale `0.3.19`. This env has KaRaMeL `11bb8e1` + F\*
  `2025.12.15` (both newer); KaRaMeL's wasm codegen is not byte-stable
  across versions (proven: a `WasmSupport.wasm` built here is 1131 B vs
  upstream 1135 B, identical through offset 394 then divergent).
- The `krml -backend wasm` **pipeline works with our tools** end to end
  (emits `*.wasm` + `loader.js` + `shell.js` + `layouts.json`). The
  missing input is HACL\*'s crypto `.krml` (an F\* extraction output,
  not shipped upstream, needing a multi-hour verified build).
- Recipe + full write-up:
  [`third_party/hacl/wasm/reproduce-hacl-wasm.sh`](../../third_party/hacl/wasm/reproduce-hacl-wasm.sh),
  [`docs/designissues/2026-07-08-self-hosted-hacl-wasm.md`](../../docs/designissues/2026-07-08-self-hosted-hacl-wasm.md).
- Keep the vendored binary as the shipping artifact until a run with the
  pinned toolchain produces a self-built `.wasm` to swap in and repoint
  the npm-entry. Relates to #63 / #286.

## Rules of engagement

- Never implement a primitive (digest, curve, signature, RNG) in F*
  or OCaml ourselves — not even "just for tests" (iron rule cousin:
  test-only crypto becomes production crypto within a month).
- Never add a new crypto opam/npm dependency without updating this
  skill and issue #63 in the same commit.
- Any new crypto assume val follows iron rule #3 (stub patch +
  open issue) AND names this skill in its patch header.
- When HACL* lands for a primitive, delete the corresponding stub
  from `63_regex_hash_uuid_stubs.sh` in the same commit, and record
  before/after wasm suite results in the PR.

## Pointers

- Issue #63 — the tracker for all regex/hash/UUID assume vals
  (regex stays out of scope for HACL*; it is a host-engine call-out,
  not crypto).
- `docs/designissues/2026-07-05-vc-program-plan.md` — the VC stages
  that force signature crypto, and where the adoption order above
  was first recorded.
- `formal/fstar/ocaml-output/wasm_stub_shims.py` — the current wasm
  digest gap, in its own words.

## Lean 4 tree amendment (owner-approved 2026-08-22)

Owner decision, verbatim: "yes, approved re policy and browser
strategy (assuming we might choose to look around at other C to WASM
options, and noting that non-webplatform JS eg. Node/Deno is
important too). We'll need HACL* everywhere etc."

Two-tier rule for `formal/lean4/` (analysis:
`docs/designissues/2026-08-22-lean4-external-dependencies.md`):

1. **Hashes: pure Lean is the SPECIFICATION; what runs on data of
   unknown sensitivity is HACL\*.** (Owner, 2026-11-13. This replaces
   the 2026-08-22 wording, which allowed pure Lean for "hashes over
   public data".)

   *Why the old wording was wrong:* this code cannot know whether data
   is public. The input of SPARQL `MD5(?x)` or `SHA256(?x)`, of XPath
   `fn:hash`, of RDFC-1.0 bnode hashing and of a VC document hash is
   whatever the graph holds, which may be a person's private pod.
   Nothing in an RDF or SPARQL engine records the rights or the
   sensitivity of its inputs, so the code cannot follow a rule that
   depends on them.

   *The test instead:* is the input non-secret **by the definition of
   the protocol**, in every deployment? That holds for the WebSocket
   `Sec-WebSocket-Accept` value (RFC 6455 sends the key in clear) and
   for the RSA public operation and signature verification over a
   public key. There, a pure Lean hash or operation is permitted.
   Everywhere else, that is any hash whose argument is user or graph
   data, the run-time path must be HACL\*'s where HACL\* has the
   algorithm (SHA-1, SHA-2, BLAKE2; MD5 upstream, not yet vendored).
   Where it has none (BLAKE3), the pure Lean code is a flagged risk
   under [`lean-risk-flags`](../lean-risk-flags/SKILL.md) until its
   constant-time property is shown, not assumed. Test vectors as
   `#guard`s are tests. They are not a security argument.
   Why Lean `Nat` arithmetic is not constant time, and how that differs
   from the AES case: [`docs/designissues/2026-11-27-bignum-timing-and-aes.md`](../../docs/designissues/2026-11-27-bignum-timing-and-aes.md).

   Open on 2026-11-13: the SPARQL MD5 and SHA builtins, `fn:hash`,
   RDFC-1.0 and VC hashing still run the pure Lean code. The follow-up
   is to move them to HACL\*, keeping pure Lean as the specification and
   comparing the two by differential test. SPARQL and XPath require MD5,
   SHA-1 and BLAKE3. MD5 and SHA-1 are broken for collision resistance:
   label them as such; do not justify them.

   The pure Lean hashes stay what every build-time `#guard` and theorem
   evaluates. HACL*'s `Hacl_Hash_SHA2.c` through Lean FFI as the
   run-time path: DONE for SHA-256 on 2026-09-02:
   `formal/lean4/L4Factoidal/Crypto/SHA2Native.lean` declares
   `@[extern "l4_hacl_sha256"] opaque sha256Hacl`, realised in
   `ffi/hacl_ed25519.c`. It is ADDITIONAL to the pure Lean `sha256`,
   which stays the specification and stays what every build-time
   `#guard` and every theorem evaluates — a `#guard` runs in the Lean
   interpreter, which cannot call an extern, so an
   `@[implemented_by]` on `sha256` would delete the FIPS 180-4
   build-time vectors. Consumers that want the fast one take a hasher
   PARAMETER (`Storage/BlockMerkle.lean`'s `Hasher`, instantiated by
   `pureHasher` in the library and `Harness.nativeHasher` at the
   executable edge). The two are compared on the FIPS vectors, the
   SHA-256 block/padding boundaries and a 1 MiB buffer by the
   `sha256 differential` section of `lake exe l4vc-probe`, which is a
   required step of `.github/workflows/verify-lean4.yml`.
2. **Signatures and key agreement (Ed25519 for VC Data Integrity and
   did:key; anything touching a secret): HACL* via Lean FFI ONLY**
   (`@[extern]` over an `opaque` declaration, compiled through lake's
   `extern_lib`). Never a hand-written Lean implementation. This is
   the FIRST member of the Lean tree's permitted crypto `extern`
   family; the second is `sha256Hacl` under item 1, added 2026-09-02
   for speed on public block bytes. Both must be labelled in
   `formal/lean4/PORT_NOTES.md`'s assumption report, exactly as rule
   #11 realisations are labelled in F*. Every member of the family is
   HACL* through `ffi/hacl_ed25519.c`; a NEW primitive here needs the
   same three things — a module-header trust statement, a shim with no
   arithmetic, and a run-time vector check in `l4vc-probe`.
3. **HACL* everywhere**: every Lean deployment target links the same
   HACL* — native via the C sources, browser AND non-web JS runtimes
   (Node, Deno) via HACL*'s official wasm build already vendored
   under `npm/factoidal/hacl-wasm/`. No target gets a different
   crypto implementation.

As built on 2026-10-10 (stage 2 of
https://github.com/danbri/factoidal/issues/713): the Lean wasm module serves
Ed25519 through the dispatch ops `vcEd25519SecretToPublic`, `vcEd25519Sign`,
`vcEd25519Verify`, `vcEddsaCreateFromCanonical` and `vcEddsaVerifyFromCanonical`
(`Wasm/Ops/Vc.lean`). The HACL\* in that module is the vendored C of
`third_party/hacl` compiled to wasm32 by `build-wasm.sh` step 6, the same source
the native build links. It is NOT the `hacl-wasm` npm artifact of item 3 above,
so these ops need no `initHacl()` call and the Lean path does not read
`npm/factoidal/hacl-wasm/`. The two builds of HACL\* share a source and a pinned
commit and differ in the compiler. The `@[extern]` verifier answers `false` on a
malformed or wrong-length input; `npm/factoidal/test/l4-parity-2.test.js` pins
that, and checks the primitives against `node:crypto`.

### The `@[extern]` crypto family, as it stands 2026-09-07

Every member is HACL\* from the SAME pinned commit,
`hacl-star/hacl-star` `f557259007db9933442dde10aa995c1b00bd3446`
(`third_party/hacl/PROVENANCE.md`). A NEW member needs the same three
things every existing one has: a module-header trust statement naming
what is trusted and what is NOT checked, a shim carrying length checks
and no arithmetic, and a run-time vector check in a probe (a `#guard`
cannot reach an extern).

| Module | Primitive | Shim | Probe |
|---|---|---|---|
| `Crypto/Ed25519.lean` | Ed25519 sign/verify | `ffi/hacl_ed25519.c` | `l4vc-probe` |
| `Crypto/SHA2Native.lean` | SHA-256, and the block walk | `ffi/hacl_ed25519.c` | `l4vc-probe` |
| `Crypto/P256Native.lean` | ECDSA P-256 (JWS ES256) | `ffi/hacl_p256.c` | `l4jose-probe` |
| `Crypto/P256Native.lean` | ECDH P-256 (`p256Ecdh`, JWE and XML Encryption ECDH-ES) | `ffi/hacl_p256.c` | `l4crypto-probe` (`p256-ecdh`), `tests/crypto/ecdh-diff.mjs` |
| `Crypto/RsaNative.lean` | the RSA public operation (RS256) | `ffi/hacl_rsa.c` | `l4jose-probe` |
| `Crypto/RsaOaep.lean` | the RSA private operation (constant time) and RSAES-OAEP padding in pure Lean | `ffi/hacl_rsa.c` | `l4crypto-probe` section `rsa-oaep`, `tests/crypto/rsa-oaep-diff.mjs` |
| `Crypto/ChaChaPoly.lean` | ChaCha20-Poly1305 AEAD | `ffi/hacl_chachapoly.c` | `l4crypto-probe` |
| `Crypto/K256Native.lean` | ECDSA secp256k1: key check, public key, RFC 6979 recoverable signing with low-S and recovery id (Ethereum), low-S verification; `SecretKey` is opaque (`tools/secret-type-gate.py`) | `ffi/hacl_k256.c` | `l4k256-probe`, `tests/ct/run.sh valgrind` |
| `Crypto/AesGcmNative.lean` | AES-128-GCM, AES-256-GCM (EverCrypt AEAD over Vale assembly; x86-64 Linux and macOS only, refusal elsewhere; `Crypto/Aead.lean` `AeadOps` is the parameter type) | `ffi/hacl_aesgcm.c` | `l4crypto-probe` section `aes-gcm` |
| `Crypto/Hkdf.lean` | HMAC-SHA-256, HKDF-SHA-256 | `ffi/hacl_kdf.c` | `l4crypto-probe` |
| `Crypto/X25519.lean` | X25519 | `ffi/hacl_kdf.c` | `l4crypto-probe` |
| `Crypto/Hpke.lean` | HPKE base mode (RFC 9180) | `ffi/hacl_hpke.c` | `l4crypto-probe` |

**Constant time is checked on compiled code, per compiler.** HACL\*'s proofs end at C; a C compiler
can add a branch on a secret. On 2026-11-27 clang -O2 for x86-64 did so in
`Hacl_Bignum64_mod_exp_consttime` (316 memcheck errors; gcc 0):
https://github.com/danbri/factoidal-core/issues/1200. Run `tests/ct/run.sh valgrind` with each
compiler and target that builds HACL\* (`.github/workflows/check-k256-ct.yml`), and add a case there
for each new secret-key path.

Owner, 2026-12-04, verbatim: "Option 1: gcc, refuse". So the HACL\* units and their shims are
compiled with gcc where a real gcc exists (`haclCompiler` in `formal/lean4/lakefile.lean`,
`tools/hacl-cc.sh` for the Foafnaut native build; override `L4_HACL_CC`), and a shim compiled by
clang for x86-64 refuses every RSA private-key operation (`l4_hacl_rsa_private_op`,
`l4_web_hacl_rsa_private`, `l4_web_hacl_rsapss_sign`) with one line on standard error that names the
issue. The decision is one macro, `L4_HACL_BIGNUM_SECRET_REFUSED` in
`formal/lean4/ffi/l4_hacl_ct_policy.h`; `tests/ct/ct_valgrind.c` reads the same macro, so a leak
where the macro allows, or no leak where it refuses, fails the run. A new shim that calls a HACL\*
bignum exponentiation with a secret exponent includes that header and refuses on it.

Design record for the last four:
[`docs/designissues/2026-09-07-crypto-primitives.md`](../../docs/designissues/2026-09-07-crypto-primitives.md).

Consumers of `ChaChaPoly` besides HPKE: the sealed LWS storage snapshot
(`L4Factoidal/LWS/SnapshotSeal.lean`, encryption at rest under
`FACTOIDAL_LWS_KEY`, https://github.com/danbri/factoidal/issues/921). It adds
no primitive: its theorems take the AEAD as a parameter, and its run-time
vector check is section `lws-snapshot-seal` of `l4crypto-probe`.

No Lean theorem relates an extern to a pure Lean specification yet
(https://github.com/danbri/factoidal/issues/777, expected-failure case NX-1).
Options, sources and the recommended order:
[`docs/designissues/2026-10-12-native-crypto-equivalence.md`](../../docs/designissues/2026-10-12-native-crypto-equivalence.md).

### AES through WebCrypto on JavaScript hosts (owner, 2026-10-27)

Why AES is never written here, the theorems that tie AES output to the CPU's AES instructions, and
the gate that keeps a table implementation out of the tree: [`aes-hardware-only`](../aes-hardware-only/SKILL.md).

Owner, 2026-10-27, verbatim: "Ok  yeah ofc sorry - assembly can’t be wasm’d.
We discussed reverse engineering it to lean but that is perilously close to
rolling yr own crypto. Why not just WebCrypto everywhere (browser/node or wasm
fallback?)." and, to the question whether to amend this policy and record the
decision, "Yes".

This AMENDS the rule below for AES (AES-GCM, AES-CBC, AES Key Wrap):

* On every JavaScript host (Node, Deno, browsers) AES is the host's WebCrypto
  `SubtleCrypto` (Node: OpenSSL; Chromium: BoringSSL; Firefox: NSS; Safari:
  Apple CoreCrypto). The wasm engine never contains AES code.
* Lean makes every decision (algorithm allowlist, key and IV lengths, the
  XML Encryption and JWE structure, one error for every failure); the host
  runs only `encrypt`/`decrypt`/`wrapKey`/`unwrapKey` on bytes Lean names,
  through the same request-and-resume step as the authorization server's
  fetches. No crypto decision in JavaScript (iron rule 7).
* Native Lean executables (no JavaScript host): owner, 2026-10-27,
  verbatim: "Ok for now: “My proposal is HACL* Vale on x86-64 and a refusal on
  other CPU”". Native x86-64 links HACL\* Vale AES-GCM (verified assembly, the
  `aesgcm-x86_64-*.S` files of the HACL\* distribution, with a run-time check
  for AES-NI, PCLMULQDQ, AVX, SSE and MOVBE); every other native CPU, and an x86-64 CPU without
  those instructions, refuses AES with a message that names
  https://github.com/danbri/factoidal/issues/677. "For now": revisit when
  HACL\* ships a portable AES.
* WebCrypto is not formally verified. The obligation that replaces the proof
  is MEASURED: Wycheproof, NIST CAVP and RFC vectors, plus a random
  differential run across every implementation available (Node/OpenSSL,
  Chromium/BoringSSL, Firefox/NSS when installed, Vale on x86-64), where any
  difference in output or in accept/refuse is a failure that is reported with
  its input. Owner, verbatim: "For testing hammer both and flag differences if
  that makes sense, seek trustworthy tests too".
  The run: `node tests/crypto/aes-diff.mjs [N]` (host side
  `npm/factoidal/lib/cipher-host.mjs`; Vale column needs `lake build
  l4crypto-probe`, mode `--gcm-stdin`); score line "aes-diff: N agree, M
  differ (out of T)", exit 1 on any difference or vector failure.
* Every other primitive (RSA-OAEP over the HACL\* bignum, ECDH-ES over HACL\*
  P-256 and Curve25519, SHA-2, HMAC, HKDF, Concat KDF) stays HACL\*; WebCrypto
  is a second implementation in the same differential tests.
* Tracking: https://github.com/danbri/factoidal/issues/1081 (XML Encryption
  and JWE), https://github.com/danbri/factoidal/issues/677 (AES).
* Design record (primitives per surface, the AES request-and-resume step,
  the XML Encryption and JWE profiles):
  `docs/designissues/2026-10-27-xml-encryption-and-jwe.md`.

**AES-GCM status, 2026-10-27.** Native x86-64 Linux and macOS executables
have AES-128-GCM and AES-256-GCM: `Crypto/AesGcmNative.lean` over
`ffi/hacl_aesgcm.c`, EverCrypt's AEAD and the Vale `aesgcm-x86_64-*.S`
assembly, all from the pinned commit (`third_party/hacl/PROVENANCE.md`,
section "AES-GCM on x86-64"). The lakefile assembles the Vale files only
when Lake runs on an x86-64 Linux or macOS host (`valeHost`). At run time
the CPU must have AES-NI, PCLMULQDQ, AVX, SSE and MOVBE. Every other target
(the wasm32 module, arm64, an x86-64 CPU without those features) compiles
the shim to stubs: `available = false`, and `nativeOps` answers with a
message that names https://github.com/danbri/factoidal/issues/677. Not
offered: AES-192-GCM (EverCrypt has none), IVs other than 96 bits, tags
shorter than 128 bits. Vectors: `lake exe l4crypto-probe`, section
`aes-gcm` (McGrew–Viega cases 1–4 and 13–16, Wycheproof
`aes_gcm_test.json`). Still not to be done: hand-written AES or GCM, or the
AES-NI path in the wasm module. Before 2026-10-27 this paragraph said AES-GCM
was not available on any target; the owner's decision quoted in the section
above changed that for native x86-64.

A derived construction is NOT a new primitive under this policy. HMAC
(RFC 2104), PBKDF2 (RFC 8018 §5.2) and HKDF (RFC 5869 §2) are defined as
calls to an unmodified hash, hold no internal state of their own, and may
therefore exist in pure Lean beside the HACL\* binding — which is what
`Crypto/Hmac.lean` and `Crypto/Hkdf.lean` do, so the RFC vectors can be
build-time `#guard`s. The Concat KDF of SP 800-56A §5.8.1 (JWE ECDH-ES, XML
Encryption 1.1 ConcatKDF) is the same kind of construction:
`Crypto/ConcatKdf.lean`, pure Lean over a hash parameter, with the RFC 7518
Appendix C vector as a `#guard`. When both exist, their agreement is an OBLIGATION
that must be MEASURED in a probe, never assumed: one side is opaque, so it
cannot be proved.

### Hash agility (owner, 2026-08-22)

Owner, verbatim: "wherever we use SHA-256 maybe we should prep the
next one, since it sooner or later will fall and we want to be
ready." Rule for both trees: no consumer calls a concrete hash
function directly. The Lean tree exposes `HashAlgorithm`
(`sha256 | sha384 | sha512`, with `sha3_256`/`shake256` as the
planned next entries) and `hashHex (alg)` dispatchers; RDFC-1.0
(whose spec already parameterises the hash, SHA-256 default, SHA-384
tested alternate), VC Data Integrity cryptosuites, and the SPARQL
hash builtins take the algorithm as a parameter. Adding the successor
is then one constructor + one dispatcher arm + its test vectors, not
a hunt through call sites.

## Algorithms deferred or behind an opt-in (2026-11-17)

DSA (https://github.com/danbri/factoidal/issues/1224) and ECDSA P-384/P-521
(https://github.com/danbri/factoidal/issues/1223) are not implemented, by owner decision of
2026-11-17. RSA verification with a 1024-bit key is HACL\*'s operation behind the risk token
`Risk.rsa1024Verify` (https://github.com/danbri/factoidal/issues/1227). Status of each family,
real use, and the verified libraries that exist (no verified DSA is known; NSS ships HACL\*-generated
`Hacl_P384`/`Hacl_P521`, upstream HACL\* does not):
`docs/designissues/2026-11-17-xmldsig-dsa-p384-p521-status.md`.

## libcrux for ML-KEM and ML-DSA (owner, 2026-12-09)

Owner, 2026-12-09, verbatim: "libcrux approved". Cryspen libcrux may supply the ML-KEM and ML-DSA
primitives of page WebCrypto, beside HACL\* (HACL\* at the pin has neither). Same rules as HACL\*:
pinned, unmodified, provenance and licence recorded, decisions in Lean, constant-time checks on the
compiled code.

- Vendored: `third_party/libcrux/` (tag `libcrux-ml-kem-v0.0.12`, commit `24330863`), provenance and
  what libcrux states is proved: `third_party/libcrux/PROVENANCE.md`. The proofs are partial; the C is
  generated from the Rust and the translation is not verified.
- Boundary: `formal/lean4/ffi/libcrux_pqc.c` (shape of `ffi/hacl_webcrypto.c`). Known-answer test:
  `python3 tests/crypto/libcrux_mlkem_kat.py` (NIST files of libcrux, 200 cases).
- At the pin the C extraction has ML-KEM-768 and ML-KEM-1024 only; ML-DSA C is ML-DSA-65 only and is
  C++. ML-KEM-512, ML-DSA-44 and ML-DSA-87 stay refused.
- Tracking: https://github.com/danbri/factoidal-core/issues/1551.
- A known-answer test of the plain C does not test the Lean boundary. On 2026-12-09 three ML-KEM
  externs took the parameter set as an implicit argument of their precondition beside an explicit
  `code`; Lean passed both to C, every later argument was one place off, and encapsulation,
  decapsulation and the key check failed in the engine while the C known-answer test passed 200 of
  200. Check: `lake env lean -c OUT.c Module.lean`, then compare each `l4_*` prototype in OUT.c with
  the shim's definition. An implicit non-`Prop` argument of an `@[extern]` is passed to C.
