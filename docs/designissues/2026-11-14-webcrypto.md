# Web Crypto API: inventory, what HACL\* allows, and the theorems

Date: 2026-11-14. Records it joins: `2026-11-09-hacl-web-crypto.md` (the layers, the C
boundary, randomness, secret lifetime), `2026-11-13-wpt-small-fixes.md` (the order of the
refusals' errors). Policy: `skills/crypto-policy`, `skills/lean-risk-flags`.

## 1. Where the WPT subtests are

Main 19fb349c1, Linux x86-64 full run 43550560855, BubblePopJS: 48,428 of the 70,798 subtests
Chrome reports in `WebCryptoAPI/` (68.4%). The scale counts Chrome's subtests per test, not
Chrome's passes, so a subtest Chrome fails still counts when Foafnaut passes it. The 22,370
lost subtests, by cause (both variants, window and worker):

| Cause | Lost | Verified implementation in HACL\* at the pin (05c3d8fb) |
|---|---|---|
| AES key objects with no AES operation: generateKey, importKey, deriveKey into an AES key, serialization | 6,120 | none needed; the keys are refused because AES is |
| AES-GCM/CBC/CTR/KW encrypt, decrypt, wrap | 2,574 | no portable AES; EverCrypt AES-GCM is Vale assembly for x86-64 only |
| AES-OCB | 1,254 | no |
| RSA with imported keys: import/export, sign/verify, encrypt/decrypt | 2,620 | yes: `Hacl_Bignum64`, `Hacl_RSAPSS` |
| RSA generateKey (456) and the wrapKey page, which generates its wrapping keys (722) | 1,178 | no prime generation |
| ECDSA, ECDH on P-384 and P-521 | 1,282 | no (P-256 only) |
| Ed448, X448 | 468 | no |
| ML-KEM (1,752), hybrid KEMs (1,530), ML-DSA (804), encapsulation into AES keys (384) | 4,470 | no |
| KMAC | 792 | no: needs the Keccak sponge with another domain byte, which `Hacl_Hash_SHA3` does not expose |
| TurboSHAKE, KangarooTwelve, Argon2 | 658 | no |
| SHA3-256/384/512, cSHAKE with empty name and customization | 272 | yes: `Hacl_Hash_SHA3` |
| `SubtleCrypto.supports`, `getPublicKey` | 780 | not a primitive |
| idlharness, getRandomValues, script errors in two pages, small API gaps | about 175 | not a primitive |

Everything without a verified implementation stays refused with NotSupportedError, after the
argument checks the specification puts first. Nothing here adds a primitive of our own.

## 2. What this change adds

### 2.1 Without any new binding (branch `wip/webcrypto`)

- **`SubtleCrypto.supports(operation, algorithm, lengthOrAdditionalAlgorithm)`**:
  `WebCryptoKeys.supports`. prelude.js makes the WebIDL conversions and normalizes the
  algorithm for the operation (an algorithm that does not normalize is not supported); Lean
  answers from the same tables the operations use, including the parameter checks that do not
  depend on a key or on data (an HMAC length of 0, an HKDF length above 255 blocks or not whole
  octets, a null length, a ChaCha20-Poly1305 nonce or tag length, an ECDH public key of the
  wrong kind, a derived key longer than the derivation can give). It is truthful about what
  the engine refuses: AES, P-384 and P-521, Ed448, X448, ML-KEM, ML-DSA and KMAC answer false,
  where the WPT pages expect true for them.
- **`subtle.getPublicKey(key, usages)`**: `WebCryptoKeys.getPublicKey`. The public key is
  built from the public key a private key already carries; no primitive runs.
- wrapKey takes the bytes it encrypts through `wrapPlain`, which is `exportKey` and nothing
  else, so the extractability theorems cover it by name.

### 2.2 With new HACL\* bindings (branch `wip/webcrypto-hacl`)

- **RSA for imported keys** (RSASSA-PKCS1-v1_5, RSA-PSS, RSA-OAEP): import and export as SPKI,
  PKCS #8 and JWK, sign, verify, encrypt, decrypt, wrapKey and unwrapKey with an imported
  RSA-OAEP key. From `wip/haclweb-2` (9dc4d564d), brought onto current main. Primitives:
  `Hacl_Bignum64_mod_exp_vartime` (public operation), `Hacl_Bignum64_mod_exp_consttime`
  (private operation, d padded to |n| octets), `Hacl_RSAPSS` (sign and verify, SHA-2 only).
  Encodings in Lean: EMSA-PKCS1-v1_5 (`JOSE.Pkcs1`) and EME-OAEP (`Crypto/OaepEncoding.lean`,
  split out of `Crypto/RsaOaep.lean` unchanged so that the engine does not link that module's
  two externs). Moduli of 1024 to 4096 bits in whole 64-bit limbs. generateKey still makes no
  key: HACL\* has no prime generation (`generateKey_rsa_refused`). RSA-PSS with SHA-1 is
  refused at import.
- **SHA3-256, SHA3-384, SHA3-512 and cSHAKE128/256 digests**: `Hacl_Hash_SHA3.c` vendored from
  the same pin (`third_party/hacl/PROVENANCE.md`). cSHAKE is served only with an empty function
  name and customization, where it is SHAKE; otherwise NotSupportedError
  (`cshakeLen_named_refused`). There is no pure-Lean SHA-3 and so no fallback: where HACL\*
  cannot answer, `sha3?` answers nothing and the digest is an OperationError.
- **The hygiene ratchet.** A new verified primitive is a new `@[extern]`. `LabHygiene`'s
  `lab_ratchet` caps the engine's closure at 22 externs and says raising it needs the owner.
  These two features need 27 (five entry points: `rsaPublicRaw`, `rsaPrivateRaw`,
  `rsaPssSignRaw`, `rsaPssVerifyRaw`, `sha3Raw`). The raise is a separate, marked commit. The owner
  approved it on 2026-11-14: the formal extern baseline is 27, for exactly these five entry
  points. The approval does not extend to AES key objects without an AES operation, RSA-PSS with
  SHA-1, or any source of primitives other than HACL\*; those stay refused (section 6).

## 3. The C boundary (branch `wip/webcrypto-hacl`)

`ffi/hacl_webcrypto.c` gains five entry points of the shape the 2026-11-09 record describes
(length checks, a fresh output of the primitive's size, one HACL\* call, refused outputs zeroed
and never answered). `tools/hacl-web-glue-audit.py`: 24 C entry points, 24 Lean externs, clean.
`tests/crypto/run-kat.sh`: 67 checks pass (44 before). New: FIPS 202 values for SHA3-256/384/512
and SHAKE128/256; an RSA 2048-bit test key made for the test, where RSASP1 of the
EMSA-PKCS1-v1_5 encoding of "abc" equals OpenSSL's signature and RSAVP1 of that signature gives
the encoding back; `rsapss_verify` accepts OpenSSL's PSS signature and refuses a wrong message,
salt length, signature length and SHA-1; the refusals of each entry point.

## 4. Theorems

Proved (no `sorry`, no axiom beyond Lean's three):

| Theorem | Says |
|---|---|
| `keyFor_no_usage`, `sign_no_usage`, `verify_no_usage`, `deriveBits_no_usage`, `crypt_no_usage` | an operation whose usage the key lacks IS the InvalidAccessError, for all other arguments: the answer is a constant, so no primitive ran |
| `keyFor_wrong_alg`, `sign_wrong_alg` | the same for a key of another algorithm |
| `wrapPlain_extractable`, `wrapPlain_blind` | wrapKey gets bytes to encrypt only from an extractable key; for a non-extractable key the answer does not depend on its bytes |
| `subtle_exportKey`, `subtle_exportKey_blind` (`Hosts/WebApi.lean`) | over the API's own function: `crypto.subtle.exportKey` is exactly the export rule, and its answer is the same when the bytes of every non-extractable key of the session are replaced |
| `subtle_sign_no_usage` (`Hosts/WebApi.lean`) | over the API's own function: `crypto.subtle.sign` with a key lacking "sign" always answers an error |
| `keyFields_blind` (`Hosts/WebApi.lean`) | what the page receives for a key from generateKey, importKey, deriveKey, unwrapKey, cloneKey and getPublicKey (handle, type, extractable, usages, algorithm) is the same whatever the key's bytes |
| `getPublicKey_hidePrivate`, `getPublicKey_ok` | getPublicKey's answer is a function of the public parts only; it is public, extractable, with exactly the usages asked, each allowed for a public key |
| `supports_refused` | for a name with no keys here and no digest, `supports` is false for every operation and all arguments |
| `tlv_of_readTlv`, `tlv_of_expect` | DER reading is exact: what is accepted is the canonical encoding of what is answered, so non-minimal, indefinite and over-long lengths are refused and nothing is skipped |
| `readSpki_spkiOf`, `readSpki_spkiOf_params`, `readPkcs8_pkcs8Of` | reading what the SPKI and PKCS #8 writers wrote gives the parts back |
| `spkiOf_of_readSpki` | an accepted SPKI is exactly the canonical SPKI of its parts: export after import is the identity on accepted bytes |
| `unb64_b64` | the base64url of JWK members decodes to the bytes |
| `sha3?_size`, `sha3?_fixed`, `cshakeLen_named_refused` (hacl branch) | SHA-3 answers have the length asked; a fixed-length function is never answered at another length; a named cSHAKE is refused |
| `generateKey_rsa_refused` (hacl branch) | generateKey of an RSA algorithm is an error for all arguments and asks for no random bytes: no RSA key is ever generated |
| `readUInt_uintContents` (hacl branch) | the DER INTEGER written for an RSA key part reads back as the number without leading zero octets |
| `rsaPublic?_size`, `rsaPrivate?_size`, `rsaPssSign?_size`, `rsaPssVerify_false_of_bad_sig` (hacl branch) | RSA answers are |n| octets; a signature of another length never verifies |

Already on main and still holding: `exportKey_extractable`, `exportKey_blind`,
`exportOp_extractable`, `exportOp_blind`, `keyOf_blind`, `sign_usage`, `verify_usage`,
`deriveBits_usage`, `crypt_usage`, `importKey_usages`, `generateKey_refused`,
`importMade_refused`, `readTlv_tlv`.

Tested only (`#guard`s and WPT): the answers of `supports` for the WPT cases; the order of
errors; cSHAKE lengths; the key formats at the level of whole keys.

Open:

- Whole-key round trips (`importKey` of `exportKey k` is `k`) are proved only as far as the
  containers: the EC and RSA imports call HACL\* to validate, which Lean cannot unfold, and
  the JWK path goes through prelude.js's object. They hold under the hypothesis that HACL\*
  accepts the key it made; stating that needs the key invariant as a predicate on the store.
- PKCS #8 exactness is proved as far as the format allows (`pkcs8_of_readPkcs8`, with
  `algId_of_readAlgId`): an accepted input is one SEQUENCE with nothing after it, holding the
  version 0 or 1, the AlgorithmIdentifier and the privateKey OCTET STRING in that order with no
  byte skipped, then a tail. The tail (RFC 5958 attributes and public key) is not shown to be
  well-formed DER: the reader does not interpret it.
- Constant time is HACL\*'s claim for its C (record 2026-11-09 §6); nothing here restates it.

## 5. Unverified or flagged lines (`skills/lean-risk-flags`)

- `hashFast` on the message of an RSA or ECDSA signature falls back to pure Lean above
  HACL\*'s bound (already in the register; never reached by a page's arguments).
- EME-OAEP decoding (`OaepEncoding.emeDecode`) runs in Lean on the output of the private
  operation. It is written in a constant shape with one refusal for every failure, but Lean's
  lists allocate: its timing is not shown independent of the padding. Existing code and an
  existing row of the policy's table; now also reachable from pages (branch only).
- The RSA private operation is HACL\*'s constant-time exponentiation without blinding and
  without CRT.
- JWK and DER parsing of private keys branches on structure and lengths (record 2026-11-09 §6).
- `supports` and `getPublicKey` follow the WICG "Modern Algorithms in the Web Cryptography
  API" draft as the WPT pages exercise it; the draft's text was not at hand, so the checks are
  from the tests.

## 6. Found and left

- **Secure contexts** (done on branch `wip/webcrypto-pkcs8`). `historical.any.html` expects
  `crypto.subtle`, `SubtleCrypto` and `CryptoKey` to be absent from a page that is not a
  secure context. `Net/SecureContext.lean` decides it (Secure Contexts §3.1 and §3.2, HTML's
  "secure context" on the top-level creation URL): `https`, `wss` and `file` URLs; `http`,
  `ws` and `ftp` on a loopback host (127.0.0.0/8, ::1, localhost names); `about:blank`,
  `about:srcdoc` and `data:`; `blob:` of such an origin. web_api op 43 answers it; the prelude
  asks once per realm when `crypto` is first used, and leaves out the `[SecureContext]`
  members (`subtle`, `SubtleCrypto`, `CryptoKey`, `randomUUID`) when the answer is no.
  `isSecureContext` (windows, which had none, and workers, which had a JavaScript test of the
  protocol) answers from the same op. Proved: `urlTrustworthy_https`,
  `urlTrustworthy_http_remote` (the refusal), `secureContext_unparsed`; 19 `#guard` cases.
  Not modelled: the ancestor check for frames (a frame is judged by its own URL).
- **RSA-PSS with SHA-1** (about 250 subtests on the branch with RSA): HACL\*'s `Hacl_RSAPSS` is
  SHA-2 only, so the key is refused at import. An EMSA-PSS encoding in Lean over HACL\*'s hash
  and private operation would serve it, as EMSA-PKCS1-v1_5 does; it is not written, because
  HACL\* has a verified PSS and left SHA-1 out of it.
- **AES key objects** (6,120 subtests): generateKey, importKey, exportKey and deriveKey of an
  AES key need no primitive, but would make keys that cannot encrypt. Not done; a product
  decision.
- `ecdh_bits` and `ecdh_keys` (142): their setup imports P-256, P-384 and P-521 keys together,
  so the P-256 cases cannot run while the other curves are refused.
- `algorithm-discards-context` (12): a script error in the page ("Identifier 'testId' has
  already been declared"), not in the crypto code. `sharedarraybuffer` (16): needs a shared
  `WebAssembly.Memory`. `getRandomValues` with `Float16Array` (2): the script engine has no
  `Float16Array`. Two idlharness cases on each page come from the lazily made globals.

## 7. Measurements

Baseline: full run 20261114T0647Z of main d799500c7, WebCryptoAPI 48,427 of 70,798 Chrome subtests.

| Branch | WebCryptoAPI | Difference | Worse |
|---|---:|---:|---:|
| `wip/webcrypto` (merged as main 610d4b48d; no new extern) | 48,616 | +189 | 0 (also 0 in `sample:40`, 2,694 names) |
| `wip/webcrypto-hacl` (RSA for imported keys, SHA-3, cSHAKE; extern 22 -> 27) | 51,414 | +2,987 | 0 |

Per directory for `wip/webcrypto-hacl`: import_export 7,854 -> 9,534, modern-algos 6,340 -> 6,756,
encrypt_decrypt 10 -> 370, sign_verify 444 -> 800, wrapKey_unwrapKey 78 -> 208, top level 196 -> 241.

What still fails and is not an algorithm left out: 162 subtests on each `supports` page stop at a
script engine error ("yield in this position is not supported": an `await` inside a `switch` case
of an async function in the test's helper), not at `supports` itself.

Timings: the change adds nothing to a page that does not touch `crypto` (the section is made on first
use of the global); `supports` is one Lean call per query.

Against the full run of main 2b464c0a8 (which already holds the first merge, 610d4b48d), the
combined branch (glue, RSA and SHA-3, PKCS #8 theorems, secure contexts, `crypto` as an accessor)
measured: import_export +1,680, encrypt_decrypt +360, sign_verify +356, modern-algos +272,
wrapKey_unwrapKey +130, top level +13, secure-contexts +6 (check 43585629355). In all, WebCryptoAPI
goes from 48,427 (main d799500c7) to about 51,440 of 70,798.

## 8. Cloud checks

- 43574231128: `wip/webcrypto` at 171497bb7 on main 2db04faba, `/WebCryptoAPI/,sample:40`.
- 43574286463: `wip/webcrypto-hacl` at b2417453c, `/WebCryptoAPI/`.
- 43577423637: `wip/webcrypto-glue2` (brand check of `getRandomValues` and `randomUUID`;
  `QuotaExceededError` exposed in workers).
- 43577958280: `wip/webcrypto-land` (glue, RSA and SHA-3, extern 27), `/WebCryptoAPI/,sample:40`.
- 43578477604, 43581516145, 43585629355: `wip/webcrypto-pkcs8` (the above, PKCS #8 exactness,
  secure contexts; the last also `crypto` as an accessor), `/WebCryptoAPI/,/secure-contexts/,sample:40`.

## 9. ML-KEM through libcrux (2026-12-09)

Issue https://github.com/danbri/factoidal-core/issues/1551 (WebCryptoAPI plan after the December
2026 cryptography statements). Owner, 2026-12-09, verbatim: "libcrux approved".

- Source: `third_party/libcrux/ml-kem` (Cryspen libcrux tag `libcrux-ml-kem-v0.0.12`, commit
  `24330863`), unmodified; what libcrux states it proves, and what it does not, is in
  `third_party/libcrux/PROVENANCE.md`. The C extraction has ML-KEM-768 and ML-KEM-1024 only.
- Boundary: `ffi/libcrux_pqc.c` (length checks, a fresh output, one libcrux call, temporaries
  wiped) and `Crypto/PqNative.lean` (four externs, each with its length precondition as a proof;
  `keygen?_size`, `encaps?_size`, `decaps?_size`, `keygen?_none_of_not`).
- Decisions in `Crypto/WebCryptoKeys.lean`:
  - A private key keeps its 64-byte seed `d ‖ z` (FIPS 203 §6.1) and the encapsulation key that
    the seed generates. The decapsulation key is generated again from the seed at each
    decapsulation (one key generation per call), so the store holds no expanded key.
  - Formats: `raw-public` and `spki` (id-alg-ml-kem-768 and -1024, no parameters) for a public key,
    which must pass the FIPS 203 §7.2 encapsulation key check (else DataError); `raw-seed` and
    `pkcs8` in the seed form `[0] IMPLICIT OCTET STRING (SIZE (64))` for a private key; `jwk`
    with `kty` "AKP", `alg` the algorithm name, `pub`, and `priv` the seed (a `priv` whose key
    does not give `pub` is a DataError). The expanded and "both" PKCS #8 forms are refused with
    DataError.
  - `encapsulate` and `decapsulate`: algorithm and usage first (InvalidAccessError, theorems
    `encapsulate_usage`, `decapsulate_usage`), then the key type, then the primitive. A
    ciphertext of the wrong length is an OperationError. A ciphertext of the right length that
    was not made for the key gives the implicit-rejection secret (FIPS 203 §6.3), not an error.
  - encapsulateKey and decapsulateKey import the shared secret as `raw-secret` with the shared
    key algorithm, so the shared key's own rules apply (an AES shared key is refused as AES is).
  - `supports` answers true for ML-KEM-768 and ML-KEM-1024 and false for ML-KEM-512.
- Wasm: the engine's Wasm build compiles `libcrux_pqc.c` with `-DL4PQ_REFUSE` and no libcrux unit,
  so ML-KEM is refused there until the libcrux C is built and tested for wasm32.
- Checks: `tests/crypto/libcrux_mlkem_kat.py` (200 NIST cases), `tests/ct/run-libcrux.sh valgrind`
  (encapsulation and decapsulation; key generation not covered, the file says why).
- The WPT score counts few of these subtests: the ML-KEM files have 0 Chrome subtests in the
  wpt.fyi summary at WPT `6bb79b12` (Chrome has no ML-KEM), so only `supports-modern` and
  `getPublicKey` subtests count.

## 10. AES-GCM through HACL\* Vale on native x86-64 (2026-12-09)

Owner, 2026-10-27, verbatim: "HACL* Vale on x86-64 and a refusal on other CPU"; the coordinator read it
as covering page WebCrypto (2026-12-09). Owner, 2026-12-09, "WebCrypto: approved x3": the size budget
and the extern ratchet raised; no short-tag check built from two HACL\* encryptions.

- `WebCryptoKeys` uses the existing `AesGcmNative` entry points (`aesGcmEncrypt?`, `aesGcmDecrypt?`,
  `available`); no new C. Every AES-GCM operation is gated by `aesGcmUsable` (`AesGcmNative.available`):
  where it is false (other CPUs, the Wasm engine) the refusal paths of before answer.
- Keys of 128 and 256 bits; encrypt and decrypt with a 96-bit IV; encryption with a tag shorter than
  128 bits answers the first t bits of the full tag (SP 800-38D §7.1 step 6).
- Refused, expected failures in https://github.com/danbri/factoidal-core/issues/1584: decryption with a
  short tag, 192-bit keys, IVs other than 96 bits.
- The engine build compiles `ffi/hacl_aesgcm.c` for every target and EverCrypt AEAD, EverCrypt
  AutoConfig2 and the Vale assembly on native x86-64 only (`build-web-render.sh`).
