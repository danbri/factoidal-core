---
name: lean-risk-flags
description: How code that rests on something unproved, unverified or unsafe is flagged so the risk is visible where it is used, in the build and to the person running it — the risk token, `--dangerously-…` flags, no silent fallbacks, and the register of open risks. Use before adding or reviewing crypto, code that handles secrets or private data, a fast path or fallback, or anything whose safety is assumed rather than shown; and before describing such code as safe.
---

# Flagging risky properties in Lean code

Owner, 2026-11-13: code we wrote ourselves for a job that needs assurance we do not have (the example
was a home-grown AES) is off by default. Keeping it in the codebase is fine, with warnings. Using it is an
explicit choice that shows where it is made: a client accepts the risk by name, in code and on the
command line. Companion rules: [`local-lean-rules`](../local-lean-rules/SKILL.md) (the banned escape
hatches), [`crypto-policy`](../crypto-policy/SKILL.md) (HACL\*, never hand-rolled).

## 1. What needs a flag

A risk is a property the code depends on that is neither proved here nor supplied by a verified source we
trust (HACL\*, for example). In particular:

- **Crypto or secret handling we wrote**: an implementation of a primitive, or any code whose timing,
  allocation or branching depends on a secret, unless its constant-time property is shown. Pure Lean on
  `Nat` and `ByteArray` leaks through allocation and the interpreter's timing (`Crypto/ChaChaPoly.lean`).
- **Data of unknown sensitivity.** Code cannot know that its input is "public". An RDF or SPARQL engine
  has no record of the rights or sensitivity of a graph, so any argument that starts "this data is
  public" is not one the code can rely on. The only inputs that count as non-secret are those that are
  non-secret **by the protocol's definition**, in every deployment (the WebSocket accept key, a public
  key, a signature to verify).
- **A silent fallback** from a verified path to an unverified one: for example, HACL\* refusing and pure
  Lean answering instead.
- **An unproved fast path** standing in for a proved specification, beyond what `local-lean-rules` §4
  already allows (a differential test, said so).
- **Unbounded work on page-controlled input**: a loop, recursion or allocation with no proved bound, or a
  bound held only by a test or a host limit. Crashes, hangs and resource exhaustion are safety
  properties (`local-lean-rules` §11).

Refusing is not a risk. `NotSupportedError` for AES on hosts without a verified AES is the safe default.

## 2. The mechanism: a risk token

The risky function takes a value that only a loudly named function can make:

```lean
/-- The risks the tree knows of. Each constructor's doc comment says what is not shown. -/
inductive Risk where
  | unverifiedAes      -- an AES that is not HACL*'s
  | pureHashOnPrivate  -- a pure Lean hash run on data of unknown sensitivity
  deriving DecidableEq, Repr

/-- Evidence that a caller accepted risk `r`. The constructor is private: the only way to make
one is `Risk.dangerouslyAccept`, so every acceptance is a call to that name. -/
structure Risk.Accepted (r : Risk) : Type where
  private mk ::

def Risk.dangerouslyAccept (r : Risk) : Risk.Accepted r := ⟨⟩

def aesEncryptUnverified (_ : Risk.Accepted .unverifiedAes) (key iv data : ByteArray) : ByteArray := …
```

- Code that does not pass a token **does not compile**. The token is erased at run time, so it costs
  nothing.
- `git grep dangerouslyAccept` lists every acceptance. Each one needs a comment naming who decided and
  why, and it is listed in section 5. A new acceptance needs the owner, as raising a hygiene baseline does.
- Planned (not yet built): a Lean-level check like `labs/demos/foafnaut/LabHygiene.lean` that walks
  the constants each shipped entry point (Hub, CLI, npm) depends on and fails the build when one reaches
  `Risk.dangerouslyAccept` with a risk that is not allowed for that target. It is the same machinery as
  the hygiene ratchet, and it can check what grep cannot (an acceptance reached through three modules).

**Why not an axiom.** `axiom AcceptsUnverifiedAes : Prop` would make `#print axioms` list the risk on
every theorem that depends on it, which is attractive. But `local-lean-rules` §1 bans user axioms, and a
theorem may report only `propext`, `Classical.choice` and `Quot.sound`. Using axioms for this needs the
owner's exception first. Until then, use the token.

## 3. At run time: `--dangerously-…`

Where a person, not code, must choose the risk (a CLI run, a Hub setting, an npm option):

- The flag is off by default, named `--dangerously-enable-<risk>` (for example
  `--dangerously-enable-unverified-aes`), and it is the only code path that calls
  `Risk.dangerouslyAccept` for that risk.
- When it is on, it is reported: a warning on start, and a line in `about:foafnaut`, `--version` and the
  build or run record. A run whose results depend on it says so in its output (a WPT score made with an
  unverified AES is not the same score).
- Not reachable from page content. A web page cannot turn a risk on.

## 4. No silent fallbacks

A verified path that cannot answer **refuses**. It does not hand the request to an unverified path. A
fallback is allowed only behind a token, and then it is a flagged risk like any other. Proving the two
paths equal (as `hmacFast_eq_pure` does in `Crypto/WebHacl.lean`) shows they give the same answer. It
does not show the fallback has the verified path's timing.

## 5. Register of open risks

Keep this current. Remove an entry in the commit that removes the risk.

| Where | What is not shown | Since | Way out |
|---|---|---|---|
| SPARQL `MD5`, `SHA1`, `SHA256/384/512` (`SPARQL/Expr.lean` over `Crypto/MD5.lean`, `SHA1.lean`, `SHA2.lean`) | pure Lean on graph data of unknown sensitivity; constant time not shown | 2026-08-22 (flagged 2026-11-13) | run on HACL\* (SHA-1, SHA-2 vendored; MD5 upstream), pure Lean as the specification |
| XPath `fn:hash` BLAKE3 (`Crypto/Blake3.lean`) | as above; HACL\* has no BLAKE3 | 2026-10-28 | constant-time argument for the compiled code, or a verified BLAKE3 |
| RDFC-1.0 and VC document hashing (`Wasm/Ops/Vc.lean`, `Crypto.hashHex`) | pure SHA-256 on documents that may be private | 2026-08-22 | `sha256Hacl` at run time |
| WebDriver endpoint (`WebDriver/Gate.lean`, token `Risk.webdriverEndpoint` in `Risk.lean`) | the compiled secret comparison's timing (`Gate.sameText` reads every character but branches on each); that the host binds only the loopback address `Gate.start` allowed. Off by default, loopback only, 128-bit secret, no `Origin`, own `Host` only, locked after 16 refusals (proved in `Gate`); accepted only by the test runner's `--dangerously-enable-webdriver-endpoint` (no listener on main yet) and by the `#guard`s of `Gate.lean` | 2026-11-14 | constant-time comparison shown for the compiled code, or HACL\*'s |
| WebDriver endpoint on a network address (`WebDriver/Gate.lean` network mode, `Launch.network`, token `Risk.webdriverEndpointNetwork` in `Risk.lean`) | confidentiality and integrity of the traffic: HTTP is in clear text, so a device that reads the network's traffic reads the secret, the commands and the answers, and with the secret controls the page; the client address check (`Gate.admit`, `admit_peer`) does not stop a device that takes the client's address on that network. Proved in `Gate`: bind and client are private IPv4 addresses (`start_network_private`, never loopback, wildcard or IPv6), only the client's peer is let in, `Host` is the bound address and port, no `Origin`, the lock counts refused peers; the loopback mode is unchanged. No acceptance in the tree yet except the `#guard`s of `Gate.lean`: the lab wiring (`webdriverStart` with `dangerouslyEnableNetwork: true`, for the iOS test app's `-BubblePopDangerouslyEnableWebDriverOverNetwork`) is a later commit. Owner, 2026-12-03: "2 dangerously webdriver, over wifi not need cable" | 2026-12-03 | TLS or signed requests from a verified source (`skills/crypto-policy`), or a listener reached only through the operating system's encrypted device tunnel |
| WebDriver file upload (`WebDriver/Page.lean` `fileRead`, token `Risk.webdriverFileRead` in `Risk.lean`) | that the WebDriver client may read the files it names: a client with the endpoint's secret names any path that the browser process can read, and the bytes go into the page, where page script can read them and send them out. The page never names a path or reads a file; the host reads only the paths of the client's Element Send Keys command, after `Page.filePaths` checks them, each at most `Page.maxFileBytes`. Off by default: without the token, Send Keys to a file input answers `unsupported operation` (`#guard`s of `Page.lean`). Accepted only by `webdriverStart` with `dangerouslyEnableFileRead: true`, which the WPT runner sends only for `--dangerously-enable-webdriver-file-read`. Owner, 2026-12-09: "2. yes" (relayed by the coordinator) | 2026-12-09 | none planned: wdspec tests need it; a read limited to one directory that the runner names is possible |
| XML Signature verification under a 1024-bit RSA key (`Crypto.Rsa.rsaPublicOp1024`, `XML.DSig11.nativeBackendRsa1024`, token `Risk.rsa1024Verify`) | that the key resists factoring (NIST SP 800-131A Rev. 2: legacy verification only). The arithmetic is HACL\*'s. Off by default; accepted by the `xmlVerify` option `dangerouslyAndRegrettablyAcceptRsa1024: true` (wasm op and npm; the result carries `warnings`) and by the test runner `l4xmldsig` (`rsa1024Backend`). Owner, 2026-11-17, https://github.com/danbri/factoidal/issues/1227 | 2026-11-17 | none planned: the option exists for legacy documents; record `docs/designissues/2026-11-17-xmldsig-dsa-p384-p521-status.md` |
| Web Audio's autoplay rule off (`WebAudio.Api.State.autoplay`, token `Risk.audioWithoutActivation` in `Risk.lean`) | that the person wants the sound: a page may start real-time audio as it loads. Off by default. Accepted only by the engine's start request with `dangerouslyPermitAudio: true` (`labs/demos/foafnaut/WebScripts.lean`, `audioLimits`), which the window sends for `--dangerously-permit-audio` or its Settings switch (a settings-only command, `WebRoute.settings_only_from_settings`) and the WPT runner for its own `--dangerously-permit-audio`; and by the `#guard`s of `WebAudio/Api.lean`. No page op changes it, nor the page's activation (`Api.op_gate`); Lean decides which input gives activation (`WebDriver.Input.activates`). Owner, 2026-11-26, `CLAUDE.md` "Audio: AAC through AudioToolbox, HRTF data, autoplay rule" | 2026-11-27 | none planned; another way to trust a page (owner: "In future we may have other mechanisms for page trust") changes `Api.allowedToStart` |
| `hashFast` and `hmacFast` (`Crypto/WebHacl.lean`) | fall back to pure Lean when HACL\* refuses (only above HACL\*'s size bound, never for a page's arguments) | 2026-11-09 | refuse instead |
| Ethereum wallet typed-data and `personal_sign` hashing (`formal/lean4/ethereum-wallet/EthereumWallet/Eip712/TypedData.lean`: `hashTypedData`, `signRequestOfJson`, `personalSignDigest`, token `HashRisk.pureKeccakOnMessages`) | pure Lean Keccak-256 (`EVMCleanroom.Keccak`) on message data of unknown sensitivity: constant time not shown, digest values tested against vectors and two reference libraries, not proved. Accepted only by the test tool `wallet-abi-vectors` under `--dangerously-enable-pure-keccak-on-messages`; a wallet entry point needs the owner's decision. Selectors, topics, type strings, `CREATE`/`CREATE2` preimages and addresses are public by the protocol's definition and take no token | 2026-11-27 | a verified Keccak-256 (HACL\* has SHA-3/Keccak), with the pure Lean one as the specification |

| The bookmarks pod's access token on Android (`labs/demos/foafnaut/WebPod.lean` `tokenStore`, token `Risk.podTokenInPlainFile` in `Risk.lean`) | that no other code that runs as the app, or a backup of the app's data, reads the token: it is in a file of the app's private storage (`files/Foafnaut/pod-token`), not wrapped by the Android Keystore. The app sandbox keeps it from other apps. Accepted only for the Android platform fact; the Settings token form says where the token is kept before the person saves one. Coordinator's choice under the owner goal of 2026-12-07 (`CLAUDE.md`, "Goal: mobile Foafnaut browsers"), not an owner decision | 2026-12-07 | the Android Keystore: https://github.com/danbri/factoidal-core/issues/1504 |
| Classical public-key algorithms that page WebCrypto exposes (`Crypto/WebCryptoKeys.lean`: ECDSA and ECDH on P-256, Ed25519, X25519, RSASSA-PKCS1-v1_5, RSA-PSS and RSA-OAEP with imported keys; primitives are HACL\*'s) | that these algorithms stay secure. December 2026 reports: Anthropic and OpenAI found weaknesses "in the underlying mathematics" of some deployed cryptography, algorithm not named (https://www.anthropic.com/news/joint-statement-cryptography); Chrome and Edge plan warnings for ECDSA P-256 CA chains by March 2027, Mozilla names P-256, Curve25519 and RSA-2048 among its uses, a report that P-256 is broken is not confirmed (https://www.securityweek.com/openai-anthropic-confirm-cryptographic-flaws-as-browsers-move-away-from-p-256/); the industry statement asks to move to NIST's PQC standards (https://www.anthropic.com/news/joint-statement-post-quantum-cryptography). Pages get them because the Web Cryptography API requires them. Rule: no classical public-key algorithm becomes a new default in our own protocols. Tracking https://github.com/danbri/factoidal-core/issues/1551 | 2026-12-09 | ML-KEM and ML-DSA from a verified source (owner decision in issue 1551); defaults of our own protocols move to them |
| The page global `foafnaut` of the browser's own pages (`foafnaut.glyphWarp`, `WasmVM/Hosts/WebApi.lean` op 230, `Page.Limits.privileged`) | that no outside markup or script reaches the realm of a privileged page: authority belongs to the page's script realm, so a script that a `foafnaut://` page adds to itself, or a same-origin frame of it, has the interface. Proved: only a top-level session with a `foafnaut://` address is privileged (`WebScripts.startLimits_privileged`), no frame is (`frameLimits_unprivileged`), an unprivileged session stores nothing (`WebApi.privilegedOp_keeps`). The interface today only bends the picture of the page's own text. Owner, 2026-12-09 ("yes" to `foafnaut://warp` with the API only for `foafnaut://` pages); https://github.com/danbri/factoidal-core/issues/1562 | 2026-12-09 | an interface added to this global names its own token; outside markup in `foafnaut://` pages stays escaped (check per page) |

Not risks: page WebCrypto AES-GCM on native x86-64 (HACL\* Vale, `AesGcmNative`, since 2026-12-09); AES elsewhere (off, refused with `NotSupportedError` on arm64 and Wasm; the host's WebCrypto in npm),
P-384, P-521 and RSA key generation (off).

## 6. In reports

Name the risk and where it is accepted. Do not call code with an open risk "verified" or "safe". Say what
is shown (proved, tested, HACL\*'s) and what is not, as `local-lean-rules` §3 requires.
