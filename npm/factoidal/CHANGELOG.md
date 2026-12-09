# Changelog

## Unreleased

- RDFC-1.0 has a low default limit: `canonicalize`, `canonicalHash`, `canonicalizeNQuads`, `Dataset.canonicalize`, `toString('rdfc')` and the native `l4factoidal canonicalize` stop after 1,000 calls of Hash N-Degree Quads (RDFC-1.0 section 4.4, poison graphs) and throw an error that names the limit. The option `maxHndqCalls` (`l4factoidal canonicalize --max-hndq-calls N`) raises it for a large graph with many blank nodes that hash the same. Before, the limit was 1,000,000 and the W3C poison clique ran 25 s and was answered (https://github.com/danbri/factoidal-core/issues/1565).
- `authz-serve --workload-issuer FILE`, also with `lws-serve --authz` (option `workloadIssuers` of `@factoidal/core/authz`): agents of another platform get access tokens as themselves with a Workload Authorization Grant (IETF draft, revision 02). Off by default. The storage controller's grants decide what an agent may do. Tutorial: https://danbri.github.io/factoidal/web/hub/agent-grants-tutorial/. Open work: https://github.com/danbri/factoidal-core/issues/1535.

## 0.42.0 (2026-12-08)

This release contains all work on `main` from 0.41.0 (2026-12-01) to 2026-12-08. The release candidate of 2026-12-04 (commit `73ff37dea`, the ident demo) was not tagged and not published; its changes are in this release.

Package (`@factoidal/core`):

- The package API is the same as in 0.41.0. The Lean engine is built from the release commit.

Foafnaut, engine and desktop:

- The ident demo is a built-in page and is on the new tab page: a 30 second animation in CSS and SVG with a Web Audio score.
- The engine computes CSS animations of `transform` and `opacity` in the render call, with no script turn and no layout for each frame. Compositor layers on the GPU are the default frame path of BubblePopView (https://github.com/danbri/factoidal-core/issues/1383).
- The Web Audio engine does no work for a node that does not play, and it sends each audio buffer to the host one time (https://github.com/danbri/factoidal-core/issues/1384, https://github.com/danbri/factoidal-core/issues/1387).
- Foafnaut starts on the new tab page. The page shows RSS and Atom feeds; Lean parses the feeds. Feeds and pod sync send nothing when Tor mode is on (https://github.com/danbri/factoidal-core/issues/1524).
- The browser's own pages have one address each, in the form `foafnaut://NAME`. `foafnaut://offline` shows the game Particle Rex when a server cannot be reached (https://github.com/danbri/factoidal-core/issues/1473).
- The desktop browser keeps bookmarks and history in a remote LWS pod when one is set in Settings (https://github.com/danbri/factoidal-core/issues/1500).
- HTTP/2 client, stage 1: HPACK (RFC 7541) and frames (RFC 9113) in Lean; TLS ALPN offers `h2` and `http/1.1`, and Lean chooses the codec. Settings names the HTTP version of each HTTPS transport (https://github.com/danbri/factoidal-core/issues/1330).
- HTTP/1.1 client: Lean decides the framing of a response, and reads to the close when the response has no length. A request has one `Host` field, equal to the host of the URL (https://github.com/danbri/factoidal-core/issues/1480).
- Page text controls accept paste and Select All (https://github.com/danbri/factoidal-core/issues/1518). `dir=auto` follows the value; Backspace removes the logical previous character. URLs and page strings in the browser chrome use isolated bidirectional order (https://github.com/danbri/factoidal-core/issues/1481).
- The GPU of the native renderer draws page canvases (https://github.com/danbri/factoidal-core/issues/1502).
- CSS: `line-height: normal` comes from the metrics of the font (https://github.com/danbri/factoidal-core/issues/1485); the flow-relative border shorthands (`border-inline-start`, `border-block` and others) expand to their longhands.
- Native hosts give the engine the installed system fonts, under the `font.system` policy setting (https://github.com/danbri/factoidal-core/issues/1482).
- The first item of Settings is "Boring mode: on". Settings shows one-of-N choices as radio rows and has a TLS trust anchor setting.
- BubblePopJS: `%` of two integral numbers below 2^53 uses no big integers; typed array reads and copies are faster; unhandled promise rejections are reported; compiled function code is shared between threads correctly again (https://github.com/danbri/factoidal-core/issues/471).
- New gates: a frame budget for each page (`tools/frame-budget.py`) and a picture compare of the layers path against the plain path on a page set. A layout comparison tool (`layout-diff`) measures boxes against Chromium and Mobile Safari.

Foafnaut on phones (built on the owner's Mac; not built or published by CI in this release):

- iOS: the browser host has tabs, an address field with text input and paste, network pages with fetch and XMLHttpRequest, a long-press link menu and a tab list that Lean draws, fling and pinch zoom that Lean decides, a bookmark star, and persistent cookies. Engine calls run on a thread with a 64 MiB stack (https://github.com/danbri/factoidal-core/issues/1473).
- Android: the first Foafnaut app for Android, with the shared view host, a render thread, a Vulkan pipeline cache, soft keyboard input and the offline page (https://github.com/danbri/factoidal-core/issues/1495).

Crypto:

- HACL\* is compiled with gcc where it exists; a clang x86-64 build refuses RSA private-key operations (https://github.com/danbri/factoidal-core/issues/1200).

Tests on 2026-12-08 (Lean engine):

- Web Platform Tests, full measured run on linux-x86_64 at core `7f0a13dce920`: 92.7615% (85.3964% without `encoding/`), valid; run 20261208T1503Z and repeat 20261208T1945Z. macOS arm64: 92.7628%.
- Test262 on BubblePopJS: 47,549 pass (out of 53,795), 88.39%.
- RDF, SPARQL, XML and the other suites: release tests run https://github.com/danbri/factoidal-builds/actions/runs/47969236279 (12 jobs, 12 pass).

[Foafnaut release note of the ident demo](../../docs/20261204-foafnaut-0420-release.md)

Claims: 34 in foundation/claims.toml (0 reviewed by the owner); `python3 -I tools/claims-gate.py` exit 0.
Defects found by proof since the last release: 0 (label found-by-proof in danbri/factoidal-core and danbri/factoidal, issues created from 2026-12-01).

## 0.41.0 (2026-12-01)

- Foafnaut opens the bundled start page on ordinary launch and restores the SPARQL planner and Wasm demos.
- The desktop launcher uses BubbleWrap. Lean routes navigation and supplies the default encoding control in Settings.
- The native browser carries trusted keyboard phases to Lean and uses the presented frame for pointer hit testing.

## 0.40.0 (2026-12-01)

- Foafnaut selects BubbleWrap by default on Apple Silicon. The local native development package has its own `--bleeding-edge` command.
- Lean resolves Console toolbar clicks and decides whether a page click can navigate after its event handlers have run.
- Lean decodes stylesheet and classic-script response bytes and resolves CSS imports and relative URLs against the final stylesheet response.
- Download outcomes report the saved name or failure in the originating tab's Console.
- Native browsing adds closed-tab restore, keyboard scrolling, text zoom, trackpad history, selection and context menus, View Source, Open File and Save Page. Script-free pages can present before deferred images arrive.
- The Lean library adds JSON-LD and legacy HTML metadata extraction with a pinned Schema.org 30.1 context.

## 0.39.0 (2026-11-30)

- Foafnaut adds BubbleWrap, an optional native desktop host for Apple Silicon and Linux x86-64. Lean handles navigation, page decisions and rendering. The Rust host presents Lean’s frames and handles windows, input and I/O.
- The `9254b5ea9` development build passed 23 installed Apple Silicon probes, including live tab titles. The same source passed Linux X11 checks for live titles, address and history controls, Find, Settings, Console and downloads. [Apple Silicon receipt](https://github.com/danbri/factoidal-builds/actions/runs/46522152314/artifacts/15427253523) · [Linux titles](https://github.com/danbri/factoidal-builds/actions/runs/46515748776) · [Linux history](https://github.com/danbri/factoidal-builds/actions/runs/46515748946) · [Linux controls](https://github.com/danbri/factoidal-builds/actions/runs/46515748948)

Source cut on 30 November 2026. Publication and evidence for the final 0.39.0 packages remain pending. [Foafnaut release note](../../docs/20261130-foafnaut-0390-release.md)

Claims: 13 in foundation/claims.toml (0 reviewed by the owner). `python3 -I tools/claims-gate.py` exit 0.
Defects found by proof since the last release: 0 (label found-by-proof in danbri/factoidal-core and danbri/factoidal).

## 0.38.1 (2026-11-27)

- XMPP server startup checks the TLS certificate and key before listening, on Node and Deno.
- Updated the bundled Lean engine and added differential regression cases for RDF parsing and SPARQL.

Claims: 13 in foundation/claims.toml (0 reviewed by the owner). `python3 -I tools/claims-gate.py` exit 0.
Defects found by proof since the last release: 0 (label found-by-proof in danbri/factoidal-core and danbri/factoidal).

## 0.38.0 (2026-11-26)

- First publication of the 0.37.3 changes below: 0.37.3 was prepared on 2026-11-24 and never published (npm had 0.37.2).
- The Lean engine of core main of 2026-11-26. The package API is the same as 0.37.3.

## 0.37.3 (2026-11-24, not published)

- `parseSparqlStructure(query, options)` returns the query form, projected variables and a property-path-preserving S-expression without evaluating the query. Set `wdqs: true` to enable Wikidata's implicit prefixes. The parser defaults to SPARQL 1.1 and accepts `version: '1.2'` for SPARQL 1.2. Available in Node and browser Wasm.
- `wikidataRewrite(query, { language })` exposes the experimental Lean Wikidata rewriter in Node and browser Wasm. The pinned oracle audit records supported rewrite cases and migration limits.
- `xmlEncrypt` writes the PBKDF2 key derivation method of XML Encryption 1.1 §5.4.2 and `xenc11:DerivedKey` (§5.4.3). New option `keyDerivation`: `'ConcatKDF'` (the default, as before) or `{algorithm: 'pbkdf2', prf, iterations, saltLength}` (PRF HMAC-SHA-1, -256, -384 or -512; 1 to 1,000,000 iterations; a random salt of 8 to 64 octets, 16 by default), for an `EC` or `OKP` recipient (key agreement) or a derived key. New option `derivedKey: true` with an `oct` recipient: the content key is wrapped under a key derived from that master key, and the recipient's `kid` is written as `xenc11:MasterKeyName`. `lake exe l4xmlenc-probe`: 43 pass, 0 fail, 6 host-only, 1 expected failure (out of 50); the 6 new cases check that the key encryption key the writer derives (HACL* ECDH and PBKDF2) is the one the reader derives from the written document. [XML Encryption track B, item 5](https://github.com/danbri/factoidal/issues/1165)
- `xmlDecrypt` reads `xenc11:DerivedKey` (XML Encryption 1.1 §5.4.3) in `ds:KeyInfo` of `EncryptedData` (the content key) and of `EncryptedKey` (the key encryption key of AES Key Wrap): Concat KDF or PBKDF2 over the caller's symmetric master key, named by `xenc11:MasterKeyName`. An `oct` key may now have 1 to 1024 octets, so a master key or a PBKDF2 password can be given; a key encryption key or content key must still have the size of its algorithm. With the new member `octets: true`, `xmlDecrypt` returns the plaintext octets (`{ok: true, octets: base64}`) of a document element `EncryptedData` with any or no `Type` (§4.4 step 3); without it an absent `Type` is still refused. W3C cases: SYM.1 passes; DRV.1 and DRV.2 (Microsoft) are excluded as defective test data, because their ciphertexts have no §5.2 padding block; the key Lean derives for them equals the key Node's crypto derives (https://github.com/danbri/factoidal/issues/1303). [XML Encryption track B, item 5](https://github.com/danbri/factoidal/issues/1165)
- `xmlDecrypt` reads the PBKDF2 key derivation method of XML Encryption 1.1 §5.4.2 in `xenc:AgreementMethod` (ECDH-ES on P-256 or X25519, and `xmldsig-more#x25519`), beside Concat KDF: a specified salt, an iteration count of at most 1,000,000, a key length that must equal the length of the key it makes, and the PRF HMAC-SHA-1, -256, -384 or -512 (HACL* HMAC on native and Wasm). `OtherSource` salts, other PRFs and parameters out of schema order are refused with a reason. The W3C case AGRMNT.9 does not decrypt yet and is an expected failure (https://github.com/danbri/factoidal/issues/1303). [XML Encryption track B, item 5](https://github.com/danbri/factoidal/issues/1165)
- `xmlDecrypt` supports SHA-1, SHA-224, SHA-256, SHA-384 and SHA-512 as RSA-OAEP label hashes. `rsa-oaep-mgf1p` uses MGF1-SHA-1. `xmlenc11#rsa-oaep` can select any of the five MGF1 hashes independently. XML RSA-OAEP uses checked HACL* digests on native and Wasm. A digest refusal gives the existing decryption error. [XML Encryption track B, item 5](https://github.com/danbri/factoidal/issues/1165)
- `xmlVerify` accepts RSA keys of 1024 bits only with the option `dangerouslyAndRegrettablyAcceptRsa1024: true`; the result then has a `warnings` array. Without it such a key is refused, with a reason that names the option (owner decision of 2026-11-17 on https://github.com/danbri/factoidal/issues/1227). XML Signature 1.1 §6.4.2 permits 1024-bit keys; NIST SP 800-131A Rev. 2 allows them only to verify legacy signatures. The arithmetic is HACL*'s (`l4_hacl_rsa_public_op_1024`); the Lean entry `Crypto.Rsa.rsaPublicOp1024` takes the risk token `Risk.rsa1024Verify`. Signing keys keep the 2048-bit floor. `lake exe l4xmldsig`: the 11 vectors with 1024-bit keys (10 of the 2012 set, 1 of 2001) are refused by default and validate with the opt-in: 12 pass, 0 fail (out of 12, with one changed signature value).

## 0.37.2 (2026-11-17)

- `foafnaut --update`, `--latest` and `--which` read the release list again. 0.37.1 asked for every page the list named, but GitHub serves only the first 1000 results of a list and refuses later pages with HTTP 422; when the list passed 10 pages that refusal failed the whole lookup, and the launcher fell back to the macOS lane's pointer (it kept the newer installed build, so nothing was replaced wrongly). The launcher now asks for at most 10 pages, and a later page that fails is left out with a note under `--verbose`. Textnaut's copy of the lookup has the same fix.

## 0.37.1 (2026-11-17)

- `foafnaut --update` (and `--latest`) now installs the newest macOS build of main. Before, the launcher read only the first 60 releases of `danbri/factoidal-builds` and took the most recently published one: GitHub lists releases in no useful order, so the newest build could be missed (on 2026-11-16 it installed an older build in place of `build-0137191edfef`), and a branch build could be taken. The launcher now reads every page of the release list (pages read together, at most 20), asks `danbri/factoidal-core` which of the most recently published candidates are on main, and takes the one nearest main's head. Branch builds and drafts are skipped. If GitHub's API limit is reached, the macOS lane's pointer (`latest/darwin-status.json`) is used, and the launcher says so; `GITHUB_TOKEN` is used when set. The archive is still checked against the sha256 in the release's `build-info.json`, and nothing changes when it does not match.
- `foafnaut` modes are simpler. `foafnaut` opens the installed build and makes no network call. `foafnaut --update` installs the newest build of main and prints the build it replaced and the new one (commit, commit date, build time); it keeps an installed build that is newer than every release. `foafnaut --latest` updates, then opens the page; if the update fails it says why and opens the installed build. `foafnaut --bleeding-edge` opens your local build and prints its path, commit and age. `foafnaut --which` shows which build runs, the newest build of main and how many commits the installed one is behind, and the local build; `--list` shows installed builds with their dates. `--install-latest` still works, as `--update`, with a one-line note. Errors say what failed: no network, the API limit, no macOS build yet, a digest mismatch. `--help` is shorter.
- Before, plain `foafnaut` started whichever of the installed release and the local build had the newer files; now it starts the installed build and says when the local build is newer.
- Textnaut's `--install-native latest` uses the same lookup (the next Textnaut release carries it).
- The RDF engine is built from current main; the package suite passes on it in the release build.

## 0.37.0 (2026-11-14)

- Foafnaut: Web Platform Tests on the Linux engine, full measured runs: 85.06% on the morning of 2026-11-14, 91.76% (2,082,990 of 2,270,129 subtests) at commit 53326e401; 66 crashed tests and 4,876 harness timeouts in that run. Test262 on BubblePopJS: 42,515 of 53,833 (79.0%).
- Foafnaut: CSS Grid placement, track sizing, alignment and absolutely positioned grid items as pure modules with bound theorems; a page's own web fonts are its fonts when the host holds none, which most grid tests need (css-grid 9,115 to 11,121 subtests).
- Foafnaut: CSS animations and transitions on the effect stack: replaced animations, `commitStyles()`, animated values in the layout of pages with `::before`/`::after`, one cascade for a layout and an element's matches made once a measure.
- Foafnaut: the cascade works out structural pseudo-classes and `:has()` once per document: the first layout of a page with 2,000 rules and 3,000 elements went from 845 ms to about 340 ms on the macOS engine.
- Foafnaut: real pages start sooner: scripts, images and the icon are read while the style sheets are, and the engine's first call is made while the page is fetched (Hacker News load 3.4 s to 1.9 s, measured on an M1).
- BubblePopJS: the RegExp `Symbol.match`, `replace`, `search`, `split` and `matchAll` protocol, ArraySpeciesCreate and TypedArraySpeciesCreate, typed array `[[DefineOwnProperty]]`, regular expression literals checked at parse time.
- Foafnaut: reflected IDL attributes such as `el.title` read and write through one host call (5.4 to 3.9 µs a read).
- Foafnaut: client storage has a budget: 32 MiB per storage key over IndexedDB, the file system and the Cache API, with theorems for the bound; storage buckets, Cookie Store `maxAge` and change events.
- Foafnaut: networking fixes for workers and service workers (a worker script fetch asked while frames are answered is now answered), the WebSocket close code, ORB for classic scripts, and network theorems for credentials across redirects.
- Foafnaut: `getComputedStyle(el).paddingLeft` and `.borderRightWidth` answer their values again: two internal operation numbers had collided with the computed-style range; theorems now keep the ranges apart.
- Build: the engine build refuses a Lean module that imports parts of `Std` the WebAssembly engine does not link.

## 0.36.0 (2026-11-12)

- Foafnaut: dedicated Web Workers on BubblePopJS. `new Worker`, `postMessage` both ways through a structured clone, transfer of ArrayBuffers, `importScripts`; WPT `.any.worker.html` and `.worker.html` variants run (11,749/11,866 subtests on 78 pages). A worker start takes about 1.2 ms and a `postMessage` round trip about 0.2 ms. Each worker seeds `Math.random` from its own entropy.
- Foafnaut: `XMLHttpRequest` and `fetch()` for page scripts, on both script engines, in the desktop window and on the Hub. The origin policy, CORS with a preflight on each hop, redirects, forbidden fields and methods, and mixed content are decided by the built-in engine; no cookies or credentials are sent. `data:` URLs and `Blob`, `File` and `FormData` bodies; synchronous XHR. WPT xhr/: 1156/1449 subtests on BubblePopJS (was 816/1407), 1022/1433 on QuickJS-NG (was 681/1399). Security: a name is resolved before anything is sent and refused if any address is special-purpose, else one address is pinned for the transfer (no DNS rebinding); a method-override field naming a forbidden method is dropped; `Authorization` is dropped on a cross-origin redirect; a cross-origin redirect to a URL with credentials is refused; on the Hub, a final URL outside the policy is not read.
- Foafnaut: Shadow DOM and sandboxed iframes. Shadow trees and slots, declarative shadow roots, events through shadow trees (retargeting, `composedPath`), `slotchange`, `:host` and `::slotted`; a page with no shadow host pays nothing for them. `iframe` `sandbox` flags and opaque origins, and `postMessage` between frames. Theorems include `sandboxed_no_access`, `frameFlags_narrows` (flags only narrow), `nested_sandboxed_opaque` and `exchange_data` (only posted message records cross). WPT shadow-dom: 440/690 subtests on BubblePopJS, 547/695 on QuickJS-NG (both were 18/694).
- Foafnaut: the built-in engine keeps its state as one value passed through each call, not in hidden cells. Starting fib(24) on QuickJS-NG in the Wasm engine went from about 1330 ms to 800 ms; frame times are unchanged.
- Foafnaut: five bitwise SIMD instructions of the built-in Wasm engine take 4 to 6% less time, with a proof that the fast path gives the same results.
- Foafnaut: `foafnaut:about` is written by the built-in engine, from facts compiled into it (version, commit, build time, hygiene counts) and the list of specifications it implements. Facts the desktop program reports are in a section of their own, and a line says when the engine and app builds differ. `foafnaut --version` prints the engine's line first. Menu item About Foafnaut (macOS).
- Foafnaut (macOS): find in page. Cmd-F, Cmd-G and Shift-Cmd-G; matches and marks are made by the built-in engine. The Hub says find is in the desktop app only.
- Foafnaut (macOS): Open File (Cmd-O), Save Page As and Close Window (Shift-Cmd-W) in the File menu.
- Foafnaut: a 600 ms splash drawn by the built-in engine at start; `--no-splash` skips it.
- `foafnaut --dev-help`: developer options, in-browser tools, the developer proxy (`HTTP_PROXY`, `HTTPS_PROXY`, `DENO_CERT`; `tools/devproxy`), and what is not there yet (CDP, WebDriver BiDi, MCP).
- LWS: no lockout of the root ACL. With authorization on, `lws-serve` refuses with 409 any request that would leave `/.acl` with no agent that has `acl:Control` on the storage root (a PUT or PATCH that drops the last Control agent, a DELETE of `/.acl`, a move, an access grant); the refused request changes nothing. A write that keeps a Control agent, or swaps the owner for another, is accepted as before; `--insecure-no-auth` is not changed. The decision is in Lean (`L4Factoidal/LWS/NoLockout.lean`, `NoLockoutTheorems.lean`; theorems `step_keeps_root_control`, `lockout_iff`, `hasRootControl_iff`, `guard_refused_unchanged`). New command `factoidal lws-acl-reset DIR FILE --operator`: the offline operator recovery of the root ACL of a stopped storage, under the storage directory lock, through the storage library (new op `lwsAclReset`, theorems `reset_has_control`, `reset_other_paths`, `reset_refuses`). Test: `test/lws-no-lockout.test.mjs`.

- LWS: `lws-serve DIR --authz AS --root-acl FILE` (and `--owner`) on an EXISTING storage with no root ACL, for example one made with `--insecure-no-auth`, installs FILE as `/.acl` at start, before any request is answered. Before, the root ACL was written only into a new storage, and such a storage refused every agent (403), its owner too, so the only way out was to serve it with no authorization for a moment. An existing `/.acl` is never replaced; a line on standard error says which happened. No other resource changes, and with `--insecure-no-auth` nothing is installed. The decision is in Lean (`L4Factoidal/LWS/RootAclInstall.lean`; theorems `install_only_when_absent`, `install_keeps_existing`, `install_has_root_acl`, `install_other_paths`, `allowed_without_acl`). `openLwsStorage` and `openInPageLwsStorage` do the same with a snapshot. Test: `test/lws-root-acl-install.test.mjs`.

## 0.35.1 (2026-11-11)

- Foafnaut (macOS): a heavy page no longer freezes the app. The host keeps one frame of GPU work in flight for heavy frames (three for light ones); after three frames over 250 ms it slows the page's animation and shows "SLOWED: HEAVY PAGE". Quitting or closing the window stops GPU work, so the app quits within seconds (before, up to 209 s on the Spinal Tap page at 2x). `--gpu-frames-in-flight N` sets the limit.
- Foafnaut: Arabic letters join again on a page that loaded Noto Sans Math first; a font whose GSUB covers the script is preferred. Chinese, Japanese and Korean text breaks between characters, so long runs wrap instead of pushing right-to-left lines out of their cells.
- BubblePopJS: conversions between byte arrays and the engine's values are faster (Pako about 14% faster on the native engine), with proofs that the fast forms give the same results.
- XMPP: xmpp-serve logs each connection by its address tag, never the address (--quiet stops it).

## 0.35.0 (2026-11-10)

- Foafnaut: partial frames. A frame compiles again only the primitives that changed, keeps a damage rectangle, and redraws only that part of a layer. On the Spinal Tap page, one animated frame went from 351 ms to 3.9 ms of GPU and JS time at 1x (1225 ms to 4.0 ms at 2x); engine time per frame 28.5 ms to 10.9 ms. `retained:false` still gives the full path, and tests check that both give the same bytes.
- Foafnaut: BubblePopJS, the built-in JavaScript engine, runs page scripts by default everywhere, also on the Hub. QuickJS-NG stays in the builds for comparison. Fixes: `r.exec(s)` in a loop no longer pays for the length of `s` on each call; a block with `let` or `const` may hold an `await`.
- Foafnaut: a shader gallery page (WebGPU, WGSL), the same results on both JavaScript engines.
- Foafnaut: the Hub starts faster, and layout is faster on large pages.
- Foafnaut: on a Retina Mac the page is drawn at full resolution.
- Foafnaut: iframes; form submission in the page's encoding; colour emoji (COLR/CPAL) in text, SVG text and canvas text; more fonts and SMIL animation.
- Foafnaut: a click is no longer lost when the engine is busy; pointer input runs before queued engine work, and script hit tests use the frame on screen.
- Foafnaut (macOS): the app links Lean's runtime without GNU MP. The releases that still contain GNU MP carry its notice.
- `foafnaut` command: with no channel, it starts the newer of the installed release and the local bleeding-edge build, and says which. `--bleeding-edge` says the commit and age of the local build and warns when it is more than 6 hours old.
- LWS client: `verifyNotification` accepts a notification whose `Signature-Input` covers the derived component `@query` (RFC 9421 section 2.2.7; https://github.com/danbri/factoidal-core/issues/379). The value comes from the inbox URL: `?` and the query, or `?` alone when the URL has no query. Before, the client read `@query` as a header field and refused the notification with "a covered component is missing", so `createNotificationReceiver` answered 401 to every notification from a storage that signs `@query` (sparq-lws-core; seen with 0.26.0 and 0.34.0). The client derives `@method`, `@scheme`, `@authority`, `@path` and `@query` only. Another name that starts with `@` (`@target-uri`, `@request-target`, `@query-param`) is refused and is not read as a header field. The decision is in Lean (`inboxBase` and `urlQuery`, `L4Factoidal/LWS/Client/Machine.lean`), through the wasm op `lwsClientStep`.
- `foafnaut` command: `--version` prints the commit and the build time of the app that would run. The app gives the answer, from the record that its build wrote. An app that is too old to answer gives the line "this build is too old to answer --version".
- `foafnaut` command: a page given as `file:name.html`, with no `//`, is a path relative to the current directory. A `file://` URL is read as a URL, so percent-encoded characters in its path are decoded.
- XMPP: every IQ result the server sends has a `from` (RFC 6120 section 8.1.2.1): the address asked, or the account's bare JID when the request had no `to`. Theorems `handleIq_send_has_from` and `handleIq_domain_from`.

## 0.34.0 (2026-11-08)

- `foafnaut` command: `--url` and `--html` open a page or a file (`file:` URLs too), and other options are passed to the app.
- XMPP: `xmpp-serve --proxy-protocol` (`proxyProtocol` in `createXmppServer`): every connection, on every listener, must start with a PROXY protocol v2 header, read before TLS, and the failed-login limit counts the client address it names. So the limit per client address can stay on behind Fly's proxy, where `--no-address-limit` was needed. The header is decided in Lean (`L4Factoidal/Net/ProxyProtocol.lean`, new wasm op `proxyHeaderParse`, theorems `parse_signature`, `parse_more_bounded`, `parse_proxy_le`); a connection without a valid header in 10 seconds (`proxyHeaderTimeoutMs`) is closed. Without the flag no header is read.
- XMPP: the server keeps no client address. The limit counts an HMAC-SHA-256 tag of the address (IPv6 by its /64) under a random key that is in memory only and new at each start (`LoginLimit.addressTag`; `xmppOpen` takes `addressKey`; `xmppSessionOpen` and `xmppWsOpen` answer `addressTag`, its first 12 digits). The "connection from" log line shows the tag, not the address and port.
- XMPP: the server pings a bound session that has been silent, and closes it if it stays silent, so a dead connection frees its resource. A ping is XEP-0199 on TCP and a ping frame on a WebSocket; any byte from the client counts as an answer. `xmpp-serve --ping-interval SECONDS` (default 30, 0 disables) and `--ping-timeout SECONDS` (default 20); `pingIntervalMs` and `pingTimeoutMs` in `createXmppServer`. New ops `xmppSessionPing` and `xmppWsPing`.
- XMPP: a client that binds a resource a live session holds gets a server-generated one (RFC 6120 section 7.7.2.2), in the bind result. The live session stays. A client must use the JID in the bind result. A resource with no live session is free, and a room seat goes when its stream ends.
- XMPP: room moderation (XEP-0045 sections 8 to 10): kick (status 307), ban (status 301), grant and revoke voice, moderator, member, admin and owner, the admin and owner lists, and status 321. `xmpp-serve --muc-owners FILE` names the owners, as `room: a@x` or `*: a@x` for every room. With that flag, also with an empty file, the first occupant of a room gets no rights, XMPP cannot change a configured owner, and with `--state-key` bans, grants and revoked voices survive a restart. Without the flag the first occupant is the owner as before, and a room's bans go with the room.

## 0.33.0 (2026-11-06)

- XMPP: held stanzas have caps per recipient and per server and a rate per sending account. A stanza for a name with no account is not held. Rosters have a cap on items and a rate on writes.
- XMPP: SASL closes a stream after three failed attempts, adds a slower limit per client address, and uses one SCRAM exchange for every name. `--no-address-limit` is for a listener behind a proxy.
- XMPP: accounts have a salt per name and more SCRAM iterations by default. An accounts line can hold keys in place of a password (`xmpp-serve --verifier NAME`). A malformed accounts file stops the start.
- XMPP: a stanza has at most 64 levels and 8192 elements. Rooms have reserved nicks and nick checks, and a session leaves its rooms at a clean stream end.
- XMPP: XEP-0421 occupant ids in rooms. A room seat stays until the last session of a full JID goes.
- XMPP: `xmpp-serve --starttls --tls-port N` serves STARTTLS and XEP-0368 direct TLS from one server.
- XMPP: members-only rooms (XEP-0045 section 7.2.6). `xmpp-serve --muc-members FILE` lists who may join each room; anyone else gets `registration-required` and cannot see the room.
- XMPP: disco#info and disco#items results carry `from`. Without it, Profanity 0.19.0 stopped with a segmentation fault after login.
- The URL decisions of the LWS SBM11 reader and of the compositor's pod storage are now in Lean (`L4Factoidal/LWS/ContainerPath.lean`, new pure wasm op `containerPath`), not in JavaScript: the container URL, each resource URL from a raw relative path, one new file name, a URL inside a pod root, and the folder above (https://github.com/danbri/factoidal/issues/1127). Theorems `resourceIn_under`, `segmentIn_under`, `within_under`, `parentIn_under` (an accepted URL has the container's origin and the container URL, which ends with `/`, is its prefix) and `within_sibling_refused` (`https://s.example/alice-other/` is not within `https://s.example/alice/`). `lwsSbm11Reader` is now asynchronous (`await lwsSbm11Reader(url, opts)`): it loads the engine first; `opts.engine` gives one. An empty `?` or `#` in a container URL is now refused too. The LWS client's token scope (`TokenEntry.covers`) has the same path-segment boundary: a token for the root `https://s.example/alice` is no longer sent to `https://s.example/alice-other/x` (theorem `covers_sibling_refused`). The hub compositor's pod storage needs an engine with `containerPath`; with an older engine it refuses every pod operation.
- Requests to private addresses (https://github.com/danbri/factoidal/issues/1126). One Lean decision for every outbound request whose URL a remote party chooses, `L4Factoidal/Net/Egress.lean`: it refuses every address of the IANA IPv4 and IPv6 special-purpose registries (now also 100.64.0.0/10, 198.18.0.0/15, 192.0.0.0/24, the documentation ranges, 224.0.0.0/4, 240.0.0.0/4, 255.255.255.255, fec0::/10, ff00::/8, every IPv6 address outside 2000::/3, and NAT64 64:ff9b::/96 or 6to4 2002::/16 with such an IPv4 address inside) and localhost names, unless the operator opts in with `--allow-private-fetch`. The authorization server and CID retrieval use it (theorem `egress_refuses_special`). `lws-serve`: a webhook inbox at such an address answers 400 at subscription; every webhook, access-request, access-grant and controller-inbox delivery is checked again just before it is made, against the addresses the host resolves then, and the host connects to the address the engine chose (new wasm op `lwsEgress`; theorems `deliveries_pinned`, `egressOf_refuses_special`), so a name that resolves to a private address only at delivery time is refused. A refused delivery is not retried. Deliveries to one destination are limited for all subscriptions together: `--delivery-dest-limit N` (default 10 per window, theorem `admit_per_destination`). `lws-serve --allow-private-fetch` now also lets inboxes be private addresses, and its warning is printed also with `--quiet`. Hosts and tests that deliver to 127.0.0.1 must opt in.
- `webdav-serve --xmpp` accepts `--users`, `--login-limit`, `--login-window` and `--dangerously-disable-ratelimits` (https://github.com/danbri/factoidal/issues/1125). Each request over XMPP passes the JID allow list and then the same Lean login as on TCP (`Login.admit`); HTTP Basic credentials in the XEP-0332 headers log in. `--users` over XMPP needs `--xmpp-tls` or a loopback `--xmpp-host`. `--cert` and `--key` are refused with `--xmpp` (no port opens).
- The failed-login limit counts per requester (https://github.com/danbri/factoidal/issues/1128): the client address on TCP, the sender's bare JID over XMPP (`L4Factoidal/Net/LoginLimit.lean`, `requesterKey`), never an empty key; one JID's failures do not block another JID. Over XMPP, requests that wait for `chunkedBase64` chunks are limited to 4 per sender and 16 in total, and wait at most 60 seconds (`resource-constraint`).
- `xmpp-serve` limits failed SASL logins by default: 5 in 60 seconds per account name and per client address, then `temporary-auth-failure` with no password check until the window ends. `--dangerously-disable-ratelimits` turns it off and prints a warning at start. Wasm: `xmppOpen` takes `disableRateLimits` and answers `warnings`; `xmppSessionOpen` takes `remoteAddress` and `now`; `xmppClientTick` also serves the serving mode; `xmppClientFeed` request records carry `requester`; `webdavOpen` takes `login.transport: "xmpp"` and `login.jid`; `ready.login`.

## 0.32.0 (2026-11-05)

- XMPP: stanzas are held to RFC 6120 section 11.1. A DTD, a comment or a processing instruction is refused (https://github.com/danbri/factoidal-core/pull/355). Upgrade if you run `xmpp-serve`.
- XMPP: `xmpp-serve` limits connections (`--max-connections`, default 1024), the time to log in (`--login-timeout`, default 30 seconds) and the bytes queued for a client that is not reading (https://github.com/danbri/factoidal-core/pull/358).
- `foafnaut` command to start the Lean browser on macOS (https://github.com/danbri/factoidal-core/pull/349). The document renderer itself ships through the foafnaut build sets, not through this package.

## 0.31.1 (2026-11-05)

- Engine start uses less stack. Two more test fixtures ran with one stack frame for each byte when the engine started: `swapLabelGo` (`Storage/ShardManifest.lean`) and `bytesOfHexLiteral` (`Storage/LiteralGramIndexWire.lean`). Both are now loops. In 0.31.0, WebKit needed between 640 KB and 768 KB of stack to start the engine.

## 0.31.0 (2026-11-05)

- Stack use on phones. The engine failed on iPhone Safari with "Maximum call stack size exceeded". Two faults are fixed:
  - The ordered regex matcher (`cmatchE`) nested stack frames for each character of a star. `REPLACE`, `fn:replace` and other capture-aware operations overflowed on long text: in 0.30.0, `REPLACE` with a star failed at 40,000 characters under Node's default stack. A star over one character class is now a loop, with the same order of outcomes. A star over a group still recurses.
  - Engine start decoded a test fixture (`Codec/Archive.lean`, `realTar`) with one stack frame for each byte. In WebKit, start needed about 1 MB of stack. The decoder is now a loop.
  - `test/stack-use.test.mjs` gates both faults in the package suite. All of its tests fail against 0.30.0.
- SPARQL `SERVICE`: variable correlation, and scoped query provider grants (https://github.com/danbri/factoidal-core/pull/283).
- XPath: `parse-QName` function values capture static namespaces (https://github.com/danbri/factoidal-core/pull/278).
- VC-JOSE-COSE: draft plan and checklist (https://github.com/danbri/factoidal-core/pull/232).
- Proof that checked normalization is preserved into the actual RDFS closure (https://github.com/danbri/factoidal-core/pull/288).

## 0.30.0 (2026-11-04)

- The Lean XMPP server now has an in-page host (`@factoidal/core/xmpp/inpage`): `openInPageXmppServer` exposes ordered message connections and `inPageWebSocket` adapts them for RFC 7395 clients. Protocol decisions remain in Lean, with shared routing for direct messages, MUC rooms, MIX channels and experimental GC3 groups. This provides an app-to-app transport; it does not include a chat UI or WebMCP bridge.
- The Node XMPP host adds STARTTLS and WebSocket transport, IQ routing and sealed LWS-backed state for restart persistence. LWS writes enforce the configured content limit with a 413 response; component requests carry their principal through authorization.

- `openInPageLwsStorage({ engine, baseIri, principal, rootAcl?, storageKey?, snapshot?, onSnapshot? })` (`@factoidal/core/lws/inpage`): one Lean LWS storage with no network, in a page, a worker or Node, reached through a `fetch`-shaped function that answers real `Response`s. Every request is the component principal's (issue 1238) and Web Access Control decides it; notifications are off. The storage is kept as one snapshot, sealed when a `storageKey` is given: after each change it is handed to `onSnapshot`, and the caller passes it back as `snapshot` to reopen (the engine refuses one sealed under another key). No Node API. Test: `test/lws-inpage.test.mjs`.
- `openLwsDataset(storageRootUrl, { fetch, auth })` (`@factoidal/core/lws/dataset`): an LWS storage as an RDF dataset (https://github.com/danbri/factoidal/issues/1011, version 2 of the view). The default graph is empty. The first named graph is the table of contents, named by the storage description IRI (the target of the root's `https://www.w3.org/ns/lws#storage` link; the result member `toc`): the containment as `lws:items`, each listing member's `rdf:type` (`lws:Container` or `lws:DataResource`) with its `dcterms:format`, `schema:size` and `dcterms:modified`, and `<resource> <http://www.iana.org/assignments/relation/linkset> <linkset>` for each linkset read. Then one named graph per RDF resource (named by its IRI) and one per linkset (named by the linkset IRI, one triple per link; relation types become IRIs from the LWS vocabulary, else `http://www.iana.org/assignments/relation/<name>`). `query()` answers `{result, evidence}`; the evidence is each document read with its ETag and each linkset read with its linkset IRI and ETag. A full crawl on every open (one HEAD and one GET per resource for its linkset), no search index, no caching. The definition is Lean (`LWS/DatasetView.lean`, theorems `view_names_nodup`, `view_toc_first`, `view_replace`); the source theorem `lwsSource_query_sound` rests on the named assumption `lwsReadsAtSnapshot`. Needs a wasm build with version 2 of the ops `lwsViewPlan` (with `metadata`) and `lwsDatasetView`.
- The experimental code notice now says "EXPERIMENTAL UNDER-REVIEWED CODE" (was "UNREVIEWED"), in the README, the package description, every help text, the warning on standard error when a server, client or key command starts, and the hub pages. Owner decision of 2026-10-28, confirmed 2026-11-03.

## 0.29.0 (2026-11-02)

- The Data Compositor can open and save versioned pipeline JSON files. Import validates the recipe and never runs it automatically.
- The Data Compositor can discover storage declared by an explicitly selected FOAF profile, browse and load pipelines, and create or update files with LWS preconditions. Remembered data contains pod metadata only; credentials stay in the dialog session. The server still controls write access.
- The browser LWS client no longer eagerly imports its Node-only transport loader. Browser applications can import the public client and supply a browser transport without loading Node built-ins.
- Package functions `xmlVerify` and `xmlSign` (XML Signature 1.1, all hosts) over the wasm ops of the same names. `xmlVerify(document, {key?, hmacKey?, keyFromKeyInfo?, certificates?, documents?})` gives `{valid: true, signedInfo, references: [{uri, octets}], key, certificate}` or `{valid: false, reason}`; wrong arguments throw a `FactoidalError`. `xmlSign(document, {key, signatureMethod?, canonicalizationMethod?, inclusivePrefixes?, references?, enveloping?, keyValue?})` gives `{document}`. Keys are JWKs, octets are `Uint8Array`; the ECDSA nonce comes from `crypto.getRandomValues`. Test: `test/xmldsig.test.mjs` (RSA, ECDSA and HMAC round trips; node:crypto checks each signature value over the reported `ds:SignedInfo` and each `DigestValue`).
- XML Signature 1.1 on the wasm dispatch surface (`formal/lean4/Wasm/Ops/XmlDsig.lean`): new wasm ops `xmlVerify` (`{document, key?, hmacKey?, keyFromKeyInfo?, certificates?, documents?}` -> `{valid, signedInfo, references, key, certificate}` or `{valid: false, reason}`) and `xmlSign` (`{document, key, signatureMethod?, canonicalizationMethod?, inclusivePrefixes?, references?, enveloping?, keyValue?, random?}` -> `{document}`). Keys are JWKs; RSA and P-256 by HACL\*, HMAC in Lean; a private key goes only to the custodians of `XML/DSig11Native.lean`, and every signed document passes core validation before it is returned.
- XML Signature 1.1 `ds:RetrievalMethod` (§4.5.3) in the Lean engine: the `URI` is dereferenced as a reference's (same-document, or the caller's resolver; the engine fetches nothing), its `ds:Transforms` are applied, and the result is read as its `Type` says: `rawX509Certificate` octets, or one element (`ds:X509Data`, `ds:KeyValue`, `ds:RSAKeyValue`, `dsig11:ECKeyValue`, `dsig11:DEREncodedKeyValue`) whose name is the `Type`. One level only. Theorems `dsig11_2013_retrieved_x509Data_eq_direct`, `dsig11_2013_raw_eq_x509Certificate`, `dsig11_2013_retrieved_type`. `lake exe l4xmldsig`: retrieval fixtures 17 pass, 0 fail (out of 17); certificate selection in the 2001 vectors 7 pass, 0 fail (out of 7). Closes https://github.com/danbri/factoidal/issues/1228. No npm or wasm op yet.
- XML Signature 1.1 `ds:X509Data` keys (§4.5.4) in the Lean engine: `X509Certificate`, `X509IssuerSerial`, `X509SubjectName` (RFC 4514 names), `X509SKI` and `dsig11:X509Digest` select one certificate among those of the element and those the caller gives (`Config.certificates`); with no identifier, the one end-entity certificate of the element. The key is the certificate's SubjectPublicKeyInfo, read as `dsig11:DEREncodedKeyValue` is (theorem `dsig11_2013_x509_key_eq_derEncoded`); the selected certificate matches every identifier (theorem `x509SelectCore_2013_identified`). Certificate path validation stays the caller's (`signingCertificate?`). New DER reader `L4Factoidal/XML/X509.lean`. `lake exe l4xmldsig`: X509Data fixtures made by signxml 16 pass, 0 fail (out of 16); certificate selection in the 6 X.509 vectors of `merlin-xmldsig-twenty-three` 6 pass, 0 fail (out of 6; their DSA keys stay refused, https://github.com/danbri/factoidal/issues/1224). Closes https://github.com/danbri/factoidal/issues/1226. `ds:RetrievalMethod` is not followed (https://github.com/danbri/factoidal/issues/1228); the certificate of the 2012 `X509Digest` vector is not published (https://github.com/danbri/factoidal/issues/1229). No npm or wasm op yet.
- The XSLT transform of XML Signature 1.1 (§6.6.5) in the Lean engine (`L4Factoidal/XML/DSigXslt.lean`): the stylesheet in `ds:Transform` runs on the XSLT 4.0 processor over the input octets, and the result is written with the stylesheet's `xsl:output`. Theorem `dsig11_xslt_1999_output`. `lake exe l4xmldsig` on Merlin Hughes's 2001 interop vectors `merlin-xmldsig-twenty-three` (now vendored): 38 pass, 0 fail, 14 expected failures (out of 52; every reference digest matches, the XSLT reference included; the 14 are DSA, https://github.com/danbri/factoidal/issues/1224, and one 1024-bit RSA key, https://github.com/danbri/factoidal/issues/1227). Closes the XSLT part of https://github.com/danbri/factoidal/issues/1225. No npm or wasm op yet.
- XML Signature XPath Filter 2.0 (W3C Recommendation, 2002) in the Lean engine (`L4Factoidal/XML/DSigFilter2.lean`), as a transform of XML Signature 1.1 core validation and generation: intersect, subtract and union over subtree-expanded node-sets, evaluated by the XPath 4.0 engine; `here()` for this transform and for the XPath filtering transform. Theorem `filter2_2002_single_pass`: the filter set equals the single-pass flag of §3.4. `lake exe l4xmldsig` on Merlin Hughes's `merlin-xpath-filter2-three` vectors: 4 pass, 0 fail, 2 expected failures (out of 6; DSA signatures, https://github.com/danbri/factoidal/issues/1224). The XSLT transform is still refused (https://github.com/danbri/factoidal/issues/1225). No npm or wasm op yet.
- XML Signature 1.1 ECDSA P-256 with each digest of §6.2 (SHA-1, SHA-224, SHA-256, SHA-384, SHA-512) in the Lean engine, for core validation and signature generation: the digest is computed in Lean and HACL\* checks or makes the signature over its FIPS 186-4 §6.4 representative (`Crypto.P256.p256MsgRep`, `Hacl_P256_ecdsa_verif_without_hash`, `Hacl_P256_ecdsa_sign_p256_without_hash`). P-384 and P-521 are still refused (https://github.com/danbri/factoidal/issues/1223). No npm or wasm op yet.
- XML Signature 1.1 signature generation (§3.1) in the Lean engine (`L4Factoidal/XML/DSig11Sign.lean`): references are digested and `ds:SignedInfo` is canonicalized by the same functions as core validation, in the document that is returned; enveloped and enveloping placement; `ds:KeyValue` with `ds:RSAKeyValue` or `dsig11:ECKeyValue`. Keys stay in one signer component (`Signer`: `hmacSigner`; `rsaSigner` with RSASSA-PKCS1-v1_5 and the HACL\* private operation, the value checked before it is given out; `p256Signer` with a nonce per call). Every signed document is checked by core validation before it is returned (theorem `dsig11_sign_validates`). `lake exe l4xmldsig`: signature generation 15 pass, 0 fail (out of 15); signxml 5.2 verifies the same 15 documents (`tests/xmldsig/verify_lean_signed.py`). No npm or wasm op yet.
- XML Signature 1.1 core validation in the Lean engine (`L4Factoidal/XML/DSig11.lean`): reference processing (§4.4.3) over the node-sets of `XML.C14n`, with same-document references, the enveloped-signature, XPath filtering, base64 and the six canonicalization transforms; SHA-1, SHA-224, SHA-256, SHA-384 and SHA-512 digests; HMAC with `HMACOutputLength` (§6.3.1), RSASSA-PKCS1-v1_5 and ECDSA P-256 SHA-256 signatures; keys from `ds:KeyValue`, `dsig11:DEREncodedKeyValue` and `dsig11:KeyInfoReference`. The SAML profile verifier is unchanged and is a case of it. `lake exe l4xmldsig`: W3C 1.1 interop vectors 9 pass, 0 fail, 36 expected failures (out of 45; https://github.com/danbri/factoidal/issues/1223 (ECDSA other than P-256 SHA-256), https://github.com/danbri/factoidal/issues/1227 (1024-bit RSA keys), https://github.com/danbri/factoidal/issues/1226 (X509Data)); signxml fixtures 22 pass, 0 fail (out of 22). New: SHA-224 (`Crypto.sha224`), HMAC over any hash (`Crypto.hmacWith`), EMSA-PKCS1-v1_5 for every DigestInfo of RFC 8017 (`JOSE.Pkcs1.rsaPkcs1Verify`). No npm or wasm op.
- The Direct Mapping of relational data to RDF (W3C Recommendation, 2012) in the Lean engine, `L4Factoidal/RDB2RDF/`, over a SQL subset in Lean (`L4Factoidal/SQL/`: CREATE TABLE with keys, ALTER TABLE, INSERT, and the SELECT forms of the W3C RDB2RDF test scripts), with the natural RDF literals of R2RML §10.2. R2RML (W3C Recommendation, 2012) in the Lean engine, `L4Factoidal/RDB2RDF/R2RML.lean`: an R2RML mapping graph is read into the RML model by a term table and runs through the existing RML validator and evaluator; logical tables are queries of the Lean SQL subset, cells are the natural RDF literals of §10.2, and the R2RML-only rules (`rr:sqlVersion`, one logical table per triples map, duplicate result columns, SQL identifier case, valid `rr:language`) are checked in Lean. `bash tests/rdb2rdf/run.sh`: W3C Direct Mapping cases 24 pass, 0 fail (out of 24); W3C R2RML cases 63 pass, 0 fail (out of 63). No npm or wasm op yet.
- XInclude with XPointer in the Lean engine (`XInclude.expandX`, `L4Factoidal/XPath4/XInclude.lean`): the `xpointer` attribute by the XPointer Framework, element(), xmlns() and xpointer(), on the acquired infoset; intra-document references; namespace, base URI and language fixup; the XInclude 1.1 loop rule and fatal errors; `parse="text"` decoding by `encoding` or detection. `lake exe l4xinclude` on the W3C XInclude test suite: 166 pass, 0 fail, 8 expected failures (out of 174; https://github.com/danbri/factoidal/issues/1218 (unexpanded and unparsed entities), https://github.com/danbri/factoidal/issues/1219 (EBCDIC text, HTTP resources)). The `xinclude` option of `fn:doc` does not evaluate `xpointer` yet: https://github.com/danbri/factoidal/issues/1220. No npm or wasm op.
- RELAX NG in the Lean engine (`L4Factoidal/RelaxNG/`): the XML syntax of RELAX NG (OASIS 2001, ISO/IEC 19757-2), with simplification, the §7 restrictions, validation by derivatives, and the XSD datatype library through `XSD.SimpleType`. Also the RELAX NG compact syntax (OASIS 2002), translated to the XML syntax as its Appendix A specifies. `lake exe l4relaxng`: James Clark's spectest 965 pass, 0 fail (out of 965); compacttest 87 pass, 0 fail (out of 87). No npm or wasm op yet (https://github.com/danbri/factoidal/issues/1200).
- Web Annotation Data Model and Vocabulary (W3C Recommendations, 2017) in the Lean engine, `L4Factoidal/WebAnnotation/`: the procedure of the W3C annotation-model tests (`JsonTest.lean`) over the JSON Schema validator, which gains a draft-04 dialect (`draft04Ajv4`: unknown keywords ignored, boolean `exclusiveMinimum`/`exclusiveMaximum`, `format` checked as ajv 4.0.4 "fast" mode checks `uri` and `date-time`); the vocabulary checks over the existing JSON-LD 1.1, N-Triples, Turtle and RDF/XML code (`Vocab.lean`). `bash tests/webannotation/run.sh`: model tests on the 44 Recommendation examples and 41 protocol samples 246 pass, 0 fail (out of 246 runs), 6 excluded (defective test data, https://github.com/danbri/factoidal/issues/1193); 19 negative documents 19 pass, 0 fail (out of 19); vocabulary 342 pass, 0 fail (out of 342). The Web Annotation Protocol (2017) as a Lean request handler over the LWS store (`Protocol.lean`): the `server-manual.html` assertions run against it (`ProtocolSuite.lean`), MUST 35 pass, 0 fail (out of 35), SHOULD 10 pass, 0 fail (out of 10). No npm or wasm op and no HTTP host yet, and no Turtle representation (https://github.com/danbri/factoidal/issues/1197).

## 0.28.0 (2026-10-31)

- The public LWS SBM11 reader rejects resource paths that escape its configured container before calling transport. Default Node HTTP reads refuse redirects. Browser default XHR now rejects caller-supplied headers, including authorization; authenticated browser use requires an explicit trusted, redirect-safe transport. Custom transports remain responsible for redirect and credential policy. WebDAV read-only behavior is unchanged.
- The Lean HTML parser improvements merged in PR269 now reach the package, including processing instructions, namespace/template handling and public parse-html regressions. This is parser support, not a browser layout engine or a claim of complete HTML conformance.
- Valid zero-second IETF dates no longer emit panic diagnostics. The targeted native fn-parse-ietf-date set passes 105 cases.
- Bounded slice and positional consumers of fn:generate evaluate finite prefixes without increasing the generation cap. Native fn-generate improves from 13 pass / 3 fail to 15 pass / 1 fail; the constructed-node identity failure remains visible. All 104 fn-slice cases pass. These targeted native results are not whole-catalog WASM conformance claims.

Native server executables and the SVG graphics experiment have separate release gates; this package version does not claim new executable or SVG compatibility coverage.

## 0.27.0 (2026-10-30)

- New CLI commands `factoidal xpath4`, `factoidal xquery` and `factoidal xslt4` expose the existing Lean XML operations. They accept explicit local input files, display JSON or the engine's serialized result, and preserve QT4 error codes such as `XPST0003`. See the README for arguments and examples.
- The public dataflow API now has `xpath4Eval`, `xqueryEval` and `xslt4Transform` nodes. Their output wires carry serialized XDM or XSLT results. These nodes are marked tested, with `checked: false` evidence; no evaluator correctness theorem is claimed. Existing registry IDs are preserved.
- Public `xpath4Eval` and `xqueryEval` now install the pure inline `fn:transform` adapter already used by the QT4 harness. It supports supplied source nodes and stylesheet text without fetching external resources. Assertions default to disabled for `fn:transform` and can be enabled explicitly; direct `xslt4Transform` retains its enabled default. A nested `fn:transform` inside a `post-process` callback remains unsupported (`FOXT0004`).
- QT4 fixes include assertion handling, QName environments and nested-transform resource bases (https://github.com/danbri/factoidal-core/pull/268). The native `fn-transform` set improves from 127 pass / 9 fail / 1 unsupported to 132 / 4 / 1. XPath grapheme behavior remains Unicode 15.1, with 1,189 / 0 / 0 on the pinned QT4 set. These are native measurements, not full WASM conformance claims.
- Schema-aware `fn:element-to-map` now uses schema components and typed values, including inherited declarations and conversions (https://github.com/danbri/factoidal-core/pull/270). Native QT4 results improve from 186 pass / 35 fail / 0 unsupported to 219 / 2 / 0; the two remaining fixture/specification disagreements remain visible. Schema-driven behavior requires a validating host and is not newly exposed through the pure public API.

The XProc atomic-step bridge to the Lean dataflow graph remains available in the Lean tree; this release adds no npm XProc operation. Native server executable publication is separate and remains blocked by the WebDAV regression failures tracked in https://github.com/danbri/factoidal/issues/1202.

## 0.26.0 (2026-10-29)

- QT4 processor feature switches (https://github.com/danbri/factoidal-core/pull/252): the native qt4tests runner can run as a processor without a feature, so the tests written for such processors run instead of being unsupported; qt4tests in XQuery mode, measured on that PR: `fn` 17188 → 17217 pass, `prod` 13819 → 13823 pass, no new failures.
- XPointer in the Lean engine: the XPointer Framework, element() and xmlns() schemes (W3C Recommendations 2003) in `L4Factoidal/XML/XPointer.lean`, and the xpointer() scheme (W3C Working Draft 2002) through the XPath 4.0 engine in `XML/XPointerXPath.lean`. Over the 98 pointers of the W3C XInclude test suite: 98 pass, 0 fail (out of 98) (`lake exe l4xpointer`). Not yet used by XInclude, and no npm or wasm op yet.

## 0.25.0 (2026-10-29)

- XQuery 4.0 and XPath 4.0 engines (behind `xqueryEval` and `xpath4Eval`) toward all of qt4tests (https://github.com/danbri/factoidal-core/pull/214). qt4tests b1616b79, native runner, measured on that PR: XQuery mode 45040 → 45855 pass, 1187 → 619 fail, 1397 → 1150 unsupported (out of 47624); XPath mode 32928 → 32982 pass, 106 → 78 fail. One test set has one pass fewer (`fn-system-properties`, 23 → 22): the runner now declares the `infoset-dtd` feature. The wasm limits on deep recursion and very large documents still apply (https://github.com/danbri/factoidal/issues/1110).

## 0.24.0 (2026-10-29)

- `xslt4Transform`: a function call that the XSLT host does not handle falls back to the XPath host of the base environment instead of failing (https://github.com/danbri/factoidal-core/pull/249). (Corrected after publishing: the 0.24.0 package's own changelog says the wasm does not change; it does, by this change.)

In the Lean tree (native runners; no new package functions):

- WHATWG URL Standard (`L4Factoidal/WHATWG/URL/`): web-platform-tests `url/` at ce5ca396, 4570 pass, 0 fail (out of 4570). Theorem `whatwg2026_path_eq_rfc3986`: the parser's path-segment rule gives the same path as RFC 3986 §5.2.4 `removeDotSegments` when no segment contains `/`; a theorem for the whole parser is open (https://github.com/danbri/factoidal/issues/1188). (https://github.com/danbri/factoidal-core/pull/241, https://github.com/danbri/factoidal/issues/1167 milestone 3)
- XProc 3.1 (`L4Factoidal/XProc31/`, `lake build l4xproc`): XProc test suite (Codeberg, dc530eb6) 2243 pass, 125 fail, 995 unsupported (out of 3363); bridge theorems in `XProc31/Bridge.lean` and `XProc31/Sequence.lean` (https://github.com/danbri/factoidal-core/pull/249).

## 0.23.0 (2026-10-29)

- RIF PRD (W3C Recommendation, Second Edition 2013) in the Lean engine, `L4Factoidal/RIF/Prd.lean`, over the RIF Core matcher: conditions with `Not` and the PRD membership rule, the actions Assert, Retract (of a fact, of all slot values, of an object), Modify and Execute (`act:print`), action blocks with `New()` and slot-value action variables, and the `rif:forwardChaining` strategy (refraction, priority, recency) over cycle and transitional states. The RIF/XML syntax of PRD is read by `L4Factoidal/RIF/PrdXml.lean`. W3C PRD manifest (53 cases, 46 shared with RIF Core): 49 pass, 0 fail (out of 49 decided), 1 undecided, 3 excluded (defective test data, https://github.com/danbri/factoidal/issues/1031); the 37 shared Core entailment cases give the Core verdict. No npm or wasm op yet.
- XSLT Streaming 4.0, round 3 (https://github.com/danbri/factoidal-core/pull/244).

## 0.22.0 (2026-10-29)

### XPath 4.0, XQuery 4.0 and XSLT 4.0 in the package

- XPath 4.0, XQuery 4.0 and XSLT 4.0: new functions `xpath4Eval(xmlText, expr)`, `xqueryEval(query, contextXml?)` and `xslt4Transform(stylesheetXml, sourceXml)`, in Node, Deno and the browser, over the Lean engines `L4Factoidal/XPath4`, `XQuery4` and `XSLT4`. `xpath4Eval` and `xqueryEval` give `{count, items, adaptive, xml}` (each item with its type and its Serialization 4.0 adaptive form; the whole sequence with the adaptive and the xml method); `xslt4Transform` gives `{output, method, secondary, messages}` (the principal result serialized with the stylesheet's output definition, the `xsl:result-document` results, the `xsl:message` texts). An error rejects with a `FactoidalError` (code `xml.failed`) whose new member `qtError` is `{code, namespace, message}`, for example `XPST0003`. No I/O: `fn:doc`, `fn:unparsed-text`, `fn:json-doc`, `file:` functions, `import module`, `xsl:import` and `xsl:include` of anything but the arguments fail with the specification's error code (FODC0002, FOUT1170, `file:io-error`, XQST0059, XTSE0165). An evaluation deeper than 4,000 nested steps fails with FOER0000; in the wasm module the host's call stack ends first for a document of more than about 6,000 sibling elements, a recursion more than about 400 calls deep or an expression nested more than about 200 levels, measured under Node's default stack; the limits depend on the host's stack size (the call rejects with `op.failed`, https://github.com/danbri/factoidal/issues/1110). New wasm ops `xpath4Eval`, `xqueryEval`, `xslt4Transform` (full engine only); `capabilities().xpath4`, `.xquery`, `.xslt4`. `xpathEval` (XPath 1.0) and `xsltTransform` (XSLT 1.0) do not change.

### Verifiable Credentials and JSON-LD

- JSON-LD expansion of a `null` document gives `[]` (JSON-LD 1.1 API §5.1.2 step 1 and the `expand()` method); it was the error `not JSON-LD`.
- Verifiable Credentials: the Data Integrity ECDSA cryptosuites `ecdsa-rdfc-2019` and `ecdsa-jcs-2019` (Data Integrity ECDSA Cryptosuites v1.0) with P-256 keys, in one table with `eddsa-rdfc-2022` (`L4Factoidal/VC/Cryptosuite.lean`; https://github.com/danbri/factoidal/issues/1165). New wasm ops `vcDiKey`, `vcDiSecure` and `vcDiVerify` (through `loadEngine().call`): secure and verify a credential at the document level, with did:key resolution on Ed25519, P-256 and P-384. P-384 is refused (HACL\* has no P-384: https://github.com/danbri/factoidal/issues/1166).
- Verifiable Credentials: `eddsa-jcs-2022` (Data Integrity EdDSA Cryptosuites v1.0 §3.4) in the same table, through the same ops.
- Verifiable Credentials: Bitstring Status List v1.0 (`L4Factoidal/VC/StatusList.lean`): entries, list credentials, the GZIP and base64url list, and the §3.2 validation, through new wasm ops `vcStatusEntryNew`, `vcStatusListCredential`, `vcStatusEntryCheck` and `vcStatusValidate`.
- VC DI §2.4 data-loss check: also refuses a top-level member that no context of the document defines, and reads `credentialSubject` keys under the subject's type-scoped contexts.
- Fixed: base64url decoding of long inputs no longer overflows the wasm stack (loop forms with `csimp` proofs).
- Fixed: the RFC 8785 (JCS) writer sorts object member names by UTF-16 code units (RFC 8785 §3.2.3); it used code-point order, which differs for names with characters above U+FFFF. This changes the canonical form of JSON-LD `@json` literals with such names.

### In the Lean tree (native runners; not new package functions)

- RIF BLD (W3C Recommendation, Second Edition 2013) in the Lean engine, `L4Factoidal/RIF/Bld.lean`, over the RIF Core engine: equality in rule conclusions with congruence and list injectivity, inconsistency when two data values are made equal, the semantic conditions on `#` and `##`, rules whose body does not bind every variable, named-argument uniterms, open lists and conjunctive conclusions in the presentation syntax. W3C BLD suite: 28 pass, 0 fail (out of 28 decided), 1 undecided, 3 excluded (defective test data, https://github.com/danbri/factoidal/issues/1186). No npm or wasm op yet.
- XML Schema 1.1 structures (`L4Factoidal/XSD11/`): schema components, schema documents (include, import, redefine, override), content models by derivatives with counted repetition and 1.1 `all`, assessment to a PSVI, identity constraints, type alternatives and assertions; the schema-aware parts of XPath 4.0, XQuery 4.0 and XSLT 4.0 use it (https://github.com/danbri/factoidal-core/pull/206, https://github.com/danbri/factoidal-core/pull/217). Native `l4xsd11`: 41086 pass, 479 fail, 103 unsupported (out of 41668), measured on that PR.
- XSLT 4.0 (https://github.com/danbri/factoidal-core/pull/208) and XSLT Streaming 4.0 (https://github.com/danbri/factoidal-core/pull/213): xslt40-test, all vendored sets, 9096 pass, 1557 fail, 3149 unsupported (out of 13802), measured on PR 213.
- XQuery 4.0: `%private` across modules and the `xml` prefix in constructors (https://github.com/danbri/factoidal-core/pull/210). qt4tests in XQuery mode, measured on PR 206: 42202 pass, 1788 fail, 1956 unsupported (out of 45946); XPath mode 28248 pass, 707 fail, 9704 unsupported (out of 38659).
- RDF Data Cube 2014: normalization and the integrity constraints IC-0 to IC-21 (`L4Factoidal/DataCube/`, `lake exe l4datacube`), each computed two ways (the SPARQL queries of the Recommendation and a direct Lean definition) that must agree; 31 pass, 0 fail (out of 31) project cases (the Recommendation has no test suite); theorems `normalize_extensive`, `phase1_rdfs_sound` (https://github.com/danbri/factoidal-core/pull/219).
- Design records for RDFa and Microdata, XForms, MathML and SMIL 3.0 (https://github.com/danbri/factoidal-core/pull/218).
- XPath 4.0 and F&O 4.0 toward all qt4tests (https://github.com/danbri/factoidal-core/pull/205).
- N3 (Notation3): reasoner and built-ins in Lean (https://github.com/danbri/factoidal-core/pull/234).
- YAML-LD 1.0: a YAML 1.2.2 loader with the JSON-LD 1.1 API on it (https://github.com/danbri/factoidal-core/pull/235).

### Hub

- New pages: "WebDAV, LWS and custodians" (the 0.21.0 theorems and the design behind them), "Pods, bots and access control" (rewritten for 0.21.0), "SPARQL-RL, and how it compares with RIF"; the hub pages load this release.

## 0.21.0 (2026-10-28)

### Security: WebDAV (https://github.com/danbri/factoidal/issues/1147)

- `webdav-serve` is read only: PUT, DELETE, MKCOL, COPY, MOVE, PROPPATCH, LOCK and UNLOCK answer 403 on every mount; `writable:` is ignored; OPTIONS answers `DAV: 1` with the read methods in `Allow`, so a file browser mounts the volume read only. Before, any client that reached the listener could act as a mount's LWS agent, and a `kind: local` mount opened a storage with no authorization.
- Every request acts as one named user. New `--guest NAME`: a request with no credentials acts as NAME (with no `--guest`: 401). A request with credentials logs in through `--users` (with no users file: 401). A mount file needs `users:`; another user gets 404 for that mount, and the root does not list it.
- `kind: local` mounts are refused at start (use `kind: lws` with an agent key). `auth: bearer` needs `allow-external-token: true` (a warning is printed).
- Lean theorems (`L4Factoidal/WebDAV/Theorems.lean`, `Route.lean`): `webdav_within_lws` (every storage operation that a request causes is a read, on a mount that lists the request's user, and leaves the server only as an LWS client operation on that mount, which the LWS server authorizes), `load_no_unauthorized_storage` (every accepted mount is `kind: lws`), `handle_no_write`, `hidden_mount_trace`. Not yet: each WebDAV user mapped to an LWS agent of its own (a mount's listed users act as the mount's agent).

### Security: LWS storage data

- LWS: a Lean theorem, `lws_data_only_through_authorized_step` (`L4Factoidal/LWS/AccessTheorems.lean`), proves that only the LWS request handler reads or changes an LWS storage's data, and only after `Authorization.decide`; a refused request changes nothing. The one exception is `lws-serve --insecure-no-auth` (`insecureNoAuth`). The engine's LWS handle tables are private to the LWS ops, and `lwsStep` is the only op that serves resource content. Not covered: file system access to the storage directory (encryption at rest, `FACTOIDAL_LWS_KEY`, addresses it), and JavaScript in the same process.
- `solid-serve` (and `openSolidStorage`) refuses a directory that holds an LWS storage written by `lws-serve`. Before, it served that data under Solid rules, with no authentication when no `auth` option was given, and dropped the LWS notification and access state.

### Other changes

- The engine is checked against its release stamp when it loads (https://github.com/danbri/factoidal/issues/1106, layer 1): when `l4-assets/version.json` is stamped, the SHA-256 and size of `l4factoidal.wasm` must match it, in Node, Deno and the browser, or the package does not start (error code `engine.modified`, naming the file and both digests). An unstamped copy (a source checkout) loads as before. `FACTOIDAL_ALLOW_MODIFIED_ENGINE=1` loads a changed engine with a warning. This catches a stale or partly upgraded install; it does not defend against someone who can edit the package. In the browser a stamped engine is compiled from its fetched bytes, not streamed.
- `rdfcStage` takes a Dataset or text again, as `canonicalize` does (0.20.0 took a Dataset only), and `canonicalHash` takes what `canonicalize` takes: a Dataset, or text with `{format, baseIRI}`. Text is a string of characters: decode bytes as UTF-8 first; a `Uint8Array` is refused (owner decision 2026-10-27).
- `syntaxFor('onto.owl')` is `'rdfxml'` when no media type is given, as Jena's `RDFLanguages.filenameToLang` gives (0.20.0 gave `null`). `.owl` is not registered for RDF/XML; `.xml` still gives `null`, and `formatOfDocument` (the proved `decodeStage`) keeps to the registrations (owner decision 2026-10-27).
- SBM11: `openSbm11` admits any chunk size of 1 to 16 MiB that agrees with a file's length and chunk count (0.20.0 required 65,536, the size every packer writes). The checked-chunk cache keeps 16 MiB per file whatever the chunk size. Every byte is still checked against the manifest's Merkle roots (owner decision 2026-10-27).
- Fixed: `Dataset.query(q, { output })` (json, xml, csv, tsv, table) calls registered extension functions (SPARQL 1.1 §17.6), sync and async, as `Dataset.query(q)` does (https://github.com/danbri/factoidal/issues/1090).
- Fixed: `Dataset.add` and `Dataset.delete` take a quad in a graph named by a blank node (RDF 1.1 Concepts §4) (https://github.com/danbri/factoidal/issues/1094).
- Fixed: in a SPARQL Update, `IRI()` and `URI()` resolve a relative IRI against the `BASE` of the request (SPARQL 1.1 Query §17.4.2.8) (https://github.com/danbri/factoidal/issues/1095).
- Changed: a `GRAPH ?g { … }` block of an INSERT or DELETE template whose `?g` is unbound or not an IRI (for example a literal) adds and removes nothing; before, it used the default graph (SPARQL 1.1 Update §3.1.3) (https://github.com/danbri/factoidal/issues/1096).
- SBM11 trust anchor (https://github.com/danbri/factoidal/issues/1105): `openSbm11(source, { manifestSha256 })` refuses the open when the SHA-256 of `manifest.sbm11` is not the anchor (64 hex digits), naming the manifest and both digests; the anchor also binds the manifest fields that no read checks. `store.manifestSha256` (and `manifestSha256` in the answers of the wasm ops `sbm11Open` and `sbm11Verify`) gives the digest to pin. Every open also checks the manifest's term count against the dictionary header.
- Controlled Identifiers v1.0 (https://github.com/danbri/factoidal/issues/1100 items 7 and 9): new functions `cidValidate(doc)` and `cidRetrieveVerificationMethod(url, relationship, {fetch?, resolve?, now?, allowHttp?, allowPrivateFetch?})` in Node, Deno and the browser; the authorization server's fetch guard applies; a fetched document needs status 200 and a CID media type; with `now`, an expired or revoked method is refused. New wasm ops `cidValidate`, `cidRetrieve`; `capabilities().cid`.
- New command `factoidal xmpp-http-proxy --xmpp JID --xmpp-password-file FILE --target JID/RESOURCE` (https://github.com/danbri/factoidal/issues/1107, step 2): a local HTTP listener on 127.0.0.1 (default port 8091; `--host` with any other address is refused) whose every request goes over XMPP (XEP-0332) to the one target JID, so a file browser, rclone, cadaver or curl reaches `webdav-serve --xmpp` behind NAT through `http://127.0.0.1:PORT/`. Options `--xmpp-host`, `--xmpp-port`, `--xmpp-tls`, `--xmpp-ca`, `--xmpp-resource` (default `proxy`), `--timeout SECONDS` (1 to 3,600, default 60). Requests go to `--target` only; an answer from another JID is dropped; `Authorization` passes unchanged and the proxy adds no credential; `Proxy-Authorization` and hop-by-hop headers are not forwarded; 400 for an absolute-form request target, 405 for CONNECT, 413 for a body above 16 MiB, 503 for more than 16 waiting requests, 504 on timeout, 403 when the proxy's JID is not on the server's allow list. Lean `XMPP/HttpRequester.lean`; new wasm ops `xmppClientRequest`, `xmppClientTick` and the requester mode of `xmppClientOpen` (`proxyTarget`); `xmppClientFeed` and `xmppClientClose` answer `responses`. Not yet: a `Host`/`Origin` check on the listener (https://github.com/danbri/factoidal/issues/1124), an expected failure. Test: `node tests/webdav/xmpp-proxy.mjs` (litmus 104 of 104, rclone and cadaver through the proxy).
- **Breaking:** listeners without authentication refuse browser reach from other sites (https://github.com/danbri/factoidal/issues/1124; row C7 of `docs/designissues/2026-10-28-feature-combination-safety.md`). (1) `lws-serve --insecure-no-auth` sends no CORS fields by default (before: it echoed any `Origin`, so any web page could read and write the storage); `--cors-origin ORIGIN` still names pages, and config `cors: true` with `insecureNoAuth` stops the start. (2) `lws-serve --insecure-no-auth`, `solid-serve --insecure-no-auth`, `webdav-serve` (with or without `--users`) and `factoidal serve` answer 421 Misdirected Request when `Host` names no name of the listener (DNS rebinding), and 403 to a request with a method other than GET, HEAD or OPTIONS whose `Origin` is another origin (a cross-site form POST of `update=DROP ALL`). Names: `localhost`, `127.0.0.1`, `[::1]`, the `--host` address, the interface addresses and the base IRI host. New repeatable options `--allow-host NAME` and `--allow-origin ORIGIN` on the four commands (config members `allowHosts`, `allowOrigins`; for `serve` and `webdav-serve` the host passes `localGuard`). Requests with no `Origin` (curl) and same-origin requests work as before. Lean `HTTP/LocalGuard.lean` (theorems `localGuard_foreign_host`, `localGuard_cross_origin_write`, `localGuard_admits_safe`, `localGuard_admits_no_origin`), `LWS.Cors.policyFor` (`insecure_no_echo`), `HTTP.Cors.decorate_no_credentials`, `StoreEndpoint.handle_guard_refused`. Still open, expected failures under the same issue: `solid-serve` echoes any `Origin` (reads) and sends `Access-Control-Allow-Credentials: true`. Test: `test/local-guard-1124.test.mjs`.
- One writing process per storage directory (https://github.com/danbri/factoidal/issues/1135): `lws-serve DIR`, `solid-serve DIR` and every `webdav-serve` local mount (and `openLwsStorage({dir})`, `openSolidStorage({dir})`) hold the lock file `DIR/lws.lock` (format `lws-lock-1`: process id, command, start time, host name, a random token of the process) while they run; `close()`, SIGINT, SIGTERM and the end of the process remove it. A start whose lock names a process that runs, a lock of another host, a file that is not a lock, and a second open in the same process are refused (exit 1, the message names the lock file and the holder). A lock whose process does not run is taken over with a warning. Lean `LWS/DirLock.lean` (`decide`; theorems `decide_alive_refuses`, `decide_otherHost_refuses`, `decide_sameInstance_refuses`, `decide_replace_dead`, `decide_create_absent`); new pure wasm op `lwsDirLock`. Test: `node tests/lws/dir-lock.mjs`.
- Encryption at rest stays off by default; every start of `lws-serve`, `solid-serve` and each `webdav-serve` local mount now says on standard error whether the storage is sealed (and its key id) or written in clear text, and how to make a key (owner, 2026-10-28: "For our lws encourage attention to encryption at rest also"). New command `factoidal lws-keygen [--json]` prints a new 32-byte storage key (64 hex digits) and its key id. New pure wasm ops `lwsAtRestNotice` and `lwsStorageKeyNew`; `openLwsStorage` and `openSolidStorage` answer `notices` and `lockFile`. Docs: section "Encryption at rest" of the hub servers page and of this README. Not yet: a key change, and sealing an existing clear storage (https://github.com/danbri/factoidal/issues/1136, expected failure in `tests/lws/encryption.mjs`).
- Pipelines as acyclic graphs with named ports (https://github.com/danbri/factoidal/issues/1130, stage 1b). `graph({ inputs, nodes: [{ node, from }] })`: each node reads one source per input port, a graph input (`{ input: k }`) or the output of an earlier node (`{ node: j }`); one output can feed many nodes. The engine checks the graph (new wasm op `graphCheckNodes`, Lean `graphIssues`) and `graph()` refuses a graph with an issue: an unknown graph input, a reference to the node itself or to a later node (a cycle), a wrong number of sources, or a wire that neither equals the port's wire nor converts to it (`FactoidalError` code `op.failed`, the list in `err.issues`; with an older wasm, code `op.unknown`). `run(graph, inputs[])` runs the nodes in order and answers `graph` (the last value), `values` (every node's value), one evidence record per node with `node` and `from`, and the engine's union of the named assumptions. `node('datasetMerge')`: the first stage with two ports (`left`, `right` on `Dataset`), status `proved`, contract `DatasetDen.IsMerge`; `node.ports` lists the ports of every node. New function `datasetMerge(a, b)` and wasm op `datasetMerge`: the RDF merge of two datasets (RDF 1.1 Semantics section 5.2), with the blank nodes of each input kept apart (Lean theorem `mergeDatasets_isMerge`). `capabilities()` reports `graphCheck` and `datasetMerge`. `pipe()` is unchanged; it refuses a node with more than one port. Test: `node --test test/pipeline-graph-1130.test.mjs`.
- `webdav-serve CONFIGDIR --xmpp JID --xmpp-password-file FILE --xmpp-allow JID[,JID]` (https://github.com/danbri/factoidal/issues/1107, step 1): the WebDAV server connects out to an XMPP server as JID and answers HTTP over XMPP (XEP-0332) requests from the allowed bare JIDs; it opens no port, so a server behind NAT is reachable. Options `--xmpp-host`, `--xmpp-port` (no DNS SRV lookup), `--xmpp-tls` (direct TLS, XEP-0368; STARTTLS is not implemented), `--xmpp-resource` (default `dav`). It prints `xmpp:JID/RESOURCE`. Lean: the client half of RFC 6120 (`XMPP/ClientStream.lean`: stream, SASL SCRAM-SHA-256 with the server signature checked, binding, `service-unavailable` for an IQ that is not HTTP); `HttpOverXmpp.step` split into `plan` and `finish` with no change of behaviour. New wasm ops `xmppClientOpen`, `xmppClientFeed`, `xmppClientAnswer`, `xmppClientClose`. The JID allow list is the access control on this path, so the start is refused when `--xmpp-allow` is missing or names a JID with a resource, when the transport is plain TCP to a host that is not loopback, or when a local mount is writable and `--dangerously-allow-writable-without-login` is not given (https://github.com/danbri/factoidal/issues/1125); `--xmpp-ca FILE` trusts a certificate for `--xmpp-tls`. Not yet: a login on the XMPP path (https://github.com/danbri/factoidal/issues/1125) and a login limit keyed by JID (https://github.com/danbri/factoidal/issues/1128), both expected failures. No file browser speaks XEP-0332; the local proxy is the next step. Test: `node tests/webdav/xmpp.mjs`.
- `webdav-serve --users` limits failed logins by default (https://github.com/danbri/factoidal/issues/1119). Owner, 2026-10-28: "default to protection but have a —dangerously-disable-ratelimits option". After 5 failed logins in 60 s for one user name (known or not) or from one client address (IPv6 by its /64), a request with credentials gets 429 with `Retry-After`, with no PBKDF2 derivation and no cache read, also for the right password, until the window ends. A success resets no counter; at most 10,000 counters, and a blocked one is never evicted. New options `--login-limit N` (1 to 1,000), `--login-window SECONDS` (1 to 86,400) and `--dangerously-disable-ratelimits` (no limit; a warning on standard error at start). Lean `WebDAV/Login.lean` (`Failures`, `limitsOf`, theorem `gate_no_derive_of_blocked`); `webdavOpen` takes `login.limit`, `login.window`, `login.disableRateLimits`; `ready` carries `warnings`; a `webdavStep` request carries `remoteAddress`.
- `webdav-serve`: a PUT with no Content-Type (or an empty one), and a LOCK that makes an empty resource, now store the media type of the target's name: the extension of the last segment, in ASCII lower case, by a fixed table (text, Markdown, CSV, HTML, JSON, JSON-LD, RDF syntaxes, SPARQL, images, PDF, `.desktop`, `.url`, `.webloc`, ...); a name with no known extension gets `application/octet-stream` as before, and a name that starts with `._` (macOS AppleDouble) gets `application/applefile` (RFC 1740). A Content-Type the client sends is kept. Before, every such resource was `application/octet-stream`, and GNOME Files (gvfs, which sends no Content-Type) then showed a saved text file as binary (https://github.com/danbri/factoidal/issues/1122). Lean `WebDAV/MediaType.lean` (theorem `mediaTypeForName_cases`, a `#guard` per rule), used by `WebDAV/Server.lean`.
- Deno: a `deno compile` executable of the CLI packs in process; before, `pack` and `sample-store` re-ran the executable with `run ...` (meant for the `deno` command) and stopped with `unknown command "run"` (`bin/pack-host.mjs`, `denoReexec`).
- Tools: `tools/build-exe.sh OUTDIR` builds the CLI as one executable per platform with `deno compile` (Linux, macOS and Windows on x86_64 and arm64), the engine wasm included; `tools/check-exe.sh EXE` checks one (help, version, sample-store and a query, serve over HTTP, the desktop WebDAV harness). Stage 1 of `docs/designissues/2026-10-28-single-file-app.md`.
- LWS client, three options the lws-driver adapter answered `Unsupported` (https://github.com/danbri/factoidal/issues/1116), Lean `LWS/Client/Machine.lean`: (1) new session option `requireHttps` (`createLwsClient({ requireHttps: true })`, `factoidal lws-client --require-https`; default off): the client sends no request to a URL whose scheme is not `https`, in any phase (the operation, discovery, metadata, the authorization server, the token endpoint); the operation fails with code `insecureTransport` and the URL. Theorems `step_requireHttps`, `start_requireHttps`. (2) Operation member `ifNoneMatchTags` (CLI `--if-none-match TAG[,TAG]`): `If-None-Match` with entity tags (RFC 9110 §13.1.2) on `update`, `patch`, `delete`, `updateLinkset` and `move`, alone (precondition `ifNoneMatch`, the default when only tags are given) or with `If-Match` or `If-Unmodified-Since`; a malformed tag, or `*` with another tag, is `badArguments`. (3) Operation member `policies`: `requestAccess` and `grantAccess` write a document with any number of policies (`[{actions, assignee, targets, constraint}]`, CLI `--policies JSON`); the single-policy members still give one policy. The driver adapter maps `allowInsecureHttp: false`, a non-`*` `ifNoneMatch` (also with `ifMatch`, and on `patch`) and multi-policy documents to them; it answers `Unsupported` for no option now.
- `webdav-serve` has its own login and TLS (https://github.com/danbri/factoidal/issues/1108). `--users FILE`: every request needs HTTP Basic (RFC 7617) for a user of FILE, else 401 with `WWW-Authenticate: Basic realm="factoidal webdav", charset="UTF-8"`. A users file line is `NAME:pbkdf2-sha256:ITERATIONS:SALT_B64:HASH_B64` (PBKDF2-HMAC-SHA256); a malformed line stops the start with the file name and line number. New command `factoidal webdav-user FILE NAME [--iterations N]` reads the password from standard input (no echo on a terminal), makes a 16-byte salt, and adds or replaces the line (default 600,000 iterations, at least 100,000; mode 0600, written by rename). PBKDF2 runs in WebCrypto: the engine answers `need` (`op: 'pbkdf2-hmac-sha256'`) and the host gives the answer of `answerCipherRequest` to `webdavResume`; `@factoidal/core/cipher-host` has the new op. A successful login is cached for 300 s in the engine's memory. Without TLS, `--users` is refused unless the address is loopback. `--cert FILE --key FILE` (PEM) serve HTTPS. Lean `WebDAV/Login.lean`; new wasm op `webdavUser`; `webdavOpen` takes `login: {users, tls, host}`. Expert review requested: https://github.com/danbri/factoidal/issues/1117.
- `webdav-serve`: dead properties and locks survive a restart (https://github.com/danbri/factoidal/issues/1078). The engine keeps them in `CONFIGDIR/.webdav-state.json` (JSON with `format` and `version` members; form in Lean `WebDAV/State.lean`). At start it reads the file and drops locks that have expired; a file that is not JSON, has an unknown format or version, or a malformed member stops the start with a message that names the file. After a request that changes them, the `webdavStep`/`webdavResume` response carries `write`, and the host replaces the file (new file in the same directory, mode 0600, then rename) before it sends the response. `webdavOpen` takes `now`.
- `query(sparql, { sparql12: true, entail })` and `Dataset.query` with both options: the engine closes the dataset under the regime and runs the SPARQL 1.2 evaluator (new wasm op `datasetQuery12Entail`). Before, the combination was refused with `option.conflict`. `output` with SPARQL 1.2 is still refused (https://github.com/danbri/factoidal/issues/1109).
- LWS client, three interop defects found with Touchstone's target servers (https://github.com/danbri/factoidal/issues/1115), Lean `LWS/Client/Machine.lean`: (1) new option `legacyChallenge` (`createLwsClient({ legacyChallenge: true })`, `factoidal lws-client --legacy-challenge`, session member `legacyChallenge`; default off) follows a 401 with only `Bearer as_uri="…", realm="…"` (the drafts before 2026-10-19; css, sparq-lws) when the realm has the origin of the requested URL and contains it; it skips checks 1 and 2 of lws10-core §Discovery Validation by a Client. (2) An access token now also goes to the service endpoints of its storage description that have the origin of the requested URL (lws-drupal's type index is outside the StorageRoot path); a token entry of the session has a new member `endpoints`. (3) `subscribe` with `endpoint` (CLI `--endpoint URL`) POSTs the subscription to the named notification endpoint with no storage-link discovery (lwsd). The driver adapter `deploy/lws-client-adapter/` passes both.
- `webdav-serve`: two `did-key` mounts that name one key file that does not exist yet get one key. Before, the engine made a key for each mount, the host wrote the first and the start stopped with `EEXIST` on the second (Lean `Wasm/Ops/WebDAV.lean`, `davKeyPathKey`; `alice.jwk` and `./alice.jwk` are one file).
- Docs: hub page "RDF 1.2 use cases in JSON-LD-star" (`docs/web/hub/rdf12-jsonld-usecases.md`): annotation and reification use cases, each read from JSON-LD-star and queried with SPARQL 1.2; `entail` with `sparql12` is refused (https://github.com/danbri/factoidal/issues/1109).
- Docs: hub page "WebDAV" (`docs/web/hub/webdav.md`): quick start, mount files, a remote LWS storage with did:key login, login and HTTPS options, Tailscale and SSH tunnels, the XMPP gap (https://github.com/danbri/factoidal/issues/1107), file browser steps; the listener has no login or TLS (https://github.com/danbri/factoidal/issues/1108).
- JWE (RFC 7516 Compact Serialization), decryption and encryption, Lean 4 (https://github.com/danbri/factoidal/issues/1085): new wasm ops `jweDecrypt` and `jweEncrypt`. `alg` RSA-OAEP, RSA-OAEP-256, ECDH-ES, ECDH-ES+A128KW, ECDH-ES+A256KW, A128KW, A256KW, dir; `enc` A128GCM, A256GCM, A128CBC-HS256, A256CBC-HS512. Refused before any key is read: RSA1_5, PBES2-*, every other `alg` or `enc`, `zip`, `crit`. Every failure after that is the one error "decryption failed". RSA, P-256 ECDH and X25519 run in the wasm (HACL*); every AES operation is a `need` request that the host answers with WebCrypto (`runWithCipher` from `@factoidal/core/cipher-host`). Byte fields are standard base64. Lean: `JOSE/Jwe.lean`, `JOSE/JweKey.lean` (private JWKs), `JOSE/JweTests.lean`, HMAC-SHA-512 in `Crypto/Hmac.lean`; nested JWT (RFC 7519 §5.2) in Lean as `Jwe.decryptThenVerify`. Tests: `lake exe l4jwe-probe`, `tests/jose/jwe-wasm.mjs`, `tests/jose/jwe-diff.mjs`.
- XML Encryption 1.1 (https://github.com/danbri/factoidal/issues/1084): new wasm ops `xmlDecrypt` and `xmlEncrypt` (`{document, keys, allowCbc, answers}`; `{document, recipient, algorithm, keyTransport, keyWrap, content, saml, random, answers}`), answering `{document, canonical}` or `{need: {op, key, iv, aad, data}}`. AES runs in the host's WebCrypto through `runWithCipher` (`@factoidal/core/cipher-host`); RSA-OAEP, P-256 and X25519 run in the wasm (HACL\*); every decision is in Lean (`XML/Enc.lean`). Allowlist: `aes128-gcm`, `aes256-gcm` (`aes128-cbc`, `aes256-cbc` only with `allowCbc`), `rsa-oaep-mgf1p`, `xmlenc11#rsa-oaep` (SHA-1/mgf1sha1 or SHA-256/mgf1sha256), `kw-aes128`, `kw-aes256`, ECDH-ES (P-256, X25519) and `xmldsig-more#x25519` with ConcatKDF SHA-256; `rsa-1_5`, `CipherReference` and remote `RetrievalMethod` are refused. Every failure after the structure check is one error, `XML decryption failed`. Keys are JWKs (`kid` is the `ds:KeyName`). Checked against Apache Santuario 4.0.4 in both directions and the W3C XML Encryption 1.1 test cases (`tests/xmlenc/`).
- Package functions `xmlDecrypt`, `xmlEncrypt`, `jweDecrypt` and `jweEncrypt` (all hosts: Node, Deno, browsers) wrap the four ops: each answers the engine's AES requests with WebCrypto (`runWithCipher`) and returns the result, or throws a `FactoidalError`. `jweDecrypt` gives the plaintext as a `Uint8Array`; `jweEncrypt` takes a `Uint8Array` or a string (written as UTF-8). The random octets come from `crypto.getRandomValues`. Test: `test/xmlenc-jwe.test.mjs` (round trips, and node:crypto in both directions).
- SAML (https://github.com/danbri/factoidal/issues/1073): Lean `SAML.validateWith` decrypts a `saml:EncryptedAssertion` subject token and a `saml:EncryptedID` subject with configured keys; the decrypted assertion must carry its own valid signature. `authz-serve --saml-decrypt-key FILE` (repeatable, a private JWK: RSA, EC P-256, OKP X25519 or oct; also `lws-serve --authz`), config member `samlKeys`, gives the server its decryption keys. RSA-OAEP, P-256 and X25519 run in the wasm (HACL*); each AES operation comes back from `authzStep` as `{cipher: {op, key, iv, aad, data}}`, the Node host answers it with WebCrypto and passes `{request, answer}` to `authzFetched`. Without keys, encrypted assertions are refused. `saml:EncryptedAttribute` stays refused.

## 0.20.0 (2026-10-27)

- **Breaking:** in a checked pipeline (`node`, `pipe`, `run`), each node now puts a value of its output wire on the wire: text after a writer, the rows after SELECT, a boolean after ASK, the report after `shaclValidator`, `[canonical, sha256]` after `rdfcStage`, the result after `rdfsExplainGraphStage`. Before, such a node left its input Dataset on the wire, so a well-typed reader → writer → reader pipeline failed at run time. `run()` rejects a runner value that is not of the node's `wireOut`. `rdfcStage` as a node takes a Dataset only (https://github.com/danbri/factoidal-core/pull/155).
- `node()` keeps its own copy of its settings (frozen at every depth; a Dataset is cloned). A change to the caller's objects after `node()` no longer changes what runs while the evidence keeps the old `settingsDigest`. `run()` rejects a node whose settings changed through `node.params` (https://github.com/danbri/factoidal-core/pull/155).
- **Breaking:** `canonicalHash(dataset)` keeps graph names: it is the SHA-256 of the text `canonicalize()` answers. 0.17.0 to 0.19.0 dropped graph names, so datasets that differ only in graph names got one hash. New `asDefaultGraph(dataset)`; `canonicalHash(asDefaultGraph(g))` gives a graph's hash whatever its name (https://github.com/danbri/factoidal-core/pull/155).
- SBM11 stores opened with `openSbm11` (and the wasm ops `sbm11Open` / `sbm11Query`) are checked against their Merkle roots by default: the open admits each file's `.merkle` sidecar against `manifest.sbm11`, and every byte a query decodes comes from a 65,536-byte chunk checked by its Merkle proof. A changed data file, sidecar or Merkle reference in the manifest fails the open or the query with an error that names the file (before, a changed `dict.gdv1` was answered as data). `openSbm11(source, { verify: 'none' })` keeps the earlier length-only check; `store.verify` says which mode is in use. Measured cost: within run-to-run noise on stores of 1 to 6 MB (https://github.com/danbri/factoidal-core/pull/157).
- Parse is faster again after the IRI check of 0.19.0 (https://github.com/danbri/factoidal/issues/1057): the check tests bytes, and a repeated IRI is not checked again. Parse of 100,000 triples is now about 3% slower than 0.18.0 (it was 10% to 19%). The IRIs that are accepted and refused do not change (https://github.com/danbri/factoidal-core/pull/158).
- CID 1.0 (Controlled Identifiers, W3C Recommendation 2025-05-15): new Lean module `L4Factoidal/CID/` with the section 2 data model (one named error per MUST), Multikey and JsonWebKey material, the five verification relationships, Fragment Resolution, Retrieve Verification Method and the section 3.5 processing errors. The CID context is vendored. Authorization server, CID suite (lws10-authn-ssi-cid): the subject document is checked as a whole and the method is found by Retrieve Verification Method with `authentication`; `expires`/`revoked` need a time zone; `Accept` starts with `application/cid`. VC Data Integrity (Lean): `verificationMethod` can be a method in a controlled identifier document (not only an Ed25519 did:key), and it must be in the relationship that `proofPurpose` names. No npm functions yet (https://github.com/danbri/factoidal/issues/1100, https://github.com/danbri/factoidal-core/pull/161).
- `parse` takes the option `rdfstar` for JSON-LD, as the 0.18.0 changelog says: `parse(text, { format: 'jsonld', rdfstar: true })` reads `@triple`, `@reifies` and `@annotation` as RDF 1.2 triple terms and reifiers, as `jsonldToRdf` does. 0.18.0 and 0.19.0 refused the option with `option.unknown`. `rdfstar` with another format, or with `lenient`, is refused with `option.conflict` (https://github.com/danbri/factoidal/issues/1091, https://github.com/danbri/factoidal-core/pull/152).
- Docs: hub page "JSON-LD-star and JSON-LD 1.3" (`docs/web/hub/jsonld-star.md`), with live cells on 0.19.0; the hub pages load 0.19.0 (were 0.16.0).
- Value matching (https://github.com/danbri/factoidal/issues/1052): new `sameValue(a, b)` is SPARQL 1.1 `=` on two terms (sections 17.3, 17.4.1.7), decided by the engine (Lean `SPARQL/SameValue.lean`). It answers `true`, `false`, or `null` for incomparable (the type error of `=`). `Dataset.has`, `match` and `delete` take `{match: 'value'}`: a literal object then matches each object literal of the same value (`"1"^^xsd:int` finds `"01"^^xsd:integer` and `"1.0"^^xsd:decimal`), through an index of the literals by value. Term matching stays the default. New wasm op `sameValue`; `datasetMatch`, `datasetMatchCount` and `datasetDeleteQuadsJson` take an optional options argument.
- Syntax names (https://github.com/danbri/factoidal/issues/1053): new `syntaxFor(fileName)` and `syntaxFor({fileName, mediaType})` give the syntax of a document from the W3C registrations (Lean `RDF/MediaType.lean`), or `null`. Each row of `formats()` has `mediaTypes` and `extensions` from the same table (README format table: two new columns). New wasm op `syntaxFor`.
- IRIs, vocabularies, lists and containers (https://github.com/danbri/factoidal/issues/1051 items 4 to 6): new `splitIri(iri)` (namespace and the longest XML NCName suffix), `isNCName(text)`, `vocabularies()` (rdf, rdfs, xsd and owl with their terms; foaf, dcterms, dc and schema namespaces), `memberIri(n)` and `memberOrdinal(iri)` (`rdf:_n`). Dataset methods `listItems(head, graph?)` (refuses a list that is not well formed, with the reason), `containerItems(node, graph?)` and `addList(items, graph?)`. Lean `RDF/IriSplit.lean`, `RDF/VocabularyTable.lean`, `RDF/Collections.lean`. New wasm ops `splitIri`, `isNCName`, `vocabularies`, `memberIri`, `memberOrdinal`, `datasetListItems`, `datasetContainerItems`, `datasetAddList`. These need a wasm built from this source.
- Literal values (https://github.com/danbri/factoidal/issues/1051 items 1 to 3). New functions `literalValue(term)`, `isValidLiteral(term)`, `canonicalLiteral(term)` and `literalFromValue(value, {datatype?})`, synchronous after `ready()` (API.md "Literal values"). `literalValue` gives the XSD 1.1 lexical-to-value mapping of a literal for every XSD built-in the engine has (numeric types and the derived integer types with their bounds, boolean, the string types, date/time and `g*` types, durations, binary, lists) and for `rdf:langString`, `rdf:dirLangString`, `rdf:XMLLiteral`, `rdf:JSON`: `{datatype, recognized, valid, value?, canonical?}`, with the value as JSON-safe data (a number that a JavaScript number does not hold exactly is a decimal string). `valid: false` is an ill-typed literal; `recognized: false` is a datatype the engine does not have. `literalFromValue` maps a boolean, number, bigint, string or Date to a typed literal with one engine table (safe integer `xsd:integer`, other number `xsd:double`, bigint `xsd:integer`, Date `xsd:dateTime` in UTC), or to a named datatype (`{datatype: 'int'}`) when the value is in its value space, else a `FactoidalError` with the new code `literal.value`. New wasm ops `literalValue` and `literalFromValue` (Lean `L4Factoidal/RDF/LiteralValue.lean`, `Wasm/Ops/LiteralValue.lean`). An extension function may now answer a `Date` (an `xsd:dateTime`).
- The canonical form of an `xsd:float` or `xsd:double` value is now the XSD 1.1 Part 2 §3.3.4.2/§3.3.5.2 form (algorithm §E.1): the fewest significant digits that map back to the value. `"0.1"^^xsd:double` has the canonical form `1.0E-1`; before, it was the exact binary expansion `1.000000000000000055511151231257827021181583404541015625E-1`. It is the `canonical` member of `literalValue` and RML's canonical form of a double (RML-Core natural mapping). SPARQL casts do not change (`xsd:double("0.1")` is still `"0.1"^^xsd:double`). Theorems `double_canonical_roundTrip`, `float_canonical_roundTrip`, `integer_canonical_roundTrip` (`XSD/CanonicalTheorems.lean`).

## 0.19.0 (2026-10-27)

- Notice (owner decision, 2026-10-27): "EXPERIMENTAL UNREVIEWED CODE - USE WITH CARE - DO NOT CREATE PUBLIC SERVICES USING THIS WITHOUT CAREFUL INDEPENDENT EXPERT REVIEW." It is at the top of both READMEs and the hub, in the package description, in every `factoidal` help text, and on standard error when `serve`, `lws-serve`, `solid-serve`, `solid-client`, `lws-client`, `authz-serve`, `authz-keys`, `xmpp-serve` or `webdav-serve` starts.
- Authorization server (https://github.com/danbri/factoidal-core/pull/150): SAML 2.0 subject tokens (lws10-authn-saml, token type `urn:ietf:params:oauth:token-type:saml2`) from the identity providers the configuration trusts: `authz-serve --saml-idp FILE` (repeatable; also `lws-serve --authz`), config member `samlIdps` (`[{ entityId, jwk }]`, an RSA public JWK of 2048 bits or more). The assertion needs one enveloped XML Signature in the SAML Core §5 profile (Exclusive XML Canonicalization 1.0, rsa-sha256, SHA-256 digest, the reference `#` + the assertion's `ID`), verified under the configured key, never a key from `ds:KeyInfo`; a document type declaration, comments, processing instructions, a second signature or a wrapped assertion are refused. `saml:NameID` is the subject, the bearer `Recipient` the client; `Conditions` times and every `AudienceRestriction` must name this server. Encrypted assertions are refused (https://github.com/danbri/factoidal/issues/1073). The token type is advertised only when a provider is configured (https://github.com/danbri/factoidal/issues/926). Lean: `XML/ExcC14n.lean`, `XML/DSig.lean`, `SAML/Assertion.lean`; record `docs/designissues/2026-10-27-saml-xml-signature.md`.

Fixes for defects found by the echo test ports (https://github.com/danbri/echochamber: Jena-, RDFLib-, N3.js- and RDF4J-style test suites run against this package).

- SPARQL (https://github.com/danbri/factoidal-core/pull/146): blank nodes written by SPARQL Update get valid N-Triples labels, so CONSTRUCT, DESCRIBE and `shaclValidate` on that Dataset no longer fail (https://github.com/danbri/factoidal/issues/1074); IN and NOT IN raise an error when a comparison errs and no other element decides, so `2 IN (3, 1/0)` is an error, not false (§17.4.1.9, https://github.com/danbri/factoidal/issues/1049); ORDER BY an aggregate (`ORDER BY DESC(COUNT(?s))`) orders the groups of a grouped query (https://github.com/danbri/factoidal/issues/1050); SUBSTR takes start and length of types derived from xsd:integer, such as xsd:int (https://github.com/danbri/factoidal/issues/1060); no XSD constructor function casts a language-tagged literal: `xsd:string("foo"@en)` and `xsd:byte("1"@en)` are errors, use `STR` (§17.5, https://github.com/danbri/factoidal/issues/1062); `true.` and `false.` read as the keyword and the triple terminator (https://github.com/danbri/factoidal/issues/1075); a variable used only inside MINUS is not in scope, so `(1 AS ?z)` is allowed (§18.2.1, https://github.com/danbri/factoidal/issues/1069).
- Readers and writers (https://github.com/danbri/factoidal-core/pull/147): N-Triples 1.2 and N-Quads 1.2 read the VERSION directive (https://github.com/danbri/factoidal/issues/1055); TriG refuses a top-level triple with no final '.' (https://github.com/danbri/factoidal/issues/1056); Turtle and TriG read white space or a comment after `^^`, and a prefix named `true` or `false` (https://github.com/danbri/factoidal/issues/1063); one RFC 3987 IRI check: the readers, `fromQuads`/`Dataset.add`, the SPARQL parser and the writers refuse a string that is not an IRI, such as `<a_b:c>`, `<http://www:example.org/>` or `<http://a/%zz>`, with `term.invalid-iri`, so no writer writes text that no reader reads (https://github.com/danbri/factoidal/issues/1057); RDF/XML writer: CR in a literal is written `&#xD;` (https://github.com/danbri/factoidal/issues/1047), a predicate such as `urn:example:p` is written with namespace `urn:example:` (https://github.com/danbri/factoidal/issues/1048); RDF/JS: `dataFactory.literal` gives the language tag in lowercase, and the `Literal` type has `direction` (https://github.com/danbri/factoidal/issues/1054); JSON-LD: a `"@foo"` key in a value object is ignored with or without a base (https://github.com/danbri/factoidal/issues/1064); `parse()` with no format: JSON-LD only for JSON text, N-Quads when a statement names a graph; the rules are in API.md (https://github.com/danbri/factoidal/issues/1058).
- Cost: the IRI check makes parsing slower: 100,000 triples, median of 3, 0.18 → 0.19: N-Triples 581 → 646 ms (+11%), Turtle 606 → 718 ms (+19%), N-Quads 1.2 616 → 681 ms (+10%). Work to recover it is in progress.

## 0.18.0 (2026-10-27)

- XSD constructor functions for datatypes outside the SPARQL 1.1 §17.5 table (`xsd:byte`, `xsd:int`, `xsd:unsignedInt`, `xsd:date`, `xsd:time`, `xsd:gYear` and the other `xsd:g*` types, the duration types, `xsd:token`, …) now cast as XPath F&O 3.1 §19 says. Before, they changed only the datatype and gave ill-typed literals such as `"HaHa"^^xsd:byte`. An invalid value or a cast that F&O does not allow is now an error (the variable is unbound) (https://github.com/danbri/factoidal/issues/1041, https://github.com/danbri/factoidal-core/pull/142).
- SPARQL: STRSTARTS, STRENDS, CONTAINS, STRBEFORE and STRAFTER compare the base direction of `rdf:dirLangString` arguments (SPARQL 1.2 §17.4.3: same language tag and same base direction). `CONTAINS("abc"@en--ltr, "a"@en)` is now an error. STRBEFORE and STRAFTER keep the base direction of the first argument: `STRBEFORE("abc"@en--ltr, "b")` is `"a"@en--ltr` (https://github.com/danbri/factoidal/issues/1042, https://github.com/danbri/factoidal-core/pull/136).
- Store open sends the manifest to the engine as bytes, not as hexadecimal inside the JSON arguments, and decodes it once for the plan and the open (new ops `storeManifestInspectBytes`, `storeQueryPlanBytes`, `storeOpenBytes`; the hexadecimal ops stay). On the londat store (1,046 blocks, 753 kB manifest) a scoped `openStoreHandle` takes 198 ms, not 305 ms with 0.17.0 (median of 9) (https://github.com/danbri/factoidal/issues/1039, https://github.com/danbri/factoidal-core/pull/141).
- Tests: the W3C manifest runner `l4w3c` reads `.n3` expected results when they are Turtle-compatible (else the test is unsupported, with the reason) and runs Jena's `mfx:TestQuery` as a query evaluation test; Jena ARQ manifests: 31 pass (was 13) of 308 (https://github.com/danbri/factoidal-core/pull/138). The Jena ARQ expression suite drops the 62 expected failures these fixes remove. `tools/split-read-differential.sh` runs on macOS and fails when it checks no file (https://github.com/danbri/factoidal-core/pull/133).
- LWS client (https://github.com/danbri/factoidal/issues/1065): `read` takes `rangeStart`, `rangeEnd`, `ifNoneMatch` and `prefer` and reports `notModified` (304) and `contentRange`; `verifyNotification` takes `trustedStorages` and never asks an untrusted storage for its description (theorem `step_start_verify_trusted`); `search` and `typeIndex` take `onePage` (one page with its `next`, theorem `onPage_onePage_no_fetch`) and `endpoint` (the service endpoint, no discovery); `describe`, `readPage`, `findLinkset`, `putLinkset`, `getSubscription` and `queryFormats` (OPTIONS, `Accept-Query`) are new kinds; `subscribe` takes `expires`; `updateLinkset` takes `linksetUrl`; a session key may be Ed25519 (EdDSA) as well as P-256; the session takes `bearer` (`{token, realm?}`, a token with no realm goes to every request) and `idToken`. New wasm op `lwsClientNewKey` and `createDidKey({ algorithm })` make a P-256 or Ed25519 `did:key` agent from host random bytes (theorems `multikeyJwk?_p256`, `multikeyJwk?_ed25519`). Each `done` document has a `report` (Metadata, Item, Page, Storage, Subscription shapes read in Lean, `Client/Report.lean`) and each `fail` document a `report` with the driver error kind (`LwsClientError.report`). The lws-driver/1 adapter `deploy/lws-client-adapter/adapter.mjs` only translates JSON now; checker result in its README. Needs a wasm with the op `lwsClientNewKey`.
- WebDAV: `factoidal webdav-serve CONFIGDIR [--port N] [--host ADDRESS]` serves LWS storages to file browsers (macOS Finder, Windows Explorer, GNOME Files, KDE Dolphin) over WebDAV, RFC 4918 classes 1 and 2 (https://github.com/danbri/factoidal/issues/1066). The root collection holds one folder per mount; a mount is one Markdown file `CONFIGDIR/NAME.md` (`- kind: local` with `- path:` an `lws-serve` storage directory, or `- kind: lws` with `- url:` a remote storage and `- auth: none | did-key | bearer`). A local mount is opened by the ops `lws-serve` uses, as the storage's owner; a remote mount is reached through the LWS client, with a self-issued `did:key` credential from a P-256 key file (made when absent). Every decision is in Lean (`L4Factoidal/WebDAV/`); the host `webdav/server.mjs` carries sockets, files and fetches. New wasm ops `webdavOpen`, `webdavLoad`, `webdavStep`, `webdavResume`, `webdavClose`. JS: `listen({ configDir })` and `openWebdav({ configDir })` from `@factoidal/core/webdav`. litmus 0.13: 208 pass, 0 fail (out of 208: basic, copymove, props, locks, http on a local and a remote mount). Not yet: dead properties and locks kept across a restart (https://github.com/danbri/factoidal/issues/1078); checks with the real file browsers (https://github.com/danbri/factoidal/issues/1079). Design record: `docs/designissues/2026-10-27-webdav.md`.
- JSON-LD-star (RDF 1.2 triple terms, reifiers, annotations; JSON-LD-star draft, json-ld/json-ld-star `1.2-tests`): option `rdfstar` on `jsonldToRdf`, `jsonldFromRdf`, `parse` and `serialize` with `format: 'jsonld'` reads and writes `@triple`, `@reifies` and `@annotation`; without it a triple term is refused when writing JSON-LD. 170 of 171 json-ld-star tests pass (the one fail is a defective fixture, fromRdf tst07); W3C json-ld-api unchanged (791 pass, 2 local-override, of 793) (https://github.com/danbri/factoidal-core/pull/134, https://github.com/danbri/factoidal-core/pull/140).

## 0.17.0 (2026-10-27)

- **Breaking:** `canonicalHash(graph)` now returns the SHA-256 (64 lowercase hex digits) of the RDFC-1.0 canonical N-Quads, as the RDF Dataset Canonicalization specification uses it. Before, it returned the canonical text. Use `canonicalize()` for the text. The engine computes the digest in Lean (new op `datasetCanonicalHash`) (https://github.com/danbri/factoidal/issues/1040, https://github.com/danbri/factoidal-core/pull/127).
- SPARQL string functions follow SPARQL 1.1 §17.4.3 argument types: STRLEN, SUBSTR, UCASE, LCASE, STRSTARTS, STRENDS, CONTAINS, ENCODE_FOR_URI, MD5 and SHA* give a type error on a number, boolean or IRI argument (MD5/SHA* also on a language-tagged literal). STRSTARTS/STRENDS/CONTAINS check argument compatibility. SUBSTR follows `fn:substring`: `SUBSTR("12345", 0, 3)` is now `"12"` (was `"123"`) (https://github.com/danbri/factoidal/issues/1036, https://github.com/danbri/factoidal-core/pull/126).
- `factoidal pack --layout sbm11` writes an SBM11 generation: the same files as `l4sbm11-pack`, byte for byte (605 of 605 W3C census inputs). This layout also reads RDF/XML and JSON-LD. `factoidal activate`, `inspect` and `query` read SBM11 stores. `activate` checks the length, SHA-256 and Merkle root of every file before it moves `CURRENT`. `serve` does not read SBM11 stores yet. IBK5 stays the default layout. New wasm ops `storeLayout` and `sbm11Verify` (https://github.com/danbri/factoidal/issues/1009, https://github.com/danbri/factoidal-core/pull/131).
- Store open in Node is faster: on the londat store (142,314 quads, 1,046 blocks) `openStoreHandle` takes 562 ms, not 1485 ms (median of 7 runs, Apple M1, Node 22). The engine decodes the hexadecimal manifest over bytes, reads `JSON.stringify` arguments in place, verifies artifacts with HACL* SHA-256 in `storeOpen`, and decodes the arguments once per call. What remains is the manifest parse, which grows with the number of blocks; an SBM11 store opens in about 5 ms (https://github.com/danbri/factoidal/issues/1039, https://github.com/danbri/factoidal-core/pull/135).
- The chunked Turtle reader (the default `l4sbm11-pack` path and the source layer's split read) reads a subject such as `prefix:Atto`, `base:x` or `version:v` as a prefixed name. Before, it took the name for a `PREFIX`/`BASE`/`VERSION` directive and refused the document (QUDT-all-in-one-OWL.ttl) (https://github.com/danbri/factoidal/issues/1028, https://github.com/danbri/factoidal-core/pull/128).
- RML: a reference to a SPARQL result binding (`formats:SPARQL_Results_CSV`) keeps the literal's datatype when the term map states none. `"5"^^xsd:integer` gives `"5"^^xsd:integer`, not `"5"` (https://github.com/danbri/factoidal/issues/1034, https://github.com/danbri/factoidal-core/pull/129).
- Tests: 996 Apache Jena ARQ expression tests run as SPARQL on the package (`test/jena-arq-expr.test.mjs`). Each case that differs from Jena has a verdict: a Factoidal defect with an open issue (https://github.com/danbri/factoidal/issues/1041, https://github.com/danbri/factoidal/issues/1042, https://github.com/danbri/factoidal/issues/573), or a Jena extension or difference from the SPARQL specification (https://github.com/danbri/factoidal-core/pull/132). Graph names that are blank nodes: `test/graph-names-876.test.mjs` (https://github.com/danbri/factoidal/issues/876 part 2, fixed in 0.16.0 by https://github.com/danbri/factoidal-core/pull/75; https://github.com/danbri/factoidal-core/pull/130).
- Tests and release process: no npm test skips when the wasm lacks an op; each test file asserts the ops it needs, so a wasm without an op fails. The `serve --tdb2` test, which needs Apache Jena, moved to `npm run test:jena`. Core PR CI runs `tests/dataflow/run.sh` and `npm test`. `tools/npm-release-check.mjs` checks the version in package.json, package-lock.json and lib/version.mjs, and a dated changelog heading; the publish workflow runs it. `tools/fetch-builds.sh` warns when the installed release was built from a commit whose source differs from HEAD; `--strict` fails (https://github.com/danbri/factoidal/issues/1038, https://github.com/danbri/factoidal-core/pull/124, https://github.com/danbri/factoidal-core/pull/125).
- LWS: `factoidal lws-serve DIR --authz ASDIR` serves the storage and an authorization server on one port, the issuer the storage root without its trailing slash. The token endpoint and the JWK Set are under the storage root's `.well-known/` (`lws-token`, `lws-jwks`), so no storage resource name is taken from clients; the RFC 8414 metadata is at `/.well-known/lws-configuration` + the issuer's path. The engine decides which requests are the authorization server's (new op `authzOwns`, Lean `L4Factoidal/Authz/Mount.lean`, theorem `endpointOf?_mem`); the storage trusts the issuer with the JWK Set the engine publishes. JS: `listen({ authz: { dir, ... } })` from `@factoidal/core/lws/server`. `authzOpen` takes `mountedOn`, `tokenPath` and `jwksPath`, and answers `resources` and `jwks`.
- LWS and the authorization server read both forms of their well-known paths: the whole path (a client that reaches the server directly) and the path with the storage root's or issuer's path removed (a reverse proxy that serves the server at a path prefix and removes the prefix, as the router of Touchstone's `targetservers` does). Up to 0.16.0 the protected resource metadata named the wrong resource behind such a proxy (`L4Factoidal.LWS.resourceOfMetadataPath`). Test: `tests/authz/mounted.mjs`. Docker target for third-party testing: `deploy/lws-target/`.

## 0.16.0 (2026-10-26)

- Node settings in the evidence (https://github.com/danbri/factoidal/issues/975). The params of `node()` are the node's settings. With a wasm module that has the new op `pipelineCheckNodes` (Lean `Wasm/Ops/PipelineNodes.lean`, `Dataflow/NodeSettings.lean`), each evidence record carries `settings` (canonical: keys sorted, defaults of absent settings that narrow the contract such as `lenient: false` and `entail: 'none'`, a Dataset value as `{nquadsSha256}`) and `settingsDigest` (`sha256:` and the hex SHA-256 of the canonical text). A setting outside the proved domain of a proved stage (a lenient reader, an evaluator with `entail` other than `none` or with `output`, a key the stage's settings table does not name) makes the node's status `unproved`, with `registryStatus` and `outside` (each setting and the reason) in the record, so `run()` reports `proved: false`. A reader's `format` must name the stage's syntax (`ttl12` selects RDF 1.2 mode, reported as `derived.mode`); an evaluator's query must parse, else `node()` rejects. Design record: `docs/designissues/2026-10-25-pipeline-settings-and-provenance.md`.
- The output wire of a `shippedEvaluator` node follows its query form: SELECT gives `Table`, ASK `Answer`, CONSTRUCT and DESCRIBE `Dataset` (owner, 2026-10-25: "select give table? Sure"). So reader, CONSTRUCT, CONSTRUCT is well typed, and reader, SELECT, CONSTRUCT is not. Proved: every answer that meets the evaluator contract has the wire of its query form (`Dataflow.evalContract_wire`) (https://github.com/danbri/factoidal/issues/1026). The Lean wire enumeration has a new wire `table`.
- CSVW is a registered, bound stage: `node('CSVW (tabular data to RDF)', { metadata, mode, base, url })` runs `csvwToRdf` on CSV text and gives a Dataset and an evidence record with status `tested` (the W3C csv2rdf suite; no Lean contract, so `checked: false`) (https://github.com/danbri/factoidal/issues/975). `stages()` marks a stage `bound` only when the engine also reports it runnable.
- With the wasm of 0.15.0 or older (for example a mismatched local install), records have no settings, the evaluator's wire is the registry's `Answer`, and the CSVW stage stays `missing` and unbound.

- `packSbm11(text, { syntax, base })` packs an RDF document into the files of one SBM11 generation in memory and resolves to a `Map` from file name to bytes (data files, `.merkle` sidecars, `manifest.sbm11`; no `CURRENT`); `mapReader(files)` is a reader over such files for `openSbm11(source, { reader })`. The wasm op is `sbm11PackFiles` (Lean `Storage/Sbm11/PackBytes.lean`), one call per file. The files are byte for byte those of the native `l4sbm11-pack` for the same quads: 23 of 23 files for `test/fixtures/sbm11-tiny`, and all files of 605 of 605 W3C SPARQL 1.0 and 1.1 inputs (`SBM11_PACKFILES=1 tests/sbm11/census.sh`) (https://github.com/danbri/factoidal/issues/1009 stage 2). On the wasm of 0.15.0 or older, `packSbm11` rejects with `code: 'SBM11_NO_PACK_OP'`. The whole document and every file are in memory at once. Not yet: `factoidal pack` on SBM11, and a pack that streams its input.
- SPARQL: the inverse path `^p` keeps a pair whose object is a literal. SPARQL 1.1 §9.3 and §18.4 make `?x ^p ?y` the same as `?y p ?x`, so `?x` can bind a literal; up to 0.15.0 both evaluators (the in-memory one and the SBM11 id path) dropped those pairs, and `SELECT ?x ?y WHERE { ?x ^<http://e/p> ?y }` over `<http://e/s> <http://e/p> "v" .` gave no row. Apache Jena ARQ 5.6.0 gives the same rows as the fix (https://github.com/danbri/factoidal/issues/1023). Tests: `test/inverse-path-literal-1023.test.mjs` and the `#guard`s in `SPARQL/QueryTests.lean`. The F* tree has the same fix.
- SPARQL: a `FROM` or `FROM NAMED` IRI that names no graph of the dataset gives a warning of class `dataset-iri-not-found` in the `warnings` member of the query envelope (`class`, `clause` (`FROM` or `FROM NAMED`), `iri`, `message`), and on standard error in the native `l4factoidal query` command. The rows do not change: the clause adds no graph, as before (https://github.com/danbri/factoidal/issues/1032). Lean: `SPARQL.datasetWarnings` beside `applyDataset`, whose merge theorem is unchanged; `#guard`s in `SPARQL/QueryTests.lean` and `Wasm/Ops/Query.lean`. Tests: `test/from-iri-not-found.test.mjs` (plain assertions; https://github.com/danbri/factoidal/issues/1038 records why an expected failure that waits for a rebuild blocked the build of this release).
- Tests, no engine change: GeoSPARQL `geo:wktLiteral` values made with `STRDT(CONCAT("POINT(", STR(?lon), " ", STR(?lat), ")"), geo:wktLiteral)` in SELECT, in a sub-SELECT that feeds `geof:sfWithin`, and by an INSERT whose stored literal `geof:sfWithin` then tests; from a CSVW column whose datatype object is `{"@id": "http://www.opengis.net/ont/geosparql#wktLiteral", "base": "string"}`; and from an RML object map with `rml:datatype` or a `rml:datatypeMap` with `rml:constant`. `test/wkt-generation.test.mjs` (6 pass on the 0.15.0 wasm) and `#guard`s in `Wasm/Ops/Query.lean` and `Wasm/Ops/Formats.lean`.

- Tests, no engine change: `test/sparql-string-arg-types.test.mjs` holds 6 expected failures for SPARQL 1.1 string functions that accept arguments the specification makes type errors, and for SUBSTR rounding (https://github.com/danbri/factoidal/issues/1036), found by porting Apache Jena ARQ expression tests (`docs/designissues/2026-10-25-jena-style-facade-feasibility.md`).

## 0.15.0

- `openSbm11(source)` and `registerSbm11Source(source, reader)` are back, with the wasm ops `sbm11Open`, `sbm11Query`, `sbm11Close`: SPARQL over an SBM11 generation (the Shardborough store) in Node and in the browser, reading each file at an offset through a host reader (https://github.com/danbri/factoidal/issues/1009, https://github.com/danbri/factoidal-core/pull/93). Fix: in 0.14.0 `sbm11Open` trapped (wasm `unreachable`) because the C host-read functions had a signature that differs from the generated one; the wasm build now fails on any such mismatch. Not yet: the Merkle check of each read, a generation with a delta log (refused at open), packing SBM11 from npm.
- `lwsSbm11Reader(url, { auth, headers, transport })`: a reader for `openSbm11` of an SBM11 generation held as Linked Web Storage resources, by HTTP `Range` GETs when the server answers `206` with a matching `Content-Range`, else by whole GETs kept in memory; a changed `ETag` refuses the read, and `store.evidence` lists each resource read with its `ETag` (https://github.com/danbri/factoidal/issues/1010, https://github.com/danbri/factoidal-core/pull/90). In Lean every reader is now a storage `Medium`. `browser.d.ts` now types `openSbm11` and `registerSbm11Source`.
- The native `l4factoidal query` command keeps a named graph with no triple (RDF 1.1 Concepts §4); before, the dataset went through an N-Quads round trip, which cannot state an empty graph (https://github.com/danbri/factoidal/issues/876 part 1, https://github.com/danbri/factoidal-core/pull/94).
- SPARQL: a property-path alternative of IRIs (`?s p|q ?o`) is planned as the UNION of its triple patterns, so the store planners use their indexes for it; a theorem proves the two forms give the same solutions in the same order and multiplicity, and a test checks that both give the same plan and rows (https://github.com/danbri/factoidal/issues/1008, https://github.com/danbri/factoidal-core/pull/96).
- `pipe()` and `run()` take the type check and the union of the named assumptions from the engine's op `pipelineCheck`, computed from the Lean stage registry; one theorem (`Pipeline.guarantee_sound`) gives the guarantee of every well-typed pipeline (https://github.com/danbri/factoidal/issues/1002 step 1, https://github.com/danbri/factoidal-core/pull/82). `pipe()` adds `wellTyped` and `check`; `run()` adds `wellTyped` and refuses a pipeline that is not well typed unless `{unchecked: true}`, then reports `proved: false`. `stages()` adds `params`. With a wasm build that has no op `pipelineCheck`, `wellTyped` is null and the union is computed from the nodes as before.

## 0.14.0

**Checked pipelines.** Each component (reader, store, query evaluator, writer, reasoner, validator, proof checker) has one interface type whose contract against the W3C specifications is part of the type. A component cannot be added without a contract; a contract that is not proved yet is a named assumption, listed and counted in CI. A theorem states that the SPARQL answer agrees with the SPARQL 1.1 semantics for data from any source (a parsed document, a Dataset after edits, an update, a reasoner's output, a union of stores), given the listed assumptions. Status and gaps: https://github.com/danbri/factoidal/issues/975.

- `explain(sources, description, { profile: "rdfs" })`: whether the sources RDFS-entail a description graph (its blank nodes are variables), with a checked derivation (`bundle`) when it does and the reason (`rejection`) when not (https://github.com/danbri/factoidal/issues/1002).
- `run(pipeline, input, { unchecked: true })`: runs nodes whose stage is not proved; each evidence record has `checked`, and the result has `proved` and `uncheckedSteps`. Without the option a stage with no contract does not run.
- `Dataset.warnings`: a language tag that is not well-formed BCP 47 is kept and reported with its line, column and offset; the writers write it unchanged (https://github.com/danbri/factoidal/issues/1004).
- SPARQL `SELECT *` on the store path returns the variables in query order, the same header as the in-memory path (https://github.com/danbri/factoidal/issues/1014).
- SBM11 in npm (`openSbm11`) is **not** in this release. Its wasm op `sbm11Open` traps (`unreachable`) in the release build, so the ops are not dispatched and the functions are not exported; the native `l4sbm11` commands are unchanged (https://github.com/danbri/factoidal/issues/1009).
- `factoidal pack`, `factoidal sample-store` and `sampleStorePath()` write the IBK5 layout (wire version 10, manifest layout `quad-ibk5-ptd2-lgi4-gbi1-merkle-v0`) when no `--layout` is given; the default was IBK3. Owner, 2026-10-25: "yes IBK5 not IBK3 as default sounds sensible, assuming no major downside" (https://github.com/danbri/factoidal/issues/1009). `factoidal serve` over such a store takes changes to every graph; over an IBK3 store a change to a named graph answered 501. `--layout ibk3` still writes IBK3. `sampleStoreFacts.layout` is now `'ibk5'`.
- `stages()`, `node()`, `pipe()`, `run()`: the registered Lean stages as nodes (https://github.com/danbri/factoidal/issues/1002, step 2). `stages()` is the engine's op `stageList`, read from the Lean stage registry: name, interface type, wire types, status, contract and named assumptions of each stage. A value on a wire is `{graph, evidence}`; each node adds one evidence record `{stage, status, contract, assumptions, artefact}`, and `run()` reports the union of the named assumptions of the nodes. A stage with status `missing` does not run. Needs a wasm build with the op `stageList`.
- `factoidal pack` writes a set of rows in every layout (https://github.com/danbri/factoidal/issues/1006). Correction to 0.13.0: its entry says that the stores keep one copy of a repeated triple, but in 0.13.0 that was true for the IBK4 and IBK5 layouts only, and only on read. The default layout (IBK3) kept a repeated triple, and kept `"a"@en` and `"a"@EN` as two rows, so `COUNT(*)` counted both; the IBK4 and IBK5 packers also wrote the repeated rows. Now each packer keeps the distinct triples it has written and writes a triple only once (per graph on the quad layouts). A source with no repeated triple gives the same generation as before. The packer's memory now grows with the number of distinct triples of the source. Proved: `Dataflow.packedRows_keyNodup`; tests: `test/pack-is-a-set-1006.test.mjs`.
- The N-Triples, N-Quads, Turtle and TriG writers give a fresh valid label to a blank-node label outside BLANK_NODE_LABEL (the same label for each occurrence, never a label of another blank node), and refuse a language tag outside LANGTAG with an error that names the tag (https://github.com/danbri/factoidal/issues/986).
- A language tag is kept in lower case (RDF 1.2 Concepts §3.4: `"x"@en` and `"x"@EN` are one RDF term). Every reader, `STRLANG`, `STRLANGDIR` and the term constructors write the tag in lower case, so `LANG()` returns it in lower case, and a SPARQL answer no longer depends on the order of the triple patterns when the data spells one tag in two ways (https://github.com/danbri/factoidal/issues/1001).

## 0.13.0

**A parsed document is a set of quads** (RDF 1.1 Concepts §3 and §4;
https://github.com/danbri/factoidal/issues/972). Up to 0.12.0 a document
that stated the same triple twice gave a graph with two copies: `size`
counted 2 and `SELECT (COUNT(*) AS ?n)` answered 2. Every parser, the
streamed parse, the command's `query` and the stores now keep one copy.
Language tags compare case-insensitively (RDF 1.2 Concepts §3.4), so
`"a"@en` and `"a"@EN` are one term in a graph and in a store dictionary
(https://github.com/danbri/factoidal/issues/977).

SPARQL and RDF semantics fixes:

- `=` and `!=` follow RDFterm-equal (SPARQL 1.1 §17.4.1.7). Terms of
  different kinds (IRI, blank node, literal, triple term) give `=` false.
  Two literals that are different terms give a type error, except where
  the §17.3.1 extension of the W3C tests gives false: `rdf:langString`
  against another datatype, and `xsd:dateTime` against `xsd:date`. The
  SPARQL 1.0 open-world tests: 18 pass, 0 fail (out of 18); were 13 pass,
  5 fail.
- `rdf:XMLLiteral` values compare by RDF term equality; SPARQL `=` on two
  different XMLLiteral terms is a type error
  (https://github.com/danbri/factoidal/issues/963). The RDF/XML parser's
  exclusive XML canonicalization is repaired.
- A query with `FROM` clauses queries the RDF merge of those graphs
  (SPARQL 1.1 §13.2.1): blank nodes from different `FROM` graphs are no
  longer joined (https://github.com/danbri/factoidal/issues/979).
- RDFS closure rule rdfs9 accepts a blank node as the sub-class
  (RDF 1.1 Semantics §9.2; https://github.com/danbri/factoidal/issues/982).
- The RDF/XML writer keeps the base direction of a directional language
  string (`its:dir` with `rdf:version="1.2"`). The JSON-LD writer still
  drops it: https://github.com/danbri/factoidal/issues/984.
- Opening a dataset renames blank nodes inside triple terms as well as at
  the top level.
- `factoidal sample-store` under Deno printed its path three times: the
  pack and the activate each re-executed the whole command. It now
  re-executes once, before any work.

**`proofCheck` no longer joins blank nodes across artifacts**
(https://github.com/danbri/factoidal/issues/976). Up to 0.12.0 a bundle
could take `:A rdfs:subClassOf _:x` from one graph artifact and
`_:x rdfs:subClassOf :C` from another with the same RDFC-1.0 digest, and
conclude `:A rdfs:subClassOf :C` with `valid: true`. Blank nodes are now
scoped to the artifact or assumption they come from (RDF 1.1 Semantics
section 5.2), so that bundle is refused. A chain inside one artifact, and
a chain across artifacts through triples with no blank node, are still
accepted. The report has a new member `rejection`: `null` for a valid
bundle, else the first failed check in words. The bundle format and the
profile `fpp0/1` are unchanged.

**XMPP server from wasm.** `factoidal xmpp-serve DIR` and
`@factoidal/core/xmpp/server` run the Lean XMPP server
(`L4Factoidal.XMPP.Server` — RFC 6120 negotiation, SASL PLAIN and
SCRAM-SHA-256, binding, RFC 6121 roster/presence/messages) in the
WebAssembly engine, one engine session per TCP or direct-TLS (XEP-0368)
connection. New engine ops `xmppOpen`, `xmppSessionOpen`,
`xmppSessionFeed`, `xmppSessionDeliver`, `xmppSessionClose`,
`xmppRosterGet`, `xmppRosterSet`, `xmppClose`
(`formal/lean4/Wasm/Ops/XmppSession.lean`). The state directory is the
native carrier's layout (`accounts`, `roster/`, `spool/`), so a stanza
written as a file under `spool/<bare jid>/` is delivered to that
account. See `xmpp/README.md`.

Linked Web Storage kept in files, stage 2 (https://github.com/danbri/factoidal/issues/918;
design record `docs/designissues/2026-10-22-lws-storage-on-disk.md`):

- Stage 2 (`L4Factoidal/LWS/Bodies.lean`): with `--storage files` the bodies
  stay in their body files. An entry keeps its length, its FNV-1a and SHA-256
  digests and the types of a Turtle body, and no bytes (ACL resources keep
  theirs). A step that needs bytes (GET body or range, JSON Patch, a PUT a
  subscription may hear of, a move of a Turtle resource) answers
  `read: [PATH, ...]`; the host reads those files and gives them to the new op
  `lwsRead` (byte-region entry only), which checks them, and steps again. A
  start reads no body file unless the metadata lacks a fact; the peak RSS of a
  start and one GET of 1,000 and 4,000 resources of 16 KiB is 230 and 211 MiB
  (stage 1: 258 and 515 MiB). A changed body file is refused when it is read
  (the request answers 500), no longer at start.
- The LWS handles run a tree store (`TreeStore`, theorem `treeStoreLaws`) and
  a type index in persistent trees: the engine's step and persist of a PUT
  take 0.30, 0.27, 0.28 and 0.29 ms in a storage of 1,000, 2,000, 4,000 and
  16,000 resources (stage 1: 0.21 ms at 1,000, about 3 ms at 16,000). A POST
  no longer lists every path; a DELETE lists paths only for a container.
- The order of the entries of a snapshot and of `lws-files.json`, and of the
  activities of a recursive DELETE in one notification, is path order (was
  newest first). `lwsSnapshot` of a storage kept in files is refused.
- `solid-serve` keeps the snapshot: an expected failure naming issue 918.

An authorization server as a component (https://github.com/danbri/factoidal/issues/916;
design record `docs/designissues/2026-10-22-authorization-server.md`; skill
`skills/authz-server/SKILL.md`), decided in Lean (`L4Factoidal/Authz/`):

- `factoidal authz-serve DIR --resource IRI[,IRI...]` and
  `import { listen } from '@factoidal/core/authz'`: RFC 8414 metadata at
  `/.well-known/lws-configuration` (and `/.well-known/oauth-authorization-server`),
  a JWK Set, and an RFC 8693 token endpoint that exchanges a subject token for
  an RFC 9068 access token whose `aud` is exactly the requested resource
  (lws10-core "Authorization"). `lws-serve --issuer <its issuer>` accepts its
  tokens with no other setting. `factoidal authz-keys DIR` prints the JWK Set.
- Subject tokens: OpenID Connect ID tokens (lws10-authn-openid) and
  self-issued JWTs for https and did:key subjects (lws10-authn-ssi-cid; P-256
  and Ed25519 did:keys). SAML 2.0 is refused and not advertised: there is no
  XML Signature verifier (https://github.com/danbri/factoidal/issues/926).
  solid-serve does not accept these tokens yet
  (https://github.com/danbri/factoidal/issues/928).
- Documents the server fetches for a subject token: `https` only (`--allow-http`
  for tests), never from a loopback, link-local or private address
  (`--allow-private-fetch` for tests), from the address the engine checked,
  with no redirect.
- Keys: ES256 by default (`--alg EdDSA`), signed by HACL\* through three new
  P-256 externs (sign, secret-to-public, point decompression; RFC 6979 and
  Wycheproof vectors in `lake exe l4crypto-probe`); `kid` is the RFC 7638
  thumbprint; `--rotate-after` rotates and keeps the old key published until
  its tokens expire; `DIR/authz-keys.json` (mode 0600) is sealed under
  `FACTOIDAL_LWS_KEY` when it is set.
- New ops `authzOpen`, `authzStep`, `authzFetched`, `authzKeys`, `authzRotate`,
  `authzClose`.
- Theorems: `issueToken_verifies_published` and `issueToken_audience_exact`
  hold because of a run-time check of every issued token (the proof that
  removes the check: https://github.com/danbri/factoidal/issues/927);
  `exchange_refused_no_token` (a subject token that fails validation never
  yields an access token), `cid_valid_verified`, `didKey_valid_verified`,
  `oidc_valid_named_provider`, `chooseAddress_refuses_private` and others.
- Touchstone with this server in place of its reference one
  (`tools/lws-touchstone.sh --config auth --authz factoidal`, 2026-10-22):
  212 passed, 0 failed, 9 inapplicable (out of 221); of these
  core/authorization_server 9 pass, 0 fail (out of 9), auth/oidc 6 pass,
  0 fail (out of 6), auth/cid 22 pass, 0 fail (out of 22), auth/saml 3
  inapplicable (issue 926).

CORS in the LWS HTTP binding (https://github.com/danbri/factoidal/issues/923),
decided in Lean (`L4Factoidal/HTTP/Cors.lean`, `L4Factoidal/LWS/Cors.lean`), so
a page on another origin (for example GitHub Pages) can call `lws-serve`:

- A CORS-preflight request (`OPTIONS` with `Access-Control-Request-Method`
  and `Origin`) is answered 204 before any other decision, with no token and
  no access check: `Access-Control-Allow-Methods` (with `QUERY` and `PATCH`),
  `-Allow-Headers` (`Authorization`, `Content-Type`, `If-Match`,
  `If-None-Match`, `If-Modified-Since`, `If-Unmodified-Since`, `Link`,
  `Prefer`, `Slug`, `Range`, `DPoP`, `Accept`), `-Max-Age` 7200. An `OPTIONS`
  without `Access-Control-Request-Method` is answered as before.
- Every answer carries `Vary: Origin` (one `Vary` field with the answer's
  own), and, for an answered origin, `Access-Control-Allow-Origin` and
  `Access-Control-Expose-Headers` (`ETag`, `Link`, `Location`, `Allow`,
  `Accept-Patch`, `Accept-Post`, `Accept-Put`, `Accept-Query`,
  `Accept-Ranges`, `Content-Location`, `Content-Range`, `WWW-Authenticate`,
  `Preference-Applied`, `Repr-Digest`, `Last-Modified`,
  `Factoidal-Merkle-Root`). No `Access-Control-Allow-Credentials`: the token
  goes in `Authorization`.
- Default: echo a valid request `Origin` (Solid Protocol §8.1), never `null`.
  `lws-serve --cors-origin ORIGIN` (repeatable) answers only those origins;
  `--no-cors` sends no CORS field; config member `cors` (`false` or a list).
  A malformed origin stops the start.
- `authz-serve` gets the same (`Authz.stepCors`; methods `GET, HEAD, OPTIONS,
  POST`), with the same flags. `solid-serve` keeps its own Solid §8.1 CORS;
  its preflight is now answered before Web Access Control (it was 401 for a
  resource that is not public).

An LWS client (https://github.com/danbri/factoidal/issues/917; design record
`docs/designissues/2026-10-22-lws-client.md`):

- `@factoidal/core/lws/client`: `createLwsClient({ fetch, subjectToken,
  subjectTokenType })` with `discover`, `read`, `head`, `create`, `update`,
  `patch`, `delete`, `readLinkset`, `updateLinkset`, `move`, `list`,
  `typeIndex`, `search`, `subscribe`, `unsubscribe`, `requestAccess`,
  `grantAccess`, `getAccess`, `revokeAccess`, `verifyNotification`; and
  `createNotificationReceiver`, a webhook receiver that answers each delivery
  with the engine's verdict. `fetch` is injected (Node, a browser, or a
  transport such as XMPP).
- Every decision is in Lean (`L4Factoidal/LWS/Client/`, wasm ops
  `lwsClientStart` and `lwsClientStep`): the 401 flow with the three checks of
  lws10-core "Discovery Validation by a Client", RFC 8414 metadata and RFC 8693
  token exchange; conditional writes (the current ETag by default for
  `update`, `patch`, `updateLinkset`, `move`); no repeat after 405 or 415, no
  POST again after a 5xx or a lost answer; paging by `rel="next"` only;
  linkset writes only in advertised methods and formats; the RFC 9421 check of
  a notification. Theorems: `walk_concat`, `walk_members_once`,
  `step_write_precondition`, `step_no_token_request_without_validation`,
  `step_no_blind_create_retry`, `step_no_repeat_after_refusal`.
- CLI `factoidal lws-client <op> URL`.
- Self-issued credentials (lws10-authn-ssi-cid): `createLwsClient({ selfIssued:
  { subject, keyId, jwk } })`; the engine signs the ES256 JWT with HACL*.
- Expected failure: OpenID sign-in is not built (row names issue 917).

## 0.12.0 — 2026-10-22

One error model for the whole package
(https://github.com/danbri/factoidal/issues/882 item 4,
https://github.com/danbri/factoidal/issues/901 KR 3.1). Every op error
envelope of the engine carries a stable `code`, the input `position` where
the input defines one, and the `spec` section where one applies; the engine
decides all three (`formal/lean4/Wasm/Ops/ErrorModel.lean`). The package
copies them into one class, `FactoidalError`. The README "Errors" table is
generated from the engine's list.

### Breaking changes

- `DatasetHandle`, the name of `Dataset` before 0.10.0, is removed. Use
  `Dataset`.

- `ParseError` is removed. Every function rejects with `FactoidalError`
  (`code`, `position`, `spec`, `cause`); a parse error has
  `code: 'parse.syntax'` (or `parse.rdf12-required`, `term.invalid-iri`,
  `term.invalid-langtag`) and `err.position.{line, column, offset}` in place
  of `err.line`, `err.column`, `err.offset`. `position.byteOffset` is new.
- Error messages are the engine's text, with no `<function>: l4factoidal:`
  prefix. A parse with an inferred format no longer appends "(format inferred
  as ...)" to the message; `err.formatInferred` and `err.format` say it.
- An unknown option key, an unknown format name, an `entail`, `output`,
  `version`, `owlClosure` mode, `rmlMap` source kind or `Dataset.closure`
  regime outside the engine's tables, and options that cannot be combined
  were a `TypeError`; each is now a `FactoidalError` (`option.unknown`,
  `format.unknown`, `option.invalid-value`, `regime.refused`,
  `option.conflict`) decided by the new engine op `apiCheck`. A `TypeError`
  stays only for an argument of the wrong JavaScript type.
- A method of a disposed `Dataset` was a `TypeError`; it is now the engine's
  `FactoidalError` with code `handle.disposed`. A closed `Store` is the same.
- `queryRaw` rejected with an `Error` whose message began "SPARQL query
  failed:" and which had `stderr`; it now rejects with the engine's
  `FactoidalError` (`query.syntax` with a position, or `query.failed`).
- File-system and IndexedDB failures (`openStore`, the delta log) are
  `FactoidalError` with code `host.io` and the original error as `cause`.
- `@factoidal/core/fn` `entail()` with an `x-ikl-*` regime rejects with code
  `regime.refused` and the message names `query`, the function that refuses.

Linked Web Storage kept in files, stage 1 (https://github.com/danbri/factoidal/issues/918;
design record `docs/designissues/2026-10-22-lws-storage-on-disk.md`), decided in
Lean (`L4Factoidal/LWS/Journal.lean`, `FileLayout.lean`):

- `factoidal lws-serve DIR --storage files` (config member `storage: "files"`,
  `listen({ storage: 'files' })`; the default stays `snapshot`): DIR holds one
  file per resource body under `bodies/`, a journal `lws-journal` with one
  record per change, and a metadata file `lws-files.json` that the journal is
  folded into when it passes max(1 MiB, the size of the metadata file). A
  write no longer rewrites the whole storage: a PUT into a storage of 1,000,
  2,000 and 4,000 resources took 2.70, 2.40 and 2.89 ms, against 42.6, 83.9 and
  170.4 ms with the snapshot (`tests/lws/scaling.mjs`, rows "storage").
- A journal record is valid only when it is complete and its SHA-256 matches;
  a torn last record is ignored at start (theorem `decodeFrames_torn`).
  Replaying the records of a sequence of steps gives the metadata of the store
  after them (`replay_records`, `persist_replay`).
- With `FACTOIDAL_LWS_KEY` every body file and journal record is sealed with
  ChaCha20-Poly1305 (HACL*), the file's own name in the associated data, and
  `lws-files.json` as the snapshot is.
- An existing `lws-state.json` is migrated at the first start in files mode and
  renamed to `lws-state.json.migrated`.
- New ops `lwsLoad` and `lwsPersist` (byte-region entry only): the engine names
  the files to read and gives every file operation and byte; the host
  (`lws/persist.mjs`) performs them. `tools/lws-touchstone.sh --storage files`.
- Stage 1 still holds the whole storage in memory; stage 2 (bodies read on GET,
  the metadata in an on-disk index) is an expected failure in
  `tests/lws/scaling.mjs` naming issue 918.

Linked Web Storage Search and Type Index Services (`lws10-index`, w3c/lws-protocol
`9a08ff65`; https://github.com/danbri/factoidal/issues/912), decided in Lean
(`L4Factoidal/LWS/TypeIndex.lean`, `Search.lean`):

- The storage description advertises a `TypeIndexService`
  (`GET /.well-known/lws-type-index`, a paged `TypeIndex`) and a
  `TypeSearchService` (`QUERY /.well-known/lws-type-search` with an
  `application/lws-query+json` filter in conjunctive normal form over `type`
  and indexed relations such as `describedby`; a paged ContainerPage).
  Option `typeIndex: false` of `listen`/`openLwsStorage` turns both off.
- Types come from the native class, from `Link: <T>; rel="type"` on POST and
  on `Prefer: set-linkset` PUT and PATCH, and from `rdf:type` in Turtle
  content up to 1 MiB. Such a `type` link was refused with 409 before; it is
  now a declared type and appears in the linkset document. A `type` link
  that names an LWS or LDP class is still refused with 409. A PUT or PATCH
  that applies `Prefer: set-linkset` answers `Preference-Applied: set-linkset`.
- The index is kept by the store on every write and rebuilt in one pass when
  a snapshot is opened. Answers, `totalItems` and the type index hold only
  what the requesting agent may read now. Theorems `ixSearch_eq_specSearch`
  and `searchAnswer_authorized`.

Linked Web Storage Access Requests and Grants (LWS core §Access Requests
and Grants, w3c/lws-protocol `9a08ff65`;
https://github.com/danbri/factoidal/issues/913), decided in Lean
(`L4Factoidal/LWS/AccessPolicy.lean`, `AccessGrants.lean`):

- The storage description advertises an `AccessRequestService`
  (`/.well-known/lws-access-requests/`) and an `AccessGrantService`
  (`/.well-known/lws-access-grants/`), each with `conformsTo`
  `https://www.w3.org/ns/lws#AccessProfile`. Both endpoints are LWS
  containers: GET lists (paged), POST of an `application/lws+json` document
  answers 201 with `Location`, GET and DELETE act on one member. Option
  `accessGrants: false` of `listen`/`openLwsStorage` turns both off.
- Any authenticated agent creates an access request; only the storage
  controller (`acl:Control` on the storage root) creates or revokes a grant.
  A document without `type`, `storage` (this storage), `access`, a policy
  `type` with `AccessPolicy`, `action` (`read`, `modify`, `create`,
  `delete`), `assignee`, or with a bad `inbox`, `target` or constraint,
  answers 400.
- A grant is part of the access policy beside Web Access Control: it permits
  exactly its actions on exactly its targets (a container grant does not
  reach the members) to its assignee (`foaf:Agent` for the public), when
  every constraint holds: `dateTime` (`eq`, `gt`, `gteq`, `lt`, `lteq`),
  `format` and `type` of the resource, `client` (the token's `client_id`)
  with `eq` or `isAnyOf`; `purpose` is accepted and no request satisfies it.
  A move needs `delete` of the resource and `create` in the destination.
  Notification subscriptions and deliveries, and the type index answers,
  see the same access. Theorems `grantsPermit_sound`,
  `policyPermits_excluded`, `recordPermits_expired`, `grantsPermit_revoke`,
  `grantAllows_acl`.
- A new grant is announced (one `Create` notification) to its `inbox` and
  to the inbox of each access request naming one of its assignees. Grants
  and requests are kept in the storage snapshot (member `access`).
- The storage controller hears of a new access request
  (https://github.com/danbri/factoidal/issues/920). Core §Access Requests and
  Grants: "When a new access request is submitted, the storage controller
  SHOULD be notified." The draft names no inbox for the controller, so this
  server's is configuration: `listen({ controllerInbox: URL })` or
  `factoidal lws-serve --controller-inbox URL`. When it is set, each new
  access request gives one `Create` notification there (signed, retried, as
  every delivery); when it is not set, nothing is sent. An inbox that is not
  `http` or `https` stops the start.

Linked Web Storage moves and notifications, three more rules
(w3c/lws-protocol `9a08ff65`), decided in Lean:

- 301 at the previous identifiers of a moved resource
  (https://github.com/danbri/factoidal/issues/914;
  `L4Factoidal/LWS/MoveRedirect.lean`). §Moving Resources: "Such a server
  SHOULD respond to subsequent requests on the previous identifiers of the
  resource and of its auxiliary resources with 301 Moved Permanently,
  including a `Location` header field pointing at the new identifier." After
  a move, a request to the old path of the resource, of each descendant of a
  moved container, of its `.acl` and `.meta` and of its `?linkset` answers
  301 with the new IRI, when the same request at the new path would be
  authorized (§Privacy Considerations, "Redirects": "Servers SHOULD apply the
  same access control to such responses as to the moved resource itself");
  otherwise the old path answers as before. A chain of moves answers the
  current path. The table holds at most `redirectsMax` pairs (default 256,
  `lws-serve --redirects-max N`), is kept in the snapshot (member `moved`),
  and loses a pair when a new resource is created at its old path or the
  moved resource is deleted. Theorems `redirect_current`, `after_ok`,
  `redirect_after_move`.
- A webhook inbox that names this server under another host name, an IP
  address or `localhost`, at its port, is refused with 400
  (https://github.com/danbri/factoidal/issues/915;
  `L4Factoidal/LWS/InboxGuard.lean`). The engine compares the inbox
  authority with the base IRI, the bound address and the interface
  addresses; for a host name it answers `lwsStep` with `resolve: {host}`, the
  host resolves the name and steps the request again with `resolved`. The
  host passes `listen: {address, port, addresses}` to `lwsOpen`.
- A delivery rate limit per subscription (issue 915; the webhook suite:
  "Rate limiting and endpoint verification are suggested to prevent abuse of
  the subscription mechanism"): at most `deliveryLimit` deliveries (default
  10) in a window of `deliveryWindow` seconds (default 60;
  `lws-serve --delivery-limit N --delivery-window S`; `deliveryLimit: 0`
  turns it off). The activities over the limit wait and go, when the window
  ends, in one envelope with an `activity` array (core §Batching
  Notifications). An answer may carry `wake: SECONDS`; the host then calls
  the new op `lwsFlush`. Theorem `admits_le`: at most `deliveryLimit`
  deliveries per subscription in one window. Endpoint verification: the
  drafts define no procedure (no request, no challenge, no expected answer),
  so there is no behaviour to implement.

Linked Web Storage, three rules of the editor's draft (w3c/lws-protocol
`9a08ff65`, 2026-10-19), all decided in Lean:

- Container pagination (§LWS Media Type, Pagination;
  https://github.com/danbri/factoidal/issues/887). A container with more
  than `pageSize` members (option of `listen`/`openLwsStorage`, default 100,
  0 turns it off) answers in pages: `Link` relations `first`, `last`, `next`
  (not on the last page) and `prev` (not on the first page), page URIs
  `CONTAINER?page=N`, `totalItems` over the full membership, one `ETag` per
  page. Members are listed in increasing path order, each once (theorem
  `pageItems_concat`).
- Client-managed links (§Metadata, §Update Resource;
  https://github.com/danbri/factoidal/issues/888): `Link` with
  `Prefer: set-linkset` on PUT (replace) and PATCH (add), `Link` on POST, and
  JSON Patch or PUT of `application/linkset+json` on `PATH?linkset`.
  Server-managed relations (`linkset`, `type`, `format`, `size`, `modified`,
  `up`, `items`, `lws#storage`) answer 409; a malformed link answers 400.
  Client links are kept in the storage snapshot.
- Notifications (§Notifications and the webhook notification suite
  `lws10-notifications-webhook`;
  https://github.com/danbri/factoidal/issues/890). The storage description
  advertises a `NotificationService` (`subscriptionType`
  `["WebhookSubscription"]`, endpoint `/.well-known/lws-subscriptions/`) and
  an Ed25519 `JsonWebKey` verification method. An authenticated POST of a
  `WebhookSubscription` (`topic`, `inbox`, optional `expires`) answers 201;
  each topic must be readable by the agent (403 otherwise). Every successful
  write gives Activity Streams 2.0 `Create` (with `target`), `Update` or
  `Delete` (with `origin`) activities, sent only to subscribers who may read
  the resource at that time, as an `application/lws+json` POST to the inbox,
  signed with HTTP Message Signatures (RFC 9421) and `Content-Digest`
  (RFC 9530). The endpoint lists the agent's subscriptions; GET and DELETE
  manage one. A delivery answered 5xx, 408, 425, 429 or not at all is tried
  up to three times; 410 or three failed deliveries deactivate the
  subscription. Subscriptions and the signing key are kept in the storage
  snapshot. The host makes the requests the engine names and reports each
  status to the new op `lwsDelivered`; `listen`/`openLwsStorage` take
  `notifications: false` to turn it off.
- Moving resources (§Moving Resources;
  https://github.com/danbri/factoidal/issues/914). The storage description
  describes a `MoveResource` capability (`appliesTo` DataResource and
  Container, `preservesIdentifier` false). A JSON Patch (or PUT) of a
  resource's linkset that changes its `up` link moves it to that container,
  with its descendants when it is a container, in one step: the answer is
  200 with the new linkset and `Content-Location`, both containers get a new
  ETag, and a subscriber hears one `Move` activity (`origin`, `target`). A
  destination that is missing or not a container, a cycle, the storage
  root, a name already taken, another storage or a removed `up` link is
  409. The agent needs the delete of every moved resource and the create in
  the destination. `listen`/`openLwsStorage` take `moves: false` to turn it
  off. Theorem `move_tree`: a move keeps the containment hierarchy a tree.
- Three server options, each off by default and decided in Lean
  configuration, so that every Touchstone test that one of our
  configurations can satisfy runs (`tools/lws-touchstone.sh --config all`):
  `lws-serve --moves all|data|off` (`moves: "data"` describes `appliesTo`
  `[DataResource]` and answers a change of a container's `up` link with 409;
  `"off"` describes no `MoveResource`), `--no-linkset-put` (`linksetPut:
  false`: a linkset's `Allow` leaves out PUT and a PUT answers 405 with
  `Allow`, as lws10-core §Metadata requires when PUT is not advertised) and
  `--paginate-always` (`paginateAlways: true`: a container listing that fits
  on one page is still one paginated page, with `rel="first"` and
  `rel="last"` and no `rel="next"` or `rel="prev"`). An unknown `moves`
  value stops the start.
- Fixed: on a paginated container, `If-Match` with the `ETag` of its first
  page (which a GET of the container URI answers) failed with 412; the
  first page's tags are now current tags of the container.

Encryption at rest of the LWS and Solid storage snapshot, off by default
(https://github.com/danbri/factoidal/issues/921; owner, 2026-10-21: "Yes env
var please. Again off by default but good to show we can."):

- When the environment variable `FACTOIDAL_LWS_KEY` holds a 32-byte key (64
  hex digits or base64url), `lws-serve` and `solid-serve` write
  `DIR/lws-state.json` as format `lws-snapshot-sealed-1`: format id, cipher
  id `chacha20-poly1305`, key id (first 8 bytes of SHA-256 of the key), a
  12-byte nonce new for every write, and the ChaCha20-Poly1305 (RFC 8439,
  HACL*) ciphertext of the snapshot, with the header as associated data.
  `listen`/`openLwsStorage`/`openSolidStorage` take `storageKey` (text, or
  `null` to read no key).
- At start the file is authenticated before use. A wrong key, a changed or
  truncated file, a clear-text file with the variable set and a sealed file
  without it each stop the start with a one-line message (exit 1). With the
  variable unset, behaviour is unchanged.
- It protects the file on disk only: not the memory of a running server, not
  the key in its environment, not the answers to clients.
- Decided in Lean (`L4Factoidal/LWS/SnapshotSeal.lean`), with theorems over
  any AEAD with RFC 8439 correctness (`unsealDoc_sealDoc`,
  `unsealDoc_authenticated`, `unsealDoc_wrongKey`, ...). `lwsSnapshot` and
  `solidSnapshot` take an optional second argument `{"nonce":…}`.
- Cost with a key (2026-10-21, about 1,050 resources): a write takes about
  2.7 times as long (133 to 143 ms against 49 to 54 ms), the file is 1.33
  times larger, a restart about 2.1 times as long.

### Breaking changes

- The storage description has a second service, `NotificationService`, and
  `verificationMethod` and `authentication` members; its `ETag` is a digest
  of the document.
- A container listing is in increasing path order. Before, it was in the
  order of the store (newest write first).
- A container with more than 100 members returns only its first 100 members
  unless `pageSize` is set; follow `rel="next"`.
- PUT on a linkset resource replaces the client links. Before, it answered
  405.

### Unstable

- ANTICIPATORY AND UNSTABLE, off by default: a type search results resource
  (https://github.com/danbri/factoidal/issues/922). With
  `listen({ searchResults: true })` or `factoidal lws-serve
  --unstable-search-results`, a QUERY answer of the Type Search Service by an
  authenticated agent carries `Content-Location` naming
  `/.well-known/lws-type-search/results/<id>` (RFC 10008 section 2.3).
  lws10-index defines no such resource; its path, lifetime, snapshot member
  and behaviour are likely to change. A GET by the same agent and client lists
  the QUERY's results that a new QUERY would still answer (paged, filtered by
  current read access); anyone else gets 404; after `searchResultsTtl`
  (600 s) 410. The storage description marks it with the extension member
  `https://github.com/danbri/factoidal/issues/922#unstableResultsResource`.
  `lwsStep` request documents may carry `random` (16 bytes, base64); the LWS
  host sends it with every request. Decided in Lean
  (`L4Factoidal/LWS/SearchResults.lean`).
- Off by default: Merkle hashes of the LWS storage
  (https://github.com/danbri/factoidal/issues/919; owner, 2026-10-21: "As an
  optional, probably default off until we settle on stronger motivating
  usecase but good to have the fundamentals there"). With
  `listen({ merkle: true })` or `factoidal lws-serve --merkle`: a GET or HEAD
  of a resource carries `Repr-Digest: sha-256=:<base64>:` (RFC 9530, SHA-256
  of the stored bytes, HACL*); a container listing carries
  `Factoidal-Merkle-Root` and the member
  `https://github.com/danbri/factoidal/issues/919#merkleRoot` (a Merkle digest
  over its members and their digests); the storage description carries
  `https://github.com/danbri/factoidal/issues/919#storageMerkleRoot`. Under
  authorization the roots go to the storage controller only. Entity tags do
  not change. The hashes are kept by the store on every write, delete and
  move (only the containers above the change are recomputed) and rebuilt when
  a storage is opened; no hash is in the snapshot. Decided in Lean
  (`L4Factoidal/LWS/Merkle.lean`, `MerkleHttp.lean`), with theorems
  `MkState.dig_eq_recompute` (the kept digests equal a recomputation from the
  store) and `change_reaches_ancestor` (a change reaches every container
  above it, with collision-freedom of SHA-256 as a stated hypothesis).
  Cost (2026-10-21, wasm in Node): a write into a container of 2,000 members
  takes about 6.3 ms with the option on against 0.9 ms off (linear in the
  members of each container above the write); a reopen of 2,000 resources
  with the hashes rebuilt takes 246 ms.

### Performance

- LWS and Solid PUT and GET of a large body
  (https://github.com/danbri/factoidal/issues/903): one 100,000-triple
  N-Triples body (7.7 MB) took about 17 s to PUT and the GET stopped the
  engine with out of memory; now the PUT takes 85 ms and the GET 40 ms
  (`npm run test:costs`). The cause was the FNV-1a digest of the entity tag,
  computed in `Nat`: on wasm32 each byte made heap numbers. It now runs in
  `UInt32` (theorem `fnv1a32_eq_spec`: same value as the `Nat` definition).
  Peak memory of the 100,000-triple PUT and GET fell from 2,640 MiB to
  288 MiB. Scaling check: `node tests/lws/scaling.mjs`.

### Fixed

Seven defects of `lws-serve` that the Touchstone LWS conformance harness found
(https://github.com/danbri/factoidal/issues/911; record:
`docs/designissues/2026-10-21-lws-touchstone-run.md`). All are decided in
Lean (`formal/lean4/L4Factoidal/LWS/`):

- A POST or PUT with no content and no `Content-Type` is accepted
  (`Operations.writeMediaType`). Before, it answered 400, so the draft's own
  container-creation example (`POST`, `Content-Length: 0`, the
  `lws#Container` type link) failed. An empty data resource made this way
  has type `application/octet-stream`. Content without `Content-Type` still
  answers 400.
- The Turtle form of a container uses `http://schema.org/size`, as the
  `application/lws+json` context and the core draft's examples do. Before,
  it used `https://schema.org/size`, so the two forms were not RDF
  isomorphic. The WG's `lws10-vocab/vocabulary.yml` declares
  `https://schema.org/`; the conflict is recorded in `Binding.containerTurtle`.
- A container's `ETag` carries the FNV-1a digest of its listing in the
  negotiated media type (`Binding.containerTag`). Before, it was the
  container's clock only, and a host with a real clock sets the clock to
  the current second, so two changes in one second gave one strong tag.
  `Last-Modified` is unchanged.
- The `lws#storage` link of a 401 and the default token audience are the
  storage description IRI `<base>.well-known/lws-storage`, the IRI every
  other response links and the description's `id` (`Authorization.storageIri`).
  Before, both were the storage root `<base>`.
- `If-Unmodified-Since` is evaluated for every method (412 when the resource
  changed after the date), and `If-Modified-Since` and `If-Unmodified-Since`
  are compared as instants in all three HTTP-date formats of RFC 9110
  §5.6.7 (`HttpDate.parseHttpDate`; theorem `unixOfCivil_civilOfUnix`).
  Before, `If-Unmodified-Since` was ignored and `If-Modified-Since` matched
  only the exact `Last-Modified` text.
- A POST names its new resource with the first free name of the hint (or
  `res<clock>`), `-1`, `-2`, ... (`Operations.childPathFor`, theorem
  `childPathFor_fresh`). Before, a clash got the clock as its one suffix,
  and under a real clock the third POST to one container in one second
  REPLACED the second resource.
- The Turtle form of a container gives a contained container no
  `dcterms:modified`: the `application/lws+json` context defines
  `modified` for a DataResource only, so the JSON item's `modified` of a
  container is no triple, and the two forms must be RDF isomorphic.
- `factoidal lws-serve --page-size N` passes `N` to the engine's
  `pageSize`.
- Result: Touchstone (221 tests) runs with no failure, open 70 pass, 0
  fail, 151 inapplicable; with authorization 146 pass, 0 fail, 75
  inapplicable.

Breaking: an LWS access token must name the storage description IRI in
`aud` (or the `--audience` given). A token for the storage root IRI is now
refused with 401 `invalid_token`.

## 0.11.0 — 2026-10-21

No RDF, SPARQL, datatype or IRI decision is made in JavaScript any more
(https://github.com/danbri/factoidal/issues/894; owner, 2026-10-21: "The ja
leak fix is p0"). The engine parses, writes, escapes, compares and chooses
datatypes; the JavaScript copies term components and calls ops.
`tools/host-purity-lint.sh` group 3 scans the npm and hub JavaScript for RDF
syntax and runs in `npm test`.

### Breaking changes

These shapes could not be kept:

- `shexValidate` and `Dataset.validateShex`: a focus or shape given as a
  string is read as one RDF 1.2 N-Triples term (`'<http://…>'` or `'_:b'`);
  a bare IRI string is refused. Every API that takes a term as a string
  now reads it through one engine reader (`TermJson.readTermString`), so
  `_:x` is always a blank node and `<…>` always an IRI.
- `graphs()` returns `[NamedNode|BlankNode, Dataset]` pairs, not
  `[string, Dataset]`, so an IRI graph and a blank-node graph with the same
  text are never confused.
- A literal with a language and a direction has datatype
  `rdf:dirLangString` (RDF 1.2 Concepts; RDF/JS Data Model); before, the
  RDF/JS default gave `rdf:langString`.

- `factoidal lws-serve` and `@factoidal/core/lws` enforce storage-server
  authorization from the LWS editor's draft (401 with
  `WWW-Authenticate: Bearer resource_metadata`, the RFC 9728 metadata
  document, Bearer JWT access tokens checked for signature, `iss`, `aud`,
  `exp`, `nbf` and `iat`, then Web Access Control). `lws-serve` needs
  `--issuer IRI`, `--auth-config FILE` or, for development only,
  `--insecure-no-auth`; `listen()` with neither `auth` nor
  `insecureNoAuth` serves only what the ACLs give to the public. New op
  `lwsFetched`. https://github.com/danbri/factoidal/issues/886

- The N-Quads text functions of `@factoidal/core/rdfjs` (`nquadsToQuads`,
  `nquadsLineToQuad`, `quadsToNQuads`, `quadToNQuads`, `termToNQuads`,
  `DatasetCore.fromNQuads`, `DatasetCore.prototype.toNQuads`) call the engine.
  They throw until the engine is loaded: `await ready()` (new) or any other
  `@factoidal/core` call first. `nquadsToQuads` now rejects a line the
  N-Quads grammar rejects (before, `<http://e/a b>` was read as an IRI), and
  the writers escape as the engine's canonical N-Triples form does (before,
  `\b`, `\f` and other control characters were written raw).
- A JavaScript number answered by a registered extension function becomes
  `xsd:integer` only for an integer within ±(2^53 − 1); every other number is
  an `xsd:double` in the XSD 1.1 canonical form (`1e21` is `"1.0E21"`, before
  `"1e+21"^^xsd:integer`; `0.1` is `"1.0E-1"`, before `"0.1"`). `NaN`,
  `Infinity` and `-Infinity` answer `"NaN"`, `"INF"`, `"-INF"`; before they
  were the §17.6 error. A `bigint` answers `xsd:integer`
  (`L4Factoidal.XSD.JsValue.jsLiteral`).
- `queryHdt` answers a Dataset for CONSTRUCT and DESCRIBE; before it threw a
  TypeError chosen by a regular expression over the query text.
- `Literal` has a `direction` member (`''`, `'ltr'`, `'rtl'`), and a
  directional language-tagged string from the engine keeps its direction and
  its `rdf:dirLangString` datatype; `equals` compares it.

### New

- `isomorphic(a, b)`: dataset isomorphism by the engine
  (`Dataset.isomorphicOutcome`, blank nodes in triple terms included).
  `@factoidal/core/fn`'s `equals` uses it.
- `fromQuads(quads)`: a Dataset from RDF/JS quads, sent as term components.
- `ready()`: load the engine. `engineTables()`: the engine's format,
  regime, query-output and pack-syntax name tables.
- Ops (formal/lean4/Wasm/Ops/Handles.lean): `datasetQuadsJson`,
  `datasetAddQuadsJson`, `datasetDeleteQuadsJson`, `datasetFromQuadsJson`,
  `datasetGraphNames`, `datasetGraphAsDefault`, `datasetIsomorphic`,
  `parseQuadsJson`, `quadsToNQuads`, `termsToNTriples`, `resolveIri`,
  `queryForm`, `engineTables`; `datasetMatch`/`datasetMatchCount` take term
  objects. Theorems: `TermJson.decodeTerm_encodeTerm`,
  `TermJson.decodeQuad_encodeQuad`, `TermJson.mem_quadList_default`,
  `TermJson.mem_quadList_named`, `TermJson.toCanonicalNQuads_eq_quadList`,
  `TermJson.quadPage_append`, `XSD.JsValue.doubleLexical_inLexicalSpace`,
  `XSD.JsValue.integerLexical_inLexicalSpace`,
  `XSD.JsValue.jsLiteral_number_double`, `XSD.JsValue.jsLiteral_number_integer`.

### Added

- An extension function may answer an exact term: an RDF/JS term
  (Literal, NamedNode, BlankNode, or a Quad as an RDF 1.2 triple term), or
  `{value, datatype}`, or `{value, language, direction?}`. The lexical form
  and the datatype IRI are kept as given, ill-typed literals included (RDF
  1.1 Concepts §3.3). The engine checks only what RDF requires: absolute
  IRIs, a well-formed BCP 47 language tag, direction `ltr` or `rtl`; a term
  that fails is the §17.6 error for that call. A plain JS number still gets
  its datatype from `jsLiteral`. Theorem `TermJson.extAnswerJson_encodeTerm`:
  an app-supplied term is the answer, unchanged.

### Performance

- Dataset iteration reads the quads from the engine as one byte region (op
  `datasetQuadsBin`: a term table in the delta-log v2 term codec and four
  u32 indices per quad), decoded in JavaScript with `DataView` and
  `TextDecoder`. 60,000 quads: 178–205 ms under load, against 214–280 ms in
  0.10.0 and about the time of the N-Quads writer op in the same run.
  Theorems `decodeBin_quadsBin` and `quadsBin_binSpec`
  (`formal/lean4/L4Factoidal/RDF/QuadsBinTheorems.lean`) prove the region
  reads back as exactly the dataset's quads, so no run-time check is made.
  https://github.com/danbri/factoidal/issues/900

### Fixed

- `graphs()` (both APIs) no longer merges an IRI graph and a blank-node graph
  whose strings are equal.
- `Dataset` iteration builds its quads from the engine's term objects; it no
  longer parses N-Quads text in JavaScript.
- The Solid client resolves a relative target against `baseIri` by RFC 3986
  §5.2 (op `resolveIri`); before it concatenated strings.
- `factoidal query` table cells and `factoidal inspect` graph names are the
  engine's canonical N-Triples forms (escaped); `factoidal pack` reads its
  suffix table from the engine and detects the syntax of a file with an
  unknown suffix from its content.

## 0.10.0 — 2026-10-21

### Breaking changes

One wasm carries every capability (owner, 2026-10-20: "all this stuff goes
into a single mod we call Factoidal/core and a dingle wasm"):

- The duplicate smaller wasm (`l4-assets/l4factoidal-core.{wasm,mjs,js}`) and
  its `./core` and `./core-browser` subpaths are gone. `l4factoidal.wasm`
  serves every function of the package; import `@factoidal/core`.
  `l4-assets/version.json` has no `coreWasmSha256`/`coreWasmBytes`.
- No demonstration triples ship (owner: "All the CLIs are still bundled i
  just didn't want any actual demo triples cluttering the file"): the
  4,434-triple `sample-store/` directory is gone. `factoidal sample-store
  [DIR]` and `sampleStorePath([dir])` now pack 15 triples held in
  `sample-store.mjs` into a store under DIR or the temporary directory and
  return its path; `sampleStoreFacts` describes that store.
- The demonstration functions `matrixDeterminant`, `matrixScalarProduct`,
  `matrixVectorProduct`, `matrixOuterProduct`, `sigmoidPoints` and
  `sigmoidFormulaMathml` (and `capabilities().matrix`/`.sigmoid`) left the
  JavaScript API, `@factoidal/core/fn` and the types. The Lean ops stay and
  answer through `loadEngine().call(op, args)`.

One `Dataset` class whose data stays in the engine
(https://github.com/danbri/factoidal/issues/882 item 1):

- `Dataset` is a handle into the engine's dataset store; it no longer holds
  N-Quads text. `new Dataset(...)` and `Dataset.fromNQuads(...)` are gone:
  make one with `parse`, `openDataset` or another producer. It still implements RDF/JS DatasetCore:
  `add`, `delete`, `has` and `match` run in the engine (`match` and `has` use
  its indexes; `match` answers a new Dataset). The in-memory RDF/JS DatasetCore is
  `DatasetCore` in `@factoidal/core/rdfjs` (that subpath no longer exports
  `Dataset`).
- `DatasetHandle` is a deprecated alias of `Dataset` (removed in 0.11.0).
  `handle.close()`, `handle.closed` and `handle.toDataset()` are replaced by
  `dispose()`, `disposed` and the Dataset itself. Using a disposed Dataset
  throws a `TypeError`.
- `openDataset` answers a `Dataset` (a Dataset argument is cloned).
- `coreRdfsClosure`/`rhoDfClosure` and `rdfsPlusClosure` answer a `Dataset`
  (before: `{ok, ntriples}` and `{ok, ntriples, rounds}`; `rounds` is gone).
  `fn.coreRdfsClosure` and `fn.rdfsPlusClosure` drop `rounds` too.
- Text input with no `format` is no longer read as Turtle: the engine infers
  the format (op `detectFormat`: JSON-LD, RDF/XML, TriG or Turtle, in RDF
  1.2 mode) and reports it in `dataset.format` / `dataset.formatInferred`, or
  in the error message. N-Quads is never inferred; name it.
- Every function throws a `TypeError` for an unknown option key.
- `update(dataset, text)` answers a new Dataset and leaves its argument
  unchanged (as before); `dataset.update(text)` changes it in place.
- `fn.toDataset` answers a DatasetCore; `fn.fromDataset` takes a `Dataset`
  or a DatasetCore.

### New

- `Dataset` methods: `query` (with `entail` and `output`: SPARQL results
  JSON, XML, CSV, TSV), `update`, `validateShacl`, `validateShex`,
  `closure(regime)`, `canonicalize`, `serialize({format, version})`,
  `toString(format)`, `clone`, `has`, `match`, lazy RDF/JS quad iteration,
  `dispose`, `[Symbol.dispose]`; a `FinalizationRegistry` releases a
  collected Dataset.
- `serialize` writes every writer the engine has: N-Quads, N-Triples,
  Turtle, TriG, RDF/XML, JSON-LD, RDFC-1.0 canonical N-Quads, each with
  `version: '1.1'` (refuses RDF 1.2 terms) or `'1.2'`. `formats()` gives the
  engine's list; the README table is generated from it. Writers the engine
  lacks: https://github.com/danbri/factoidal/issues/883.
- `closure(data, regime)`.
- Engine ops (Lean, `Wasm/Ops/Handles.lean`, `Wasm/Ops/DatasetFull.lean`):
  `datasetClone`, `datasetCanonicalize`, `datasetClosure`,
  `datasetShaclValidate`, `datasetQueryRaw`, `datasetFormats`,
  `detectFormat`, `datasetFromCsvw`, `datasetFromRml`, `datasetFromJsonLd`,
  `datasetToJsonLd`, `datasetShexValidate`, `datasetRifEval`; and
  `datasetSerialize` writes N-Triples, TriG, RDF/XML and RDFC-1.0.
- Every example in README.md and API.md is executed by
  `test/doc-examples.test.mjs`.

### Other changes

- The README is a short summary: what the package is, a usage example, the
  JavaScript API and command list, the specifications covered with test
  scores and their sources, and measured strengths and gaps. The previous
  README is `API.md` in the repository (not in the tarball).
- New pure functions over engine ops that had no JavaScript function:
  `aeadSeal`, `aeadOpen` (ChaCha20-Poly1305, RFC 8439), `hpkeSeal`,
  `hpkeOpen` (RFC 9180 base mode), `proofCheck`, `proofInspect` (FPP0 proof
  bundles), `canonicalizeNQuads` and `normalizeNQuads` (N-Quads text in, text
  out). Tests: `test/pure-and-serve.test.mjs`.
- New `serveStore(root, {port, host})`: the `factoidal serve` SPARQL 1.1
  Protocol server as a function, `{url, port, close()}`. Node only.
- `factoidal serve --file DATA /ds`, the `fuseki-server --file` form, and
  the Fuseki service names `/ds/query`, `/ds/update` and `/ds/get` beside
  `/ds/sparql` (decided in `StoreEndpoint.lean`). Record and gaps:
  `docs/fuseki-replacement.md`; tests `test/fuseki-compat.test.mjs`. W3C live
  protocol run: 50 pass, 0 fail (out of 50).
- The wasm is rebuilt from `main`; the package carries the Lean 4 engine only.
  Package suite: 432 pass, 0 fail (out of 432); 4 of them are expected
  failures naming issues 829, 830 and 831.
- Removed: the 0.9.x subpath aliases `@factoidal/core/l4` and
  `@factoidal/core/l4-core` (files `l4.js`, `l4.d.ts`, `l4-core.js`,
  `l4-core.d.ts`), as announced in 0.9.0. Import `@factoidal/core`; the
  low-level engine handle is `loadEngine()`.
- `l4-assets/version.json` is written at release from the
  `danbri/factoidal-builds` release that built the wasm
  (`tools/fetch-builds.sh --set web`): source commit, build time, sha256 and
  size of both wasm files, and the engine's own version. The committed file
  is a placeholder. `factoidal version` prints the stamp and the loaded
  engine's `version()`, and exits 1 when the stamped sha256 differs from the
  installed wasm.
- RDF 1.2 format tags `turtle12`, `ntriples12`, `nquads12`, `trig12` are in
  the `DataFormat` type.
- Includes the entries listed under "Unreleased" below.

## Unreleased (included in 0.10.0)

- **The durable update log in the browser, on the Lean engine**
  ([issue 728](https://github.com/danbri/factoidal/issues/728); hub post 18).
  `deltaLogOpen`, `deltaLogAppend`, `deltaLogReadAllHex`, `deltaLogMerge`,
  `deltaLogDestroy` and `_deltaLogCorruptLastForTest` are back, with the names
  and result shapes of the F\* browser entry before 0.9.0, and
  `deltaLogInspect` and the capability `deltaLog` are new. One record per
  update, in the DLB1 format of the store's delta log; the engine ops
  `deltaLogEncode`, `deltaLogDecode` and `deltaLogMerge` make every decision
  about the bytes (checksums, a torn last record, merge on read), with
  theorems in `formal/lean4/L4Factoidal/Storage/BrowserLogTheorems.lean`.
  The browser entries keep the records in IndexedDB; the Node entries keep
  them in the memory of the process. A record that does not verify, and
  every record after it, is not applied.

- **SPARQL `SERVICE` failures inside `EXISTS` and under an outer `SILENT`**
  ([issue 735](https://github.com/danbri/factoidal/issues/735); SPARQL 1.1
  Federated Query §2.3 and §3.2). A failed `SERVICE` call without `SILENT`
  inside `EXISTS` or `NOT EXISTS` (in `FILTER`, `BIND`, an `OPTIONAL`
  condition, `HAVING`, `ORDER BY` or a `SELECT` expression) now fails the
  query, as the same call in a graph pattern does. A failed `SERVICE` call
  nested in the body of an outer `SERVICE SILENT` is a failure of the outer
  call, so the outer call gives one solution with no bindings; without
  `SILENT` on the outer call the query fails. The two expected-failure cases
  in `test/l4-parity.test.js` are now assertions.

- **`factoidal serve STORE --port N`: a SPARQL 1.1 endpoint over an activated
  store** ([issue 669](https://github.com/danbri/factoidal/issues/669), step
  1). SPARQL 1.1 Protocol query and update at `/sparql`, the Service
  Description on a GET there with no query string, and the Graph Store HTTP
  Protocol at `/data`. An update or a Graph Store write is appended to the
  generation's delta log as one batch, synced, before it is answered. The
  request framing, routing, status codes, negotiation and the delta-log batch
  are decided by the engine (`storeServeKeys`, `storeServeOpen`,
  `storeServeRequest`, `storeServeCommit`, `storeServeClose`); `bin/serve.mjs`
  moves bytes. W3C protocol, graph-store and service-description tests over
  a live socket: 50 pass, 0 fail (out of 50). Open gap: a quad generation's
  delta log is not replayed by the native quad reader
  ([issue 770](https://github.com/danbri/factoidal/issues/770)).
- **`@factoidal/core/core`: the core engine** ([issue 713](https://github.com/danbri/factoidal/issues/713),
  stage 4). `l4factoidal-core.wasm` (5.68 MB, 1.07 MB with gzip; the full
  engine is 10.54 MB, 2.07 MB) serves parse and serialize (Turtle, TriG,
  N-Triples, N-Quads, RDF/XML, lenient), SPARQL 1.1 and 1.2 query and update
  over text and dataset handles, canonicalization, the RDFS and OWL 2 RL
  closures and SHACL. The entry has the same exports as `.`; a function
  outside that subset rejects naming `@factoidal/core`, and
  `capabilities().profile` is `'core'` (`'full'` on the other entries).
  Files: `core.mjs`, `core.js`, `core-browser.js`, `core.d.ts`,
  `core-browser.d.ts`, `l4-assets/l4factoidal-core.{js,mjs,wasm}`.
- A SELECT of more than about 11,000 solutions, and `canonicalize()` of more
  than about 20,000 blank-node quads, no longer fail under Node's default
  stack with "Maximum call stack size exceeded". Four functions of the Lean
  library recursed once per row or per quad (`SPARQL.numberRows`,
  `SPARQL.rowsJoined`, `RDF.Canonical.collapseKeyedQQuads`, `dedupAdj`);
  each now compiles to an accumulator form proved equal to it. The Results
  JSON writer had also copied the rest of the document once per row.
- `NOW()` is bound ([issue 743](https://github.com/danbri/factoidal/issues/743)).
  Through `query()`, `update()`, dataset handles, the entailment path,
  `queryHdt()` and the store queries, SPARQL `NOW()` answered an error and left
  its variable unbound (W3C `functions/now01.rq` answered `false`). The engine
  now reads the system clock once per query or update and gives every `NOW()` of
  that execution the same `xsd:dateTime` value in UTC (SPARQL 1.1 §17.4.5.1).
  The wasm modules grow by about 82 KB (full) and 89 KB (core).
- The pure dispatch entries take the instant of `NOW()` as an optional last
  argument ([issue 748](https://github.com/danbri/factoidal/issues/748)).
  `call` and `callBlob` read no clock, so a host that uses them got an error
  for `NOW()`. `queryDataset` and `updateDataset` (fourth, after the base IRI),
  `queryRaw` and `storeQuery` (fourth) and `queryHdt` (second) now accept an
  `xsd:dateTime` lexical form such as `2026-10-10T12:34:56Z`; an empty string
  means none, and a text that is not a dateTime lexical form is an error. Hosts
  that pass fewer arguments do not change. `callIO` and `callBlobIO` still read
  the clock themselves.
- `Dataset` (`./rdfjs`) adds and looks up a quad in constant time. It
  scanned every quad it held, so `parse()` of 12,000 quads spent 3.1 s
  building the result; it now takes 0.35 s.

## 0.9.0 — 2026-10-10

**One engine: the Lean 4 build.** ([issue 713](https://github.com/danbri/factoidal/issues/713),
stage 3.) Owner, 2026-10-10: "We should make the main module Lean4-based.
Private builds might compare this with F\* (or indeed different wasms from
different toolchains)." The main entry (`.`: `index.js`, `index.mjs`),
`./api`, `./fn` and `./browser` now load the Lean 4 library `L4Factoidal`
compiled to WebAssembly (`l4-assets/`). Every function is a dispatch op of
that module behind the typed wrapper the F\* engine had, with the same
signatures and result shapes except where the list below says otherwise.

Removed, with no replacement shim (there are no users):

- the F\* bundles (`factoidal.js`, `factoidal.wasm.js`,
  `factoidal-npm-entry*.js` and their wasm assets) and the entry points
  that loaded them: `./wasm`, `./lite`, `./browser-wasm`, `./select`, and the
  `./factoidal*.js` subpaths. The F\* bundles stay build artifacts of
  `danbri/factoidal-builds`, for private comparison builds:
  `tests/engine-compare/run.sh PATH/TO/factoidal-npm-entry.js`.
- `hacl-wasm/` and `hacl-init.js`: Ed25519 is HACL\*'s C code compiled into
  the Lean wasm module, SHA-256 is the Lean hash, and there is no
  initialisation step.
- the COTTAS functions `openCottas`, `queryCottas`, `closeCottas` and
  `toCottas` (on the main entry and on `./fn`), and the browser delta log
  (`deltaLogOpen` ... `deltaLogDestroy`), which wrote COTTAS batches. The
  owner ruled the F\* COTTAS store essentially unused
  ([issue 566](https://github.com/danbri/factoidal/issues/566)). The
  Lean persisted store replaces them (below); its update path in JavaScript
  is [issue 641](https://github.com/danbri/factoidal/issues/641).
- the F\* `version.json` with its claims block. `l4-assets/version.json` is
  the engine's provenance.

New:

- **The persisted store on the main entry**: `openStore(source, options)`
  answers a `Store` (a store handle inside the engine: every artifact
  verified against its manifest's SHA-256 once, then queried from the
  retained blocks), `queryStore(source, sparql)`, `listStores()`, and
  `sampleStorePath()` / `sampleStoreFacts`. `source` is a collection root
  path (Node) or a reader function `(path) => bytes`, which is how a page
  reads a store over `fetch()`.
- `shaclValidate` and `shexValidate` on the Lean engine (ops of
  `formal/lean4/Wasm/Ops/Validate.lean`): SHACL Core, SHACL-SPARQL and SHACL
  1.2 node expressions; ShExJ or ShExC schemas. `shexValidate` answers a
  boolean (the F\* engine answered `null` outside its decidable fragment).
- SPARQL 1.2 queries: `query(data, q, {sparql12: true})` and
  `handle.query(q, {sparql12: true})` (ops `queryDataset12`,
  `datasetQuery12`): triple-term patterns, reified triples, annotations,
  `TRIPLE`/`isTRIPLE`/`SUBJECT`/`PREDICATE`/`OBJECT`.
- `query(data, q, {entail})` with `RDFS`, `OWL-RL`, `x-rdfscore` or
  `x-rdfsplus` runs in the engine (op `queryRaw`): the default graph is
  closed under the regime, then the query is answered. SELECT, ASK,
  CONSTRUCT and DESCRIBE.
- `loadEngine()`: the low-level engine handle (`call(op, args)`), for the
  dispatch ops the typed layer does not wrap.
- Common Logic: `clParse`, `clSerialize`, `clAlphaNorm`, `clNormalize` on the
  main entry (they were on `./l4-core` only).
- `browser.js` loads the wasm with `fetch` and
  `WebAssembly.instantiateStreaming`; `setAssetsUrl()` names another
  directory for the engine's three files.
- `parse(text, {lenient: true})` (op `parseDocument`,
  [issue 716](https://github.com/danbri/factoidal/issues/716)): the Turtle,
  TriG, N-Triples and N-Quads parsers skip each bad statement, keep the good
  ones and list one diagnostic per skipped statement in
  `dataset.diagnostics`: `message`, `line`, `column`, `offset` (a UTF-16
  index, as `ParseError.offset`) and a stable `class` (for example
  `undefined-prefix`, `bad-escape`, `unexpected-token`). The new option
  `maxErrors` stops the parse after that many diagnostics with one
  `too-many-errors` diagnostic. `capabilities().parseDiagnostics` is `true`.
  A document with no error gives the strict result and no diagnostics (a
  theorem in the Lean source). RDF/XML and JSON-LD parse strictly.

Changed:

- **`ParseError.offset` is a UTF-16 code-unit index into the input string**,
  so `text.slice(err.offset)` starts at the error. The F\* engine counted
  UTF-8 bytes; the Lean engine counts Unicode scalar values and the wrapper
  converts. (`line` is 1-based; `column` counts Unicode scalar values.) This
  unit is a coordinator default, recorded in
  `docs/designissues/2026-10-10-npm-lean-only.md`.
- Each SELECT solution `Map` iterates in the order of the SELECT clause
  (`head.vars`); it followed the member order of the engine's JSON binding
  objects, which carries no meaning.
- DESCRIBE answers the Concise Bounded Description of each named resource
  (the F\* engine answered the empty graph,
  [issue 702](https://github.com/danbri/factoidal/issues/702)).
- `serialize(data, {format: 'ntriples'})` answers the engine's N-Quads text
  and refuses data with a named graph (N-Triples has no graph term).
- `xmlWellformed` reads a DOCTYPE with an internal subset (the F\* parser
  answered `false` for any DOCTYPE); `xpathEval` is the full XPath 1.0
  evaluator and its node kinds include `root` and `namespace`;
  `mathmlEval` also evaluates `vector` and `matrix`; `rifEval`'s envelope
  has no `rounds`/`engineMs`; `tableauMaterialise` adds `budgetHit`;
  `rmlMap` reads the iteration format from the mapping's
  `rml:referenceFormulation`. Record:
  `docs/designissues/2026-10-10-npm-lean-only.md` section 6.
- `capabilities()` reports what the loaded wasm serves: new members
  `entailment`, `hdt`, `sparql12`, `store`; `cottasBytesStore` is gone.
- `engines.node` is `>=22.12`: `index.js` hands the ES module `index.mjs`
  to `require()`, so CommonJS and ES module callers share one engine and
  one `Dataset` class. (Node 20 reached end of life on 2026-04-30.)

Open, each with an expected-failure test:

- A failed `SERVICE` call without `SILENT` inside `EXISTS`, and a failed
  nested `SERVICE` under an outer `SILENT`
  ([issue 735](https://github.com/danbri/factoidal/issues/735)). A failed
  `SERVICE` call without `SILENT` elsewhere now fails the query
  ([issue 717](https://github.com/danbri/factoidal/issues/717), fixed).

Deprecated: `./l4` and `./l4-core` are aliases of `.` in 0.9.x and go in
0.10.0. (`./l4` was the low-level loader; `loadEngine()` replaces it.)

### Earlier in 0.9.0 (before the switch; `./l4-core` was the Lean entry then)

**Lean engine (`factoidal/l4-core`): 26 more functions of the main
entry** ([issue 713](https://github.com/danbri/factoidal/issues/713),
stage 1 of making the package Lean-only). `jsonldToRdf`,
`jsonldFromRdf`, `rmlMap`, `csvwToRdf`, `xmlWellformed`, `xpathEval`,
`xsltTransform`, `schematronValidate`, `jsonSchemaValidate`,
`mathmlEval`, `xformsRecalc`, `rifEval`, `queryHdt`,
`tableauMaterialise`, `tableauDlInconsistent`, `queryRaw`, the three
extension-function and two SERVICE-endpoint registry functions, and the
five `toan*` functions now run over the Lean wasm. Signatures and
result shapes are the F\* engine's. `parse(text, {format: 'jsonld'})`
now works on this engine. `tableauMaterialise` also returns `budgetHit`
on the Lean engine. The main entry (`index.js`) is unchanged.

**`factoidal/l4-core` serves the maths, VC and DID functions, and matches the
F\* engine's envelopes** (stage 2 of
[issue 713](https://github.com/danbri/factoidal/issues/713)). New on the Lean
engine, with the signatures and result shapes `index.d.ts` declares:
`matrixDeterminant`, `matrixScalarProduct`, `matrixVectorProduct`,
`matrixOuterProduct`, `sigmoidPoints`, `sigmoidFormulaMathml`, `vcSha256Hex`,
`vcEd25519SecretToPublic`, `vcEd25519Sign`, `vcEd25519Verify`,
`vcEddsaCreateFromCanonical`, `vcEddsaVerifyFromCanonical`, `vcCheckCredential`,
`vcCheckCredentialSubject`, `vcCheckNoDataLoss`,
`vcCheckRelatedResourceDigests` and `didKeyResolve`. The Ed25519 operations run
HACL\* compiled into the wasm module; they need no `initHacl()` call. Envelope
parity ([issue 685](https://github.com/danbri/factoidal/issues/685)): a Turtle,
TriG, N-Triples or N-Quads syntax error rejects with a `ParseError` carrying
`line`, `column`, `offset` and `format` (the Lean `offset` counts Unicode scalar
values, the F\* `offset` counts UTF-8 bytes); `parse()` and `openDataset()`
record the prefixes of a Turtle or TriG document; Turtle output accepts the
`prefixes` and `literalShorthand` options and prints bare numeric and boolean
literals by default; and each document that is parsed gets its own blank-node
scope, so merging two documents that both write `_:b0` keeps two nodes. The
Lean engine still has no `{lenient: true}` parse and no SPARQL 1.2 handle
query.

**Store format: the literal index is renamed LGI3 and LGI4; re-pack older
generations.** The literal search index folds each lexical form before it takes
character 3-grams. On 2026-10-10 the fold changed from ASCII-only to the Unicode
case mapping that SPARQL `LCASE` uses
([issue 706](https://github.com/danbri/factoidal/issues/706)), so the grams of a
non-ASCII literal differ and an index written under the old fold lacks rows the
Unicode `LCASE` keeps. The two layouts are now named LGI3 (was LGI1, sidecar
`.lgi3`) and LGI4 (was LGI2, sidecar `.lgi4`), and the manifest layout labels
changed with them. A generation packed earlier names LGI1 or LGI2; `storeOpen`,
`storeManifestInspect`, `storeQueryPlan`, `storeQuery`, `l4block-shard-activate`
and `l4block-quad-query` refuse it with the cause and ask for a re-pack.
`storeOpen` and `storeHandleList` also report `literalIndexes` and
`geoIndexes`, the number of retained blocks that hold a decoded index of each
kind. Record: `docs/designissues/2026-10-10-literal-index-lgi3.md`.

## 0.8.0 — 2026-09-16

**Behaviour change: parsing is strict by default.** `parse()` (and
every function that parses text input) now rejects on a syntax error,
an undeclared prefix, or a relative IRI with no `baseIRI` in effect,
instead of silently dropping the affected statements. The error is a
new `class ParseError extends Error` (`name`, `line`, `column`,
`offset`, `format` — position fields present for Turtle/TriG/
N-Triples/N-Quads, absent for RDF/XML and JSON-LD, which carry a
message only), exported from every entry point (`index.js`/`.mjs`,
`wasm.js`, `l4-core.js`, `api.js`/`.mjs`, `lite.js`/`.mjs`, and
`browser.js`, which declares its own copy since it has no imports).
Pass `{lenient: true}` to `parse()` to recover instead: the returned
Dataset holds whatever the parser recovered, and the new
`dataset.diagnostics` array lists what was skipped (needs the
npm-entry engine bundle's `parseDocument` export). Issues
[344](https://github.com/danbri/factoidal/issues/344),
[680](https://github.com/danbri/factoidal/issues/680),
[681](https://github.com/danbri/factoidal/issues/681).

**Dataset handles.** `openDataset(data, {format?, baseIRI?})` parses
once and keeps the result indexed in the engine, so repeated
`query()`/`update()`/`serialize()` calls against the returned
`DatasetHandle` skip both the re-parse and the SPARQL-index rebuild a
fresh `query(ds, ...)` call pays every time (measured ~2x faster per
call on a 2,000-triple two-pattern join in this session — see
`tests/perf/npm_handle_vs_stateless.mjs`). `query(data, sparql,
options)`, `serialize(data, options)` and `canonicalize(data)` also
accept a `DatasetHandle` directly; `update(handle, ...)` rejects with
a `TypeError`, since `update()` always returns a fresh Dataset while
`handle.update()` mutates the handle in place. `select.js` (the F*/
Lean backend selector) deliberately does not route `openDataset()` —
a handle is opened against one engine's own entry object, so there is
no "same handle on the other engine" to fall through to.

**Prefixes and Turtle literal shorthand.** `Dataset` gains `.prefixes`
(the declared map from parsing, `{}` for N-Triples/N-Quads) and
`.diagnostics` (own, non-enumerable properties, so `JSON.stringify()`/
`toArray()` are unaffected either way). `serialize(data, {format:
'turtle', prefixes?, literalShorthand?})` uses caller prefix pairs
(dropping unused caller namespaces, skipping caller labels when
auto-generating `nsN:` ones) when given, or automatically when `data`
is a Dataset with non-empty `.prefixes`; `literalShorthand` (default
`true`) controls whether `xsd:integer`/`decimal`/`double`/`boolean`
literals with a Turtle-grammar-matching lexical form print bare.
`DatasetHandle.serialize()` has the same options.

**New entry point `@factoidal/core/lite`** (`lite.js`/`.mjs`/`.d.ts`):
a smaller npm-entry ABI bundle (`factoidal-npm-entry-lite.js`, about
half the gzip size of the full bundle — see README.md's "Choosing a
bundle: full or lite") implementing the core surface (`parse`,
`query`, `update`, `serialize`, `canonicalize`, `graphs`,
`canonicalHash`, `openDataset`/`DatasetHandle`, the extension-function
and SERVICE-endpoint registration functions, `capabilities`) with no
SHACL, ShEx, OWL closure, JSON-LD, RDF/XML, CSVW, RML, RIF, XML,
XPath, VC crypto, COTTAS, or CLI bundle (no entailment regimes, no
`queryHdt`). `capabilities()` gains `profile` (`'full'` | `'lite'`),
`abiVersion`, `datasetHandles`, `parseDiagnostics`, `turtlePrefixes`.
Issue [684](https://github.com/danbri/factoidal/issues/684).

**`browser.js`: `query()` and `toRdf()` route through the npm-entry
ABI.** Whenever the persistent ABI bundle is available (already on
`globalThis`, or fetched by `loadNpmEntry()`), `query()` with `entail:
'none'` and `output: 'json'` (both defaults), and every `toRdf()`
call, now go through it instead of the eval-per-call CLI bundle —
falling back to the CLI bundle only when loading the ABI fails. This
makes the classic-`<script>` route (README.md's "Bundlers and Content
Security Policy" §b) CSP-safe for parsing and SELECT/ASK too, not only
for the operations already ABI-routed. New `openDataset(text,
{format?, baseIRI?})` on `browser.js` returns a handle with `query`/
`update`/`serialize`/`close` over the same ABI. Issue
[682](https://github.com/danbri/factoidal/issues/682) (second half).

Three new entry points, for two storage protocols:

* `@factoidal/core/lws` — a Node `http` server for the
  [Linked Web Storage Protocol 1.0 core](https://w3c.github.io/lws-protocol/lws10-core/);
* `@factoidal/core/solid/server` — the same shape for the
  [Solid Protocol v0.11.0](https://solidproject.org/TR/protocol) server
  conformance class, including the CORS preflight and the storage root;
* `@factoidal/core/solid/client` — the client conformance class over
  `fetch`, whose every request is built by the engine and whose every
  response is read by it.

Three commands: `factoidal lws-serve DIR`, `factoidal solid-serve DIR`
and `factoidal solid-client <get|put|post|delete|discover> URL`.

Every protocol decision is the Lean engine's; the hosts move bytes. The
operations are `lwsOpen`/`lwsStep`/`lwsClose`,
`solidOpen`/`solidStep`/`solidClose` and
`solidClientRequest`/`solidClientResponse` on the WebAssembly dispatch
ABI. **A module built before they landed answers `unknown op`**: the
entry points report it through their `…OpsAvailable(engine)` probe and
the commands exit 3. `DIR` is not read or written yet — the resource tree
lives in the engine handle — and Solid-OIDC token verification is not
built, so the first slice serves public resources and unauthenticated
writes. Issue
[659](https://github.com/danbri/factoidal/issues/659).

New entry point `@factoidal/core/api`: `createApi(entry, options?)`
wires the typed `parse`/`query`/`serialize`/... surface around an
already-loaded npm-entry ABI object, with no `fetch` and no `new
Function(src)` eval — the route for a bundler (esbuild, webpack,
Rollup) or a page under `Content-Security-Policy: script-src 'self'`.
`entry` accepts the `factoidalNpmEntry` object itself, a Promise of
it, or a zero-argument function returning either. `browser.js`'s
`loadNpmEntry()` now checks `globalThis.factoidalNpmEntry` before
fetching anything, so a classic `<script src="factoidal-npm-entry.js">`
tag (or the new `setNpmEntry(abi)`) makes every `browser.js` operation
already routed through that ABI CSP-safe too. `package.json`'s
`exports` map gains `./api` and direct subpaths for
`factoidal-npm-entry.js`/`.wasm.js`/`.wasm.assets/*` (already shipped
in `files`, not previously importable as package subpaths). Every
typed entry point (`factoidal`, `factoidal/wasm`, `factoidal/api`,
`factoidal/l4-core`) now reports `version` and `engine`. See
README.md's "Bundlers and Content Security Policy" section. Proved
against a real headless-Chromium page under that CSP header
(`tests/web-demos/bundler_csp_smoke.sh`) and against esbuild's bundler
(`test/bundler-esbuild.test.mjs`). Issue
[682](https://github.com/danbri/factoidal/issues/682).

README.md documents `parse()`'s output order (canonical/sorted
N-Quads, not document order) and the blank-node label scheme
(`_anonN` in document order for anonymous nodes, `p<k>_d<n>_` scope
prefixes, no RDF meaning beyond within-dataset identity), pinned by
`test/parse-order.test.js`. No behavior changed. Issue
[683](https://github.com/danbri/factoidal/issues/683).

A bare string where `parse`, `query`, `update`, `openDataset`,
`serialize`, `canonicalize` or `DatasetHandle.serialize` take an
options object now means `{ format: <string> }`, so
`serialize(ds, 'turtle')` is `serialize(ds, { format: 'turtle' })`.
Until now the string was read as an empty options object and
`serialize(ds, 'turtle')` returned N-Quads with no error (found by the
0.8.0 release probe). Any other non-object value throws a `TypeError`
naming the function. Pinned by `test/options-format-string.test.js`.

The shipped bundles are built from a fresh extraction of the F\* OWL
closure source. The committed OCaml for `OWL.Closure` and
`OWL.DirectMapping.Filter` had lagged the `.fst` files since the
2026-09-07 OWL soundness audit (commit 709f3c4; the "Check F\* Extraction"
workflow was red on `claude/main` from that date, runs 200 and 201),
so 0.7.1 was built from the pre-audit rules. Observable in this
release: the rule that derived `owl:sameAs` between named classes
from `owl:equivalentClass` is removed, datatype-range clashes are
decided by XSD value-space disjointness (`xsd_value_spaces_disjoint`),
and the direct-mapping filter also excludes the built-in OWL annotation
properties, not only declared ones. The npm-publish workflow re-extracts and refuses drift,
so this correction is a precondition of the release.

## 0.7.1 — 2026-09-06

`factoidal pack --batch-bytes N` was documented in 0.7.0 and refused by the
option parser ("usage" exit 2): the value-option table for `pack` did not
list it. It is accepted now, and `tests/store-host/cli.mjs` packs with it.
No engine change; the wasm module is 0.7.0's.

## 0.7.0 — 2026-09-05

**Wire version 10.** The command and `bin/store.mjs` read a generation
packed at `--layout ibk5`: out-of-line literals, RDF 1.2 triple terms and
directional literals, and per-entry zone maps.

### The packer

`factoidal pack --layout ibk5` writes wire version 10. Blocks are now
published DURING the ingest pass, every `--batch-bytes` of source (default
64 MiB in the module, 256 MiB in the native tool), so peak memory is bounded
by a batch and not by the source: the native packer's peak on the
1,543,478,120-byte skosdex corpus fell from 5,951,730,560 to 396,869,632
bytes, and the module's 128 MiB source cap is gone for N-Quads, Turtle and
N-Triples (TriG still buffers). Rows are bucketed by predicate AND graph, so
an N-Quads file whose graphs interleave line by line packs to the same
block set as the same statements in graph order (measured: 11,636 blocks
became 483). The literal search index is LGI2, whose LEB128 gaps are 23% of
a `skos:prefLabel` block against LGI1's 54%; a version-10 generation of the
210 MB skosdex prefix is 14.5% smaller than version 9.

### Out-of-line literals

A literal above 65,536 UTF-8 bytes is stored as one `blob-<sha256
hex>.lit` file beside the block, committed by the manifest blob table.
The block holds only the byte extent and the digest, so a host must fetch
the blob as well as the block:

- `storeQueryPlan` lists them under `blobKeys`, after `keys` and
  `sidecarKeys`, and counts their bytes in `bytes`;
- `queryStore` and `openStoreHandle` fetch them without a flag;
- a blob that is absent or whose bytes hash differently REFUSES the
  query by name. Nothing is answered with a shortened literal.

A store handle resolves every blob ONCE, at `storeOpen`, and the open
envelope reports how many. The two candidate-filter indexes keep an
out-of-line literal in every candidate set, so `CONTAINS` over a
70,000-byte literal and `geof:sfIntersects` over a polygon above the
ceiling both answer their rows.

### RDF 1.2 terms

A triple term and a directional language literal are stored and read
back. Wire version 9 refuses both.

### Zone maps

Each manifest entry carries the first 64 bytes of the smallest and the
largest subject key and object key of its block. A query with a constant
subject or object skips every block whose range cannot hold it, from the
manifest alone. `storeQueryPlan` reports the count as `zoneExcluded`, and
`factoidal inspect` prints the bounds beside each entry.

### Unchanged

Wire version 9 and earlier answer exactly what they answered before: no
manifest below version 10 carries a blob table or a zone map, so
`blobKeys` is empty and `zoneExcluded` is zero for them.

## 0.6.0 — 2026-09-05

**A full-text index, a geometry index, extension functions from
JavaScript, and a planner that no longer reads the whole store for a
`REGEX`.** Measured end to end on the largest corpus we have: 7,315,251
quads over 204 named graphs, 3,286 blocks, a 1.0 GB generation, queried
through a store handle on plain `node` with no flags.

| search | rows | time |
|---|---|---|
| `water` | 5 | 645 ms |
| `glacier` | **0** | 670 ms |
| `bicycle` | 2 | 617 ms |

A miss costs what a hit costs, because both are index lookups.

### The planner stopped reading the whole store

`REGEX`, `REPLACE`, `IRI()`, `NOW()`, the digest functions, aggregates in
a filter position, the triple-term accessors and every SPARQL 1.1
section 17.6 extension call each made the planner abandon predicate
selection and take every block in the manifest. On a 119-block store a
`REGEX` filter selected 119 artifacts where the same query with
`CONTAINS` selected 1.

The test was `Expr.backendLocal`, which answers a different question: may
the backend evaluate this expression, or must it materialise and
delegate. The right test is `Expr.existsFree` — `Expr.existsPat` and
`Expr.notExistsPat` are the only constructors carrying a pattern, so an
exists-free expression reads no triple whatever functions it calls. A
FILTER may narrow a plan or leave it alone; it must never widen it.
`EXISTS` and `NOT EXISTS` still widen, correctly.

### LGI1, a character-gram literal index

The packer writes a `.lgi1` sidecar beside each block and the planner
uses it where the query shape allows. It holds character 3-grams of the
case-folded lexical form and is a CANDIDATE FILTER, never a decider: it
answers a superset and the engine re-evaluates the original `FILTER`, so
the rows are the scan's rows. Tokens would not do, because `CONTAINS` is
a substring test and "underwater" contains "water" without being the
token "water".

Falls back to a scan, silently and correctly: a needle under 3
characters, a variable needle, `REGEX`, `UCASE`, `!CONTAINS`, `CONTAINS`
under `||`, a filter on a variable not bound in object position, and any
generation without the sidecar. Costs about 55% of the block bytes.

### GBI1, a geometry bounding-box index

The same construction for `geof:`. Five of the six topological functions
are filtered by a box — `sfIntersects`, `sfWithin`, `sfContains`,
`sfTouches`, `sfEquals` — at 74 to 94 times a scan, with a miss at 82
times. **`sfDisjoint` is refused** and falls back: it accepts exactly the
rows a box can exclude, so a box test inverts and would drop answers.

### Extension functions, from JavaScript, on the Lean engine

`registerExtensionFunction` reaches the Lean engine and the persisted
store, not only the in-memory F* path. Section 17.6 semantics are gated:
an unregistered IRI is unbound in SELECT and drops the row in FILTER, a
registration never overrides a built-in family, and `geof:` still
answers from the built-in table. Synchronous only; async is designed and
deferred.

### A handle is bounded by retained bytes

`storeOpen` was capped at 64 artifacts, inherited from the stateless path
where every query re-read and re-decoded its blocks. A handle pays that
once, so a count was the wrong shape — 257 small blocks may cost less
than 4 large ones. The cap is now 134,217,728 retained bytes, derived
from a measured 16.2 bytes resident per retained byte against half the
wasm32 address space, and the check runs BEFORE the read rather than
after hashing and decoding the whole set. A corpus-wide handle over 257
blocks and 741,179 rows now opens.

### Named graphs pack at scale

Blocks cut at graph boundaries, so `GRAPH <iri>` with a constant
predicate reads one block and the graph filter is exact rather than
conservative. Packer peak memory fell 32.6% and dictionary duplication
is 2.57%. No new wire version was needed: SBM7 already admitted several
entries per predicate.

**A large store no longer needs `node --stack-size`.** Several engine
paths recurse once per manifest entry and once per row, and on a
7,315,251-quad collection of 3,286 blocks `storeQueryPlan` alone
overflowed the default call stack of Node, before an artifact byte was
read ([issue 653](https://github.com/danbri/factoidal/issues/653)).

- New `@factoidal/core/store-worker`: `openStoreHandleOnWorker` holds the
  engine and the handle on a `worker_threads` thread with a raised stack.
  A handle is state inside the wasm instance and an instance does not
  cross a thread boundary, so the handle lives there and `query()` and
  `close()` are messages to it. One thread per session, many handles per
  thread. Every call is asynchronous; the synchronous `openStoreHandle`
  is unchanged.
- `factoidal query` still runs IN PROCESS, so a one-shot query pays
  nothing for a worker it would drop. It runs again on a worker only when
  the runtime runs out of frames — under Deno by re-executing itself with
  a raised V8 stack, which needs `--allow-run` and `--allow-env`.
  `--no-worker` turns the retry off.
- Measured: the worker costs about 110 ms once (thread start plus a
  second engine load) and under a millisecond per query after that.
  Deno's `worker_threads` shim does not raise the stack (10,835 frames
  by default, 13,837 at `stackSizeMb` 64, against Node's 41,195 and
  696,555), so a Deno library caller gets an in-process handle behind the
  same interface and starts its process with
  `--v8-flags=--stack-size=65536`.

### Fixed

- `openStoreHandle` with no options failed on any IBK3 generation with
  `artifact 'predicate-0.ibk3.sri2' is not declared by this manifest`.
  Two engine operations disagreed: `storeManifestInspect` reports
  `subjectIndex`, `termIndex` and `objectIndex`, while the handle's
  admission accepted only the block, `literalIndex` and `geoIndex`. One
  list now serves both.
- The README named GeoSPARQL functions that do not exist and said a text
  index was "separate work". Both corrected, with the shapes that fall
  back to a scan listed.

### Known limits, measured

- Ingest is about 2,180 quads per second and peak memory is 2.07 times
  the source, so a 142 GB corpus is not importable at that ratio. Making
  memory flat is a wire change and is not done.
- The quad packer streams N-Quads only; Turtle and TriG are buffered.
- `ORDER BY ... LIMIT n` still overflows above about 14,576 materialised
  rows. https://github.com/danbri/factoidal/issues/653
- The manifest is at version 9. Older generations still read.

## 0.5.1 — 2026-09-04

**A store can be opened once and queried many times.** `storeQuery` is
stateless: it re-reads, re-verifies and re-decodes the block on every
call, so a chat bot or a server paid the full cost for every question.
The new handle pays it once.

Measured on a 141-graph store, `skos:prefLabel` block of 5,571,302 bytes
and 45,806 rows, a DIFFERENT search string every query, load 10:

| | stateless | handle |
|---|---|---|
| first query (open + query) | 1,376 ms | 1,363 ms |
| second query, different string | 1,376 ms | **95 ms** |
| tenth query, all different | 1,382 ms | 103 ms |
| ten queries, total | 13,962 ms | **2,277 ms** |

```js
import { openStoreHandle } from '@factoidal/core/store'
import { loadEngine } from '@factoidal/core/engine'
const engine = await loadEngine()
const store  = await openStoreHandle(engine, '/path/to/store')
const a = store.query('PREFIX skos: … SELECT … ')   //  95 ms
const b = store.query('PREFIX skos: … SELECT … ')   //  95 ms
store.close()
```

**What it buys**: the per-query SHA-256 verification, block decode,
dataset build and index build all happen once. **What it does not buy**:
`CONTAINS` still scans every retained row, so cost stays proportional to
row count. This is not a search fix. There is still no inverted index.

⚠️ **Memory.** A held-open handle is about 170 MiB resident, of which
roughly 94 MiB is the decoded form of that 5.5 MB packed block — about
17 times the packed size. Query evaluation peaks at 346 MiB. A process
holding several stores should watch this; `storeHandleList` reports each
handle's retained bytes and rows.

**For a long-lived process**: several stores may be open at once, keyed
independently. `storeOpen` REFUSES at its cap and never evicts another
caller's handle — an eviction policy is a host decision and is not
implemented. The WebAssembly module is single-threaded, so a host must
queue overlapping calls; use one module instance per worker thread for
concurrency. A server would still need a re-open path when a generation
is replaced on disk, and delta-log overlay support: this path serves the
manifest's committed artifacts only.

Handle answers are gated against the stateless path by comparing ROWS,
not row counts, in `tools/wasm-store-query-smoke.sh` and
`Wasm/native-smoke.sh` (85 pass, 0 fail, out of 85; was 79).

## 0.5.0 — 2026-09-04

**Queries against a persisted store are about six times faster.** Measured
end to end the way a caller runs them — process start, engine load,
digest verification, block decode and scan — on a 141-graph store with a
5,571,302-byte `skos:prefLabel` block of 45,806 rows, at the same machine
load:

| query | 0.4.0 | 0.5.0 |
|---|---|---|
| `CONTAINS` over labels, `LIMIT 8` | 12.03 s | **2.06 s** |
| the same for a second word | 12.18 s | **2.04 s** |
| the same for a third | 11.96 s | **2.02 s** |

Two causes, both fixed.

- **A quadratic byte copy in SHA-256.** `Crypto.processBlocks256` copied
  the whole remaining message once per 64-byte block, so verifying an
  artifact was quadratic in its size. Fitting `t = c*n^k` to the
  admission step gave k = 2.08 before and **k = 0.98 after**. On the
  three blocks of that store, admission went 1,179 / 2,150 / 11,069 ms to
  303 / 413 / 872 ms. Decode and evaluation were linear throughout.
- **`LIMIT` was not pushed down through `GRAPH`.** A `LIMIT 8` cost what
  a full count cost, because `GRAPH ?g { ... }` fell through to the
  reference evaluator over the whole materialised dataset. The push-down
  now takes one `GRAPH` layer with a constant IRI or a variable.
  `ORDER BY`, `OFFSET`, `DISTINCT`, `REDUCED`, `GROUP BY`, `HAVING`,
  `VALUES` and aggregates still reject, two of them pinned by theorems.
- A `RangeError: Maximum call stack size exceeded` on `SELECT ... LIMIT 8`
  is gone with it, because the query no longer materialises 45,806 rows
  to return eight.

**A correctness fix found while measuring.** The pre-existing bare-BGP
`LIMIT` push-down could answer SHORT: a repeated variable (`?x ?p ?x`) or
an RDF-star triple term let the backend stop early on rows the match then
rejected. It now refuses both shapes.

**New exports.** `@factoidal/core/store`, `/pack` and `/engine`. A caller
can drive the store in process instead of spawning the command:

```js
import { openStore, queryStore } from '@factoidal/core/store'
import { loadEngine } from '@factoidal/core/engine'
const engine = await loadEngine()
const store  = openStore('/path/to/store', null)
const { result } = queryStore(engine, store, 'PREFIX skos: ... SELECT ...')
```

**The engine carries a day of OWL work**: OWL RL 1,181 pass, 266 fail
(out of 1,457) and OWL DL about 1,326 pass, 121 fail (out of 1,457), both
against a conclusion check corrected to require one functional blank-node
mapping (RDF 1.1 Semantics §1.5 and the interpolation lemma). A false
clash was removed — the materialiser had minted one existential witness
for several obligations, so the engine denied three consistent
ontologies; ConsistencyTest went 758 pass, 4 fail to 761 pass, 1 fail.

**Named graphs now pack at scale.** The IBK4 quad path read the whole
source file and a 553 MB, 194-graph corpus could not be packed at all. It
streams now, and a quadratic term that only named graphs paid — a hash
map copied per quad in `addQuadFast` — is gone. Peak memory per source
byte fell from 37 and 20 to between 7.4 and 11.4; a 316,816,934-byte,
194-graph input that used to fail now packs in 750 s at 2.34 GB. Byte
identity with the previous packer holds by theorem, not only by diff.

**Documentation corrected.** The GeoSPARQL section named functions that
do not exist. Six topological functions are implemented — `geof:sfEquals`,
`sfDisjoint`, `sfIntersects`, `sfTouches`, `sfWithin`, `sfContains` — and
they work against a persisted store, verified. There is no
`geof:distance`, `buffer`, `envelope`, `boundary`, `convexHull`, no
`relate` with a DE-9IM matrix, no CRS handling beyond the WKT literal and
no GML. Full text is SPARQL 1.1's own `CONTAINS` / `STRSTARTS` / `REGEX`,
evaluated per row after a block decodes: **there is no inverted index**.

Known limits, measured:

- A query is still O(rows) per search string, and nothing is retained
  between queries: `storeQuery` re-reads, re-verifies and re-decodes the
  block every call. A store handle that decodes once is the next step.
- `ORDER BY ... LIMIT n` still overflows the call stack above about
  14,576 materialised rows.
  https://github.com/danbri/factoidal/issues/653
- `update` and `compact` still exit 3.
  https://github.com/danbri/factoidal/issues/641
- A query plan is refused above 64 artifacts, 8,388,608 blob bytes or
  100,000 rows. https://github.com/danbri/factoidal/issues/648
- The two SHA-256 folds are checked equal by the FIPS 180-4 build-time
  guards and the HACL* differential, not proved.

## 0.4.0 — 2026-09-04

The package builds a store of its own. `pack` and `activate` join
`inspect` and `query`, so `npm install @factoidal/core` gives a complete
RDF store — import, activate, query — with no native binary on the
machine. https://github.com/danbri/factoidal/issues/641

- **`factoidal pack INPUT OUTPUT`** builds one immutable Shardborough
  generation from a Turtle, TriG, N-Triples or N-Quads file, streaming
  it in 65,536-byte chunks through the Lean engine's WebAssembly module.
  The generation is BYTE-IDENTICAL to what the native
  `l4block-shard-pack` writes: `diff -r` is empty for the `ibk3` triple
  layout and for the `ibk4` quad layout, on inputs up to 888,949
  triples. `--layout ibk3|ibk4`, `--syntax`, `--base`.
- **`factoidal activate STORE GENERATION`** verifies every artifact
  against the SHA-256 the manifest commits, and every cross-artifact
  relation, then replaces `CURRENT` atomically. A generation that fails
  verification never becomes current.
- **`factoidal sample-store`** prints the path of a store this package
  now carries, so a fresh install answers a SPARQL query with nothing
  else to download: 4,434 triples in 13 predicate blocks, five IPTC
  NewsCodes vocabularies under CC BY 4.0. Also exported as
  `@factoidal/core/sample-store`. See NOTICE.
- The engine gained a raw byte path out of the module
  (`l4_call_blob_io`), so artifact bytes cross the boundary with no
  encoding. Hexadecimal doubled them; base64 was refused. Measured on
  the read path: 242,416 bytes and 96 ms hexadecimal against 4,893 bytes
  and 70 ms raw.
- The pack hashes with HACL* SHA-256, the same primitive the native
  packer uses. It hashed with the pure Lean SHA-256 in development,
  which cost 3.3 times: 104 s against 31 s on 888,949 triples. Now at
  parity, 29.24 s against the native packer's 29.38 s.
- `packBegin` takes a base IRI, defaulted by the command to
  `file://<input>` so relative IRIs resolve exactly as the native packer
  resolves them. `--base ''` asks for no base, which makes a relative
  IRI a parse error rather than a silently different term.
- `pack` on a syntax the streaming fold cannot read now says so by name
  rather than raising an unhandled error.
- `store-host` gained `readChunk` (a short read means end of file, not
  an error), `writeNew` (create and fsync, refusing an existing file so
  a name collision in a generation is reported) and `makeDirectory`, on
  Node and on Deno both.
- `factoidal activate` runs on the raised stack too. Verification decodes
  the same blocks the pack encoded, so it recurses as deep; the worker was
  given to `pack` alone at first, and a 112,742-row generation packed
  successfully and then failed to activate with `Maximum call stack size
  exceeded`, leaving a store that could be built and not opened. Found by
  installing the tarball and running the command, which is why that step
  is in the release procedure. `tests/store-host/cli.mjs` now gates
  pack-then-activate on both runtimes.
- `factoidal pack` no longer needs a runtime flag. The pack fold recurses
  deeper than either runtime's default call stack allows, so an input
  above roughly 0.5 MB ended with `Maximum call stack size exceeded`
  (https://github.com/danbri/factoidal/issues/649). Under Node the pack
  now runs on a `worker_threads` worker with a 64 MiB stack; under Deno
  the command re-executes itself once with
  `--v8-flags=--stack-size=65536`, which needs `--allow-run` and
  `--allow-env` in addition to `--allow-read` and `--allow-write`.
  `gene.ttl`, 17,363,312 bytes and 888,949 triples, packs on the default
  stack of both runtimes, byte-identical to `l4block-shard-pack`.
  `--no-worker` forces the in-process path, which still reports the
  frame budget and the flag that raises it rather than crashing. A
  browser tab has a fixed frame budget and no flag, so this does not
  make an in-page packer possible.

Known limits, measured:

- `update` and `compact` still exit 3. The delta-log operations are
  stage 4 of https://github.com/danbri/factoidal/issues/641.
- The `ibk4` quad layout reads the whole source rather than streaming,
  because a quad block commits a graph-set summary over the entire
  input. The wasm packer refuses a quad file above 128 MiB.
  https://github.com/danbri/factoidal/issues/650
- A query plan is refused above 64 artifacts, 8,388,608 blob bytes or
  100,000 rows. https://github.com/danbri/factoidal/issues/648
- Packing in a browser tab is limited to about 7,800 distinct terms in
  one block, whatever the file size, and no host flag raises it.
  https://github.com/danbri/factoidal/issues/647

## 0.3.0 — 2026-09-03

- The `factoidal` command answers SPARQL against a persisted
  Shardborough store with no native binary. `factoidal inspect STORE`
  decodes the manifest through the engine's `storeManifestInspect`
  operation and prints the wire version, layout, blank-node profile and
  the entry table; `factoidal query STORE 'SELECT ...'` asks the engine
  which artifacts the query needs, reads exactly those, and hands their
  bytes to `storeQuery` through one WebAssembly heap buffer with no
  encoding. Every artifact is verified against the SHA-256 the manifest
  commits before an answer is given. Formats: `table`, `json`,
  `nquads`, `turtle`; `--explain` prints the artifact plan. Runs under
  Node and under Deno (`--allow-read`).
- The three caps of the store query operation — 64 artifacts, 8388608
  artifact bytes, 100000 rows — are reported with the cap, the value
  and a next step, and are decided before a single file is read.
  Nothing is truncated.
- `pack`, `activate`, `update` and `compact` still exit 3; they need
  operations that do not exist yet
  (https://github.com/danbri/factoidal/issues/641).
- A large piped result is no longer truncated: the command sets
  `process.exitCode` instead of calling `process.exit()`, which dropped
  everything past the 64 KiB pipe boundary.

## 0.3.0 — Lean block-worker preview

- The bundled Lean-derived WASM artifact exports
  `scanIBK2Predicate(ibk2Hex, predicateIri)` through `factoidal/l4`.
  It validates a canonical IBK2 block and executes its selective predicate
  scan, returning N-Triples plus a row count.  This is a narrow physical
  helper for the Shardborough work, not full SPARQL execution inside a storage
  backend and not a high-throughput buffer ABI (the current hex transport is
  intentionally diagnostic).
- The regenerated Lean artifact is synchronized across the package's
  `l4-assets/` and the Hub build, and is exercised against the music IBK2
  fixture by `tools/wasm-ibk2-smoke.mjs` in the repository.
- The current-format companion
  `scanIBK3Predicate(ibk3Hex, predicateIri, blankNodeScope)` validates and
  scans complete predicate-local IBK3 artifacts. Its mandatory source/dataset
  scope preserves one blank node across blocks from the same RDF import while
  keeping same-spelled labels in unrelated inputs apart. Hub post 51 composes
  three real IBK3 scans into an editable Lean-WASM SPARQL query.

## 0.2.0 — both engines in one package, with a backend selector

- The Lean 4 engine (`L4Factoidal`, wasm) now ships INSIDE
  `@factoidal/core` as `l4-assets/`, alongside the F\*-extracted
  engine. One install gets both. `require('factoidal/l4')` and
  `factoidal/l4-core` are unchanged; the resolver checks in-package
  assets first, then falls through to the old order (companion
  package, `$FACTOIDAL_L4_ASSETS`, repo checkout).
- `@factoidal/lean` is superseded and was never published.
- New subpath `factoidal/select`: a backend selector, per-instance
  with per-call override. Values `lean`, `fstar`, `lean1st`,
  `fstar1st`, `slowcompareboth`. A request naming exactly one engine
  never gets an answer from the other -- `lean` and `fstar` throw on a
  function that engine does not implement; `lean1st` / `fstar1st` fall
  through, and `lean1st` also takes a list of functions to route to
  F\* regardless. Every result carries the answering engine.
  `slowcompareboth` runs both and REPORTS disagreement rather than
  throwing; comparison is RDFC-1.0 isomorphism for Dataset-shaped
  results and bag equality (blank nodes relabelled per side) for
  SELECT bindings.
- Measured on the typed API surface at this release: 15 functions both
  engines answer, 38 F\*-only, 4 Lean-only (out of 57). This measures
  the typed wrapper surface, not the Lean engine's total capability --
  `l4-core.js` wires 16 of the engine's 21 dispatch ops.
- `clParse` (Common Logic Interchange Format text, ISO/IEC 24707:2018,
  with the IKL `that`-operator extension) is now wired into the typed
  API -- `l4-core.js`/`lib/api.js`/`select.js`, with `.d.ts` types and
  tests. It reads CLIF text and reports its shape (sentence count,
  `pureCL` dialect flag, canonical re-serialisation); it never produces
  RDF. `pureCL` is a DIALECT flag, not a validity or quality signal:
  true while the text stays inside ISO/IEC 24707 Common Logic, false
  once it uses IKL's `that` operator. It is the first Lean-only entry
  on the typed capability table -- formal/fstar has no CL/IKL parser at
  all, so `index.js`/`wasm.js` never export it, `factoidal/select`'s
  `backend:'fstar'` throws for it (never falls back to Lean), and
  `backend:'slowcompareboth'` fails the capability precondition rather
  than comparing one side against nothing.
- `clSerialize`, `clAlphaNorm` and `clNormalize` join `clParse` on the
  same Lean-only typed surface (owner instruction, 2026-08-26 -- "wire
  into js functional api"), same `.d.ts`-typed, test-covered pattern:
  `clSerialize` reads CLIF text and writes it back in canonical
  spacing, surfacing `roundTripProved: false` unmodified (the
  round-trip lemma `clif_roundTrip`, `CL/ClifAdequacy.lean`, is OPEN --
  the fragment boundary `marksLexable` is measured, not proved).
  `clAlphaNorm` gives each sentence's bound-variable-renaming canonical
  form (IKL GUIDE Appendix B condition (1)). `clNormalize` is Hayes's
  satisfiability-preserving reduction of IKL to Common Logic
  ([#625](https://github.com/danbri/factoidal/issues/625)): it
  surfaces `preserves: "satisfiability"` (not equivalence -- suited to
  entailment/consistency testing, not to transforming data you intend
  to keep) and `noIntrusion` (the proof hypothesis `CL.noIntrSs [] []`
  decides, not a paraphrase of it). `clFiniteSat`, the fifth CL/IKL op,
  is DEFERRED rather than wired: it takes a caller-supplied finite-
  interpretation JSON encoding with no user yet, and a typed wrapper
  would freeze that shape before it is known to be right; it stays
  reachable through the raw dispatch ABI.
- The IKL-to-RDF projection ops (`clToDataset`, `queryWithIklService`)
  are DELETED from the engine source (danbri/factoidal#626), along with
  the content-addressed proposition graph names they minted. They were
  never exposed through the npm API. `x-ikl-*` entailment regimes are
  still rejected at the JS layer, and the engine no longer defines the
  family either. The two ops remain present in the compiled wasm
  artifact until it is rebuilt (danbri/factoidal#627) -- the artifact
  is ahead of its source. `clParse` is a different op (it never
  produces RDF) and is unaffected.

## 0.2.0 — Lean 4 engine subpath

- New `factoidal/l4-core` subpath: the same typed API served by the
  Lean 4-extracted wasm engine instead of the F\*-extracted one
  ([#476](https://github.com/danbri/factoidal/issues/476)). Engine
  assets resolve from the `@factoidal/lean` companion package, the
  `FACTOIDAL_L4_ASSETS` environment variable, or the repository
  checkout, in that order. `capabilities()` reports the Lean engine's
  actual surface; `shaclValidate`/`owlIsConsistent`/`owlEntails`
  raise pinned errors rather than returning wrong answers
  ([#586](https://github.com/danbri/factoidal/issues/586) tracks the
  OWL verdicts).
- `serialize({ format: "nquads" })` now normalizes through the entry
  ABI instead of the CLI path.


## 0.1.0 — First published release (as `@factoidal/core`)

- SPARQL 1.1 §17.6 extension functions
  ([#463](https://github.com/danbri/factoidal/issues/463)),
  Comunica-style: `registerExtensionFunction(iri, fn)` /
  `unregisterExtensionFunction(iri)` / `clearExtensionFunctions()`.
  `fn` may be sync or async; it receives the evaluated arguments as
  SRJ-style term objects and returns a term object, a JS primitive,
  or a Promise of either. Dispatch semantics are F*-specified
  (SPARQL11.Algebra.fst's E_FunctionCall arm consults the registry
  LAST; an unregistered IRI is the spec-required error — unbound in
  SELECT/BIND position, row dropped in FILTER position). Async
  functions run over the synchronous extracted engine via a bounded
  memoised re-evaluation trampoline in `lib/api.js`.

- Final name: `@factoidal/core`, published under the `@factoidal` npm
  org (owner decision, 2026-08-22). Everything under "Unreleased"
  below ships in this first cut. The `private` flag and the
  publish-blocking `prepublishOnly` guard are removed; `prepublishOnly`
  now runs the package test suite instead.
- The wasm bundle (`factoidal.wasm.js` + assets) is rebuilt in sync
  with the js bundle. The previous in-tree wasm build predated the
  2026-08-15 COTTAS UTF-8 writer fix (issue #445) and its
  format-compatibility gate rejected stores written by the current js
  bundle (caught by the wasm/js parity test in `test/`).

## Between 0.1.0-alpha.0 and 0.1.0 — unpublished

- Package renamed from the placeholder `@danbri/foafos` to `factoidal`
  (issue #403). The package was never published under the old name, so
  there is no npm-registry alias or deprecation notice to add -- this
  is a rename of unpublished scaffolding, not a breaking change to a
  released package.
- `coreRdfsClosure`/`coreRdfsCheck`/`rhoDfClosure`/`rhoDfFragmentCheck`/
  `rdfsPlusClosure`/`owlIsConsistent`/`owlEntails` now exported from
  `factoidal/wasm` (previously js_of_ocaml-only); `coreRdfsClosure`/
  `coreRdfsCheck`/`rhoDfClosure`/`rhoDfFragmentCheck`/`rdfsPlusClosure`
  added to `factoidal/fn` (FnDataset-returning wrappers around the
  certified ρdf closure family; `owlIsConsistent`/`owlEntails` were
  already there). No new engine logic -- these functions were already
  wired into the npm-entry ABI (`bin/npm-entry/entry_jsoo.ml`) and
  `lib/api.js`'s `buildApi()`; this closes a wrapper-surface gap
  between `index.js`/`browser.js` (which had them) and `wasm.js`/
  `fn.js` (which didn't). See docs/theorem-registry.md for
  `rho_df_closure`'s decides-iff guarantee.
- `version.json` gains a machine-readable `claims` block (issue #403's
  G2 item): a summary of theorem-backed guarantees, each entry naming
  the exact F* theorem, its file, and the docs/theorem-registry.md
  section to check it against -- never a bare assertion. `build-
  ocaml.sh npm` now preserves this block across rebuilds.
- Browser-side durable-UPDATE persistence (issue #282): `browser.js`
  gains `deltaLogOpen`/`deltaLogAppend`/`deltaLogReadAllHex`/
  `deltaLogMerge`/`deltaLogDestroy` (IndexedDB-backed, survives page
  reloads and browser restarts), plus `deltaBatchToHex`/
  `deltaMergeApplyBrowser` on the npm-entry ABI. Every byte moved is
  produced/consumed by the F*-verified `RDF_Store_Columnar_DeltaLog`/
  `RDF_Store_Columnar_DeltaMerge` modules the native on-disk delta log
  (`factoidal serve --rw --delta-log`) uses -- see
  `docs/designissues/2026-07-06-browser-persistence.md` for the v1
  architecture decision (IndexedDB vs. OPFS), the crash/reload
  guarantee mapping, and the quota/eviction honesty section. Prototype
  scope: no compaction, no `navigator.storage.persist()` wiring yet
  (both named as staged next steps); supported update ops are
  `INSERT DATA`/`DELETE DATA`/`CLEAR`/`DROP`/`CREATE`, same subset the
  native `--rw` path accepts.
- CSVW csv2rdf (`csvwToRdf`) added to the npm-entry ABI, the typed API
  (`index.js`/`wasm.js`), and the functional API (`factoidal/fn`:
  `fromCsvw`): raw CSV text + an optional CSVW metadata document
  (tabular-metadata JSON; omitted = schema inferred from the header
  row) to a Dataset, in `standard` (csvw:TableGroup/Table/Row wrapper)
  or `minimal` (bare cell triples) mode. `capabilities()` gained a
  matching `csvw` probe. Engine modules: `CSVW.Metadata.fst` /
  `CSVW.URITemplate.fst` / `CSVW.Conversion.fst` (measured against the
  vendored W3C csv2rdf suite -- see the CSVW program plan's stage
  table for coverage and known gaps: datatype `format` facets,
  list-valued cells, and full inherited-property propagation are not
  yet implemented).
- SHACL Core (`shaclValidate`), ShEx (`shexValidate`), RDFS/OWL-RL
  closure (`owlClosure`), RML (`rmlMap`), and RIF Core
  (`rifEval`) added to the npm-entry ABI and the typed API
  (`index.js`/`wasm.js`) and the functional API (`factoidal/fn`:
  `validate`/`shex`/`fromMapping`/`rif`). `jsonldToRdf` exposes
  JSON-LD-specific options (`base`/`rdfDirection`/`expandContext`/
  `processingMode`); plain `parse(text, {format:'jsonld'})` through
  the npm-entry bundle also now works (previously an unhandled
  format-dispatch case). `capabilities()` gained matching
  `shacl`/`shex`/`owlClosure`/`rml`/`jsonld`/`rif` probes.
- Typed public API: `parse` -> RDF/JS `Dataset`, `query` ->
  `Bindings[]` (Maps of variable -> RDF/JS term) | boolean | Dataset,
  `update`, `serialize`, `canonicalize` (RDFC-1.0), `capabilities`.
- RDF/JS data model (`rdfjs.js`): spec-compliant DataFactory + terms
  with `.equals()`, DatasetCore `Dataset`, converters to/from the
  engine's N-Quads interchange text. Exported as `factoidal/rdfjs`.
- `factoidal/wasm`: same API on the wasm_of_ocaml engine (Node >= 22).
- npm-entry ABI consumer (`bin/npm-entry/entry_jsoo.ml` in the repo):
  persistent string/JSON ABI enabling CONSTRUCT, UPDATE and
  canonicalize; the API falls back to argv-driving the CLI bundle
  until that bundle is built and staged.
- Rewritten `index.d.ts` with self-contained RDF/JS typings; the old
  SRJ-shaped `query()` lives on as `queryRaw()`.
- `node:test` unit suite (`npm test`); entry-dependent tests skip with
  reason "pending npm-entry build".

## 0.1.0-alpha.0 — Initial scaffold, unpublished

Directory layout committed to the main repo under `npm/factoidal/`.
Not yet published to the npm registry.

- `package.json` with dual CJS (`index.js`) / ESM (`index.mjs`)
  entry points, a `browser` condition, and a TypeScript declaration
  file (`index.d.ts`).
- `index.js` wraps the js_of_ocaml-compiled `factoidal.js` bundle in
  an `async` `query(data, query, options)` API with `dataFormat`,
  `entail`, and `output` options.
- `browser.js` mirrors the same API for browsers, fetching
  `factoidal.js` via `fetch()` relative to the module URL.
- `build-ocaml.sh npm` target (in the repo root's
  `formal/fstar/build-ocaml.sh`) populates this directory from the
  existing extraction output.
