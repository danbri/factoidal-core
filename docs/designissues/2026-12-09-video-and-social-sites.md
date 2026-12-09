# Video and social sites: YouTube, Instagram, X, Facebook (2026-12-09)

Tracking: https://github.com/danbri/factoidal-core/issues/1600 (real-page survey: YouTube and social login pages).

Owner, 2026-12-09, verbatim: "How far are we from: Playing popular video sites esp YouTube / Logging into
popular social media sites - IG, X, FB, etc?" then "Yes - add those to target pages". Later the same day, verbatim, relayed by the coordinator: "We should
finish test262 and get wpt for html and css into high 90s before targeting specific socials. Oh also search
engines." So this record is measurement only. No engine work aims at these sites before test262 is
finished and the WPT `html/` and `css/` scores are in the high 90s. The plan in section 8 is the order
after that point; the gaps of stage L0 are general engine mechanisms that WPT also measures, so WPT work
may close them first.

## 1. Result

- YouTube: far. The watch page does not play. The player needs Media Source Extensions (MSE), which the
  engine does not have, and `canPlayType` answers `""` for every type. Before the player, the page shell
  stops at two engine limits (4 MiB of resources, the script step budget). From a cloud address the site
  also sends a bot check (HTTP 302 to `google.com/sorry`, then 429).
- Facebook login: the form shows (it is drawn on the server). No page script runs: all 48 scripts of the
  page are `<script src="data:...">`, and the host refuses `data:` URLs. A login also needs the scripts.
- X login: the page is blank. The form comes from a module script that an inline script adds after the
  `load` event of a `<link rel=stylesheet>`. The engine fires no `load` event for a style sheet, and a
  module script that a script adds does not run.
- Instagram login: from the cloud container, HTTP 429 at the first request. From a GitHub runner, HTTP
  200, but only the loading screen (logo, "from Meta") is drawn: the form is drawn by script, and all 38
  page scripts are `<script src="data:...">`, which the host refuses (the same gap as Facebook).

So the order of work is: (1) the three script loading gaps (data: script URLs, style sheet `load`,
script-added module scripts), which are shared engine mechanisms; (2) the YouTube shell limits; (3) MSE and
the decoders; (4) WebAuthn for passkeys. The bot checks are not ours to control (section 6).

## 2. What was run

- Engine: `build-9fae60660886-foafnaut-linux-x86_64` (core commit 9fae60660886, 50 commits before `main`
  13543f95c at the time of the run), Linux x86-64, Textnaut `--dump --timing --verbose`, through
  `labs/demos/foafnaut/realpages/survey.ts --platform linux` (Deno 2.9.4). The picture is the engine's CPU
  raster (`tests/browser-wpt/reftest-render.ts`), drawn from the recorded responses of the same load.
- Pages (in `realpages/pages.json`, `live_only`):
  `live-youtube-watch` https://www.youtube.com/watch?v=jNQXAC9IVRw (a public video of 2005),
  `live-instagram-login` https://www.instagram.com/accounts/login/,
  `live-x-login` https://x.com/i/flow/login,
  `live-facebook-login` https://www.facebook.com/login/.
- Rules kept: no login, no credentials, no form submitted, one load of each page in a run, the engine's
  own request header fields (user agent `Foafnaut`). Two runs on 2026-12-09 at about 18:26 and 18:29 UTC
  from a cloud container (its outgoing address is a data-centre address). The run in `realpages.yml`:
  section 3.5.
- Local probe of the API surface (no site fetch): a test page that reports `typeof` of each API
  (section 4). Local test pages for the X mechanisms (section 3.3).

## 3. Measured state

### 3.1 YouTube watch page

| | run 1 (18:26 UTC) | run 2 (18:29 UTC) |
|---|---|---|
| HTTP | 200 `text/html` | 302 to `https://www.google.com/sorry/index`, then 429 |
| requests | 24, all 2xx | 4 (1 3xx, 1 4xx, 2 2xx) |
| result | refused by Textnaut: `resources exceed 4MiB` after 168 s wall, 163 s CPU, peak RSS 1,712 MB | the bot check page ("Our systems have detected unusual traffic ... not a robot"), 15 rows |
| script | `halted: step budget exhausted`; one info line from the page (`LegacyDataMixin`) | `Uncaught ReferenceError: solveSimpleChallenge is not defined` (the CAPTCHA script) |
| picture | the page frame only: three grey masthead circles, no video, no title (replayed from the record) | none (document status 429) |

Run 1, what the page asked of the network before the limit: `i.ytimg.com/generate_204`,
`rr1---sn-...googlevideo.com/generate_204`, `rr1---sn-...c.youtube.com/generate_204`,
`/s/player/98ec7f09/player_ias_tcl.vflset/en_US/offline.js`, `static.doubleclick.net/instream/ad_status.js`.
Two limits were hit: `Native HTML: imported style sheets: Lean HTML: resources exceed4MiB` and
`resources of script-made elements: ... exceed4MiB`.

### 3.2 Facebook login page

HTTP 200, 28 or 29 requests (1 to `www.facebook.com`, the rest to `static.xx.fbcdn.net`), load 2.1 to
2.3 s, first layout 2.0 s, 36 rows and 36 links, peak RSS 360 to 455 MB. The picture shows the form: "Log
into Facebook", the two fields, "Log in", "Forgot password?", "Create new account".

Script errors: 48, all `script data:... was not supplied` (13 lines in the log and 35 repeats that the
console gate collapsed). The document has 48 `<script src="data:...">`, no `<script src="https:...">`, and
one `<link rel=stylesheet href="data:text/css...">`, which the picture run also refused (`Native HTML
accepts file, HTTP and HTTPS inputs only`). Cause: the host's `inputURL`
(`labs/demos/foafnaut/native_html_document.ts`) accepts only `file:`, `http:` and `https:`, so the
script resource is never given to the engine (`WebScripts.lean`, "was not supplied").

The page's scripts that do not run include its module loader (`requireLazy`, `__d`), its bootloader (which
reads `e.dataset instanceof window.DOMStringMap`; `DOMStringMap` is missing, section 4) and the deferred
script list. The form has no script behaviour in this state.

### 3.3 X login page

HTTP 200, 6 requests (the document, the style sheet, 4 images), load 1.6 to 2.8 s, 1 row, a blank
picture. No script error is reported.

Cause, from the recorded document: the page's third inline script looks for
`<link rel=stylesheet href=".../styles-DHIPqt6O.css">`. That link is later in the document (byte 7,419;
the script is at byte 5,845), so the script waits for a capturing `load` listener on `document`, then
adds `<script type=module async src=".../entry-client-logged-out-B9OEywdA.js">`. The entry script is
never requested.

Local test pages on the same engine (http://127.0.0.1, no site):

| test | result |
|---|---|
| `load` of a `<link rel=stylesheet>`: capturing listener on `document`, `onload` attribute | neither fires (the style sheet applies) |
| `<script>` added by a script, classic, `src` | runs |
| `<script type=module>` added by a script, `src` or inline | does not run |
| `<script type=module>` in the markup, `src` or inline | runs |
| `<img>` `error` event / `load` event | `error` fires; `load` does not |

So X needs two engine changes before its form can show: the `load` event of a style sheet link (HTML,
"update the rendering" of `link` fetches, `load`/`error` at the element, which bubbles to the capture
listener) and the running of a module script element that is inserted by a script.

### 3.4 Instagram login page

From the cloud container: HTTP 429 `text/html` at the first request, in both runs, 1 request, 0 rows.

From the GitHub runner (section 3.6): HTTP 200, 43 requests, all 2xx, load 5.3 s, first layout 270 ms,
0 rows, peak RSS 592 MB. The picture shows only the loading screen (the logo, "from Meta"). Script errors:
38, all `script data:... was not supplied`. The login form is made by those scripts, so it does not show.

### 3.5 Search engine results pages

Added as live targets with the same rules (`live_only`, one load, no login), for the query
`web browser`: `live-google-search` https://www.google.com/search?q=web+browser,
`live-bing-search` https://www.bing.com/search?q=web+browser,
`live-duckduckgo-search` https://duckduckgo.com/?q=web+browser.

robots.txt, `User-agent: *`: google.com `Disallow: /search`; bing.com `Disallow: /search`;
duckduckgo.com allows a query at the root (`Allow: /?*`) and disallows `/html` and `/lite`. The first try to
load them was refused by the permission check of the automated session; the owner then approved the load
(section 9). One run from the cloud container, 2026-12-09, same engine:

| page | HTTP | requests | load | rows | peak RSS | result |
|---|---|---|---|---|---|---|
| Google | 200 | 1 | 2.2 s | 0 | 211 MB | blank picture, no script error; cause not known (the record was not kept) |
| Bing | 200 | 123, all 2xx | 22.4 s | 167, 35 links | 259 MB | the results are drawn (titles, addresses, snippets, the tabs) |
| DuckDuckGo | 202 | 104, all 2xx | 95.0 s, first layout 40.3 s, 129 s CPU | 103 | 636 MB | a CAPTCHA page: "Unfortunately, bots use DuckDuckGo too ... Select all squares containing a duck" |

Gaps: Google, the cause of the blank page (next run keeps the record locally with
`REALPAGES_KEEP_RECORD`); Bing, load time (22 s, 123 requests); DuckDuckGo, a bot check from the cloud
address, and 40 s of layout for the challenge page.

### 3.6 Run in realpages.yml

Dispatched on `danbri/factoidal-builds` branch `wip/1600-sites`, engine release
`build-9fae60660886-foafnaut-linux-x86_64`, survey tools `wip/1600-sites`, record off:
https://github.com/danbri/factoidal-builds/actions/runs/48375083930 (Linux survey of the four pages).
Result: success (no page crashed). The offline survey had 0 pages (the four pages are live only). Live,
from the GitHub runner:

| page | HTTP | requests | load | rows | peak RSS | script errors | picture |
|---|---|---|---|---|---|---|---|
| YouTube watch | 200 | 24 | refused: `resources exceed 4MiB` after 129 s wall, 127 s CPU | none | 1,773 MB | 1 | none (the replayed picture run hit the same limit) |
| Instagram login | 200 | 43 | 5.3 s | 0 | 592 MB | 38, `data:` scripts | loading screen only |
| X login | 200 | 6 | 1.1 s | 1 | 241 MB | 0 | blank |
| Facebook login | 200 | 29 | 1.8 s | 37 | 442 MB | 48, `data:` scripts | the form |

No site refused the GitHub runner in this run. The Linux verdict counts X (1 row) and Instagram (0 rows)
as "usable", because on Linux the verdict reads only the exit and the first-frame time; read the rows and
the picture.

## 4. API surface (local probe, same engine)

Missing: `MediaSource`, `ManagedMediaSource`, `SourceBuffer`, `navigator.requestMediaKeySystemAccess`
(EME), `navigator.mediaCapabilities`, `PublicKeyCredential`, `navigator.credentials`,
`PasswordCredential`, `IdentityCredential`, `requestIdleCallback`, `Intl.DateTimeFormat`,
`Intl.PluralRules`, `Intl.RelativeTimeFormat`, `Intl.Segmenter` (`Intl` has only `getCanonicalLocales`,
`Locale`, `supportedValuesOf`), `navigator.userAgentData`, `Notification`, `DOMStringMap`,
`HTMLScriptElement.supports`.

Present: `HTMLVideoElement`, `HTMLMediaElement`, `HTMLAudioElement`, `VideoDecoder`, `AudioDecoder`,
`AudioContext`, `crypto.subtle`, the observers (`IntersectionObserver`, `ResizeObserver`,
`MutationObserver`, `PerformanceObserver`), `WebAssembly`, workers, `indexedDB`, storage, `fetch`,
streams, `customElements`, `attachShadow`, `trustedTypes`, `WebSocket`, `navigator.sendBeacon`, canvas
and WebGL constructors.

Media type answers: `video.canPlayType('video/mp4; codecs="avc1.42E01E, mp4a.40.2"')`,
`('video/webm; codecs="vp9, opus"')` and `('audio/mp4; codecs="mp4a.40.2"')` all give `""`.
`navigator.userAgent` is `Foafnaut`.

## 5. Ranked gaps, with counts

Counts are from the runs above. "Blocks" means: the target cannot pass this point until the gap is closed.

### YouTube: the page shell

1. Resource limit: `resources exceed 4MiB` (imported style sheets, and resources of script-made elements).
   1 of 1 run that got the page. Blocks.
2. Script step budget: `halted: step budget exhausted`, 1 of 1. Blocks the player script.
3. Time and memory: 163 s CPU and 1,712 MB before the refusal (the survey budgets are 5 s first frame and
   1,500 MB).
4. `Intl.DateTimeFormat`, `Intl.RelativeTimeFormat`, `Intl.PluralRules` (view counts, dates): missing.
   Not yet seen as an error, because the page stopped first.

### YouTube: the player path

1. `MediaSource` and `SourceBuffer` (MSE): missing. YouTube's web player gives segmented streams (DASH)
   through MSE. Blocks all playback.
2. `canPlayType` and `MediaSource.isTypeSupported`: `""` and absent. The player chooses formats from these
   answers. Blocks.
3. Decoders behind the `<video>` element for H.264/AAC (MP4) and VP9/AV1/Opus (WebM). The 2026-11-26 rule
   ("Audio first ... Video waits") puts this after audio.
4. EME (`requestMediaKeySystemAccess`): missing. Not needed for public videos without DRM; needed for some
   content.
5. `navigator.mediaCapabilities`: missing (used to choose a resolution).

### Login pages: what stops the form from showing

1. `data:` script and style sheet URLs refused by the host. Facebook: 48 scripts and 1 style sheet (the
   form shows without them, but nothing on it works). Instagram: 38 scripts (the form does not show).
2. No `load` event for `<link rel=stylesheet>`. X: 1, and it blocks the page.
3. Module script added by a script does not run. X: 1 (the entry script), blocks.
4. No `load` event for `<img>` (seen in the local test; the targets did not reach it).
5. `DOMStringMap` missing (Facebook's bootloader tests `dataset instanceof DOMStringMap`).
6. Instagram: after the `data:` scripts run, the next gaps are not known yet.

### Login pages: what the bot checks and the login need

1. The site's view of the client: address reputation (data-centre address: YouTube 302/429 on the second
   load; Instagram 429 on the first), the user agent `Foafnaut`, the missing `navigator.userAgentData`.
   We do not control these checks (section 6).
2. CAPTCHA scripts: YouTube's `google.com/sorry` page loads reCAPTCHA (`recaptcha__en.js`), and
   `solveSimpleChallenge` was not yet defined when its inline handler ran.
3. Passkeys: `PublicKeyCredential` and `navigator.credentials` are missing. Password login does not need
   them; passkey login does.
4. `navigator.credentials` also serves password managers (`PasswordCredential`, the Credential
   Management API).

## 6. Bot checks: a risk we do not control

A site decides from facts that the engine sends or exposes: the address, the TLS and HTTP/2 fingerprint,
the user agent and client hints, JavaScript behaviour (timers, canvas, WebGL, fonts), and the order of
requests. These checks change without notice, differ by region and by address, and give no reason. The
measured cases: YouTube sent a bot check on the second load in three minutes from the same address;
Instagram refused the first load.

Rules for this work:

- We do not imitate another browser's user agent or fingerprint to pass a check. That is a separate owner
  decision, and "Boring mode" (2026-12-07) does not decide it.
- A survey result from a cloud address that a site refuses is `site-refused`, not an engine failure. The
  number that counts for "can a person log in" comes from a run on a person's own network (the owner's Mac
  or phone), recorded as such.
- No credentials are used in an automated run. A login test, if the owner wants one, is a manual run with a
  test account of the owner, and its record holds no secret.

## 7. Terms and robots rules (checked 2026-12-09)

| site | robots.txt, `User-agent: *` | terms |
|---|---|---|
| youtube.com | `/watch` is not disallowed (`/login`, `/results`, `/get_video` and others are) | The Terms of Service forbid access "using any automated means (such as robots, botnets or scrapers)" except public search engines under robots.txt or with written permission (https://www.youtube.com/t/terms) |
| instagram.com | `Disallow: /` | robots.txt header: automated collection is prohibited without written permission; Meta's Automated Data Collection Terms apply (https://www.facebook.com/legal/automated_data_collection_terms) |
| x.com | `Disallow: /`, `Crawl-delay: 1` | The Terms of Service forbid crawling or scraping "in any form, for any purpose without our prior written consent" (https://x.com/tos) |
| facebook.com | `Disallow: /` | as Instagram (Meta) |
| google.com | `Disallow: /search` | not checked |
| bing.com | `Disallow: /search` | not checked |
| duckduckgo.com | root query allowed (`Allow: /?*`); `/html`, `/lite` disallowed | not checked |

What the survey does about this: no snapshot of these pages is made or vendored (`snapshot.ts` skips a
`live_only` page); the survey keeps no page content in git (the record is deleted after the run; the
summary keeps status codes, counts, error messages and the URL path without query). One load a run, no
retry, no probe fetch. They run on each release (owner's decision, section 9).

## 8. Staged plan

### Video (YouTube)

Stage V0. Shell limits. Make the 4 MiB resource limit and the step budget per-page settings with
measured defaults, and measure the watch page offline from a record (`REALPAGES_KEEP_RECORD`, local only,
not committed). Check: the watch page reaches its first frame with title and description. Measure: CPU and
RSS against the survey budgets.

Stage V1. Media type answers in Lean. `canPlayType` and `isTypeSupported` answer from one Lean table of
the decoders that the host says it has (an empty table gives `""`, as now). Check: the WPT
`media-source/` and `html/semantics/embedded-content/media-elements/` subtests for these methods.

Stage V2. MSE in Lean. `MediaSource`, `SourceBuffer`, `SourceBufferList`, byte stream parsing of fMP4 and
WebM (init segments, media segments, the coded frame processing algorithm and buffered ranges) in Lean.
Check: WPT `media-source/`. This stage gives no picture yet; frames go to stage V3.

Stage V3. Decoders through the OS, with Lean contracts. The 2026-11-26 decision applies: the Mac host may
use VideoToolbox; every part that is not Lean has a contract in Lean, Lean checks its inputs and outputs,
it is a named assumption of the paths that use it, and a conformance or differential test runs it in CI.
The same form for MediaCodec on Android and the iOS VideoToolbox. Audio (AAC through AudioToolbox) is
already approved. Linux: no OS decoder is approved; a vendored decoder Wasm module in
`danbri/factoidal-builds` `third_party/media-decoders` (the audio route) needs the owner's decision for
video codecs (H.264 and its patents; VP9 and AV1 are royalty-free).

Stage V4. The `<video>` element on the frame path: frames as GPU textures, timing with the audio clock,
`requestVideoFrameCallback`. Check: the frame budget gate (`skills/rendering-performance`).

Stage V5. EME, only if the owner wants DRM content. Not in scope until then.

### Login (Instagram, X, Facebook)

Stage L0. The three script loading gaps, as shared engine causes (record on
https://github.com/danbri/factoidal-core/issues/1546, shared engine causes found by forms work):
`data:` URLs for scripts and style sheets (decoded by Lean, per the Fetch "data: URL processor"), the
`load` and `error` events of `<link>` and `<img>`, and module scripts inserted by a script. Check: WPT
`html/semantics/scripting-1/the-script-element/`, `html/semantics/document-metadata/the-link-element/`,
`fetch/data-urls/`; then the X form shows and Facebook's scripts run.

Stage L1. The missing APIs the pages then report (`DOMStringMap`, `Intl` formatters,
`requestIdleCallback`, whatever the next survey counts), in the order of their counts.

Stage L2. Password login, manual. The forms work with a test account of the owner, run by the owner on
their own network. Recorded with no secret.

Stage L3. WebAuthn platform authenticators through the OS, for passkeys: `PublicKeyCredential` and
`navigator.credentials.create/get` decided in Lean (the WebAuthn Level 3 algorithms: RP ID checks,
client data, the origin rules), with the authenticator in the OS: the macOS and iOS
`ASAuthorizationPlatformPublicKeyCredentialProvider`, Android Credential Manager, Windows Hello. The OS
holds the keys; no key material enters Lean. A risk token and the experimental code notice apply until
expert review. Check: WPT `webauthn/` with the virtual authenticator of WebDriver, then a manual passkey
login.

Stage L4. Bot checks: observe only. Record each refusal by class (`site-refused`, the HTTP chain, the
words) from cloud runs and from the owner's own network. No change to the engine's identity without an
owner decision.

## 9. Decisions of the owner

Owner, 2026-12-09, verbatim: "1 each release 2 yes 3 whatever codecs are mainstream conventional for this,
ideally opensource but we are not zealots on this point", to these questions:

1. Run the seven live pages on every release, or only when dispatched? Answer: each release (live,
   information only). `on_request` is removed from them.
2. May a session load the Google, Bing and DuckDuckGo results pages for the survey? Answer: yes.
3. Which video codecs on Linux (stage V3), from which source? Answer: the mainstream conventional codecs
   for web video; open source is preferred, not required. Coordinator's reading, not the owner's words:
   H.264 and AAC in MP4, VP9 and Opus in WebM, AV1; open-source decoders where they exist (for example
   dav1d for AV1, libvpx for VP9, Opus); the OS decoder where the OS has one (VideoToolbox, MediaCodec);
   each with the Lean contract and the vendoring rules of 2026-11-26. This stays after the order rule of
   section 0 (Test262 and WPT `html/` and `css/` first).

## 10. How to repeat

```bash
cd labs/demos/foafnaut
deno run -A realpages/survey.ts --platform linux --engine libweb-render.so --out /tmp/rp \
  --only live-youtube-watch,live-instagram-login,live-x-login,live-facebook-login,live-google-search,live-bing-search,live-duckduckgo-search
```

Without `--only` the run takes every live page. A Linux host checkout needs `tests/browser-wpt` for the
picture. `REALPAGES_KEEP_RECORD=DIR` keeps the recorded responses for local study; they hold the sites'
bytes and are never committed or published.
