# The ident demo release and the general picture (2026-12-04)

Status: plan of the coordinator session. The stages are tracked in
https://github.com/danbri/factoidal-core/issues/1406 (release 0.42.0: the ident demo). The owner's
words are quoted; each reading of them is marked.

## 1. What the owner asked

Owner, 2026-12-04, verbatim, after phone build 13 (record section 9.27 of
`docs/designissues/2026-12-03-bubblepopview-frame-path.md`):

> "i'd like to see synthesis of progress so far into a release-grade demo, even if it leaves us with
> dangling issues to follow up on"

> "After all, this is just one page; the web contains billions! we need to step back and look at the
> general picture. Also a release means I can send the demo to friends to try."

Three things follow. The work on the ident page ends in a release. A person outside the project can
try that release. After it, work is judged on many pages, not on one.

## 2. Related work (searched 2026-12-04)

- https://github.com/danbri/factoidal-core/issues/1337 (iOS host and BubblePopView) and
  `docs/designissues/2026-12-03-foafnaut-ios-browser-foundation.md` (stages from the test app to the
  browser on iOS; TestFlight after its stage 4).
- https://github.com/danbri/factoidal-core/issues/1381 (frame path, frame budget gate).
- https://github.com/danbri/factoidal-core/issues/1303 (restore the browser's built-in demo and
  developer pages) and https://github.com/danbri/factoidal-core/issues/1332 (retire the Deno release
  paths): the desktop release path changed on 2026-12-01 to the BubbleWrap native host.
- https://github.com/danbri/factoidal-core/issues/1229 (the web-render Wasm link on Linux needs
  libuv symbols): it can hold a new Hub engine.
- https://github.com/danbri/factoidal-core/issues/1169 (audio in Foafnaut).
- Release notes of 0.40.0: `docs/20261201-foafnaut-0400-release.md`. Release rules:
  `skills/npm-release/SKILL.md` ("One owner per release"), `skills/foafnaut/SKILL.md`.
- CLAUDE.md, owner, 2026-12-03: a later "promotional animation" rendered on an iPhone; mobile needs
  fluid motion; the iOS test app is the first stage of the browser on iOS.

## 3. Channels: who can try what

| Channel | What the person does | State on 2026-12-04 | What this release adds |
|---|---|---|---|
| Desktop browser, Apple Silicon Mac | `foafnaut --update`, then `foafnaut` (npm launcher), or download the `foafnaut-native-darwin-arm64` archive, check `SHA256SUMS`, run `./foafnaut` | Last published: 0.40.0, core 937aabdccf2c (`latest/foafnaut-native-darwin-arm64.json` of `danbri/factoidal-builds`). Signature is ad hoc: no Developer ID, not notarized, so a download in a browser is blocked by Gatekeeper; the launcher route is not | The engine of phone build 14; the ident page on the new tab page |
| Desktop browser, Linux x86-64 | `foafnaut --native --update` | Last published: core 937aabdccf2c | The same |
| Hub (our engine as WebAssembly in the person's own browser) | Open https://danbri.github.io/factoidal/web/hub/foafnaut/?page=NAME.html | Engine of core 86135f0d7 (`latest/foafnaut-web.json`). A page's `AudioContext` is refused (`docs/web/hub/foafnaut/browser-worker.mjs`). The Hub does not ask for compositor layers. No record of a test in Safari on an iPhone | The ident page in the page list, without sound. A new Hub engine only if the Wasm link passes |
| iPhone app | Nothing a friend can do | Free personal team: installs from Xcode to the owner's devices only, profile valid 7 days (`skills/foafnaut-ios/SKILL.md`, trap 1) | No change. The owner can send a screen recording. TestFlight: section 6 |

The owner said on 2026-11-25 that the build inside another browser is a curio, and on 2026-11-27 that
the mission is an independent browser. So the channel that shows the product is the desktop browser.
The Hub URL is the channel with no install; it shows the page with an older engine path and no sound,
and the release note says that.

## 4. The release

Version 0.42.0 (the newest is 0.41.0 of 2026-12-01). Stages R1 to R5 and their checks are in
https://github.com/danbri/factoidal-core/issues/1406. In short:

- R1: the engine is the frozen commit of phone build 14, after the Linux gates and a run on the phone.
- R2: the ident page becomes a built-in demo page (one source file; the iOS build and the pages
  folder must hold the same bytes, with a test). Release note. Version files.
- R3: packages and release tests in `danbri/factoidal-builds`. The release tests give two numbers of
  the general picture for this engine: the Web Platform Tests share and the real pages survey.
- R4: the public site and, if possible, a new Hub engine.
- R5: the iPhone app for other people (section 6).

Open items do not hold the release. Each one has an issue; the list is in the release issue.

## 5. The general picture

### 5.1 What the ident work changed for all content

These changes are in the engine or in the shared host code, with a gate that does not name the ident
page, or with a page set:

- CSS animations of `transform` and `opacity` run in the render call, with no script turn and no
  layout for each frame (compositor; gate `tools/frame-budget.py`, pages `many-svg`, `many-html`,
  `click-svg`, `click-html`, `ident-*`).
- Compositor layers on the GPU are the default frame path (`tools/ios/layers-gate-pages.json`, 14
  pages: on Linux 6 pass the picture compare with layers and 8 make no layer).
- A frame with a new layout: 180 to 228 ms on the phone in build 10, 33 ms in builds 11 and 13.
- The Web Audio engine computes no kernel when no node is actively processing (build 14).
- The start of a page: session creation and the first script turn cost fewer instructions (build 14).
- Tools: frame budget gate with budgets in the repository, instruction counts for one call, one-second
  records on the device, CPU by thread group, the start line, the phone build chain.

Fitted on the ident page, and marked so where written: the frame budget numbers of the `ident-*`
pages, the parts (0-5 s, 5-20 s, 20-25 s, 25 s on) of the phone reports, the raster rules of layers
stage 1 (chosen from one dump).

### 5.2 Numbers on other content that the tree records

| Measure | Newest record in the tree | Source |
|---|---|---|
| Web Platform Tests | 92.82% of 2,275,702 subtests (85.49% without `encoding/`), release 0.38.1, Linux and Apple Silicon | `docs/20261130-foafnaut-paired-wpt.md` |
| Real pages survey (desktop, live) | 24 pages: 6 usable, 17 slow, 1 unusable, 0 crashed, at 3f499a901 | `docs/designissues/2026-11-25-foafnaut-architecture-briefing.md` |
| SVG Tiny 1.2 pixel suite | 136 close, 172 mismatch, 185 need animation, 2 refused, 1 unavailable (of 496), 2026-11-26 | `tests/browser-wpt/svg-tiny-pixels-20261126-b69bcd66d.json` |
| Layers picture gate | 14 pages; 6 pass, 0 fail, 8 make no layer (build 14 stage 1, Linux) | `tools/ios/layers-gate-pages.json` |
| Frame budget gate | 17 pages; 79 pass, 0 fail, 18 expected failures, 11 not run (out of 108 checks; host branch of build 14) | `tools/frame-budget/pages.json` |

The real pages number is the one that a friend with the desktop browser meets first: 17 of 24
everyday pages were slow on 2026-11-25. No number of the phone work has been measured on those pages.

### 5.3 Kinds of content and where each one stands

| Kind | Pages in the tree | Path of a frame today | Measured on Linux | Measured on the phone |
|---|---|---|---|---|
| CSS animation and transition of transform and opacity | `finite-animation`, `timer-transitions`, `many-svg`, `many-html`, `click-*`, ident pages | Compositor values in the render call; layers on the GPU | Yes (frame budget, picture gate) | Ident page only |
| Animation of other properties (colour, filter, clip, size) | none as a gate page | Layout or paint for each frame | No page | No |
| Script for each frame (`requestAnimationFrame`, canvas) | `particle-rex` | One script turn for each frame; the cost is in BubblePopJS | Script turn time on the Linux rig; cost with layers asked is open | No |
| Static text, fonts, long pages | `lettering`, `status`, `long-text-scroll*` | No layer; scroll bands kept (ScrollPlan) | Yes for scroll (frame budget) | No: the iOS host has no scroll |
| SVG, static | `svg-gallery`, SVG Tiny suite | Scene shader | Pixel suite | No |
| Forms and input | `search` | Layout after input | Picture gate page | Scripted taps only |
| Sound | ident sound page, `tone.html` | Web Audio engine on a Lean task, host sink | Kernel counts, sample compare | Ident page only |
| Pages from the network | real pages survey | Desktop host only | Survey on each release | No: the iOS host makes no network request |
| Video and other media | none | Not built (audio first, owner 2026-11-26) | No | No |

### 5.4 What is not known

- Any frame number on the phone for a page that is not the ident page.
- Scroll on the phone (speed, memory, heat): the host has no scroll.
- The effect of the build 14 engine on the real pages survey and on the Web Platform Tests share.
- The Hub in Safari on an iPhone.

### 5.5 The first steps after the release (proposal)

1. A page set on the phone: the test app takes the page from a launch argument and bundles the
   pages of the layers gate; the run list has one line for each page; the report has one row for
   each page with the same fields as the ident runs (frames served, longest frame, CPU by thread at
   rest, footprint, start line). No budget of the ident page is copied to another page.
2. The real pages survey and the paired Web Platform Tests run on the release engine (they run in
   R3), read by kind of page: which of the 17 slow pages are slow in script, in layout, in the
   first frame.
3. From those two tables, the order of work is by the count of pages that a repair helps, not by
   the gain on one page.

## 6. Decisions for the owner

1. **iPhone for other people.** TestFlight needs the paid Apple Developer Program (99 USD for each
   year). With it: internal testers (people added to the team) need no review; a public link needs
   Apple's beta review. The app shows only pages in its own bundle, so it does not browse the web;
   the rules for browser engines on iOS apply to a later browser app, not to this demo (to confirm
   with Apple's current text before an upload). Without the program there is no route to another
   person's iPhone.
2. **Release manager.** The coordinator session names itself in the release issue, because the
   owner asked this session for the release. Stage R3 needs write access to
   `danbri/factoidal-builds` for this session (an approval prompt). Another session can take R3 if
   the owner says so in the issue.
3. **The tag.** A cloud session cannot write tags (HTTP 403). The owner makes `v0.42.0`, or the
   builds workflow does.
