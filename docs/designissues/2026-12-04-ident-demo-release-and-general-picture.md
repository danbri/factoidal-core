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

### 4.1 The build in `danbri/factoidal-builds` before the tag (2026-12-04)

The tag `v0.42.0` goes on a commit for which one whole `build.yml` run is green: engines, host
tests, the macOS bundle and the publish job. The last run with every job done was of 2026-12-01
(https://github.com/danbri/factoidal-builds/actions/runs/46755968128). From 2026-12-02 the engines
job failed, so the host tests job and the macOS bundle job did not run, and each failure was
behind the one before it. The repairs, in the order in which the failures showed:

1. `0ecea3982`: the SVG CSS integration test expected a refusal of group opacity, which the engine
   now reads.
2. `ddf225829`: `Core_Prim_FloatOfNat.o` was absent from three link lists of the engines build;
   `8c793ed62` adds a check of imports and test files that runs in a cloud container.
3. `499766461`: the size reference of the renderer Wasm
   (https://github.com/danbri/factoidal-core/issues/551, binary budget).
4. `98ce0385d`: two test files of 2026-12-03 were in the pure Deno step of `test.sh`, which has
   read permission only. The engines job passed for the first time in the run on `ddee3f0c9`
   (https://github.com/danbri/factoidal-builds/actions/runs/47360530008), and then the host tests
   job showed this failure (193 passed, 1 failed).
5. `73ff37dea`: the macOS bundle job of the same run failed a memory budget of the Spinal Tap page
   (`rss_mb.growth_after_warmup` 160.7 MB against a maximum of 128; 81 MB on 2026-12-01). The check
   runs only in that job. Three engines on one Linux machine showed that the release engine has a
   lower peak than the engine of 2026-12-01 (566 to 595 MB against 607 to 630 MB), and that the
   measure gives 2 to 85 MB on one machine and one engine. The maximum went to 256 with that
   evidence in its `accepted` text; a better measure is
   https://github.com/danbri/factoidal-core/issues/1419 (the memory measure varies more than its
   budget). Not measured: two engines on one macOS machine.

Each repair of a file that the build reads changes the commit that the build must test, and one
run takes about 2 hours (engines 54 minutes, then host tests 4 minutes and the macOS bundle about
50 minutes). Rules that follow, with the commands:

- The Deno steps of `test.sh` run in a cloud session in about 1 minute:
  `bash labs/demos/foafnaut/pure-tests.sh` (Deno from npm; `skills/foafnaut/SKILL.md`, section
  Test). Run it before a release commit and before a commit that adds a `*_test.ts`.
- When a job of `build.yml` fails for more than one day, the jobs behind it have no result for all
  commits of those days. Before a release commit, list the test files and the build inputs that
  changed since the last run in which each job ran, and run what a cloud session can run.
- A release commit is named in the records only after its whole run is green. Until then the
  records say "candidate".
- A budget that fails in the release build gets a comparison of two engines on one machine before
  any change to it: three runs for each engine, the same host script. One value of a noisy measure
  does not show a defect and does not show its absence.
- A local check says which library it ran with (sha256 and engine commit).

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
| Frame budget gate | 17 runs on 8 documents; 85 pass, 0 fail, 19 expected failures, 0 stale (out of 104 checks; frozen build 14, `103dd8735`) | `tools/frame-budget/pages.json` |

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

### 5.6 Cost of a frame on the gate documents (build 14 engine, Linux, 2026-12-04)

Source: the saved measure of the frame budget gate on the frozen engine of phone build 14
(`python3 tools/frame-budget.py measure --instructions`, library sha256 4ab49b2e…917c, 402x778
points at scale 3, load average 2.3 on 4 cores). The time is the wall time of the engine render
call on Linux. It has no GPU draw and it is not a phone time: the app page has 391 of 640 calls
above 16.7 ms in this run, and the phone serves 60 of 60 frames on the same page. Use the times to
compare documents with each other. Instruction counts (Mi = million instructions, callgrind) do
not change with the load.

The gate has 17 runs on 8 documents: two ident pages, the status page, and five fixtures that were
written for the gate. No run is on a page from the network.

| Run | Content | Render call: median, p95, max (ms) | Calls above 16.7 ms | Instructions |
|---|---|---|---|---|
| `ident-cut-paper` | Ident, no sound | 10.4, 18.9, 41.1 | 27 of 240 | 68.6 Mi for each call |
| `ident-sound` | App page, sound, one tap | 14.5, 29.0, 77.1 | 391 of 640 | first script turn 7,759 Mi |
| `many-svg` | 1,000 SVG `rect`, each with a `transform` animation | 75.6, 103.4, 103.8 | 60 of 60 | not counted in this run |
| `many-html` | 1,000 `div`, each with a `transform` animation | 474.8, 600.3, 654.7 | 60 of 60 | first turn 5,828 Mi |
| `click-svg` | One SVG shape, a click starts a transition | 0.9, 1.3, 2.8 | 1 of 120 | 6.5 Mi for each call |
| `click-html` | One `div`, a click starts a transition | 0.1, 2.5, 3.7 | 0 of 120 | 13.6 Mi; repeated call 1.5 Mi |
| `status-static` | Status page, no change | 0.4, 0.5, 0.5 | 1 of 12 | 1.1 Mi for each call |
| `long-text-scroll` | Long text, scroll, plain path | 307.2, 416.4, 420.4 | 30 of 30 | 2,176 Mi for each call |
| `long-text-scroll-band` | Same, scroll bands as layers | 15.4, 159.1, 161.1 | 13 of 30 | 19.5 Mi for each call |
| `long-text-scroll-kept` | Same, the host keeps bands | 0.0, 0.0, 163.2 | 3 of 60 | 3 engine calls in 60 frames |
| `long-text-scroll-kept-fast` | Same, 5 times the scroll speed | 0.0, 167.2, 188.7 | 10 of 60 | 779 Mi for each call; 10 engine calls |
| `status-class-change` | Status page, one class change (colour) | 0.4, 0.5, 110.8 | 2 of 45 | 536 Mi for the call after the change |
| `long-text-class-change` | Long text, one class change (colour) | 1.5, 2.0, 328.8 | 2 of 45 | 1,525 Mi for the call after the change |

The other four runs (`ident-sound-input`, `ident-sound-layout`, `ident-sound-memory`,
`ident-sound-rest`) measure input, one layout and the sound engine of the app page.

What the table shows, with the issue for each cost:

1. **A `transform` animation on HTML elements lays out the page in each frame.** `many-html`: 48
   layouts in 48 steady frames (reason `unpaintableSlot`), and a render call 33 times as long as
   the app page. The same animation on SVG shapes makes 0 layouts. `click-html`: 19 layouts in a
   300 ms transition. An HTML element has no paint slot for `transform` or `opacity`. A transition
   or animation on an HTML element is the usual case on pages from the web, so this is the cost
   that most pages with motion meet.
   https://github.com/danbri/factoidal-core/issues/1391 (compositor: cases that still lay out),
   items 1 and 2.
2. **The cost of a frame grows with the count of animated shapes.** `many-svg`: 0 layouts, and a
   render call 5 times as long as the app page. The engine makes the whole scene again in each
   frame. https://github.com/danbri/factoidal-core/issues/1391 item 6 (512 Mi for each call on an
   earlier library) and https://github.com/danbri/factoidal-core/issues/1389 (steady frame: data
   kept between frames and on the GPU).
3. **Scroll.** On the plain path each scroll frame makes the whole scene again: 2,176 Mi, 21 times
   the app page. With bands that the host keeps, most frames make no engine call; a frame that
   needs a new band takes 160 to 190 ms on Linux (3 of 60 frames; 10 of 60 at 5 times the speed).
   The iOS host has no scroll.
   https://github.com/danbri/factoidal-core/issues/1393 (iOS host: no scroll path).
4. **A style change that moves no box makes a layout.** One class change that changes a colour:
   536 Mi on the status page, 1,525 Mi on the long text page (111 and 329 ms on Linux).
   https://github.com/danbri/factoidal-core/issues/1397 (a style change that moves no box makes no
   layout).
5. **The start of a page.** The first turn costs 5,828 Mi on a page with 1,000 boxes and no
   script, and 7,759 Mi on the app page.
   https://github.com/danbri/factoidal-core/issues/1398 (start of a page).
6. **A static page and a single small transition are inside the budget:** 0.1 to 0.9 ms for each
   call on Linux.

Estimate, not a measurement: on the phone (build 6, scale 2) a render call of 72.7 Mi took 4.3 to
4.5 ms. At that rate a call of 512 Mi (item 2) is about 30 ms, a call of 2,176 Mi (item 3) is
about 130 ms, and a call of 3,139 Mi (item 1; the count is in issue 1391) is about 190 ms. So
items 1, 2 and 3 are above the budget of a 60 Hz frame on the phone. The page set on the phone
(step 1 of section 5.5) replaces this estimate.

Kinds of content with no run in the frame budget gate: a page from the network, a script for
each frame (`particle-rex` is in the picture gate only), canvas, images, web fonts, forms with
text input, an animation of a property other than `transform` and `opacity`, a page whose script
listens for animation events.

Order of work that follows (proposal; by the count of pages that a repair helps):

1. Paint slots for `transform` and `opacity` of HTML elements (issue 1391, items 1 and 2).
   Measurement and design: `docs/designissues/2026-12-04-html-paint-slots.md`.
2. Scroll in the iOS host with kept bands (issue 1393), then the cost of one new band.
3. The steady frame (issue 1389): kept compile and tile lists, values on the GPU, no engine call
   on a tick where nothing can change.
4. A style change that moves no box (issue 1397).
5. The start of a page (issue 1398).
6. The other cases of issue 1391 (other animated properties, event listeners, WPT on the
   compositor path), and runs for the kinds of content that the gate does not have.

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
