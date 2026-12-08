# Foafnaut on iOS and iPadOS: from the test app to the browser (2026-12-03)

Tracking: https://github.com/danbri/factoidal-core/issues/1337 (Build Foafnaut for iOS and define
BubblePopView). Status: a record of the code as it is, and a proposal. The owner approves the
stages (section 6) and the decisions (section 8).

The [6 December shared-startup continuation](2026-12-05-native-ui-reconciliation.md#shared-startup-and-first-input-6-december)
replaces the separate eager UIKit startup/input path with consumed shared
transport around the existing Lean decisions. Its dated checks and remaining
application/device limits are in the [worknote](../20261206-native-startup-and-incremental-builds.md).
The inventory below remains the historical 3 December baseline.

Base of this record: `main` at `0f41ad4d6`. Where a part is only on a branch, the record names the
branch. The branch of phone build 9 is `wip/ios-build-9-candidate` (head `7f0cbd270`, 91 commits
not on `main`).

**Result.**

1. Most of the engine work of this week is general engine code. But it was measured on the ident
   page only, and most of the phone host work is not on `main`.
2. The two Rust hosts send different requests. The iOS host does not reach the scroll, link, find
   and kept-chrome paths of the desktop host. The desktop host does not reach the CSS compositor
   path (`timelineMs`) of the iOS host. One shared host core removes this difference. It is the
   first change to make (section 4).
3. The largest gaps to a browser: no navigation or network on iOS, no scroll or gestures, and all
   engine calls on the main thread, so input waits for page scripts (section 5).

## 1. The owner's words and the scope

Owner, 2026-12-03, verbatim:

> "YES, entire Foafnaut browser running on iOS and iPadOS is (and was) always a MAJOR GOAL. This
> particular first experimental iOS demo app (the animation) serves to shake out issues:
> bureacracy and busywork around Apple's developer tooling and program; get ios builds into our
> regular routine"

> "we don't want ... treating mobile as inherently a reduction of desktop capabilities. For this
> we need fluidity"

> "I hope all this work generalises to other web content on same engine/browser"

> "You should be laying a foundation for the ios build of complete foafnaut browser..."

The full quotes are in `CLAUDE.md`, sections "Foafnaut on iOS and iPadOS is a major goal" and "The
phone work must hold for all web content, and it is the foundation of the browser on iOS".

Scope of this record:

- What exists on iOS today (section 2).
- Which parts of this week's speed work hold for all web content (section 3).
- The request contract of the two Rust hosts, and a shared host core (section 4).
- The gap from the test app to the complete browser, stages, checks, decisions (sections 5 to 8).

Out of scope: the "character" of the mobile browser. The owner defines it. This record does not
propose a design for it.

Rules that apply (from `CLAUDE.md`): browser decisions are in Lean; page JavaScript runs on
BubblePopJS only, page WebAssembly on BubblePopWASM only ("No V8, no engine of another browser");
the native build is the product ("Foafnaut is native first"); no Deno on a device path ("One host
runtime" does not apply to the phone, because a JIT host is not used there: not checked against
Apple's rules).

## 2. What exists on iOS today

Result: one test app shows one bundled page. It draws, plays sound and takes one finger. It has no
navigation, no scroll, no text input and no lifecycle handling.

**App and page.** `tools/ios/Probe.m` (`ProbeSceneDelegate`, scene delegate) reads
`FirstPage.html` from the app bundle and makes one `BubblePopView` inside the safe area. The page
is a copy of `tools/ios/pages/foafnaut-ident-cut-paper.html` or
`foafnaut-ident-sound-noconv.html`, chosen at build time by `BUBBLEPOP_FIRST_PAGE`
(`tools/ios/signing/prepare-inputs.sh`, line 7). The app sets dark mode and a black background
(`Probe.m`, `overrideUserInterfaceStyle`). `Info.plist`: portrait only on iPhone, four
orientations on iPad, `CADisableMinimumFrameDurationOnPhone` true, `UIApplicationSupportsMultipleScenes`
false.

**View.** `tools/ios/BubblePopView.m` (808 lines on `main`; 1,461 on the build 9 branch).
`BubblePopView.h` has one method: `initWithDocument:`. The view layer is a `CAMetalLayer`
(`layerClass`, line 173).

**Engine ABI calls.** Through the Rust view host `tools/ios/view-host/src/lib.rs`:

| C function | Engine call | Use |
|---|---|---|
| `bpk_view_create` (line 110) | `web_session_new` | one session for each view |
| `bpk_view_query` (line 384) | `web_session_call` (JSON) | script turns: `start`, `presentation`, `actions` |
| `bpk_view_render` (line 288) | `web_session_call_bin` (binary packet) | one frame; decode (`decode_packet`, line 141), GPU (`gpu::Gpu::present`) |
| `render_plan` (lines 29 to 66) | `web_render_plan` | the WebGPU plan for the shader |
| `bpk_view_redraw` (line 310) | none | test only: draw the last scene again |

`tools/ios/view_host.rs` (84 lines) is an older copy of the same glue with no GPU. Not checked
whether a build still uses it.

**Input.** One touch at a time (`multipleTouchEnabled = NO`, line 185). `touchesBegan`, `Moved`,
`Ended` and `Cancelled` (lines 411 to 432) send WebDriver pointer actions with `pointerType: touch`
in a script turn (`pointer:phase:at:`, line 356). Lean does the hit test and decides user
activation (`WebScripts.performInput`). No scroll, pinch, long press, keyboard or text input. The
build 9 branch adds scripted taps (`-BubblePopTaps`) and a WebDriver endpoint behind
`-BubblePopDangerouslyEnableWebDriverOverNetwork` (`tools/ios/wd-listener/`).

**Sound.** `prepareAudio` (line 154): `AVAudioSessionCategoryPlayback`, session active, rate and
output latency to the engine in `FOAFNAUT_AUDIO_RATE` and `FOAFNAUT_AUDIO_LATENCY`. The engine's
sink is `formal/lean4/ffi/audio_sink.c` (RemoteIO). The start request has
`dangerouslyPermitAudio: true` for every document the view gets (line 448). No handler for audio
interruptions (a search for `Interruption` in both host versions finds nothing).

**Safe area.** The view fills the safe area (`Probe.m`); the test label uses `safeAreaInsets`
(line 270). The engine gets the safe-area size as its viewport.

**Lifecycle.** On `main`: the display link stops when the view leaves its window
(`didMoveToWindow`, line 234). No handler for background, foreground, memory warning or loss of
the GPU surface. On the build 9 branch: a memory warning observer
(`UIApplicationDidReceiveMemoryWarningNotification`) that goes to `layerLimits.memoryWarning`;
still no background or foreground handler.

**Threads.** All engine calls run on the main thread in the display link callback. The sound uses
its own Lean task. Source: frame path record, section 10.1.

**Output.** One JSON line each second on standard error (`bubblepopFrames`, fields at line 665),
with frame times, the time split, GPU pass time, CPU time, thermal state and Low Power Mode. Also
`bubblepopTouch`, `bubblepopIdle`, `bubblepopAudio`, `bubblepopRenderScale` and a window picture
at 3 s (`writeSnapshot`, line 786). Tools: `tools/ios/perf/phone-records.py`,
`tools/ios/perf/pull-window.sh`.

**Build.** `tools/ios/build-device.sh` starts `tools/ios/build_device_lib.py` (default `-O3`, line
46). Steps `runtime`, `libuv`, `core-c`, `core` and `engine` ran on a Mac; `fetch`, `inputs`,
`app`, `install` and `console` are written but not yet run on a Mac (comment in
`build-device.sh`). The Xcode project is `tools/ios/signing/BubblePopView.xcodeproj`. Signing
identity and team stay outside the repository (`tools/ios/signing/README.md`). There is no build
job in `danbri/factoidal-builds` (not checked in that repository; no issue says one exists).

**Host contract.** `formal/lean4/L4Factoidal/HostContract/Model.lean` (lines 263 to 268) still
says targets `ios` and `ipados` have no shell and build only Wasm. That is now wrong.

## 3. Does the speed work hold for all content?

Result: the engine parts are general code, but each was measured on the ident page and a few small
fixtures only. Two host parts are a defect for a general browser: the audio permit is fixed in the
view, and the frame budget gate has only the ident page. Most host parts are only on branches.

Classes: **G** general for any page; **G1** general code, measured on one page only; **S**
specific to the ident page or the test app.

| Work | Where | Class | Evidence and limits |
|---|---|---|---|
| CSS animations without a script turn; held animations (A4); ended animations as segments (A5) | `WebDocument.compositedFrame` (line 3922), `Compositor.stackAt`; on `main` | G1 | Only `transform` of SVG elements goes to the paint stage; no page with `requestAnimationFrame` or `Element.animate` is composited (CSS compositor record, "What it does not do"). Measured on the ident page and `tools/ios/fixtures/css-*.html`. Only the iOS host sends `timelineMs`. |
| Animated `opacity` as a paint value | not done | n/a | `opacity` still goes through layout (CSS compositor record). Item 1 of "Next" in frame path record 9.17. |
| Compositor layers: which element gets a layer | branch `wip/ios-build-9-candidate`: `L4Factoidal/Rendering/Layers.lean`, `WebLayerCount.isLayer` | G | A layer is a group or paint target with an animated `transform` or `opacity` (layers record 3.1). No page name in the rule. |
| Layers: raster reuse | branch: `WebLayers.frameOf` | G1 | A raster is keyed by the layout serial: after a layout frame all 40 rasters are made again (record 9.17, point 5). |
| Layers: caps | branch: `WebLayers.layerCap` 16 MiB, `pageCap` 256 MiB (lines 44, 47) | G1 | The comment of `pageCap` says it is "what the ident page needs at scale 3". The fit is written, as `CLAUDE.md` asks. |
| Layers: refused raster | branch: `WebLayers.frameOf` line 421 (`raster-above-cap`), line 435 (`raster-nesting`, `groupedDepth` 8) | G | A refused raster gives a plain frame; the layers stay on (build 9 host). A page with a group nesting above 8 always falls back: not measured on any page. |
| Layers: policy from device state | branch: `WebLayers.policy` (line 287) | G | Memory, thermal state, Low Power Mode, texture size. Reserve 128 MiB is a constant with no measured source. |
| Frame budget gate | `tools/frame-budget.py`, `tools/frame-budget/pages.json`, `budgets.json` | S | `pages.json` and `budgets.json` have two pages, both the ident page. The engine counts (`literalParseSites` and others) are static and general. |
| Scene shader: group stack depth from nesting | `SVG.lean` `gpuDepthFor` (line 4100), theorem `gpuDepthFor_covers` | G | Chosen from the scene's real nesting. The comment names the ident page as the cause only. |
| Skip of primitives that paint no pixel | merge `aca4478f6` (`wip/cull-invisible`) | G1 | For ordinary HTML the gain is small: the scene already holds only a band near the viewport (frame path record 8.3). |
| Audio buffer shared, not copied (https://github.com/danbri/factoidal-core/issues/1387, about 300 MB on the ident page) | branch `wip/1387-audio-buffer-share` only (`29d6a9759`, `6f46aed6b`) | G1 | Not on `main`, not on the build 9 branch. Measured on Linux after this record was written (same tool, 24 frames): memory with sound less memory without sound, 271.1 MB before and 48.3 MB after. Planned for phone build 10 (branch `wip/ios-build-10`). |
| Audio device writer at user-interactive priority | branch build 9 (`e4ebabef1`) | G | Not on `main`. |
| Audio sleep rule | `WebAudioRun.lean` lines 330 to 341 | G | General rule; the comment uses the ident page as the measured case. |
| Host: frame latency option | branch build 9, `kFrameLatencyKey` | G1 | Default 2 was chosen from ident page runs. |
| Host: animation scale rule | branch build 9, `kDefaultAnimationScale` 2, Lean `Zoom.nextZoomUnit` | G1 | The comment says "Reason (iPhone, ident page, 2026-12-03)". Default 0 with layers. |
| Host: idle rule (no work when nothing changes) | `BubblePopView.m` lines 530 to 539 | G | Uses only reply fields; no page name. The desktop host has its own rule (section 4). |
| `dangerouslyPermitAudio` for our own page | `BubblePopView.m` line 448 (also on the branch) | S, defect for a browser | The view sends it for every document. The owner's permit is for our own bundled page. The app, not the view, must choose it. |
| Script clock rate `instructionsPerMs` 7000 | `BubblePopView.m` line 41 | G1 | Measured on Linux x86-64, not on the phone. Same value in `pages.json` (`ident-sound`). |
| Start URL `about:blank` | `BubblePopView.m` line 446 | S | Correct for an inline test page only. A browser sends the document URL. |
| Launch options (`-BubblePop...`) | `BubblePopView.m`, `NSUserDefaults` | S | Test options; they print a console line and a label. |
| Build flags `-O3` | `build_device_lib.py` line 46 | G | All generated C. |

**Measured after this record was written (2026-12-03, compositor work, Linux, `tools/frame-budget.py`;
commit `cb709d250` on a branch, not on `main`).** Four new pages, not the ident page:

- 1,000 SVG `rect` elements with CSS animations: 0 layouts; 512 million instructions for each render
  call (57% animation values, 12% the JSON parse of the request's `animated` list, 7.5% a search in
  `WebPaint.patch` whose cost grows with the square of the number of slots: a defect, in work).
- 1,000 HTML `div` elements with CSS animations: one layout in each frame; 3,139 million
  instructions for each render call. So the path with no layout holds for SVG elements only today.
  Tracking: https://github.com/danbri/factoidal-core/issues/1391 (animations that still lay out
  or run a script turn in each frame).
- A transition that a click starts: no script turn, but 17 layouts during the transition.
- No WPT test runs on the path with no script turn (the WPT host does not send `compositor: true`).

**Layers picture gate on six pages (2026-12-03, host work, Linux, lavapipe, scale 2, 402x778; the
build 9 candidate `7f0cbd270`, now on `main` as merge `cd75490e8`).** One page has layers and
passes; on five pages the engine makes no layer, so every frame is the plain frame:

- `tools/ios/fixtures/css-svg-animation.html` (CSS keyframes on SVG): 321 composite frames, 0
  fallback; share of pixels above 16 levels 0.152%, longest row 8 px. Pass.
- `web-render/fixtures/status.html` (static text), `pages/solving-showcase.html` (long page),
  `pages/showcase-tables-svg.html` (SVG, no animation), `pages/particle-rex.html` (script draws;
  its external stylesheet link stopped the first run): no layer in any frame. Correct for a page
  with no CSS animation.
- A page with a `transform` transition on an HTML element (written for this run): no layer in any
  frame. This is the gap of issue 1391: the animated value of an HTML element does not reach the
  paint stage, so the layer rule does not see it.

So the layers path is general code, but it changes the frame cost only on pages with a CSS
animation of `transform` or `opacity` that reaches the paint stage (SVG elements today). Ordinary
pages move by scroll, and the iOS host has no scroll path (section 5, stage 3). The gate gets a
third outcome, NO LAYERS, reported apart from PASS and FAIL (in work).

**Layers picture gate on fourteen pages (2026-12-03, 22:58 to 23:10 UTC, host work, Linux, lavapipe,
scale 2, 402x778, the build 9 library; page list `tools/ios/layers-gate-pages.json` of branch
`wip/ios-host-next`, commit `082cae332`).** 4 pass, 3 fail, 7 make no layer (out of 14).

- Pass: `paint-write-reads` (241 composite frames, share 0.02%, longest row 5 px), `ident-cut-paper`
  (321 frames, 0.06%, 20 px), `many-svg` (38 frames, 0.19%, 20 px), `click-svg` (22 frames, 0.02%,
  3 px).
- Fail: `ident-sound` (`foafnaut-ident-sound-noconv.html`, the page that the phone app shows): all 3
  samples; share 0.49%, 0.45%, 0.42%; longest row 359, 440, 441 px; largest difference 91 levels.
  `finite-animation`: the samples at 0.5 s and 1.5 s fail on the row rule (180 px row; share 0.04% and
  0.07%; largest difference 36 and 55); the sample at 3 s passes. `particle-rex`: no layer, but the
  cost check failed (engine time 299 ms with layers asked against 215 ms; limit 287 ms; wall time at
  load 7 to 9, to be repeated as an instruction count).
- No layer (the render calls are the same with layers asked and not asked): `lettering`, `status`,
  `timer-transitions`, `svg-gallery`, `search`, `many-html`, `click-html`.

The cause of the two picture failures was not known when this paragraph was written; the next
paragraph gives it. Two facts follow now. (1) The compare that made layers the default of phone build 9 ran on the cut-paper page; the
app shows the sound page, on which the compare fails. So that default has no picture check on the
page of the app (`skills/rendering-performance/SKILL.md`, trap 20; CLAUDE.md, correction of
2026-12-03). (2) The row rule (32 px) was fitted on the cut-paper page, which has curved edges; the
finite-animation page has a box with straight edges 180 px long. Whether the rule or the picture is
wrong on that page is the question of the next run, which writes the pictures and a control compare
of two plain runs. Tracking: https://github.com/danbri/factoidal-core/issues/1383 (compositor layers
on the GPU).

**Causes of the two picture failures (2026-12-03, 23:35 UTC; that run wrote the pictures and the
control).** Control on both pages: two plain runs differ in 0 pixels, so the plain picture is stable
and each difference comes from the composed path.

- `ident-sound`: an engine defect. The slice that holds the two HTML chips (`#hint`, "Tap to play
  with sound", and `#snd`, "Sound: on") is raster 48, and its composite op is the affine
  [1, 0, 0, 1, 131.189, 0.625]: a translation with a fraction, on a layer that is at rest. The host
  samples a raster with a linear filter, so each edge pixel gives 0.12 to 0.24 of its coverage to
  the adjacent pixel. Example at column 401, rows 1464 and 1465: plain (128, 128, 174) and
  (21, 18, 46); composed (112, 112, 155) and (37, 34, 64). The difference picture shows the outline
  of the chips and the edges of their glyphs, and no other shape. The root raster has the op
  [1, 0, 0, 1, -1, -1], which is exact. The cut-paper page has no HTML chips, so its compare did not
  show the defect. Fix, stage A: `snapRegion` in `labs/demos/foafnaut/WebLayers.lean` puts the
  origin of each raster on a whole target pixel when the op is a uniform scale and a translation
  (branch `wip/layers-origin-snap`; section 11.8 of
  `docs/designissues/2026-12-03-gpu-compositor-layers.md`). The picture compare with the fix, on
  this page with the exact 32 px rule, is the check that decides the default of the next phone
  build.
- `finite-animation`: not a defect of the same kind. The box moves at the two samples that fail (op
  [1, 0, 0, 1, 320.6, 300.5] at 0.5 s), and a raster that is held while its layer moves is sampled
  at a position with a fraction. The sample at rest (3 s) passes. The gate now has a rule for each
  sample: a sample in motion uses the `edges` rule (a pixel that differs is accepted when each
  channel of the composed picture is in the range of the 3 by 3 pixels around it in the plain
  picture, made wider by 16 levels); a sample at rest uses the exact rule. Mutation tests of the
  rule: a box 2 px away fails both rules, a box that is not drawn fails both rules, a box at rest
  1 px away fails the exact rule (`compare_edges`, `labs/demos/foafnaut/native-desktop/src/gpu.rs`,
  branch `wip/ios-host-next`).
- A second defect, found while the first one was read: `movesOf` is true for each paint target,
  because each target has a value in `WebPaint.state`. So a layer that only changes its opacity
  uses the rules of a layer that moves (a margin around the raster, and no origin on whole pixels
  before stage A). Its cost in texture bytes is not measured yet.

**Search for code keyed to the ident page.** Method: a search of `labs/demos/foafnaut/*.lean`,
`labs/demos/foafnaut/native-desktop/src`, `tools/ios`, `formal/lean4/L4Factoidal/Rendering`,
`formal/lean4/ffi` and the build 9 branch files for "ident", "cut-paper", `.rip`, the viewport
`402x778`, and constants with comments that name the page. The search cannot find a constant
that was fitted to the page with no comment. Hits (10):

1. `SVG.lean` line 4094: comment only. Not a defect.
2. `WebAudioRun.lean` line 335: comment only. Not a defect.
3. `BubblePopView.m` line 41, `kBubblePopStepsPerMs = 7000`: fitted on Linux for the ident page's
   long turn. Not page-keyed, but a phone measurement is missing. Minor defect.
4. `BubblePopView.m` line 448, `dangerouslyPermitAudio`: fixed for all documents. Defect for any
   use outside the test app.
5. `BubblePopView.m` line 446, `url: about:blank`: test app only. Defect for a browser.
6. `tools/frame-budget/pages.json`: only ident pages. Defect against the owner's rule (gates on a
   set of pages).
7. Branch `WebLayers.lean` line 45, `pageCap` fitted on the ident page; written. Not a defect.
8. Branch `WebLayerCount.lean` line 232: comment with the ident page size. Not a defect.
9. Branch `BubblePopView.m` `kDefaultAnimationScale` 2: fitted; written. Not a defect.
10. Branch `gpu.rs` `layers_run` test (line 1911): default page is the ident page at 402x778
    points; `FOAFNAUT_LAYERS_HTML` selects another page. Not a defect; no other page has run.

No element id, class name or page name is used in a decision of the engine.

## 3a. Scroll conventions of UIScrollView (stage 3, boring mode, 2026-12-07)

Owner, 2026-12-07, verbatim: "Scrolling is juddery especially when left to ineria ie after a rapid
touch event or series. Please research platform conventions." and "Any offloading from main thread
we can do in lean." Owner decision the same day, verbatim: "First option in Settings should be:
Boring mode: on. This will try to replicate common/default browser experience especially webkit on
ios, Tor/Firefox in deaktop." So the iOS host follows UIScrollView. Work:
https://github.com/danbri/factoidal-core/issues/1473 (iOS browser, stage 4 and scroll).

| Convention | Value | Source | Where |
|---|---|---|---|
| Deceleration after release | speed × 0.998 each ms (`.normal`); `.fast` is 0.99 | Apple, `UIScrollView.DecelerationRate` (https://developer.apple.com/documentation/uikit/uiscrollview/decelerationrate); the rate is per ms: WWDC 2018 session 803 "Designing Fluid Interfaces", projection `v/1000 · d/(1 − d)` | `WebHistory.flingDecay` (Lean) |
| Speed at release | the pan recognizer's velocity | Apple, `UIPanGestureRecognizer.velocity(in:)` | `pagePan:` (measured), `WebHistory.flingStart` (decides) |
| Time base of a step | the display link's `targetTimestamp` (the time the frame is shown), not the callback time | Apple, `CADisplayLink.targetTimestamp` | `stepFlingTo:` (gives it), `WebHistory.flingStep` (uses it; a gap above 100 ms counts 100 ms) |
| End of a fling | below 20 points per second | Apple gives no value; ours | `WebHistory.flingStopSpeed` |
| Bounce at an edge | the rest of the fling goes into the rubber band, its speed falling to 0.98 of itself each ms | Apple gives no constant; ours | `WebHistory.flingEdgeDecay` |
| A touch during a fling | stops it; the touch is not a tap | UIScrollView behaviour (a tap on decelerating content stops the scroll) | `touchesBegan:` |
| Frame rate while scrolling | preferred 120 Hz, minimum 80 | Apple, "Optimizing ProMotion refresh rates for iPhone 13 Pro and iPad Pro" (`CAFrameRateRange`, `CADisableMinimumFrameDurationOnPhone`) | `setScrollRate:` |
| Rubber band at an edge | shown = c·x·d/(c·x + d), c = 0.55, x the pull, d the view | Apple documents the behaviour (`UIScrollView.bounces`), not the formula; this is the reconstruction used by most clones | `WebHistory.rubberBand` (Lean) |
| Return after the lift | critically damped, τ = 60 ms | Apple gives no constant; ours | `WebHistory.rubberReturn` (Lean) |

The scroll position, the pull past an edge, the rows shown and the end of the return are Lean
decisions (`WebHistory.wheelScroll`, `wheelScrollElastic`, `rubberBand`, `rubberReturn`); the
host sends the finger motion (`wheelMotion`), the gesture phase (`overscrollElastic`) and the time
since the lift (`overscrollMs`).

The fling is a Lean decision too (2026-12-07, commit of this change; until then it was
Objective-C arithmetic in `stepFlingTo:`). The view gives the recognizer's speed at the release
(`bpk_view_fling_start`) and each tick's `targetTimestamp` (`bpk_view_fling_step`); the view host
asks the engine ops `flingStart` and `flingStep` (`WebHistory.flingStart`, `flingStep`), keeps
the state that they answer, and adds the motion to the next frame's `wheelMotion`. The arithmetic
is in whole numbers (millionths of a point per ms, µs): the movement in ms `i` is the speed after
`i` ms of decay, linear inside a ms, and the motion of a step is the difference of the device rows
of the travel before and after it, so rounding does not add up. Theorems: `flingOffset_mono`
(the travel does not go down with time), `fling_ends` (the speed is below the stop speed after
`1000 · speed` µs), `flingStep_late` (a tick later than 100 ms moves as far as one at 100 ms),
`flingStep_direction`. Checks: 3 points per ms travels 1,495 points (the projection of WWDC 2018
gives 1,497) and ends after 2.49 to 2.50 s. Each step answers the travel still to come
(`remaining`, device rows), which the next frame sends as `flingRemaining`: the scroll tiles that
hold it are held ahead (record section 14 of `2026-12-03-gpu-compositor-layers.md`).

Differences from UIScrollView, open: the bounce at an edge is a decay of our own (0.98 a ms), not
Apple's spring; the plain frame path (a page with a paint target) does not
show the band, only the fixed scroll composite does (record section 14 of
`2026-12-03-gpu-compositor-layers.md`). When the `boringMode` setting lands, a choice of ours that
is not the convention goes behind boring mode off; today every value above is the only behaviour.

## 3b. The offline page: Particle Rex (2026-12-07)

Owner, 2026-12-07, verbatim: "Save this rex game alongside our svg animation. We will use it, as
Chrome use theirs, for when the browser is offline. So it will need a tiny bit of plumbing too. For
now output fps and debug perf info into console- not so much as to drown the console or slow the
code down." Work: https://github.com/danbri/factoidal-core/issues/1473.

- Files: `tools/ios/pages/particle-rex` (the game, its Silkscreen fonts under SIL OFL 1.1, and
  `PROVENANCE.md` with the hash of each file as received and the edits). The edits add one console
  line each 5 s while the game runs (`particleRex fps=... frame p50= p95= max= ms script p50= max=
  ms particles= frames=`) from fixed `Float32Array` rings, and one `particleRex start` line.
- Decision, in Lean (`WebShell.navigationOffline`, op `navigationFailure`): the offline page is
  shown when the navigation got no HTTP response (`status` 0) and the host's fact about the failed
  wire is `dns`, `refused`, `reset`, `timeout`, `unreachable` or `offline`. A response with any
  status (404, 500), a TLS refusal (`tls`), a malformed exchange (`protocol`) and a refusal by
  policy (no wire failed) keep the earlier failed-load state: the old page stays and the address
  field shows the failed address in the failure colour. This follows Chrome, which shows its game
  for a network error and an HTTP error page for a status.
- Host facts: `network.rs` `wire_fact` names the operating system's error kind of the last wire
  that failed (a resolve wire is `dns`; a `rustls::Error` is `tls`), and a transfer past its
  deadline is `timeout`. The host does not decide.
- What the person sees: the document is the game at its own address `foafnaut://offline` (its
  relative `fonts/silkscreen.css` resolves there and `offline_page.rs` gives the folder's files to
  `subresources::load`). The address field, the history entry and reload keep the failed address
  (Chrome keeps the failed URL in the omnibox and in history); `loadFailed` stays true. The failed
  address is not added to the profile's history of visits. Typing `foafnaut://offline` shows the
  game with no network (`WebRoute.builtinPages`).
- Checks on Linux, 2026-12-07 (library of this change, `build-web-render.sh --native`, exit 0):
  the game in a BubblePopJS session at `foafnaut://offline` (402 x 778, 130 turns of 50 ms) has
  no script error and writes `particleRex start canvas=402x778 dpr=1` and one
  `particleRex fps=20.0 frame p50=48.0 p95=64.0 max=64.0 ms script p50=0.0 max=0.0 ms particles=0
  frames=101` (the engine's clock moves only between turns, so `script` is 0 there; the fps is
  that of the 50 ms turns). `navigationFailure` on the library: 12 pass, 0 fail (out of 12)
  classes. `inspect` at `foafnaut://offline` names `foafnaut://offline/fonts/silkscreen.css`;
  `fontFaces` names `foafnaut://offline/fonts/silkscreen-latin-400-normal.woff2`; both woff2
  files load in the engine (218 glyphs each). The whole path on the phone (fetch, install, text
  drawn in Silkscreen) is not measured.
- Not done: the desktop host (`native-core` `navigation.rs` has the shared `Browser`, but the
  failed-load path and the page source are in each host; the desktop needs its own copy of the
  bytes and the same `navigationFailure` call); the Objective-C change (`bpk_view_set_offline_page`
  at view start) is not compiled by a Linux gate.

- Phone result, 2026-12-07 (build 257debf84), owner, verbatim: "Re foafnaut://offline I tried
  that url directly and it fails - nothing happens, not obviously attempting to load. I tried
  turning off wifi and 5G and going to w3.org but I get only "load failed"". Causes found on
  Linux (the phone's console lines were not read): `native-core` `route_destination` dropped
  page names outside a list of nine, so the typed address gave no destination; the host gave
  only a fact named from Rust's error kind, and Rust gives some Darwin socket errors
  (`EHOSTDOWN`) and resolver text as `Uncategorized`. Repair: every page route reaches the host,
  which loads it or fails visibly; the host gives the raw error number and its family with the
  fact, and the engine classes the number (`WebShell.errnoTransport`, `navigationTransport`;
  the answer of `navigationFailure` names the class). Each failed wire, transfer and navigation
  writes one console line with the facts. Trap 20 of `skills/foafnaut-ios/SKILL.md`. The exact
  error of an iPhone with no network is not measured yet.

## 3c. The bookmarks pod in Settings (2026-12-07)

Owner, 2026-12-07, verbatim: "The remote LWS pop - there is a vague and ugly formated text field,
it does not say what goes there. Could be an endpoint for pods? url of a pod? But then
username/passwd??? When it is activated, will earlier stored bookmarks/history be copied into it?
sync? we need to decide I guess. But remote bookmarks would be the first step, do not obsess on
syncing or copying until that works." Work: https://github.com/danbri/factoidal-core/issues/1500
(bookmarks in a remote LWS pod).

- Settings, section "Bookmarks pod" (`WebShell.podSettingsHTML`): the address field says what goes
  there (the URL of an LWS or Solid container, with a placeholder), and state lines in the
  `name: value` form: `Bookmarks: ...`, `Access token: set` or `not set`, and `Pod: reachable` or
  `Pod: not reachable (reason)` once the host has a fact about the pod.
- The address is checked in Lean (`WebState.podAddress`): https, or http only for a host of the
  local network (`privateHost`: loopback, `.local`, RFC 1918, link-local, IPv6 ULA), no user name,
  query or fragment; a `/` is added.
- Credentials, first step: a pod that lets the app in with no login (for example `factoidal
  lws-serve` in open mode on the owner's network), or a bearer access token typed in Settings. The
  form gives the engine a command (`WebRoute.podTokenForm`), not a navigation; the host gives the
  token to the app, which keeps it in the iOS Keychain (`kSecAttrAccessibleAfterFirstUnlockThisDeviceOnly`)
  and gives it back at start (`bpk_view_set_pod_token`). It is never in the profile file and never
  in a console line.
- The transport (2026-12-07, branch `wip/1500-pod`): bookmarks and history are read from the pod and
  written to it when Settings has a pod address. The decisions of issue 1500 that the coordinator took
  under the owner goal of 2026-12-07 (`CLAUDE.md`): a bearer token typed in Settings is the first login;
  bookmarks and history kept on the device before the pod was set are not copied to it; history goes to
  the same pod in its own container.

Owner, 2026-12-07, verbatim, relayed by the coordinator: "I look fwd to being able to save bookmarks
into cloud from either phone or from laptops, and to them build AI enrichments against that pod 🙂
(later...)".

### 3c.1 Layout and vocabulary in the pod

The pod holds the same resources as the device's local pod layout, under the pod address:

- `<pod>foafnaut/bookmarks/<16 hex digits>.jsonld`: one resource per bookmarked URL. The name is
  FNV-1a (64 bits) of the URL's UTF-8 bytes (`WebState.bookmarkPath`), so the same URL has the same
  IRI on every device.
- `<pod>foafnaut/history/<YYYY-MM-DD>.jsonld`: one resource per UTC day of history.

Each resource is a JSON-LD 1.1 document with its `@context` inline (no remote context to fetch), so any
JSON-LD processor reads it as RDF with no app code. `"@id": ""` makes the subject the resource's own
URL: the stable IRI of the bookmark or of the day. Vocabulary: schema.org where it fits, a small
`foafnaut:` namespace (`https://danbri.github.io/factoidal/ns/foafnaut#`) for the rest.

- A bookmark: `schema:BookmarkAction` with `schema:object` a `schema:WebPage` (`schema:url`,
  `schema:name`), `schema:keywords` (tags), `schema:startTime` (when it was added) and
  `schema:dateModified`, both `xsd:dateTime`. A removed bookmark keeps its resource with
  `foafnaut:deleted true`, so that a removal reaches every copy (last writer wins on
  `dateModified`).
- A day of history: `foafnaut:HistoryDay` with `foafnaut:day` and a set of `foafnaut:visit` nodes
  (each a `schema:ViewAction` with `schema:startTime`, `schema:object` a `schema:WebPage` with
  `schema:url` and `schema:name`, and `foafnaut:from`); two copies merge by set union.

Choice, the coordinator's: schema.org, because the local layout already uses it
(`docs/designissues/2026-11-08-browser-state-lws.md`) and it has the action vocabulary for "this person
bookmarked this page". The W3C Web Annotation vocabulary (`oa:Annotation` with motivation
`oa:bookmarking`) is the other standard fit; an enrichment tool can add annotations that target the
bookmark's IRI without a change here. AI enrichment is later.

### 3c.2 Sync

- Lean (`labs/demos/foafnaut/WebState.lean`, section "The remote pod's copy"): `PodCopy` is the
  device's copy of the pod (each resource's text, its entity tag, queued or not). `profileTransaction`
  reads bookmarks and history from the copy when a pod is set (`pod` field of the request); a
  change goes to the copy, queued; at most 512 resources wait (`record_bound`; a change past it is
  refused, not dropped). `PodCopy.due`: a bookmark is due at once, history after 10 visits or 5
  minutes (a visit is not one request), a full read when the copy was never read and every 15
  minutes; after a failure the next try waits 30 s, doubled to at most 10 minutes. `PodCopy.settle`
  merges a change made during the sync with the pod's text (`WebState.merge`).
- Lean (`labs/demos/foafnaut/WebPod.lean`): one sync is a list of LWS operations, each run by the
  project's LWS client (`L4Factoidal.LWS.Client.Machine`, issue
  https://github.com/danbri/factoidal/issues/917): `list` of the two containers then `read` of each
  bookmark and of the newest 31 days; or `update` (PUT) of each queued resource with `If-Match` and
  the known entity tag, or `If-None-Match: *` for a new one. A 412 reads the pod's copy, merges and
  writes the merge, twice at most. Each request of the client is one wire of the browser's network
  code (`Net.PageFetch.Wire` as JSON): a DNS lookup, then one exchange to the first address. The
  client signs nothing (`noCrypto`): `Authz/KeysCore.lean` was split from `Authz/Keys.lean` so that
  the engine library links no HACL\* unit through the client; and `LWS/UrlParts.lean` holds the two
  helpers that the client took from `LWS/Notifications.lean`, so the engine does not link the
  notification server, the Solid server, JSON-LD and SPARQL through it (16 more core modules in the
  engine's import closure, not 47; the Linux `libweb-render.so` size check had failed at +2.30%
  against its 2% limit with the 47).
- Host (`native-core/src/pod.rs`, shared by every native host): `run_sync` (the loop: give Lean each
  reply, carry each wire) and `PodHost` (the copy's text and file `pod.json`, when to ask Lean
  again; since 2026-12-08 also `PodHost::tick`, the step of the main thread on every platform: it
  settles a sync that ended and starts a due one on its own thread with the platform's runner).
  The bytes of each wire go through `native-desktop/src/pod_carrier.rs` (the socket worker, HTTP/1.1
  and HTTP/2 codec and TLS stream of page loads), which the iOS and Android view host includes as it
  includes `socket_http1.rs`. iOS and Android (`tools/ios/view-host/src/pod.rs`): the runner, with the
  trust anchors of Settings; the display link calls `bpk_view_poll_pod` at most every 0.5 s. The
  desktop: section 3c.6.
- Settings shows `Bookmarks: stored at <host>` and `Pod: reachable` or `Pod: not reachable
  (<reason>)` from the last sync (`HTTP 401`, `no connection: ...`).

### 3c.3 Invariants of https://github.com/danbri/factoidal/issues/1120 that this client touches

| Invariant | Where it holds | Check |
|---|---|---|
| The token goes to no other origin than the pod, and to no path outside the pod address | every wire leaves through `WebPod.emitWire`, which checks the URL last; the client's session holds the token for the pod's root only (`TokenEntry.covers`) | theorem `emitWire_under`; `#guard` with a URL of another origin |
| No redirect carries the token off the pod | the host's HTTP code follows no redirect; the LWS client ends a read or write on a 3xx | `#guard` (a 307 to another origin gives `HTTP 307` and no wire) |
| https only, except a host of the local network | `emitWire` (`transportOk`), `WebState.podAddress`, `Session.requireHttps` for an https pod | theorem `emitWire_transport`; `#guard`s of `transportOk` and `podAddress` |
| The token is never logged and never in the profile or the copy | the token goes only in `podSync` `begin`; `Sync.result` has no token; the host logs method, URL without query, status, size, time | `#guard` (result has no token); `native-core` test `a_sync_carries_each_wire_and_gives_the_body_back`; view host test `a_due_pod_sync_runs_on_its_own_thread_and_settles` |

### 3c.4 Token store

iOS: the Keychain (`kSecAttrAccessibleAfterFirstUnlockThisDeviceOnly`). Android: a file of the app's
private storage, `files/Foafnaut/pod-token`, a named risk (`Risk.podTokenInPlainFile`, accepted in
`WebPod.tokenStore`; Settings says so before a token is saved). The Android Keystore is the way out:
https://github.com/danbri/factoidal-core/issues/1504 (expected failure in
`tools/android/test_build_android.py`). Desktop (2026-12-08): the macOS Keychain on macOS (generic
password, service `org.factoidal.foafnaut.pod`, account `access-token`); on Linux the file
`pod-token` (mode 0600) of the profile directory, with the same risk token as Android, because the
Linux desktop has no keyring code yet (also issue 1504). Lean chooses (`WebPod.tokenStore`:
`android` and `linux` give `file`; every other platform gives `keychain`, and a host with no
keychain code then refuses to save the token, so no plain file is written for a platform that Lean
does not name). The Settings text names the store of the platform (`podSettingsHTML`, argument
`platform`).

### 3c.5 What is not done

- The desktop browser: done on 2026-12-08 (section 3c.6). Not run on the Mac desktop yet: the
  macOS Keychain code (`pod_token.rs`) was not compiled on a Mac.
- Address-bar search (`searchPage`) reads the history of the local snapshot only, not the pod copy,
  on every platform: with a pod set, it finds no new history.
- Login other than a typed bearer token (the project's authorization server, Solid-OIDC): issue 1500.
- A pod that has no PUT-to-create (LWS servers that create only with POST): the write fails with the
  server's status and Settings shows it. `factoidal lws-serve` creates on PUT, with the containers
  (Solid Protocol section 5.3).
- Not run on a phone yet.

### 3c.6 The desktop host (2026-12-08)

Owner, 2026-12-08, verbatim: "In general we must have parity between platforms wherever possible".
Earlier: "I look fwd to being able to save bookmarks into cloud from either phone or from laptops".

- `native-desktop/src/profile.rs`: `ProfileStore` holds the pod copy (`PodHost`, file `pod.json` in
  the profile directory). Each transaction sends the copy (`pod` field) and keeps Lean's new copy,
  under the profile lease; the copy is read again from its file first, because another window
  process of the same profile can write it. `pod_tick` is called from the window loop of
  `main.rs` at most every 500 ms; when another process holds the lease it does nothing then.
- The runner (`main.rs` `pod_runner`) opens the engine library again on the sync's thread, with a
  session that only that thread uses, and calls `pod_carrier::carry`: the same carrier as iOS and
  Android.
- Settings: `STORAGE_ROOT_FORM` is true; the page gets the saved address, whether a token is set,
  the last fact about the pod, `podInUse` and the platform (`ProfileStore::pod_settings`). The
  `podToken` effect goes to `pod_token.rs` (section 3c.4), never to the snapshot.
- Records: the same JSON-LD resources with schema.org terms under `foafnaut/bookmarks/` and
  `foafnaut/history/`, from the same Lean transaction. Test
  `a_desktop_bookmark_reaches_the_pod_and_a_phone_reads_it` (`native-desktop/src/pod_tests.rs`, run
  by `tools/ios/test_pod_sync.py`): the desktop profile writes a bookmark through its own `pod_tick`
  and runner, and the phone path (the profile as the view host keeps it) reads it from
  `factoidal lws-serve`.
- Error found (rule 14), 2026-12-08: the first iOS and Android carrier ran each wire with
  `pollster::block_on`. The socket worker's futures (`socket_http1.rs`) take no waker; they read
  their channel at each poll. So `block_on` waited for a wake that never came, and a sync on the
  phones stopped at its first wire, on its own thread, with no log line. The tests of 2026-12-07
  did not see it, because they carried the wires with their own polling loop, not with the phone's
  runner. The desktop test runs the real runner and found it. The shared carrier now polls again
  after 1 ms. Rule in `skills/foafnaut/SKILL.md` (traps): a test of a host path runs the host's own
  runner, not a copy of its loop.

## 4. Request contract: desktop host against iOS host

Result: the two Rust hosts share only `gpu.rs` (and `layers.rs` on the branch). Each builds its
own requests, its own script turn schedule, its own frame clock and its own engine binding. So a
fix in one host does not reach the other. On 2026-12-03 this hid the kept-frame path from the iOS
host, and it hides the CSS compositor path from the desktop host today.

Hosts compared: the Rust desktop host `labs/demos/foafnaut/native-desktop/src/` (no Deno) on
`main`, the iOS host on `main`, and the iOS host on the build 9 branch. The Deno desktop host and
the Hub are in frame path record 8.2.

**Frame request** (desktop: `frame_with_shell`, `main.rs` lines 757 to 815; iOS: `drawFrame`,
`BubblePopView.m` lines 540 to 548):

| Field | Desktop | iOS `main` | iOS branch | Effect of the difference |
|---|---|---|---|---|
| ABI call | `web_session_call`, scene as JSON numbers (`serde` into `gpu::Scene`, `main.rs` line 2195) | `web_session_call_bin`, binary packet | same as `main` | Desktop parses floats from text in each frame (cost not measured). Two decoders. |
| `html` argument | whole document each call (`document.rs` `request`) | whole document each call (line 552) | same | Same on both. Cost of the copy not measured. |
| `url` | yes | no | no | iOS frames have no document URL. |
| `commands`, `checks:false`, `nativeAnimation` | yes | yes | yes | Same. |
| `animationTime` | `PageAnimation::sample` | view time (`bpk_view_elapsed`) | same | Two clocks for one field. |
| `animationClicks` | yes | no | no | Not checked. |
| `timelineMs` | no | yes | yes | Only iOS gets the CSS compositor path (`WebDocument.lean` line 5197). |
| `animated` | no | yes | yes | From the iOS presentation turn. |
| `cpu:false` | no | yes | yes | Not checked. |
| `zoomUnit` | only when the backing scale is not 1 (`main.rs` lines 70 to 80) | always | always | Same meaning. |
| `textScalePercent` | yes, equal to `zoomUnit` | no | no | Measured 2026-12-07 (owner, iPhone, www.w3.org pages: "Tiny font"): with no field the engine uses 100 (`WebDocument.lean` `scalePercent`), one device pixel of text for each CSS pixel, so text was a third of its size at `zoomUnit` 300 while images were right. Branch `wip/1473-gestures`: in browser mode the iOS frames, `bundledFonts`, script viewports and presentation turns send it, equal to `zoomUnit` or the text zoom of the last pinch (`textZoom`; `restoreTextZoom` at another unit). |
| `shell`, `nativeScroll`, `nativeScrollCommand`, `wheelMotion` | yes | no | no | iOS has no scroll path and no chrome. Branch `wip/1473-gestures`: a one-finger pan and its fling (0.998 of the speed each ms, UIKit's normal rate; the host computes it, no Lean decision exists) send `wheelMotion` in device pixels; the engine decides the position (`WebHistory.wheelScroll`). `<meta name="viewport">`: no Lean decision reads it; the engine lays out at the view width in CSS pixels (390 on the iPhone), which is what `width=device-width` asks, and a page without the element does not get the 980 px layout viewport of Safari. Not checked. |
| `layers:true` | no | no | no | Needs `shell` (`WebDocument.lean` line 5455). Neither Rust host reaches the kept page and chrome layers. |
| `compositeLayers`, `compositeHave`, `compositeShaders`, `layerLimits` | no (test `layers_run` only) | no | yes (view host adds them, `lib.rs` branch line 299) | GPU layers reach only the iOS branch. |
| `screenZoomUnit`, `animationZoomUnit`, `stats` | no | no | yes | Scale rule only on the iOS branch. |
| `find`, selection fields, `diagnostics`, `nativeLinkFrame`, `splash` | yes | no | no | Find, selection, links, console are desktop only. |
| `resources`, `liberal`, `heldImages`, `imported`, `webFonts`, `imageViewport` | yes for network documents (`document.rs` lines 746 to 766) | no | no | iOS shows only an inline page with no subresources. |

**Script turns.**

| Turn | Desktop | iOS |
|---|---|---|
| Start | `scriptPlan`, then `start` with `resources`, `network`, `nativeWorkerScripts`, `tabTitleHint`, `layout` (`main.rs` lines 125 to 161) | `start` with `engine: bubblepop`, `url: about:blank`, `instructionsPerMs`, `dangerouslyPermitAudio` (line 445) |
| Time | `advance` when due, `net` for network replies (`main.rs` lines 376 to 395) | `presentation` with `compositor:true`, `full` (line 460) |
| Input | `nativeKey` (`main.rs` line 192), engine pointer ops, `nativeLinkHit` (`engine.rs` line 456) | `actions` (WebDriver pointer actions, line 371) |

So the two hosts use two different routes for input and for time. Lean decides in both, but
through different operations, so a gesture rule written for one route does not apply to the other.

**Reply fields read.** Desktop: `scrollPosition`, `nativeLinkFrame`, `nativeAnimation`,
`nativeSplash`, the scene. iOS: `nativeAnimation` (packet head), `nextWake`, `clock`, `animated`,
`commands`, `logs`; on the branch also the composite head.

**Shared today.** `tools/ios/view-host/src/lib.rs` line 8 includes
`labs/demos/foafnaut/native-desktop/src/gpu.rs` by path. The build 9 branch also includes
`layers.rs` (branch `lib.rs` line 11). `gpu.rs` has one `#[cfg(target_os = "ios")]` block (line
620).

**Written two times.**

1. Engine binding: desktop `engine.rs` opens the library with `Library::open` and finds symbols
   (lines 126 to 141); iOS links statically and has its own `mod engine` with `render_plan`
   (`lib.rs` lines 13 to 68).
2. Request building: section 4 tables.
3. Script turn schedule and page clock: desktop `PageAnimation` and the `advance` clock
   (`main.rs` around line 360); iOS `updatePresentationAt` and `drawFrame` in Objective-C.
4. Idle rule: desktop `PageAnimation::presented` (`main.rs` line 1494); iOS `drawFrame` lines 530
   to 582.
5. Frame record: desktop `FOAFNAUT_NATIVE_PERF` records; iOS `bubblepopFrames`. Different field
   names (not compared in detail).
6. Packet decode: iOS only (`decode_packet`); desktop uses JSON.

**One shared host core (proposal).** One Rust crate, used by the desktop host and by the iOS
view host. It contains:

- The engine binding as one interface, with two forms: a static link (iOS) and a loaded library
  (desktop).
- One request builder for the contract of the desktop browser: frame, script turns, input,
  layers, device state. A table test lists each field and its source.
- The packet decoder (binary answer for both hosts), `gpu.rs` and `layers.rs`.
- The frame scheduler: page clock, `nextWake`, the idle rule, the scale and latency settings. It
  starts the session on a Lean task (`web_session_task_start` and the other exports in
  `labs/demos/foafnaut/WebSession.lean`, lines 164 to 235), so the main thread only takes ready
  answers and presents (frame path record 10.2).
- Network: `network.rs`, `socket_http1.rs`, `http1.rs`, `tls.rs`, `script_network.rs`. They use
  `std` sockets and rustls; `rustls-native-certs` on iOS is not checked.
- Profile and cookie store (`profile.rs`, cookie code in `engine.rs`) with the directory given by
  the shell (today `discover`, `profile.rs` line 28, knows macOS and Linux paths only).
- The JSON line writer of the frame record, with one field set.

The platform shells keep only what the platform owns: the UIKit shell (view, `CAMetalLayer`,
display link, touches, `UITextInput`, audio session, scene lifecycle, accessibility bridge), the
AppKit shell (`window.rs` with `native_window.m`; 28 `cfg(target_os)` blocks), and a Linux or
winit shell. Browser decisions stay in Lean. Condition: https://github.com/danbri/factoidal-core/issues/1338
(BubbleWrap migration handover) says further Rust glue needs explicit owner approval (decision 1).

## 5. Gap table: from the test app to the browser

States: **E** exists, **P** partly, **N** not started. "Two" means written two times today.

| Area | Desktop browser has it | iOS state | Shared or two | Stage |
|---|---|---|---|---|
| Navigation, URL load, address | `navigation.rs` (`Browser::begin_navigation`, `finish_navigation`), Lean decides | N (inline page only) | shared after core | 4 |
| Network | `network.rs`, `socket_http1.rs`, `http1.rs` (Lean codec), `tls.rs` (rustls) | N | shared after core | 4 |
| Tabs, engine per tab | `main.rs` `Tab` (line 1510), one session each | N | shell part two | 6 |
| History | `navigation.rs` `History` | N | shared | 4 |
| Scroll, pan, fling | `nativeScroll`, `wheelMotion`, `trackpad.rs` | N | gesture decision in Lean; shell two | 3 |
| Pinch zoom, long press, edge swipe | none for touch | N | Lean new; shell iOS | 3 |
| Input never waits for page scripts | desktop: not checked | N: touch runs a script turn on the main thread; a touch down cost 1.7 s (record 9.18) | core scheduler | 2 |
| Text input, software keyboard (`UITextInput`) | `nativeKey` (`main.rs` line 192) | N | Lean shared; shell iOS | 5 |
| Selection, clipboard | `selection.rs`, `navigation.rs` `Clipboard` | N | shell two | 5 |
| Links, context menus | `nativeLinkHit`, `context_menu.rs` | P (tap reaches page `click`; `clickHref` only printed, line 402) | Lean shared | 4 |
| Forms | engine form state; `formInput` start | N (no keyboard) | Lean shared | 5 |
| Fonts | `engine.rs` font directory (`fonts`, `Resources/fonts`), pinned OFL set | P: no font files copied into the app (`prepare-inputs.sh`); built-in fonts of the engine not checked on iOS | shared | 5 |
| Page JavaScript | BubblePopJS | E (BubblePopJS, `engine: bubblepop`) | shared | 0 |
| Page WebAssembly | BubblePopWASM | not checked on iOS | shared | 4 |
| Audio | CoreAudio sink, autoplay rule | P: plays; no interruption handler; permit fixed in the view | sink shared | 2 |
| Video | none (audio first, owner 2026-11-26) | N | later | after 6 |
| Storage: cookies, local storage, cache | `profile.rs`, cookie jar in `engine.rs` | N | shared; path from shell | 6 |
| Downloads, share sheet | `download.rs`, `save_page.rs` | N | shell iOS | 6 |
| Settings, Console | `settings.rs`, `console.rs` (engine pages) | N | Lean pages shared | 6 |
| Accessibility (VoiceOver, Dynamic Type) | `AccessibilityView` (`main.rs` line 817) | N | engine tree shared; bridge iOS | 5 |
| Internationalisation (keyboards, bidi) | engine shaping and bidi | engine E; keyboard N | shared | 5 |
| Security: experimental code notice | in CLI and servers | P: branch prints `kReviewNotice` for WebDriver only | shell | 1 |
| Tor | macOS desktop only (owner 2026-11-26) | no Tor on iOS | n/a | none |
| App lifecycle (background, memory warning, footprint, state restore) | n/a | N on `main`; memory warning on branch | shell iOS, Lean policy | 6 |
| iPadOS: several windows, pointer, hardware keyboard, split view | window, pointer, keys | N (`UIApplicationSupportsMultipleScenes` false) | shell iOS | 6 |
| Energy and heat report | `everyFrame` CPU probes | E (CPU, thermal, Low Power Mode, idle record) | record field set two | 1 |
| Remote debugging, WebDriver | Lean `WebDriver` modules | P: branch, scripted taps and network endpoint | Lean shared | 1 |
| WPT on Simulator and device | Linux and Mac runs (`skills/wpt-runs`) | N | runner shared | 6 |
| Build routine | `factoidal-builds` desktop jobs | P: scripts in `tools/ios`; four steps not run on a Mac; no CI job | scripts | 1 |
| Distribution (TestFlight, App Store) | n/a | N; Personal Team install only (issue 1337 comment of 2026-12-02) | n/a | 6; rules to confirm with Apple's current documents |

## 6. Stages

Proposal: the owner approves stages. Each stage gives something that runs on a phone.

**Stage 0 (exists).** Test app, one bundled page, plain path on `main`; layers, scale rule and
WebDriver on the build 9 branch. Check: the one-second record of section 2.

**Stage 1: build 9 work on `main`, routine build, gates on a page set.**
Land the build 9 branch and the 1387 branch. `factoidal-builds` builds the engine and the app from
`tools/ios` for each core commit. The view gets the audio permit from the app. `HostContract`
names the iOS shell.
Exit: `tools/frame-budget.py` exits 0 on the 8 pages of section 7; `layers_run` picture compare
passes on the same pages; one CI run URL with an app build.

**Stage 2: shared host core; engine off the main thread.**
The crate of section 4. iOS calls `web_session_task_*`; the main thread presents only.
Exit: a field table test shows one request builder in both hosts; on the phone, frames presented
while a script turn of more than 100 ms runs is above 0; touch-to-frame time is in the record.

**Stage 3: scroll, zoom, gestures.**
Pan, fling, pinch, long press decided in Lean; an input lane before script turns.
Exit: on the phone, `queuedToActionMs` p95 of a pan below 16.7 ms on the long page of section 7
while `particle-rex.html` runs scripts in the same session; no frame of more than 33 ms in a pan.

**Stage 4: navigation and network.**
URL load through the shared network code, links, history, address field, subresources.
Exit: the offline fixture set and 10 `realpages` snapshots (`skills/realpages-survey`) load on the
phone with a verdict for each; a navigation trace passes the `HostContract/Trace.lean` checker.

**Stage 4 plan and decisions (2026-12-06).** Owner: "1 yes" (the Rust glue of section 8,
decision 1, for navigation and network) and "2A with B also implemented and selectable in
Settings" (TLS trust on iOS: `rustls-platform-verifier` by default, `webpki-roots` as a choice). The
chrome, address editing, history and link routing are already Lean operations (`shellHit`,
`shellText`, `shellKey`, `shellRoute`, `historyPush`) that `native-core` `Browser` calls; the iOS
host gets them through an iOS `navigation::Host`. On iOS, `rustls-native-certs` 0.8.5 finds no
trust anchors (it reads OpenSSL file paths). Steps and checks:
https://github.com/danbri/factoidal-core/issues/1473.

**Stage 5: text, forms, accessibility.**
`UITextInput` to the engine's text input, selection, clipboard, fonts, VoiceOver from the engine's
accessibility tree.
Exit: `pages/search.html` submits text typed on the software keyboard; VoiceOver reads the same
element count as the engine tree for `web-render/fixtures/status.html`.

**Stage 6: tabs, lifecycle, storage, iPadOS, WPT.**
Engine per tab on Lean tasks, background and memory warning rules, cookies and storage in the app
container, several windows on iPad, WPT on the Simulator.
Exit: 20 tabs on an iPad with footprint per tab in the record; a memory warning releases rasters
(record shows bytes before and after); a WPT run on the Simulator in `runs.csv`.

## 7. Checks that keep work general

Rule: a frame path change runs its gates on this page set before it becomes a default for pages
other than the bundled page. Each page is in the tree today.

| Kind | Page |
|---|---|
| Static text and fonts | `labs/demos/foafnaut/pages/showcase-lettering.html` |
| Long scroll | `labs/demos/foafnaut/web-render/fixtures/status.html` (14,693 primitives at 1280x3200, record 8.3) |
| CSS transition | `tools/ios/fixtures/paint-write-reads.html` (`transition: transform`) |
| CSS animations | `tools/ios/fixtures/css-finite-animation.html` |
| SVG | `labs/demos/foafnaut/pages/svg-gallery.html` |
| Script animation, canvas | `labs/demos/foafnaut/pages/particle-rex.html` (`requestAnimationFrame`) |
| Form | `labs/demos/foafnaut/pages/search.html` |
| Ident page | `tools/ios/pages/foafnaut-ident-cut-paper.html` and `foafnaut-ident-sound-noconv.html` |

Tools that take any page:

- `tools/frame-budget.py measure --pages FILE`: add one entry for each page to
  `tools/frame-budget/pages.json`, and one budget for each to `budgets.json`, each with the run it
  was fitted on.
- `layers_run` (branch `gpu.rs` line 1911): `FOAFNAUT_LAYERS_HTML`, `FOAFNAUT_LAYERS_POINTS`.
- `tools/ios/replay-frame-loop.py --html PAGE --host-rule phone`: exits 1 when a tick that the
  host does not draw would show other values.
- On the phone: the app gets its first page from `BUBBLEPOP_FIRST_PAGE` at build time. Each page of
  the set needs its own build until stage 4. A launch option that selects a bundled page would
  remove that (not written).

A page with external subresources (fonts, images) is not in the set until stage 4.

## 8. Decisions for the owner

1. **Shared Rust host core** (section 4): more Rust glue, which issue 1338 says needs approval.
   Options: shared crate; keep two hosts. Recommendation: shared crate, limited to I/O, GPU and
   byte transfer; decisions stay in Lean.
2. **Shell language on iOS.** Options: Objective-C (today); Swift. Recommendation: Objective-C
   until stage 5, then decide with the embedding API of `2026-12-01-bubblepopkit-view.md`.
3. **Network stack on iOS.** Options: the desktop host's Rust code (rustls, sockets, Lean HTTP
   codec); Apple's URL loading APIs. Recommendation: the Rust code, so that both hosts send the
   same bytes; the App Store position is to confirm with Apple's current documents.
4. **Minimum iOS version, and iPad timing.** The app sets 18.0 today (issue 1337).
   Recommendation: keep 18.0; iPhone first, iPad at stage 6.
5. **Distribution.** Options: Personal Team installs; TestFlight; App Store; other routes. Each
   rule is to confirm with Apple's current documents. Recommendation: TestFlight after stage 4.
6. **Engine per tab on iOS.** Options: Lean tasks in one library; other. Recommendation: Lean
   tasks (`--engine-mode tasks` measured 23 MB against 109 MB for each extra tab on Linux, engine
   sessions record). Whether iOS allows one loaded library copy for each tab is not checked.
7. **Layers default for pages other than the bundled page.** Recommendation: only after the stage
   1 gates pass on the section 7 set.
8. **The browser's character on mobile.** The owner's to define. Question: at which stage to ask
   for it. Recommendation: before stage 3, because gestures are part of it.

## 9. Not known or not checked

- If any build still uses `tools/ios/view_host.rs`.
- If `factoidal-builds` has an iOS job (that repository was not read).
- If the iOS app has the engine's built-in fonts and the pinned OFL set at run time.
- The effect of the missing `textScalePercent` on iOS text size.
- The cost of sending the whole HTML document with each call, on both hosts.
- The cost of the desktop host's JSON scene numbers against the binary packet.
- If the desktop host runs input before script turns (rule of 2026-11-25).
- If `rustls-native-certs` finds trust anchors on iOS.
- If BubblePopWASM runs on the phone.
- Apple's rules on JIT, on own browser engines, on network stacks and on distribution: all to
  confirm with Apple's current documents.
- Whether the composed layers picture is correct on the phone for the whole run. On Linux the
  picture compare of the ident page passed at scale 2 and at scale 3 (`CLAUDE.md`, result of
  2026-12-03). From the phone there is one window picture at 3 s (frame path record 9.18): it has
  no black or missing region, and its animation time differs from the plain picture's (cause not
  known). No other page has run through the compare.
- The constant reserve of 128 MiB in `WebLayers.policy`: no measured source.
