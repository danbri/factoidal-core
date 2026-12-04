# CSS compositor: animated values without a script turn per frame (2026-12-03)

Branch `wip/css-compositor`. Tracking: https://github.com/danbri/factoidal-core/issues/1337
(Foafnaut host and BubblePopView).

## Problem

On a page whose only animations are CSS animations and transitions, the engine ran a
script turn (a `presentation` action) for every display frame. The turn did the work of an
animation frame (`Animation.tick`), then a measure: a style change, the effect stacks
(`Animation.overridesWhere`) and a restyle of the animated elements. The render then took
the turn's `animated` list.

Measured on `main` 4c7bd96c, Linux, native library, `tools/ios/replay-frame-loop.py
--frames 60 --step 50` on the cut-paper ident page (140 animated values, `transform` and
`opacity` only, no `requestAnimationFrame`, no animation event listener):

- presentation turn median 82 ms, render 25 to 33 ms;
- `nextWake` was always the clock plus 16 ms: the wake came from `Animation.needsFrame`
  through `Host.askAnimationFrame`, not from a timer or a page frame callback;
- about half of the turn's stack samples were in `overridesWhere`, which for every frame and
  every animation computed the CSS text of every keyframe again
  (`Effect.propertyKeyframes`: tokenize, parse, compute).

## Design

1. **Snapshot** (`Rendering/Animation/Engine.lean`, namespace `Compositor`). `snapshot s ac`
   keeps, in composite order (`ordered`), for each animation: its target, timing, player,
   timeline flag and transition flag, and for each animatable property: the kind, the
   underlying value (computed style without animations) and the property-specific
   keyframes with their computed values (`Effect.propertyKeyframes` with the same
   `compute` and `withCurrentColor` as `overridesWhere`). `overridesAt snap now` recomputes
   the progress from the player and timing at `now` and the values with the same stacking
   and the same text rules (`overrideText`, shared with `overridesWhere`). `Effect.value` is
   split so that both call `Effect.valueOfPks` on the keyframes. A part's keyframes are a
   thunk (`Part.props`), made when `valuesAt` first meets a time at which the part gives a
   value, as `overridesWhere` reads the keyframes only of an effect with a progress. First
   written for every part at once, a snapshot of the ident page at 10 s (most animations
   ended or not started) cost 425M instructions to make against 344M for one
   `overridesWhere`, and a presentation turn that reused the last measure's snapshot cost
   more than one that did not (callgrind, 8 turns, `instructionsPerPresentationTurn`
   714,067,002 on `main`, 768,627,974 with the eager snapshot).
2. **Eligibility** (`compositorEligible`, a Bool with a "Says / Does not say" comment):
   every animation is a CSS animation or transition; none is pending; none holds acts for a
   script object; every live one has had its events looked for; no event waits; every
   animatable property animated is `transform` or `opacity`; no script listens for an
   animation or transition event (`Reads.animEvents`); and the host composites
   (`Host.compositorHost`, set by the `presentation` request field `compositor: true`). A
   host that does not send the field (the desktop browser, `run_html.ts`) keeps the
   animation frames as before.
3. **No frame for the animations.** Where the measure, the frame's part (op 67) and a
   style change asked a frame when `needsFrame`, they now ask when `wantsFrame` =
   `needsFrame && !eligible` (`wantsFrame_not_eligible`: unchanged on any other page).
4. **Timeline catch-up.** With no animation frame the timeline would not move. On an
   eligible page each task, and each `presentation`, runs `Host.catchUp`: the timeline to the
   clock and `Animation.tick` (pending tasks, finished states, events). When that leaves an
   event or an act, the page is no longer eligible and a frame is asked for as on any page;
   after that frame it is eligible again.
5. **Kept in the engine, not resent.** The measure keeps the snapshot as a thunk in the page
   host (`Host.compositor`: document version, script-change count of animations, and
   `Compositor.key`: each animation's start time, hold time, rate, removal and replace
   state). It is made only when a render or a later measure asks for it. Nothing is added to
   the turn's JSON. The key leaves out what a frame changes and the values do not read (the
   previous current time, pending tasks, acts): with the players in the key, as first
   written, a timer task's catch-up made the snapshot invalid until the next measure.
6. **Render, numbers to the paint.** A render request with `timelineMs` (the script clock of
   the frame: view time plus the session's initial clock) takes its animated values from
   `Compositor.valuesAt snap timelineMs` when the session's host holds a snapshot of the page
   as it is (`Host.compositorSnapshot`: same version, same count, same key, still eligible);
   otherwise the request's own list (`WebDocument.compositedFrame`). A `transform` value of a
   paint slot goes from the keyframe interpolation to the paint as a matrix of numbers
   (`WebPaint.animatedTransformAffine`, `Slots.matrices`); the layout key gets
   `WebPaint.slotMark` for it directly. No text is made or read for it. Before, each value
   was printed (`Value.toTextPrecise`), read and printed again
   (`WebPaint.animatedTransformMatrix`, from `WebPaint.slotKey`) and read a third time
   (`NativeSVG.transformOf`) in every frame. Values that are not paint slots (`opacity`, a
   `transform` with `%`, `em` or 3D functions) stay text in the key, as before.
7. **The keyframes are read once.** A measure in which the time moved, nothing was written
   and the animations have the same key takes the values from the kept snapshot
   (`Compositor.overridesAt`) in place of `Animation.overrides`, on every page with
   animations, eligible or not. `Effect.propertyKeyframes` (the computed CSS text of every
   keyframe) then runs once for each document version and set of animations, not once for
   each frame.
8. **Writes.** A write that may change a style on a page with an eligible snapshot asks a frame
   (`Host.afterWrite`), so that the host comes back (`nextWake`) and the next measure makes
   the snapshot again.
9. **Hosts.** `tools/ios/BubblePopView.m` sends `compositor: true` in `presentation` and
   `timelineMs` in each render; it still calls `presentation` only at `nextWake`.
   `tools/ios/replay-frame-loop.py --compositor yes|no` (default yes) does the same. The
   engine op `compositorValues` (with `timelineMs`) answers the list a frame would take, for
   measurement.
10. **The reply says when the picture moves.** With no animation frame asked, `nextWake` is
   absent after the first two turns of an eligible page. Until 2026-12-03 (commit 703ef9fb9)
   the render reply had no `nativeAnimation` field on such a page either (it was written only
   for paint animations, `laid.paint.animations`), so the iPhone host, which keeps its display
   link only while `nativeAnimation || nextWake`, would draw frame 2 and stop (found by the
   coordinator from the code; the replay drew every tick, so it did not show it). Now a
   composited frame sets `nativeAnimation` (and, on the layers path, `animating` and
   `animations`) from `Compositor.motion`: true while an animation runs or will start at
   `timelineMs`, false when every one is held, idle or past its end. When every animation that
   will move is before its start, the reply also gives `compositorNextMs`, the script clock of
   the first start.

## Host contract

What a host sends and reads to draw the CSS animations of a page with no script turn per
frame (the iPhone host does this; the Rust desktop host does not yet):

1. Presentation turn: send `compositor: true`. Run a turn at the start and then only when the
   script clock reaches the last turn's `nextWake`, or after an input.
2. Render, each display tick while the loop runs: `nativeAnimation: true`, `timelineMs` (the
   script clock at which the frame is shown: view time plus the session's initial clock), and
   the last turn's `animated` and `commands` (the engine uses them when it holds no snapshot of
   the page as it is).
3. Read `nativeAnimation` in the reply (present when the request had `nativeAnimation: true`
   and the frame had paint animations or was composited). `true`: the next tick's picture can
   differ; keep the loop. `false` or absent: the picture stays until `nextWake`, an input or a
   size change; the loop may stop.
4. Optional: `compositorNextMs` (present only when every animation that will move is before
   its start): no frame before that script clock differs from this one.
5. Keep the display loop while `nativeAnimation` is true or `nextWake` is set.
6. Layers hosts (`layers: true`): the head fields `animating` and `animations` carry the same.

Test: `tools/ios/replay-frame-loop.py --host-rule phone` draws only by this rule (and the idle
rule of branch `wip/ios-frame-record`: no render call when the last reply said
`nativeAnimation` false, no turn ran and `animated`, `commands` are the same) and asks the
engine at each tick which values a frame would show; it exits 1 when a tick it did not draw
would show other values than the last drawn frame. `tools/ios/fixtures/css-finite-animation.html`
has only animations that end, one after a delay.

## What is proved, what is tested

- Not proved: `overridesAt (snapshot s ac) t = overridesWhere {s with now := t} ac`. Checked
  by `#guard` tests in `Engine.lean` on seven states (width animations and transitions,
  neutral keyframes, discrete steps, a transition past its end, and a two-animation
  transform plus opacity stack with an infinite alternate animation, steps(), a delay and
  fill both) at 5 to 15 times each, and by the frame replay below.
- Not proved: that a snapshot used at a later state with the same key gives that state's
  `overrides`. Checked by `laterSame` in `Engine.lean` (four states, frames made by `tick`,
  across the end of an animation and of a transition).
- Not proved: that `animatedTransformAffine v` is the matrix of the text path. Checked by
  `nearText` in `WebPaint.lean` (eleven values; entries within 0.001 of the text path's,
  which rounds to six significant digits).
- Not proved: that the values of a snapshot are the same at every time after `now` when
  `Compositor.motion snap now` is `(false, _)`, and at every time before the start it gives
  when it is `(true, some t)`. Checked by `#guard` tests in `Engine.lean`: a fade of 1 s after
  a delay of 500 ms with fill both (before the delay ends: moving, the first start time, the
  same values at 100 ms and one unit before the start, other values 100 ms after it; active:
  `(true, none)`; after the end: `(false, none)` and the same values at 5 s and 99 s), an
  infinite animation (moving at 100 s), an animation past its end with fill none
  (`(false, none)`). Tested at the level of the host by `replay-frame-loop.py --host-rule
  phone` (section "Host contract"; results under "Measurements").
- Proved: `compositorEligible_listens` (a page that listens for animation events is never
  composited), `wantsFrame_not_eligible` (other pages ask frames as before). The theorems
  `Host.tickTask_running`, `Host.afterWrite_quiet` and `presentationHost_fresh` take one
  more hypothesis each (the page is not composited, or holds no snapshot).
- Proved (section "A turn that changes nothing"): `presentationHost_composited` (with
  `presentationKeeps` after the catch-up, the presentation is the catch-up alone),
  `presentationHost_composited_reads` (no layout and no style is counted then),
  `presentationHost_written` and `presentationHost_plain` (the cases of before), `catchUp_reads`;
  `Host.unheard_block` (no change where a script listens for an animation or transition event,
  or where the host does not composite), `Host.unheard_events`, `Host.catchUp_events` (a
  catch-up that moves the timeline leaves no event to send on such a page), `Host.noteNow_reads`
  (the list of animated properties taken at a measure changes nothing else). Not proved: that a
  turn of the sound page makes no layout (measured by `quietPresentationLayouts`), nor that the
  list `Host.noteNow` takes equals the one `Animation.overrides` gives (tested by
  tools/ios/test_delayed_animation_write.py).

## What it does not do

- `opacity` values still go through the layout of the render (the layout key holds the
  `animated` list): only `transform` of SVG elements is applied at the paint stage
  (`WebPaint.animatedSlots`, commit 788a981a). A paint path for `opacity` is not in this
  change: the layout path draws the opacity of a group through an opacity scope (a group
  surface, `SVG.lean` `opacityScopes`), while `WebPaint.patch` fades each primitive of a
  group, which differs where the primitives overlap. The paint path needs to set the
  scope's opacity in the kept scene, with a pixel check against the layout path.
  On the ident page the `opacity` values change in 35 of 240 frames (`--step 50`), mostly on
  the four `.rip` ellipses (nodes 40, 43, 46, 49: 17 or 18 frames each), which are leaf
  shapes with a stroke only; for them `primitive.opacity` gives the same pixels as the
  layout. Not done here, for two reasons: (1) the slot's layout must be made with the
  element visible (as script slots are, "with those attributes empty"), so the four ellipses
  (`.rip{opacity:0}` outside their animation) would be compiled in every frame; that is the 2.16 MB of
  finding 4.1, which branch `wip/cull-invisible` removes at layout and in `compilePrimitive`,
  and a paint slot needs that cull after the patch, in that branch's code; (2)
  `WebPaint.patch` sets a shape's matrix from `Target.base` (the `transform` attribute) when
  the slot has no matrix, which drops a stylesheet `transform` of an element that animates
  `opacity` only. Order: after `wip/cull-invisible` lands, an opacity slot for SVG leaf
  shapes only, with an optional matrix in the patch.
- The values cost about 16.5M instructions for each render call on the ident page
  (`Compositor.valuesAt`, frames 205 to 215, callgrind). Half of it is the cubic Bézier
  timing functions: `Easing.solveT` took 62.7M instructions for 259 calls in 8 render calls
  (242k each), in `Fix` integer arithmetic whose products leave Lean's small-integer range
  (`lean_int_big_mul` is in the profile). Not changed here: the turn path uses the same
  function, and its results are what the values are compared with.
- No page with `requestAnimationFrame`, script animations (`Element.animate`), animation
  event listeners or other animated properties is composited.
- Event handler attributes (`onanimationend` and others) are not seen by the listener
  check; the engine does not support them for these events today. When it does, they must
  count as listeners (`Reads.animEvents`), or `Host.unheard` drops their events at the
  catch-up.
- A task on an eligible page moves the timeline to the clock (as a frame would). A page
  with many timer tasks that read layout between two display frames pays one measure per
  such task.
- The list of animated properties that a style change reads (`Host.noteNow`) is taken again
  only while the animations are those of the last snapshot (`Compositor.key`). After a change
  of the key (an animation's end sets its hold time) the list is that of the last measure until
  the next presentation, which measures because the snapshot is not valid
  (`presentationKeeps`): the same bound as on a page whose frames measure (one frame).

## Measurements

Linux, 4-vCPU cloud VM shared with the builds of other sessions (load average 2 to 3 in
the timed runs; compare times only inside one table). Instruction counts (callgrind) do not
depend on the load. Libraries: **main** = 87878179c (the same tree as 038f8a014), with
`--compositor no`; **text** = 325659e26 (this branch, values as text); **eager** =
703ef9fb9 (numbers, snapshot of all parts at once); **branch** = 2e7aaf7c1 (numbers, lazy
keyframes, `Compositor.motion`, the reply fields). Commands: section "How to measure";
scripts of the session: `measure2.sh`, `run240.sh`, `phone.sh` (frame replay), and
`tools/ios/perf/callgrind-render.sh LIB REC 205 215 8 OUT`.

Values and pixels (`--behind`: each frame at the time main showed it; pixels at 201x437,
scale 1; 60 frames, step 50 ms):

| Page | Values equal to main | Pixels equal to main |
|---|---|---|
| ident (cut paper) | 60 of 60 (frame 0 not composited) | 60 of 60 |
| `tools/ios/fixtures/css-svg-animation.html` | 60 of 60 (frame 0 not composited) | 55 of 60 |

The 5 fixture frames differ in 1 pixel each, by at most 10 of 255 in one channel. The text
library had 60 of 60. Cause: main and the text library print each transform argument with
six significant digits and read it back; the branch builds the matrix from the
interpolated numbers (`nearText` in `WebPaint.lean`: entries within 0.001). A 16-sample
edge pixel changes by one sample. Kept as numbers: the change asked for numbers, not text.

Script turns and render time:

| Run | main | branch |
|---|---|---|
| ident, 60 frames: presentation turns | 60 | 3 |
| ident, 60 frames: render median | 33.2 ms | 22.7 ms |
| fixture, 60 frames: presentation turns | 60 | 3 |
| fixture, 60 frames: render median | 34.4 ms | 25.5 ms |
| ident at 402x778, scale 3, 240 frames: presentation turns | 240 (median 78 ms each) | 3 |
| same: render median | 44.0 ms | 32.4 ms |
| same: render layouts, kept | | 38, 202 |

The three turns on ident: the first (clock 22, `nextWake` 32), one at clock 72 that runs a
task and asks a frame (`nextWake` 80), and one at clock 122 that runs a task and asks none.
The gate's target of 2 turns is not met by this third turn (not investigated). The 38
layouts are the frames in which an `opacity` value changes (section "What it does not do").

Instructions of 8 render calls, frames 205 to 215 of the 240-frame ident recording:

| | main | branch |
|---|---|---|
| per render call | 350,370,644 | 327,872,188 |
| `WebPaint.slotKey` | 9.93% | 0.25% |
| `Value.toTextPrecise` | 3.91% | not called |
| `NativeSVG.transformList` | 3.29% | not called |
| `WebDocument.compositedFrame` | | 7.74% (`valuesAt` 5.04%, `Easing.solveT` 2.39%, `motion` 1.04%) |
| `WebPaint.animatedTransformAffine` | | 1.35% |

Presentation turns forced every 50 ms from frame 205 with no render between them (the
`instructionsPerPresentationTurn` method of `tools/frame-budget.py`; a host on an eligible
page does not send them): main 714.1M per turn, eager 768.9M, branch 717.8M.

Pages that are not eligible (`listener.html`: an `animationiteration` listener;
`width.html`: an animation of `width`): 60 turns in 60 frames and a `nextWake` in each, as
on main; values equal to main in 60 of 60; no frame composited.

Host rule (`replay-frame-loop.py --host-rule phone`, step 50 ms):

| Page, ticks | Library | Render calls | Ticks with no display link | Ticks that would show other values |
|---|---|---|---|---|
| ident, 60 | eager | 3 | 57 | 57 (exit 1) |
| ident, 60 | branch | 60 | 0 | 0 |
| ident at 402x778, scale 3, 240 | branch | 240 | 0 | 0 |
| `css-finite-animation.html`, 60 | branch | 46 (60 with `--host-rule every`) | 14 | 0 |

On the finite fixture the reply says `nativeAnimation: false` at frame 45 (2,250 ms), after
the last animation ends, and the loop stops. `compositorNextMs` is 1648 in the two frames
between the end of `slide` and the start of `late`.

Foafnaut tests that cover animations (`labs/demos/foafnaut`): `spinal_perf_check.ts` (the
Spinal Tap page, 600 animation ticks, budgets) and `script_turn_cost_test.ts`, both pass with
the branch library. Under the same load, main failed one time budget in one of two runs
(`tick.engine_ms.max` 255.5 against 250) and the eager library one in one of two
(`tick.late_over_early` 1.57 against 1.5); the counts (2 layouts, 2 whole-page ticks, 481
paint-only ticks) are equal in all runs.

Frame budget gate (`tools/frame-budget.py gate --instructions`, ident at 402x778, scale 3,
240 frames), library of b5637a341 (this branch merged with `main` c02cd7651, which has the
fast number conversion). Before: the same library with no compositor fields in the
requests (as a host that does not composite):

| Metric | Before | After |
|---|---|---|
| `presentationTurns` | 240 | 3 (target 2: expected failure kept) |
| `turnsPerFrame` | 1.0 | 0.0125 (target 0.01: expected failure kept) |
| `instructionsPerRenderCall` | 261,259,234 | 240,786,964 |
| `instructionsPerPresentationTurn` | 697,842,432 | 702,119,904 |
| `hotShare.toTextPrecise` | 5.24% | 0% (expected failure removed) |
| `hotShare.WebPaint_slotKey` | 11.8% | 0.34% (expected failure removed) |
| `hotShare.lean_byte_array_push` | 15.86% | 17.21% (same count, 41.44M; smaller total) |
| `hotShare.lean::mpz::` | 1.12% | 1.51% (2.93M to 3.64M: the timing functions moved from the turn to the render) |

`instructionsPerPresentationTurn` counts turns forced every 50 ms, which a host on an
eligible page does not send. The ratchet (`ratchet --write`) lowered 6 limits and removed 2
expected failures; the limits of the last two shares were raised to the measured values, as
`main` did in 7696a11e3 when the render call became smaller. After that the gate gives 23
checks: 11 pass, 0 fail, 12 expected failures, 0 stale. The same library gave the same values,
pixels, host-rule results and Foafnaut test results as the branch library above.

### Render calls by class over the whole ident animation

Method: Linux, engine of cd98b5aa1 (`main` 881d37351 with this branch), ident page at 402x778,
scale 3, `--host-rule phone`, `--step 17`, 4,118 frames (70 s of animation time),
`replay-frame-loop.py --frame-work`. For each render call: the engine's own `frameWork` counts of
that call (op `frameWork`, reset before and after the call) and the process CPU time of the call.

| Class | Calls | CPU median | CPU p95 | CPU max |
|---|---|---|---|---|
| `layout` (cascade, layout, scene and compile) | 241 | 231 ms | 346 ms | 411 ms |
| `paint` (kept layout, new scene from `WebPaint.patch`) | 2,741 | 11.0 ms | 15.8 ms | |
| `same` (kept layout, the scene of the frame before) | 1,133 | 10.8 ms | 15.2 ms | |

Frames 3 onward. No pointer repaints; no class for a style-only change (the cascade is part of
the layout). Calls above 3 times the median CPU (33 ms): 243, that is the 241 layout calls and 2
paint calls (35 ms). The layout calls are 59.0 s of the 103.2 s of CPU of the run. No
presentation turn ran in any of them (3 turns, all at the start).

Cause of the layout calls:

- 228 of 241: an `opacity` value changed (211 together with `transform` values, 17 `opacity`
  only). A `transform` of an SVG element is a paint slot (`WebPaint.animatedSlots`); an `opacity`
  item stays in the layout key, so each new value is a new key and a full layout.
- 13 of 241: no `opacity` change. An animated item was added or removed (an animation starts
  after its delay, or ends with no fill), which changes the set of items in the key (read with op
  `compositorValues` at the frame and at the frame before).

Stretches of layout calls (animation time), by element:

| Time | Layout calls | Element |
|---|---|---|
| 1.6 to 3.1 s | 89 | the four `.rip` ellipses (nodes 40, 43, 46, 49; `rip .8s`) |
| 13.4 to 14.0 s | 34 | node 223, `g.f3fade` (opacity 1 to 0 after 67% of 20 s) |
| 17.0 to 17.7 s | 10 | `g.drop2` and `g.wx` groups (nodes 339, 343, 365, 369), opacity steps |
| 18.2 to 18.9 s | 32 | node 373, `text.sub` (`fadein .5s ease-out 18.2s`) |
| 18.75 to 19.5 s | 5 | items added or removed |
| 22.0 to 23.0 s | 60 | node 407, `p.hint`, an HTML paragraph (`hint 1s ease 22s`, opacity 0 to 0.4) |
| single calls | 11 | at 6.9, 7.1, 8.1, 9.8, 14.4, 15.6, 21.2, 23.9, 27.0, 31.0 and 36.0 s |

These match the slow seconds of the phone record (2 to 4 s, 12 to 15 s, 18 to 20 s). The
`same` class costs as much as `paint` (10.8 against 11.0 ms median): `compositedFrame` and the
retained compile run in both. The work that follows from this: an opacity paint slot for SVG
elements (branch `wip/opacity-slot`), the class of an HTML element's opacity in the key
(https://github.com/danbri/factoidal-core/issues/1385), and one key item for each node with a
transform animation for the life of the snapshot.

## A turn that changes nothing

Problem (record docs/designissues/2026-12-03-bubblepopview-frame-path.md, section 9.12): the
sound version of the ident page (`tools/ios/pages/foafnaut-ident-sound-noconv.html`) runs a
real-time `AudioContext`, which asks the host for a turn every 25 ms (`audioTurnMs` in
WebScripts.lean). On the iPhone each presentation turn made a layout: 33 to 72 ms for each
turn, with nothing written by the page. Rule from this: a turn that changes nothing costs no
layout. Gate: `quietPresentationLayouts` of page `ident-sound` (tools/frame-budget/pages.json;
budget 0 in tools/frame-budget/budgets.json, an expected failure of
https://github.com/danbri/factoidal-core/issues/1381 until it is met).

Three causes, three commits on branch `wip/css-compositor`:

1. **A2, 1fc3937bb.** The presentation of a composited page was `Host.measured` after the
   catch-up. The catch-up moves the timeline time, so `keptNow` was not the time of the kept
   layout, and `Host.measured` made a new one, with nothing written. Now `presentationKeeps`
   (WebScripts.lean): the page is composited, the kept layout is of the current version, and
   the kept compositor snapshot is still valid (`CompositorKept.validFor`). Then the
   presentation is the catch-up alone. Theorems: `presentationHost_composited`,
   `presentationHost_composited_reads` (no layout and no style counted), and the two cases of
   before, `presentationHost_written` and `presentationHost_plain`.
2. **A3, 39ef03fce.** After the story the page runs infinite CSS animations (`nict`,
   `idlehop`, `boil`). Each iteration gives an `animationiteration` event. `compositorEligible`
   requires no waiting event, so each event made the page not eligible, the page asked a frame,
   and the frame's part (op 67) changed the version: a layout. No script listens for these
   events. Now `Host.unheard` drops the events at the catch-up when the host composites and no
   script listens (`compositorBlock` false). Theorems: `Host.unheard_block`,
   `Host.unheard_events`, `Host.catchUp_events`.
3. **460b7076b** (found while checking A2; the cause came with the compositor, before A2). CSS
   Transitions 1 §3 takes the before-change style with the animations at the current time, so
   a script write of a property that an animation gives a value starts no transition. The
   style change read the list of animated properties of the last measure
   (`Animation.State.lastAnimated`). On a composited page no frame measures, so that list can
   be seconds old. Fixture `tools/ios/fixtures/css-delayed-animation-write.html`: an
   animation that starts after 300 ms, a write at 700 ms; the correct answer is 1 animation.
   The old main (library of 06:08 on 2026-12-03, no compositor) answers 1 and lays the page out
   in each frame; this branch before the fix (libraries v5, v7, v8) answers 2. Now
   `Host.noteNow` takes the list again at the start of each measure, from the last snapshot at
   the current time, when that snapshot was eligible and no script changed an animation. Test:
   `python3 tools/ios/test_delayed_animation_write.py --lib LIB`. Theorem `Host.noteNow_reads`.

Measurements, Linux (4-vCPU VM, load average 2 to 3; counts are exact, times are not). Library
v7 is A2, v8 is A2 and A3. "Quiet turns" are the presentation turns from 2 s to the first input
(21 s) of page `ident-sound`.

| Measure | v7 (A2) | v8 (A2, A3) |
|---|---|---|
| `quietPresentationLayouts` (559 quiet turns) | 344 | 161 |
| `turnMsMedian` (frame-budget, ms) | 79.9 | 6.6 |
| Sound path, story (2 to 20 s): turns, layouts | 654, 405 | 594, 186 |
| Sound path, after the story (20 to 32 s): turns, layouts | 401, 179 | 354, 3 |
| Sound path, turn CPU median 2 to 32 s (ms) | 81.4 | 6.9 |
| Sound path, story turns without a layout: CPU median (ms) | 5.2 | 4.5 |
| `ident-cut-paper` `instructionsPerPresentationTurn` | 618,212,597 | 15,026,585 |
| Render calls by class, whole sound run: layout, paint, same | 482, 2471, 365 | 480, 2477, 363 |
| Render call CPU median by class (ms): layout, paint, same | 571.7, 30.3, 30.3 | 610.2, 30.9, 29.6 |

The render call classes do not change: A2 and A3 remove turn layouts, not render layouts.
Ticks whose values differ from the last drawn frame (host rule phone): 0 of 3330 on v8.

Commands: `python3 tools/frame-budget.py measure --lib LIB` (page `ident-sound`; the gate
numbers); the sound path is `tools/ios/replay-frame-loop.py --lib LIB --html
tools/ios/pages/foafnaut-ident-sound-noconv.html --points 402x778 --scale 3 --frames 3330
--step 17 --compositor yes --host-rule phone --frame-work --start-extra
'{"instructionsPerMs":7000,"dangerouslyPermitAudio":true}'` with a tap at 32 s and touches at
36 s and 54 s, its turns split by animation time.

What the 186 layouts of the story are (v8). A copy of the page with a `MutationObserver` that
logs each write shows that no task in the story writes the document: of 169 turns with a task
(audio turns), 142 make a layout, and all 142 wrote nothing. The layouts come in groups of
three turns (two with an animation frame, one without) at the end of CSS animations: 62
groups in 2 to 20 s. Read in the code, not yet traced by a probe:
`Player.updateFinished` (Model.lean) adds a `notify` act at the end of an animation; while an
act waits, the page is not eligible (`compositorEligible`, Engine.lean) and asks a frame; op 67
asks one more, because the script side takes the acts only after op 67 answers; and the hold
time that the end sets changes `Compositor.key`, which makes one measure. No script object
holds these animations, and the frame's script part drops their acts today. A4 (below) drops
the acts of CSS animations that no script holds at the catch-up; A5 (below) takes the end hold
out of the key.

A2 and A3 do not reduce the layouts of an input: `layoutsPerInputMax` is 9 on v8 and 8 on v7
(probably the quiet turn before the touch made, on v7, the layout that the first read in
`gaze()` makes on v8; not traced). The input is the work of `wip/opacity-slot` (fix B: a script
write of an inline `transform` or `opacity` is a paint change, and a read after it computes no
layout).

## The reason of each layout

Commit 43f1d9389. Each layout has a reason from a closed list, counted for turns and for render
calls.

- Turn layouts (`Reads.layoutWhy`, counted at each measure that lays out; the reply field
  `layoutWhy` of a script turn, `name:count` pairs, cumulative): `firstFrame`, `documentChanged`
  (a write since the kept layout), `scriptRead` (a script read the layout while the snapshot is
  valid), the reasons that the compositor is off (`compositorWhy`: `notCompositorHost`, `listens`,
  `eventWaiting`, `actWaiting`, `heldAnimation`, the reasons of `animWhy`), and the part of the
  snapshot that is no longer valid (`snapshotWhy`: `scriptAnimationChange`, `keyAnimations`,
  `keyStartTime`, `keyHoldTime`, `keyRate`, `keyRemoved`, `keyReplaced`), `other`.
- Render layouts (request field `"stats":true`; reply fields `frameClass` and `layoutWhy`):
  `firstFrame`, `documentChanged`, `viewport`, `fonts`, `images`, `pointer`, `request:<field>`,
  and for the field `animated`: `valueStart:<property>`, `valueEnd:<property>`,
  `nonSlotValue:<property>` (a composited frame where a value that is not a paint slot changed),
  `value:<property>` (the same, not composited), `valueOrder`; `unpaintableSlot` (a slot's
  element is not painted alone); when the frame is not composited, why not (`Host.frameWhy`,
  `noTimeline`, `noScriptSession`, `notComposited`); `other`.

Gate: `tools/frame-budget.py` counts them in the windows of `layoutWindows` of
`tools/frame-budget/pages.json` (page `ident-sound`: `layoutRenderCallsStart` 0 to 5 s, the
phone's first 5 s; `layoutRenderCallsStory` 2 to 20 s) and prints the reasons of each window
(`layoutReasons`). Both are expected failures of
https://github.com/danbri/factoidal-core/issues/1381 with target 0.

## Animations that a script holds (A4)

Problem: at the end of a CSS animation `Player.updateFinished` queues the finish steps (a
`notify` act). While an act waits, the page is not eligible (`compositorEligible`), it asks a
frame, and op 67 asks one more, because the script side takes the acts only after op 67 answers.
On the ident page each end made turns with a layout ("A turn that changes nothing" above). No
script object stands for these animations: the frame's script part dropped their acts.

Change (Page.lean, commit 4ea3b8399):

1. `Host.settleUnheld`, at the catch-up (`Host.catchUp`), on a page where no script listens for
   an animation or transition event and whose host composites (`compositorBlock` false): each CSS
   animation or transition that no script holds and that has acts or queued finish steps is
   settled. The finish steps run (`Player.finishNotify`), and the acts are dropped. Theorems:
   `settleUnheld_events` (no event changes), `settleUnheld_block` (nothing changes on other pages),
   `settleUnheld_key` (the compositor key does not change), `catchUp_events`.
2. A script holds an animation when op 66 (`getAnimations()`, `document.getAnimations()`) gave it
   to the script: `Host.holdAnims` records its index (`Host.heldAnims`; indices only grow). A held
   animation keeps its acts for the script. A script that gets an animation after it settled gets
   the acts of its state then (`adoptActs`): a `finished` promise that is already resolved.
3. A held animation that still waits for a promise (`Host.heldWaits`: a pending task, or running
   to a finite end) makes the page not eligible: frames run, and the script's promises settle at
   the time of a frame, as before. Theorems `compositorOn_held`, `wantsFrameOf_free`.

The first form of this change dropped the acts of every animation. Then a script that held an
animation from `getAnimations()` saw its `finished` promise resolve at the next task, 714 ms,
not in the frame of the end, 340 ms (library v9). Test:
`python3 tools/ios/test_held_animation.py --lib LIB`, fixture
`tools/ios/fixtures/css-held-animation-finished.html`. Case `held`: a script takes an animation
with `getAnimations()` and waits for `finished`. Case `late`: a script takes an animation after
it ended and waits for `finished`.

| Library | `held` | `late` |
|---|---|---|
| old main (06:08 on 2026-12-03, no compositor) | pass, 340 ms | fail (the promise does not resolve) |
| v9 (87d489d05, all acts dropped) | fail, 714 ms | pass |
| v10b (b911215b5, A4) | pass, 340 ms | pass |

`tools/ios/test_delayed_animation_write.py` on v10b: 2 pass, 0 fail (out of 2).

Layouts by reason, page `ident-sound`, `python3 tools/frame-budget.py measure --lib LIB`
(counts; they do not depend on the load). Library v10a is 5e6c97ceb (before A4, with the layout
reasons; its gate counts equal those of v9); v10b is b911215b5 (A4).

0 to 5 s (`layoutRenderCallsStart`):

| Reason | Turn layouts v10a | Turn layouts v10b | Layout render calls v10a | Layout render calls v10b |
|---|---|---|---|---|
| `actWaiting` | 15 | 0 | 15 | 0 |
| `documentChanged` | 45 | 6 | 1 | 1 |
| `firstFrame` | 1 | 1 | 1 | 1 |
| `keyHoldTime` | 0 | 32 | 0 | 0 |
| `nonSlotValue:opacity` | 0 | 0 | 45 | 60 |
| total | 61 | 39 | 62 | 62 |

2 to 20 s (`layoutRenderCallsStory`):

| Reason | Turn layouts v10a | Turn layouts v10b | Layout render calls v10a | Layout render calls v10b |
|---|---|---|---|---|
| `actWaiting` | 47 | 0 | 18 | 0 |
| `documentChanged` | 111 | 0 | 0 | 0 |
| `keyHoldTime` | 0 | 69 | 0 | 0 |
| `nonSlotValue:opacity` | 0 | 0 | 71 | 85 |
| `valueEnd:transform` | 0 | 0 | 0 | 4 |
| `valueStart:transform` | 0 | 0 | 6 | 6 |
| total | 158 | 69 | 95 | 95 |

Gate numbers, v10a to v10b: `quietPresentationLayouts` 161 to 70; `presentationTurns` 638 and
`layoutsPerInputMax` 9, no change.

What this shows:

- A4 removes turn layouts, not layout render calls. The `documentChanged` turn layouts were the
  version changes of op 67 in the frames that the acts asked for. The `keyHoldTime` turn layouts
  are the end holds that change `Compositor.key`: the job of A5 (next section).
- The render calls that were not composited because an act waited (`actWaiting`) are composited
  now, but an opacity animation runs in the same frames, so they are still layouts, with reason
  `nonSlotValue:opacity`. In 0 to 5 s, 60 of the 62 layout render calls have this reason: that
  is the job of the opacity slot (branch `wip/opacity-slot`). The other 2: the first frame, and
  one `documentChanged` (a script write).
- `valueEnd:transform` (4): the ends of the `fill: none` hops (`hopC`), which were not
  composited before. A5 keeps their layout key.

## Ended animations as segments (A5)

Problem: at the end of a forwards run, `Player.updateFinished` sets a hold time (the end time,
or the last current time when that is later). `Compositor.key` read the hold time, so each end
changed the key: the kept snapshot was no longer valid, the next turn measured again (a turn
layout, reason `keyHoldTime`) and the next render laid out. The values after the end do not
change: with an end delay of 0 or more, the progress at every time at or after the end time is
the progress at the end time (`Timing.progress_after_end`). And each frame computed the progress
of every animation of the snapshot, the ended ones too: `Compositor.valuesAt` was 12.0 M of the
72.7 M instructions of a paint-class render call at 25 s (scale 2; table below), of which
`Timing.progress` 9.0 M.

Change (Engine.lean, Timing.lean, Page.lean, WebDocument.lean; commit ddce8f74b):

1. **The end hold is not in the key.** `Compositor.endHeld`: a hold at or after the effect's end
   time `e`, a start time, rate 1, the timeline, an end delay of 0 or more, no pending task or
   rate. `Compositor.keyPlayer` takes such a hold away, and `key` (by `keyOf`) and `snapshot` read
   that player. This is exact for the values: a `tick` at a time before the end takes the hold
   away again (`updateFinished` with no seek works from the start time), and at or after the end
   the progress is that of the hold (`Timing.progress_after_end`). Theorem `keyOf_congr` (what
   the key reads); Page.lean `settleUnheld_key` with it. Test: `laterSame` from a state before
   the end of a `fill: both` animation over 5 frames across its end (Engine.lean).
2. **A part past its end costs no `Timing.progress`.** `Compositor.Settle`, made once with each
   part (`Part.settle`, with the proof field `settle_eq`): `always p` for a held player or one
   with no timeline, `after t p` for a forwards run at rate 1 with a finite end (`t` = start time
   plus end time, `p` the progress at the end), `never` otherwise. `stackAt` and `motion` read it
   before they compute: `Part.progressAt_settled` (the settled progress is `progressAt`),
   `Part.progressNow_eq`, `Part.moving_eq` (a settled part does not move).
3. **`fill: none` ends keep the layout key.** After its end such an animation gives no value, so
   the property's item left the render's layout key (`valueEnd:transform`: a layout). With
   `Compositor.stackAt … (rests := true)`, a part past its end that gives no value puts the
   underlying value at its place in the order. `WebDocument.compositedFrame` keeps that item
   when the value is a paint slot (a `transform` that `WebPaint.animatedTransformAffine` reads),
   and leaves it out otherwise (then the end is still a layout, `valueEnd:<property>`). The value
   is the underlying value, so the pixels are those with no item. `overridesAt` (the measure, and
   so `getComputedStyle`) takes no rest value.

What a script observes does not change: `getAnimations()` and the players are those of the
state (the snapshot only is changed), `animationend` comes from `tick` as before, and
`getComputedStyle` reads the measure, whose values from a reused snapshot equal those of
`overrides` (`laterSame`).

Why `Fix.mul` and `Fix.roundDiv` leave the small-number path. `Fix` keeps a time or a progress
as an `Int` with a scale of 10^9 for each ms (`Fix.scale`), and `Fix.mul a b = roundDiv (a*b)
scale` with `roundDiv n d = (2*n+d)/(2*d)`. A Lean `Int` is a scalar only inside the range of a
C `int` on a 64-bit target (`LEAN_MAX_SMALL_INT` is `INT_MAX`, lean.h line 1685), that is up to
2,147,483,647, which is 2.147 ms at this scale. Every time after 2.2 ms, every rate (1 is
10^9), and every product of two such numbers is a big number: `lean_int_big_mul`,
`lean_int_big_ediv` and `mpz_to_int` of the runtime's own `lean::mpz` (no GMP), with an object
allocated for each result. A5 removes the calls for the parts past their end; it does not change
the representation. A way out, not done: `Int64` with a scale of 10^6 for each ms (a product of
two values below 3 × 10^9, 50 minutes, fits in 63 bits), item K2 of
https://github.com/danbri/factoidal-core/issues/1389.

Measurements. Library v10b is A4 (b911215b5), v10c is A5 (192305823: ddce8f74b with main).

Instructions for each paint-class render call (callgrind, 8 calls from 24.9 s of page
`ident-sound` at a step of 100 ms, `tools/ios/perf/render-phases.py`; inclusive counts of the
named functions; counts do not depend on the load):

| Function | v10b scale 2 | v10c scale 2 | v10b scale 3 | v10c scale 3 |
|---|---|---|---|---|
| whole render call | 72.7 M | 61.5 M | 100.9 M | 89.7 M |
| `WebDocument.compositedFrame` | 18.19 M | 6.73 M | 18.20 M | 6.73 M |
| `Compositor.valuesAt` (v10b), `Compositor.stackAt` (v10c) | 11.99 M | 2.65 M | 12.00 M | 2.65 M |
| `Compositor.motion` | 2.53 M | 0.26 M | 2.53 M | 0.26 M |
| `Timing.progress` | 9.03 M | 0.15 M | 9.03 M | 0.15 M |
| `Timing.phase` | 8.66 M | 0.06 M | 8.66 M | 0.06 M |
| `Fix.mul` | 7.75 M | 0.49 M | 7.76 M | 0.49 M |
| `Fix.roundDiv` | 6.71 M | 0.75 M | 6.71 M | 0.76 M |
| `Effect.valueOfPks` | 2.13 M | 2.13 M | 2.13 M | 2.13 M |
| big-integer runtime (`lean::mpz`, `lean_int_big_*`, self) | 4.41 M | 0.45 M | | |

`Effect.valueOfPks` does not change: a settled part still computes its value from the settled
progress in each frame. A value table for settled parts is item K2 of
https://github.com/danbri/factoidal-core/issues/1389.

Layouts by reason, page `ident-sound` (`python3 tools/frame-budget.py measure --lib LIB`):

| Window, reason | Turn layouts v10b | Turn layouts v10c | Layout render calls v10b | Layout render calls v10c |
|---|---|---|---|---|
| 0 to 5 s, `keyHoldTime` | 32 | 0 | 0 | 0 |
| 0 to 5 s, `documentChanged` | 6 | 6 | 1 | 1 |
| 0 to 5 s, `firstFrame` | 1 | 1 | 1 | 1 |
| 0 to 5 s, `nonSlotValue:opacity` | 0 | 0 | 60 | 60 |
| 0 to 5 s, total | 39 | 7 | 62 | 62 |
| 2 to 20 s, `keyHoldTime` | 69 | 0 | 0 | 0 |
| 2 to 20 s, `nonSlotValue:opacity` | 0 | 0 | 85 | 85 |
| 2 to 20 s, `valueEnd:transform` | 0 | 0 | 4 | 0 |
| 2 to 20 s, `valueStart:transform` | 0 | 0 | 6 | 6 |
| 2 to 20 s, total | 69 | 0 | 95 | 91 |

Gate numbers, v10b to v10c: `quietPresentationLayouts` 70 to 0 (the target; the expected
failure is removed and `max` is 0); `ident-cut-paper` `instructionsPerRenderCall` 72,496,838
to 67,861,969. `presentationTurns` 638 and `layoutsPerInputMax` 9: no change. The shares
`hotShare.WebPaint_slotKey` (1.14% to 1.23%) and `hotShare.lean_byte_array_push` (2.40% to
2.56%) rose because the total fell; their instructions did not change (0.83 M and 1.74 M), and
their `max` is raised to the new share plus 5%.

The `fill: none` ends: the six hops (`hopA`, `hopB`, four `hopC`) end with a base `transform`
that is a paint slot, so each end keeps its item with the base value (a rest value); in 2 to 20
s no layout has the reason `valueEnd:transform` now. A `fill: none` end of a property that is
not a slot (no case on this page) is still a layout, with reason `valueEnd:<property>`.

Checks on v10c: CPU pixels of 200 frames from 0 to 20 s at a step of 100 ms (the hop ends at
8.7, 15.0 and 19.1 to 19.5 s), v10b against v10c: 0 pixel sections differ
(`tools/ios/replay-frame-loop.py --compare`). `tools/ios/test_held_animation.py` 2 pass and
`tools/ios/test_delayed_animation_write.py` 2 pass (out of 2 each). Values and pixels against
main as on v10b.

What remains in the phone's first 5 s: 62 layout render calls, 60 of them
`nonSlotValue:opacity` (the opacity slot, next), the first frame, and one `documentChanged`
(a script write); turn layouts 7 (6 `documentChanged`, the first frame).

Correction, 2026-12-04: not all of these 60 are for the opacity slot. The slot is for SVG elements
(`WebPaint.fadeTag`). On the sound page the HTML paragraph `p.hint` fades in from 1.2 to 2.0 s
(`hint .8s ease 1.2s both`), in the same 5 s; its layouts have the same reason. See the next
section.

## The opacity slot on the ident pages (measured 2026-12-04)

Method: Linux, library of branch `wip/opacity-slot` d6cbcc8a2 ("os1"), against the build 9 library;
both ident pages at 402 by 778 CSS pixels, scale 3, 2,600 frames at 16 ms (41.6 s);
`tools/ios/replay-frame-loop.py --composite --frame-work --stats`, counted by
`tools/ios/replay-layout-count.py`. The counts do not depend on the load.

| Page | Build 9: layout render calls | os1: layout render calls |
|---|---|---|
| `foafnaut-ident-sound-noconv` | 217 (`nonSlotValue:opacity` 202, `valueStart:transform` 14, `firstFrame` 1) | 67 (`nonSlotValue:opacity` 52, `valueStart:transform` 14, `firstFrame` 1) |
| `foafnaut-ident-cut-paper` | 251 (`nonSlotValue:opacity` 236, `valueStart:transform` 14, `firstFrame` 1) | 77 (`nonSlotValue:opacity` 62, `valueStart:transform` 14, `firstFrame` 1) |

The `nonSlotValue:opacity` layouts of os1, by element: 51 on the sound page are in 1,216 to 2,016
ms and 61 on the cut-paper page are in 22,032 to 23,008 ms, the fades of the HTML paragraph
`p.hint` (cut-paper: `hint 1s ease 22s both`); one on each page is at 16 ms. None is in the
times of the SVG fades (the `.rip` ellipses, `g.f3fade`, `text.sub`, section "Render calls by
class over the whole ident animation").

The layout at 16 ms is a defect of the slot. Frame 0 has no compositor snapshot: its values come
from the request, and the key holds an SVG slot's `opacity` as text. Frame 1 is composited: the key
holds the slot mark (`WebPaint.opacityMark`). The keys differ, so frame 1 lays out. The same occurs
at each change from a frame whose values come from the request to a composited frame: on the phone,
after each presentation turn that changes the page. Found by `tools/ios/test_turn_full.py` (b9: 3
pass, 0 fail; os1: 2 pass, 1 fail, out of 3; layouts at ticks 4 and 8, reason
`nonSlotValue:opacity`) and `tools/ios/test_layer_count.py` (frame 1 of its fixture falls back
with "non-slot value changed"). Fix: a frame whose values come from the request marks the same
slots as `compositedFrame` (next build).

Target error: before this run the coordinator's target was 15 layouts on each page (14
`valueStart:transform` and the first frame). That target took all `nonSlotValue:opacity` layouts
of build 9 as SVG. It left out the HTML `p.hint`, whose value the slot does not take: CSS
`opacity` between 0 and 1 on an HTML element is refused by the cascade
(https://github.com/danbri/factoidal-core/issues/1385, no group compositing for HTML boxes), and
such an element's value stays in the layout key. So 52 and 62 are not a failure of the slot. The
reason text of os1 cannot tell an SVG element from an HTML element; from the next build it names
the kind (`nonSlotValue:<property>:svg` or `:html`), and the acceptance check forbids
`nonSlotValue:opacity:svg`. Commands and the check: the docstring of
`tools/ios/replay-layout-count.py`.

The next two items of os1 went into os2 (f59beb7fc, phone build 11): rest values before the start
(the 14 `valueStart:transform`), and only the value that the layout reads of an HTML element's
`opacity` in the key (the `p.hint` fades). Layout render calls of os2: 3 on each page (table below).
On the phone (build 11 = os2, section 9.22 of `docs/designissues/2026-12-03-bubblepopview-frame-path.md`,
layers at scale 3): no frame above 33.4 ms after the first 2 s (build 10 with os1: 8 frames of 183 to
209 ms); 58.3 frames served for each second from 5 to 20 s, 60.0 after 20 s.

### os2 to os5: the layouts at the start of the animations (2026-12-04)

Libraries: os2 = `wip/opacity-slot` f59beb7fc (phone build 11); os5 = 6b9e20527 (the os4 rules on
the build 12 candidate, `wip/ios-build-12` 675643e26: build 11 with stage B of the layers work).
Method as above; the check is `tools/ios/replay-layout-count.py --max-layouts 3 --forbid
nonSlotValue:opacity:svg --forbid valueStart:transform` (exit 0 on os5 for both pages).

| Page | os2: layout render calls | os5: layout render calls |
|---|---|---|
| `foafnaut-ident-sound-noconv` | 3 (`firstFrame` 1; `valueStart:transform` 1 at 16 ms; `nonSlotValue:opacity:html` 1 at 1,216 ms) | 2 (`firstFrame` 1; `nonSlotValue:opacity:html` 1 at 1,216 ms) |
| `foafnaut-ident-cut-paper` | 3 (`firstFrame` 1; `valueStart:transform` 1 at 16 ms; `nonSlotValue:opacity:html` 1 at 22,016 ms) | 2 (`firstFrame` 1; `nonSlotValue:opacity:html` 1 at 22,016 ms) |

Fallback frames, the same on os2 and os5 (`isolation` only): 36 on the sound page (6,864 ms, `g.wx`;
13,408 to 13,952 ms, `g.f3fade`), 35 on the cut-paper page (6,864; 13,424 to 13,952). The
`nonSlotValue:opacity:html` layout is the start of the `p.hint` fade
(https://github.com/danbri/factoidal-core/issues/1385, no group compositing for HTML boxes).

Two defects of os2, and their rules:

1. `valueStart:transform` at 16 ms. The first presentation turn's style measure starts the page's
   CSS animations. Each waits for its play task: hold time 0, no start time. `Part.beforeStart`
   read the start time only, so a part with a delay and no backwards fill gave no rest value while
   its task waited, and gave one in the next frame: the layout key changed. Rule 1
   (`formal/lean4/L4Factoidal/Rendering/Animation/Engine.lean`): `Part.beforeStart` reads
   `Player.currentTime`, which is the hold time while the task waits.
2. A layout after a turn that changed nothing (`tools/ios/test_turn_full.py`, ticks 4 and 8). After
   a turn whose measure starts CSS animations, `Page.Host.compositorOn` is false (the animations have
   acts and a pending play task), so the frame took its values from the request; the next frame was
   composited, with slot marks and rest items, and its key was different. Rule 2
   (`formal/lean4/L4Factoidal/WasmVM/Hosts/Page.lean`, `Host.rendersComposited`): a frame also
   takes the kept snapshot when each live animation that no script holds is a CSS animation or
   transition (not a script animation) of compositor properties only, and waits only for its acts,
   a pending task or its first event check. `compositorOn` does not change: the host still asks
   for turns, and the turn resolves the tasks. A frame keeps the request path when a script holds
   an animation (`Host.heldAnims`: a script read or changed it in the turn), so that the frame shows
   what the script did.

os3 did not fix these defects, and it is removed. Its diagnosis was wrong: it removed the acts of
the animations that no script holds before the turn (`WebScripts`, `dropUnheld`). The acts and the
pending tasks are made by the style measure inside the same turn, after that step. The reasons that
the frame records gave (`actWaiting`, `pending`) were read after the turn, so they named the state
after the turn's own measure (trap 24 of `skills/rendering-performance/SKILL.md`).

Tests, each fails on os2 and passes on os5:

- Rule 1: guards `snapP` in `Engine.lean` (a snapshot taken while the play task waits gives the
  rest item at 100 and 900 ms). The os2 `Engine.lean` with the same guards (`lake env lean`): 2 guard
  failures.
- Rules 1 and 2, and the held case: `tools/ios/test_compositor_wait.py` with fixture
  `tools/ios/fixtures/css-start-after-load.html` (a timer starts two CSS `transform` animations at
  100 ms, one with a delay of 300 ms; the held variant changes the rate of one in the same task).
  os5: 5 pass, 0 fail; os2: 2 pass, 3 fail (out of 5).
- `tools/ios/test_turn_full.py`: os5 3 pass, 0 fail; os2 2 pass, 1 fail (out of 3). Its expected
  failure of https://github.com/danbri/factoidal-core/issues/1391 is removed.
- `tools/ios/replay-layout-count.py --forbid valueStart:transform` on both ident pages: os5 0; os2 1
  on each page.

`tools/ios/test_layer_count.py`: os5 24 pass, 0 fail (out of 24); os2 24 pass, 0 fail; build 9 16
pass, 8 fail (out of 24). Its check "no new layout after the first frame" failed on every library
after the merge of stage B (2 new layouts): the replay's phone host rule (`--animation-scale 2`)
draws the motion at zoom unit 200 and the rest at 300, and each change of zoom unit lays the page
out. The check now allows a new layout only at a change of zoom unit (the zoom unit of each count
comes from the frame line with the same `frame`); its expected failure of issue 1391 is removed.

Pictures on os5. The layers gate on the page of the app (`layers_run`, `gpu.rs`, page `ident-sound`
of `tools/ios/layers-gate-pages.json`, the rule of each sample): pass at scale 3 (1,259 composite
frames, 22 fallback frames, all `isolation`; largest share of pixels more than 16 levels apart
0.19%, longest row 23 px) and at scale 2 (share 0.27%, row 20 px); the same numbers as os2. The
start-time picture check of os2 (run A: the composed and the plain picture with compositor values
at each start T of the old `valueStart:transform` layouts and at T - 16 ms; run C: the plain picture
of a run with no compositor; sound page, 28 pictures): 13 pass, 15 fail. Before the start, at the
5 starts where no other element moves (14,416; 18,512; 22,016; 23,008; 27,008 ms), the plain
picture with compositor values and the plain picture of run C have 0 pixels more than 16 levels
apart: the rest values give the element's own style before its start. The 15 failures are frames
in motion. There run C does not give a reference: its values are late (the finding below), on os2
as on os5. So that check is not a gate.

Frame budget (`tools/frame-budget.py gate`, merged tree ca029a303, os5 library, load 4.9): 51
PASS, 1 FAIL, 18 XFAIL, 0 STALE, 11 NOT RUN (the two `long-text-scroll-kept` pages: no
`ScrollPlan.olean` in that tree). The FAIL is `ident-cut-paper` `hotShare.WebPaint_slotKey`, 1.4%
of a render call (max 1.3). It comes from os2, not from os4: `frame-budget.py measure
--instructions` on that page alone gives 1.41% (os2), 1.40% (os4), 1.40% (os5); v10c (A5) and os1
gave 1.23%. In instructions: 0.83 M of 67.9 M for each render call (v10c) to 0.97 M of 68.5 M (os2):
the key now holds the opacity slots of the SVG elements. The total is under its max (71.3 M). The
max goes from 1.3 to 1.49 (1.41 plus 5%, the ratchet rule); the target (2%) does not change.

### Finding: the turn values of the path with no compositor are late (2026-12-04)

Method: a probe in the session scratch that makes the calls of `tools/ios/replay-frame-loop.py`
with `--compositor yes` and `no`; sound page, step 16 ms, scale 3. A = op `compositorValues` at
`timelineMs` (the start reply's clock is 25 ms, so tick k is at 16 k + 25 ms); C = the `animated`
list of the presentation turn without the field `compositor`. The animations started at 32 ms in
both runs (op `compositorValues` with `anims: true`).

| Tick (ms) | Element | A (compositor) | C (no compositor) |
|---|---|---|---|
| 506 (8,121) | eye lids, nodes 59 and 65 | `scale(1, 0.715448)` | `scale(1, 0.614373)` |
| 506 (8,121) | eye lids, nodes 79 and 87 | `scale(1, 0.247238)` | `scale(1, 0.07)` |
| 507 (8,137) | node 52 | `translate(0px, -9.100975px) scale(1, 0.919367)` | no value (not started) |
| 507 (8,137) | node 75 (`boil`, steps) | `rotate(-5deg)` | `rotate(7deg)` |
| 900 (14,425) | (all 140 values) | equal | equal |
| 901 (14,441) | node 208 (`hopB`, delay 14.40 s) | `translate(0px, -20.460014px) scale(1, 0.8574)` | `translate(0px, 0px) scale(1, 1)` |

The values of os2 (build 11) are the same at the four ticks. `hopB` starts at 32 + 14,400 = 14,432
ms, so at 14,441 ms it has 9 ms of progress, as A shows. C shows its first keyframe: the value at
14,432 ms. The data agrees with sampling at the animation frame time of the event loop,
`EventLoop.frameSlot` (`formal/lean4/L4Factoidal/EventLoop/Model.lean`): the turn's target clock
rounded down to a multiple of 16 ms (14,441 to 14,432; 8,121 to 8,112; 8,137 to 8,128). The code
path of the turn values was not read to confirm this.

Hosts on that path today: those that do not send `compositor: true`. The Rust desktop host
(`labs/demos/foafnaut/native-desktop/src/main.rs`, action `advance`), the Deno desktop host
(`labs/demos/foafnaut/run_html.ts`, action `advance`), the Hub (`docs/web/hub/foafnaut/`, action
`advance`) and the WPT host. The probe used `presentation` without the field; `advance` was not
probed, but it runs the same `e.advance` (`labs/demos/foafnaut/WebScripts.lean`, actions
`presentation` and `advance`). On the compositor path: the iPhone host (`tools/ios/BubblePopView.m`),
the `layers_run` test of `gpu.rs`, and the Linux replay tools (`tools/ios/replay-frame-loop.py`,
`tools/frame-budget.py`).

Defect statement: on a host that does not send `compositor: true`, the `animated` values of a
script-session turn (`presentation` or `advance`) are the values at the last animation frame time,
the turn's clock rounded down to a multiple of 16 ms (`EventLoop.frameSlot`), not at the clock of the
turn. A frame that the host draws at the turn's clock shows each animation up to 15 ms late (9 ms in
the run above: `hopB` at 14,441 ms is at its first keyframe, where the timing model gives 9 ms of
progress), and an animation whose start falls between the frame time and the clock is not shown yet.
The compositor path evaluates at `timelineMs` and shows the value of the timing model, so the two
paths give different pictures of the same time in motion, and a picture compare between them is not
valid in motion. Seen on the ident sound page on build 11 and on os5. Not fixed:
https://github.com/danbri/factoidal-core/issues/1399 (path with no compositor: the animation values
of a script turn are up to 15 ms late). Expected failure: case "no compositor" of
`tools/ios/test_compositor_wait.py` (`.c` of `css-start-after-load.html`, 200 px in 4 s from 16 ms;
turn at 751 ms, clock mod 16 = 15: turn value 36.0 px, timing model 36.75 px, os5). Its control case
"timing model" passes: the compositor path gives 36.75 px at that time.

### Defect: a style change after load starts no CSS animation on a page with none at load (2026-12-04)

https://github.com/danbri/factoidal-core/issues/1400. Found with the variants of the fixture of
`test_compositor_wait.py`. Fixture `tools/ios/fixtures/css-start-no-load-animation.html`: no CSS
animation at load; at 100 ms a timer starts two CSS animations of `transform` by one of three style
changes (`WRITE`): the class `go` on the SVG (rules `.go .a`, `.go .b`), the class `go` on each rect
(`.a.go`, `.b.go`), or the inline style `animation` on each rect.

Measured on os5 (`tools/ios/test_compositor_wait.py`, the calls of the phone host): in each of the
three cases the timer runs (the page logs `WROTE`), the turn at 100 ms changes the document, op
`compositorValues` with `anims: true` lists 0 animations in each frame after that turn, no value
moves, and `nextWake` gives no further turn. The same class changes on
`tools/ios/fixtures/css-start-after-load.html`, which has one animation at load, start both (1 to 3
animations in the frame of the timer turn). Build 9 gives the same turns for the class change on
the SVG and for the inline style (no turn after the write; build 9 has no `anims` output). Effect: a
page that starts a CSS animation by a class change (a common pattern) shows no animation, on every
host.

Cause. The host makes no style change at the first measure of a page with no animation and no
animation or transition declaration (`Page.Host.measureNow`: `anim.idle` and no candidate of
measure op 28), so `Animation.withSheet` never runs and the animation state has no `@keyframes`
rule. The write's measure is a partial style (turn counters of the fixture: the turn at 100 ms has
`partStyles` 1 and `wholeStyles` 0), so the host calls `Animation.styleChangeOn`, which does not
read the sheets. `updateAnimations` finds no rule for the declared name and starts nothing. A page
with an animation at load reads the rules in its first style change (`styleChange` calls
`withSheet`), so the same write starts both. Check in Lean (a scratch file on the `Engine` module,
`lake env lean`): `styleChangeOn` from the empty state, with an access whose element declares
`slide`, gives 0 animations; after `withSheet`, 1. The second candidate (no wake after a style
change when no animation runs) is not the cause: with the rules read, the turn asks for the next
frame and the host gets turns at 125 and 150 ms.

Fix (02e5db470): `Animation.updateAnimations` reads the sheets (`withSheet`, which parses only when
the text changed) when a declared name is not in the state's rules. The cost is on a miss only: a
page whose rules were read pays a lookup for each declared name. Guards in `Engine.lean`: from the
empty state, `styleChangeOn` of the element that now names the animation starts it, with the
values of the whole style change; a name that no `@keyframes` rule has starts nothing. Tests: the
three cases "start" of `tools/ios/test_compositor_wait.py` are real checks, with a case "no layout"
for each. os6 library (02e5db470): 15 pass, 0 fail, 1 expected failure (out of 16; the expected
failure is issue 1399); os5: 12 pass, 3 fail. On the fixture with os6 the layouts are the first
frame and `documentChanged` at 100 ms, and every frame after 100 ms is composited, as on the page
with an animation at load.

The os5 gates on os6 (checks of 04:58 to 05:20 UTC, load 1.8 to 9.0): ident pages 2 layout render
calls each (sound: `firstFrame`, `nonSlotValue:opacity:html` at 1,216 ms; cut-paper: at 22,016 ms),
fallback frames 36 and 35 (`isolation`), as os5; `lr.sh` on the page of the app pass at scale 3
(1,259 composite frames, 22 fallback, share 0.19%, row 23 px) and at scale 2 (share 0.27%, row 20
px), as os5; `test_turn_full` 3 pass, 0 fail (out of 3); `test_layer_count` 24 pass, 0 fail (out of
24); measure3 values 60 of 60 equal to `main` and 0 pixels differ on the ident page. Frame budget:
51 PASS, 1 FAIL, 18 XFAIL, 0 STALE, 11 NOT RUN; the FAIL is `ident-sound` `inputInstructionsMax`
7,295 (max 7,160). It is not of this change: the same measure of that page alone, one run after the
other, gives 7,175 for os5 and 7,175 for os6, and the gate run of os5 gave 7,055; the value moves
from run to run by more than the margin of its max. `spinal_perf_check` failed once
(`layered.first_ms` 623.2 ms, max 400, load 9.02) and passed in four runs after it at load 3.7 to
4.4 (os5 232.6 and 176.2 ms, os6 195.1 and 190.3 ms).

Next, in this order: group opacity with layers for the `isolation` fallback frames (`g.wx`,
`g.f3fade`) and for the `p.hint` fade (https://github.com/danbri/factoidal-core/issues/1385); the
late values of the path with no compositor (issue 1399).

## Generality: other pages on the same engine

Owner, 2026-12-03, verbatim: "I hope all this work generalises to other web content on same
engine/browser". This section checks the work of this record (A1 to A5: CSS animations as segments
in the render, animated values as paint values) and of branch `wip/opacity-slot` (the opacity slot
and touch fix B, not on `main`). Library: v10c (A5; for these parts, the code of `main` and of phone
build 9). Shortfalls: https://github.com/danbri/factoidal-core/issues/1391 (animations that still lay
out or run a script turn in each frame).

### a. Which animations take the segment path

Two conditions set the work of each frame:

1. The page is eligible (`compositorEligible`) and the host sends `compositor: true`. Then a frame
   runs no script turn: the values come from the snapshot (`Compositor.stackAt`). Otherwise each
   frame runs a presentation turn (82 ms median on the ident page before A1).
2. Each animated value is a paint slot. Then the frame keeps the layout. Otherwise the frame lays the
   page out again when the value changes.

| Item | Work in each frame | Test |
|---|---|---|
| `transform` with 2D functions of `WebPaint.cssTransformFunctions` and units `px`, `deg`, `rad`, `grad`, `turn`, on an SVG `g`, `text`, shape or `image` that `WebPaint.paintable` takes | no turn, no layout (paint slot) | WebPaint.lean `#guard animatedTransformMatrix`, `nearText`; page `many-svg` (below): 0 layouts in 48 frames |
| `transform` with `%`, `em`, `var()` or 3D functions; `transform` of an HTML element; of an SVG element that `paintable` refuses (named by an `href` or `url(#…)`, or below an element other than `svg`, `g`, `a`) | no turn; a layout in each frame (`unpaintableSlot`, `nonSlotValue:transform`) | WebPaint.lean `#guard animatedTransformMatrix "translate(10%, 0px)" == none` and the `em`, `var()` cases; pages `many-html`: 48 layouts in 48 frames, `click-html`: 17 |
| `opacity` | `main`: no turn; a layout in each frame where the value changes (`nonSlotValue:opacity`). Branch `wip/opacity-slot`: no layout for an SVG element of `WebPaint.fadeTag`; a layout for other elements | page `click-svg`: 17 layouts; `ident-sound` budgets `layoutRenderCallsStart`, `layoutRenderCallsStory` |
| Every other property that the engine animates (`animatable`: all but `animation-*`, `transition-*`, `direction`, `unicode-bidi`), for example `color`, `fill`, `width`, `left`, `stroke-dashoffset`, and the CSS Transforms 2 properties `translate`, `rotate`, `scale` | not eligible: a presentation turn and a layout in each frame | Engine.lean `#guard !compositorEligible (taken (tick (styleChange {} acA))) false` (`width`) |
| CSS animations and CSS transitions | eligible | Engine.lean `sameOver` on `acA`, `acT`, `acX` |
| Script animations (`Element.animate`) | not eligible | Engine.lean `#guard !compositorEligible { taken sX with anims := … push {} } false` |
| A script listens for an animation or transition event (`addEventListener`) | not eligible, in all frames | theorem `compositorEligible_listens` |
| A script holds an animation from `getAnimations()` that waits for a promise | not eligible until the promise settles (A4) | `tools/ios/test_held_animation.py` |
| Timing functions `linear`, `ease`, `ease-in`, `ease-out`, `ease-in-out`, `cubic-bezier()`, `steps()` with its four positions, `linear()` | segment path | Engine.lean `acA` (`cubic-bezier`), `acX` (`ease-in-out`, `steps(4, end)`), `acD` (`steps(1, end)`); scratch run: `linear()`, `steps(3, jump-none)` |
| Fill modes `none`, `forwards`, `backwards`, `both` | segment path. A forwards run at rate 1 with a finite end and an end delay of 0 or more settles (A5): no progress is computed after its end | Engine.lean `acF` (`both`), `acA` (`none`), `sF1` and `sF2` (end hold); scratch run: `backwards` |
| End of a `fill: none` animation or of a transition | the rest value is kept when the underlying value is a paint slot (a `transform`); otherwise one layout at the end (`valueEnd:<property>`) | Engine.lean `stackAt … true` guards; page `click-svg`: 1 `valueEnd:opacity` |
| Directions `normal`, `reverse`, `alternate`, `alternate-reverse` | segment path | Engine.lean `acX` (`alternate`); scratch run: `reverse`, `alternate-reverse` |
| Iteration counts: finite, fractional, `infinite` | segment path; an infinite run does not settle | Engine.lean `acX` (`infinite`); scratch run: `1.5` |
| Delays: positive, negative | segment path; before the start the reply gives `compositorNextMs` | Engine.lean `acF` (500 ms), `acA` (−50 s); scratch run: −500 ms with fill `both` |
| `animation-composition`: `replace`, `add`, `accumulate` | segment path | scratch run: `add` and `accumulate` of `transform`, `add` of `opacity` |
| `animation-play-state: paused` | segment path (a held player: `Settle.always`) | scratch run |

Scratch run: a Lean file with the helpers of the Engine.lean tests (`acOf`, `sameOver`), run with
`lean --run` against the `.olean` files of build 9. For each of 10 cases, `Compositor.overridesAt`
of the snapshot equals `overridesWhere` at 15 times from 0 to 7,777 ms, the case gives a value at
777 ms, and the page is eligible: 10 of 10. The cases go into Engine.lean as `#guard` tests with the
next build that changes Engine.lean (the opacity slot build).

No WPT test runs on this path. The WPT runs use the desktop host, which does not send
`compositor: true`, so the css-animations and css-transitions tests run on the turn path only
(item 5 of https://github.com/danbri/factoidal-core/issues/1391). The tests above are our own.

### b. Code fitted to the ident page

Method: the added lines of the compositor commits on `main` (`git log` subjects with compositor,
layout reason, acts or segments; `git show -U0 -- '*.lean'`) and of `wip/opacity-slot`
(`git diff f66c74e7a ebe42a7f2`): numbers of two or more digits outside comments and tests, quoted
names, and a reading of the eligibility, key and slot rules. Result:

- No element id, class name, count of animations or cap taken from the ident page is in the code.
- `compositorProperties` (`transform`, `opacity`; `Rendering/Animation/Engine.lean`, at
  `def compositorProperties`): general. They are the two properties that change no box of the page.
- `paintKeptOps` 17, 18, 21, 38 (fix B, `WasmVM/Hosts/Page.lean` on `wip/opacity-slot`): general.
  They are the layout reads (border and client boxes, SVG bounding box, used content size, scroll
  size) that a write of only `transform` and `opacity` does not change for an element that is
  neither in nor above a written subtree; every other read lays out as before.
- `tools/frame-budget/pages.json`, page `ident-sound`: `layoutWindows` (0 to 5 s, the phone's
  first 5 s; 2 to 20 s, the story) and `quietFrom` 2000, and the `ident-sound` budgets of
  `tools/frame-budget/budgets.json`: fitted on one page by design. Each is in the entry of its page
  and names its finding.
- No defect found.

### c. 1,000 animated elements, and one transition from a click

Four fixtures, now pages of `tools/frame-budget/pages.json` (402x778 points at scale 3, frames of
17 ms; the click is a WebDriver mouse click at 1,000 ms):

- `many-svg`, `tools/ios/fixtures/css-many-svg-animations.html`: 1,000 SVG `rect`, each with an
  infinite `transform` animation (2D `translate`, `ease-in-out`, `alternate`, four phases). No script.
- `many-html`, `css-many-html-animations.html`: the same on 1,000 HTML `div` in a wrapping flex box.
- `click-svg`, `css-click-transition-svg.html`: a click toggles a class on one SVG `circle`;
  `transform` and `opacity` transitions of 300 ms. The script listens for `click` only.
- `click-html`, `css-click-transition-html.html`: the same on one HTML `div`.

Command: `python3 tools/frame-budget.py measure --lib v10c.so --pages PAGES --instructions`. Counts
and instructions do not depend on the load; times were taken at load average 6.5 to 8 (two builds
ran) and are only for comparison in this table. The instructions are 8 render calls of frames 40
to 48 (`many-*`, steady) or 62 to 70 (`click-*`, 54 to 190 ms into the transitions).

| Page | Presentation turns (frames) | Layout render calls | Reasons | Instructions per render call | Render ms, median and p95 of all frames |
|---|---|---|---|---|---|
| `many-svg` | 3 (60) | 0 of 48 (0.2 to 1.02 s) | none | 512.0 M | 143, 248 |
| `many-html` | 3 (60) | 48 of 48 (0.2 to 1.02 s) | `unpaintableSlot` 48 | 3,139.4 M | 488, 725 |
| `click-svg` | 4 (120) | 19 of 24 (1.0 to 1.4 s); 0 before and after | `nonSlotValue:opacity` 17, `documentChanged` 1, `valueEnd:opacity` 1 | 10.3 M | 0.5, 2.0 |
| `click-html` | 4 (120) | 19 of 24 (1.0 to 1.4 s); 0 before and after | `nonSlotValue:transform` 17, `documentChanged` 1, `valueEnd:opacity` 1 | 19.2 M | 0.1, 3.5 |

What this shows:

- 1,000 animations stay on the segment path: 3 presentation turns in 60 frames, no turn for each
  frame. On SVG no frame lays out. But one render call costs 512 M instructions, 5.7 times the ident
  page at scale 3 (89.7 M, A5 table). Where it goes (`tools/ios/perf/render-phases.py`, 8 calls of
  frames 40 to 48 of a `replay-frame-loop.py --record` of the page, 509.2 M for each call):
  - 292.3 M (57%) the animation values (`Compositor.stackAt`), of which 217 M the `cubic-bezier`
    solve of `ease-in-out` (`Easing.solveT`, 1,000 calls of about 217,000 instructions each; the
    record's "What it does not do" gives 242,000 on the ident page). A page with many animations
    pays this in each frame. Item K2 of https://github.com/danbri/factoidal-core/issues/1389.
  - 59.1 M (12%) the JSON parse of the request. The host sends the last turn's `animated` list in
    each render request (host contract, item 2), here 1,000 items, and the render does not read it
    when it holds a snapshot.
  - 38 M (7.5%) `WebPaint.patch`: for each primitive it finds the shape slot by its source path in a
    list (`shapeOf`, `List.find?`): 500,500 path compares for each call, a cost that grows with the
    square of the number of shape slots (140 slots on the ident page: about 10,000). This is a
    defect; the fix (a map by path) goes into the opacity slot build, which changes `patch`.
  - The rest: tile lists 28.0 M, scene 13.6 M, scene write 21.7 M, tile table 6.8 M, the slot
    the rest of `compositedFrame` (slot matrices, layout key) 36.9 M, cull and other 8.2 M, the rest
    of the request and the reply 42.6 M.
- On HTML elements each frame lays out (`unpaintableSlot`): 3,139 M instructions per render call, 6.1
  times the SVG page. Expected failure: `many-html` `layoutsSteady`, target 0, issue 1391.
- A click that starts a transition: the click's input call runs the handler and the turn's style
  change starts the transitions (3 turn layouts, `documentChanged`). Then the page is eligible and
  no frame of the transition runs a turn. But each frame of the transition lays out: `opacity` on
  SVG (the opacity slot is for this case; expected failure `click-svg` `layoutsTransition`, target 1,
  https://github.com/danbri/factoidal-core/issues/1381), `transform` on HTML (expected failure
  `click-html` `layoutsTransition`, target 1, issue 1391). The target 1 is the layout of the click's
  style change. The end of the `opacity` transition is one more layout (`valueEnd:opacity`): a rest
  value is kept for a `transform` slot only.
- `tools/ios/perf/callgrind-loop.py` did not send the input calls of a recording before this check:
  the first measure of the click pages counted 0.6 M instructions per render call, the frames of a
  page that had no click. It now sends them before the turn of their frame, as the measure does.

## Next: evaluation on the GPU

Not implemented. Owner question, 2026-12-03, verbatim: "Re animation is there anything you
can push down to the gpu eg compute shaders? Alif animations are deterministic enough could
you fill a gpu buffer pipeline of precomputed animation values so the on-gpu visuals are
drawn from numbers we may already have computed, stored, stashed on board?"

1. **Per-frame evaluation.** For an eligible snapshot the values are a pure function of the
   timeline time (`Compositor.overridesAt snap t`). The keyframes, the easing parameters and
   the timing go to a storage buffer once per snapshot. Each frame the CPU writes one time
   value; a compute shader writes the transform matrix and the opacity of each slot; the
   vertex and fragment shaders read them by slot index.
2. **A table of sampled values.** 140 slots x 64 bytes x 120 Hz is about 1.1 MB per second
   of loop. A table can not give the exact value at an arbitrary time of the audio clock or
   the script clock, so per-frame evaluation is preferred. A table is acceptable only for an
   easing too costly in a shader.
3. **Condition first: does the render keep its display list?** What the code does today
   (read in `WebDocument.lean` and `WebPaint.lean`):
   - The layout is kept: `transform` values of SVG elements are paint slots, out of the
     layout key (`WebPaint.slotKey`, `animatedSlots`). `opacity` values are not: they are in
     the layout key, so a frame whose opacity values changed is laid out again.
   - The scene is patched per frame (`Engine.paint`, `WebPaint.patch`: a walk of the scene
     tree that sets the matrices), then compiled per frame by the retained compile
     (`pageArtifact`, `WebPaint.retainedAnswer`): every leaf is visited, a leaf whose
     primitive and style are the same objects is reused, a leaf with only a new transform is
     "moved" (its geometry kept), and then the tiles and the storage data are made again.
   - Each frame's answer carries the full storage data section (341,616 bytes on the ident
     page, commit 788a981a) and the tile section, which the wgpu host uploads again.
   So the display list is partly kept (geometry of moved leaves) but not kept on the GPU:
   binning into tiles and packing are CPU work per frame, and they depend on the
   transforms. GPU evaluation of the values alone would remove only `overridesAt` and the
   patch walk; the measured cost of `overridesAt` is in the measurements section. The
   larger part of the render (25 to 33 ms Linux, 60 to 140 ms on the phone) is the leaf
   walk, the binning, the packing and the upload. To gain from GPU evaluation, the slots'
   transforms must stay out of the CPU compile: geometry in slot-local coordinates in a
   buffer kept between frames, a per-slot matrix applied in the shader, and tile binning
   that is conservative for the slot's motion (or done on the GPU). That is a change of the
   renderer's data model, and it comes first.
4. **CSS rules the shader would have to follow.** Transform lists interpolate by function
   when the lists match, otherwise by matrix decomposition with quaternion slerp (CSS
   Transforms 2 §9; `Animation/Matrix.lean`, `decompose3`, `slerp`, `blend3`); easing
   `cubic-bezier`, `steps()`, `linear()` (`Animation/Easing.lean`); composite `replace`,
   `add`, `accumulate`. Hard to put in WGSL in the same way:
   - progress and easing are fixed-point integers with scale 10^9 on Lean `Int` (no
     overflow); WGSL has 32-bit integers and `f32`;
   - `cubic-bezier` is solved by bisection on exact integer polynomials (`solveGo`), with
     only the result rounded; an `f32` solver gives different last digits;
   - the matrices are `Float` (64-bit); WGSL has no `f64`;
   - the value is text: `overrideText` keeps six significant digits of a matrix
     (`toTextPrecise`), and the paint stage parses that text again
     (`animatedTransformMatrix`). The rounding is part of what is drawn today, so a shader
     that skips it does not draw the same pixels;
   - a value whose lists do not match and can not be decomposed falls back to discrete
     interpolation; `add` and `accumulate` work on token lists.
   The decomposition path, the bisection and the text rounding are the hard parts.
5. **Assurance.** A shader is a second implementation of `overridesAt`. Per the rule that
   every part outside Lean has a Lean contract and a test in CI, it needs a differential
   test against Lean `overridesAt` on recorded snapshots (the replay above records
   `compositorValues` per frame), with a stated tolerance, run in CI on a software GPU
   adapter.

## How to measure

```sh
L=labs/demos/foafnaut/.build/web-render/engines/libweb-render.so
python3 tools/ios/replay-frame-loop.py --lib $L --html PAGE --frames 60 --step 50 --compositor yes --record new.json
python3 tools/ios/replay-frame-loop.py --lib MAIN.so --html PAGE --frames 60 --step 50 --compositor no --record main.json
```

The summary line on standard error gives frame, render and presentation medians; each
frame's JSON line gives `presentationMs` (0 when no turn ran), `nextWake`,
`nativeAnimation` and `compositorNextMs`.

```sh
# values at main's frame times: record main's per-frame lag, then replay behind it
python3 tools/ios/replay-frame-loop.py --lib $L --html PAGE --frames 60 --step 50 --behind LAG.json --record new.json
# pixels: add --points 201x437 --scale 1 --pixels DIR to both runs, then
python3 tools/ios/replay-frame-loop.py --compare MAIN_DIR NEW_DIR
# the host's drawing rule; exit 1 when a tick it does not draw would show other values
python3 tools/ios/replay-frame-loop.py --lib $L --html tools/ios/fixtures/css-finite-animation.html --frames 60 --step 50 --host-rule phone
# the class of each render call (layout, paint, same), its CPU time and the properties that changed
python3 tools/ios/replay-frame-loop.py --lib $L --html PAGE --points 402x778 --scale 3 --frames 4118 --step 17 --host-rule phone --frame-work
# the GPU opacity nesting and the shader of each frame
python3 tools/ios/replay-frame-loop.py --lib $L --html PAGE --points 201x437 --scale 1 --frames 240 --step 50 --nesting
# budgets
python3 tools/frame-budget.py gate --lib $L --ir labs/demos/foafnaut/.build/web-render/ir --instructions
```
