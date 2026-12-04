# Paint slots for `transform` and `opacity` of HTML elements (stage 0: measurement and design)

Date: 2026-12-04. Status: measurement done; the design is a proposal. No engine code changed.
Tracking: https://github.com/danbri/factoidal-core/issues/1391 (compositor: animations that still
lay out or run a script turn in each frame), items 1 and 2.

## 1. What the owner asked, and the measured cost

Owner, 2026-12-04, verbatim: "After all, this is just one page; the web contains billions! we need
to step back and look at the general picture." The frame work so far was measured on the ident
page. On other content, the largest cost that the frame budget gate shows is a CSS animation or
transition of `transform` or `opacity` on HTML elements: the engine lays out the page again in each
frame. On the web, this is the usual way to animate.

### 1.1 Engine and machine

- Engine library: the release tree of 0.42.0 (`libweb-render.so`, sha256
  `8388f1f36594e144adfef01ae75c4485075dbda8344e3eb5874485c13fb232e0`), built from the tree of
  commit 624fdac2c. No build was made for this record.
- Linux x86-64 cloud machine, 4 vCPU. `FOAFNAUT_AUDIO_SINK=null`.
- Pages and their settings: `tools/frame-budget/pages.json` (402x778 points, scale 3, 17 ms steps).
  - `many-html`: `tools/ios/fixtures/css-many-html-animations.html`. 1,000 `div` of 10x10 px in a
    wrapping flex box. Each has an infinite CSS animation of `transform` (`translate(0,0)` to
    `translate(0,6px)`, 1 s, `ease-in-out`, `alternate`). No script.
  - `many-svg`: the same animation on 1,000 SVG `rect`. This is the reference for a call with
    1,000 paint slots and no layout.
  - `click-html`: one absolutely positioned `div`. A click at 1,000 ms adds a class. The class
    starts 300 ms transitions of `transform` (to `translate(200px,0)`) and `opacity` (to 0.4).
- Instruction counts do not depend on the load. Times do; each time has its load average.

### 1.2 Layout render calls and their reasons (frame loop, no callgrind)

Command (script in the appendix): `python3 S/slots/runpages.py LIB S/slots/A many-html click-html
many-svg`. Load average at the start: 0.66, 0.23, 0.24.

- `many-html`: 3 script turns. `layoutsSteady` (window 200 to 1,020 ms): 48 layout render calls in
  48 frames. Reason of each: `unpaintableSlot` (48). Render call time: median 439.43 ms, p95
  543.84 ms, maximum 576.98 ms.
- `click-html`: 4 script turns. `layoutsBeforeClick`: 0. `layoutsTransition` (1,000 to 1,400 ms):
  19 layout render calls. Reasons: `unpaintableSlot` 17, `documentChanged` 1 (the class change),
  `valueEnd:opacity` 1. Turn layouts in the transition: 3, reason `documentChanged`.
  `layoutsAfter`: 0. Render call time over all 120 frames: median 0.07 ms, p95 2.23 ms, maximum
  3.13 ms.
- `many-svg`: 0 layout render calls in the steady window. Render call time: median 65.31 ms, p95
  87.61 ms, maximum 98.81 ms.

Correction to the brief and to the issue text: on this library the 17 layouts of the
`click-html` transition have the reason `unpaintableSlot`, not `nonSlotValue:transform`. The
reason changed because `WebPaint.animatedSlots` marks the animated items of HTML elements as slots
too (it does not check the namespace, `labs/demos/foafnaut/WebPaint.lean:598`). So the layout key
does not change. Then the plan has an element that it cannot paint (`Plan.unpaintable` is not
empty), and the render entry lays out again with the full values
(`labs/demos/foafnaut/WebDocument.lean:5721` to `5727`).

### 1.3 Split of one steady render call of `many-html`

Command: `bash tools/ios/perf/callgrind-render.sh LIB S/slots/A/many-html.recording.json 30 41 8
S/slots/B/many-html-steady`. This measures 8 render calls (frames 33 to 40) after 3 calls to warm
up (frames 30 to 32), on all threads. Load average 0.35 at the start and 0.99 at the end (callgrind
counts do not depend on it). The phases are callgrind inclusive costs of the named functions,
divided by 8 (script `phases.py` in the appendix).

Engine instructions for each call: 2,888.2 M (main thread 2,874.5 M, worker tasks 13.7 M).
In the issue text, the library v10c used 3,139 M. Control: one gated layout render call on the
main thread at 510 ms (`python3 S/slots/gated.py LIB S/slots/A/many-html.recording.json 510
S/slots/B/many-html-gated`; reason `unpaintableSlot`; load 1.02 at the end): 2,934.9 M, with the
same split (style cascade 2,305.5 M, box layout 69.3 M, `stackAt` 307.1 M).

| Phase | Functions (inclusive) | M instructions for each call | Share |
|---|---|---:|---:|
| Request JSON parse | `JSON.parseValueR` | 58.9 | 2.0% |
| Animation values | `Compositor.stackAt` (of it, `Easing.solveT` 231.9 M) | 306.8 | 10.6% |
| Rest of the composited frame | `WebDocument.compositedFrame` less `stackAt` | 37.3 | 1.3% |
| Style: cascade of the whole document | `Rendering.Generated.styled` (of it, `CSS.withAnimated` 672.1 M; `CSS.styleOfNode` 2,262.4 M; `computedFrom` 1,587.8 M; `PositionStyle.set` 514.3 M) | 2,307.4 | 79.9% |
| Box layout and display list | `Rendering.Layout.renderStyled` (of it, `flexLayout` 56.8 M; `transformBlockResult` 18.1 M) | 69.2 | 2.4% |
| Rest of the layout entry | `WebDocument.layOutDOMIn` less the two rows above | 13.5 | 0.5% |
| Layout memo and key | `Engine.layOutKept` less `layOutDOMIn` | 0.8 | 0.0% |
| Paint of slot values | `WebPaint.state`, `WebPaint.patch` | 0.0 | 0.0% |
| Scene from the display tree | `WebRenderSVG.toScene` | 21.1 | 0.7% |
| Tile table | `NativeSVG.tilesOf` | 6.7 | 0.2% |
| Scene write | `Scene.artifactWith` less `tilesOf` | 9.9 | 0.3% |
| Rest of `plainArtifact` | cull and other | 16.3 | 0.6% |
| Tile lists | worker tasks (`task_manager::run_task`) | 13.7 | 0.5% |
| Request and reply, other | the rest | 26.5 | 0.9% |

The layout render call is 82.8% style cascade, box layout and layout entry (2,390 M, the inclusive
cost of `Engine.layOutKept`). The style cascade is 79.9%. The box layout is only 2.4%. So the cost
is not the layout of the boxes. It is the cascade of 1,000 elements, each with its animated
values (`CSS.withAnimated`), in each frame.

A frame with no layout removes these 2,390 M (82.8%). About 498 M is left. Of that, 306.8 M is the
animation values (`Compositor.stackAt`, mainly `Easing.solveT`), which is the same on `many-svg`.

### 1.4 The reference: one steady render call of `many-svg`

Same command, recording of `many-svg`, 8 calls. Load average 0.99 at the start, 1.00 at the end.

Engine instructions for each call: 480.9 M (main thread 452.9 M, worker tasks 28.1 M).

| Phase | M instructions for each call | Share |
|---|---:|---:|
| Request JSON parse | 59.1 | 12.3% |
| Animation values (`Compositor.stackAt`) | 306.6 | 63.7% |
| Rest of the composited frame | 37.3 | 7.8% |
| Style, box layout, layout entry | 0.0 | 0.0% |
| Layout memo and key | 0.5 | 0.1% |
| Paint of slot values (`WebPaint.state`, `WebPaint.patch`) | 4.1 | 0.8% |
| Scene from the display tree | 13.7 | 2.8% |
| Tile table | 6.8 | 1.4% |
| Scene write | 21.7 | 4.5% |
| Rest of `plainArtifact` | 8.4 | 1.8% |
| Tile lists (worker tasks) | 28.1 | 5.8% |
| Request and reply, other | -5.4 | -1.1% |

The negative last row: some worker tasks run on the waiting main thread, so the worker row and the
main thread total count them two times (about 1%).

So a `many-html` frame served as paint slots is expected near 481 M plus the cost of the HTML slot
paint. That is 6.0 times fewer instructions than today (2,888 M). The next cost on both pages is
`Compositor.stackAt` (306.8 M, of it `Easing.solveT` 231.9 M for 1,000 easing evaluations). That
cost is outside this record; it is item 3 of section 7.

### 1.5 Split of the layout render call after the click on `click-html`

Command: `bash tools/ios/perf/callgrind-render.sh LIB S/slots/A/click-html.recording.json 62 73 8
S/slots/B/click-html-trans` (8 render calls in the transition, all with layout; load 0.92 at the
end). A control with one gated call on the main thread at 1,020 ms (`python3 S/slots/gated.py LIB
S/slots/A/click-html.recording.json 1020 S/slots/B/click-html-gated`; reason of that call
`unpaintableSlot`; load 0.95): 13.80 M.

Engine instructions for each call: 13.5 M (main thread only).

| Phase | M instructions for each call | Share |
|---|---:|---:|
| Request JSON parse | 0.2 | 1.2% |
| Animation values (`Compositor.stackAt`) | 0.6 | 4.3% |
| Rest of the composited frame | 0.2 | 1.3% |
| Style cascade (`Generated.styled`) | 4.0 | 29.7% |
| Box layout and display list (`Layout.renderStyled`) | 0.4 | 2.9% |
| Rest of the layout entry | 0.3 | 2.4% |
| Scene from the display tree | 0.5 | 3.4% |
| Tile table (`NativeSVG.tilesOf`) | 4.6 | 34.0% |
| Scene write | 1.5 | 11.4% |
| Rest of `plainArtifact` | 0.7 | 5.3% |
| Request and reply, other | 0.5 | 3.7% |

A frame with no layout removes about 35% (4.7 M). The tile table (34%) stays. On this page the
gain is in the layout count (19 to 1), not in the time: the render call is 2.23 ms at p95.

### 1.6 What was not measured

- No phone run. The numbers are Linux x86-64.
- Not a picture check. The record does not show whether the `click-html` end state (opacity 0.4)
  is drawn correctly today. Style refuses an HTML opacity between 0 and 1
  (`formal/lean4/L4Factoidal/Rendering/Style.lean:2278`; issue
  https://github.com/danbri/factoidal-core/issues/1385, CSS opacity between 0 and 1 on an HTML
  element is refused).
- No script reads (`getBoundingClientRect`, `elementFromPoint`) during the animation. The two pages
  have none.
- No WPT run. The brief forbids it.

## 2. Related work

Searches: `gh api -X GET search/issues -f q='repo:danbri/factoidal-core is:issue <word> in:title'`
for `transform`, `opacity`, `stacking`, `paint slot`, `getBoundingClientRect`, `compositor`,
`animation`, `will-change`, `z-index`; `grep -rli 'paint slot\|stacking context' docs/designissues`.
No issue title has `stacking`, `paint slot`, `getBoundingClientRect`, `will-change` or `z-index`.

Issues:

- https://github.com/danbri/factoidal-core/issues/1391 (compositor: animations that still lay out
  or run a script turn in each frame). This record is items 1 and 2.
- https://github.com/danbri/factoidal-core/issues/1385 (CSS opacity between 0 and 1 on an HTML
  element is refused: no group compositing for HTML boxes). Stage 2a below is this issue.
- https://github.com/danbri/factoidal-core/issues/1383 (compositor layers on the GPU: animated
  subtrees as textures, composed with a matrix and opacity for each frame). Stage 3 below.
- https://github.com/danbri/factoidal-core/issues/1389 (steady frame: the engine makes the whole
  scene again when 2 to 5 transforms change). After this record, `many-html` is in the case of
  that issue: the scene is made again from the kept layout in each frame.
- https://github.com/danbri/factoidal-core/issues/1363 (SVG group opacity in the planned WebGPU
  compositor). HTML group opacity on the GPU path depends on it.
- https://github.com/danbri/factoidal-core/issues/1377 (shared Linux gate: replace the stale SVG
  group-opacity refusal with a positive compositing check).
- https://github.com/danbri/factoidal-core/issues/1405 (`test_layers_content_key` fails: its
  fixture changes an animated opacity, which is a slot since e1958773b).
- https://github.com/danbri/factoidal-core/issues/1397 (a style change that moves no box makes no
  layout). Its record is `docs/designissues/2026-12-04-style-change-without-layout.md`. Its stage 1
  (recolour path) is for script writes of colour; this record is for animated `transform` and
  `opacity`. The two use the same rule: a value that moves no box makes no layout.
- https://github.com/danbri/factoidal-core/issues/1399 (path with no compositor: the animation
  values of a script turn are up to 15 ms late).
- https://github.com/danbri/factoidal-core/issues/1400 (a style change after load starts no CSS
  animation on a page with no CSS animation at load). `click-html` has an animation-free start; its
  transition starts from a class change, so it is not this defect.
- https://github.com/danbri/factoidal-core/issues/1407 (desktop host asks for no compositor layers).
- https://github.com/danbri/factoidal-core/issues/1414 (compositor snapshot: a thunk in a value
  shared with tasks; `lean_mark_mt` calls above three budgets).

Records:

- `docs/designissues/2026-12-03-css-compositor.md`: the compositor (`Compositor.stackAt`,
  `compositedFrame`), the slot marks, "The opacity slot on the ident pages", and "Generality",
  table c (the first measurement of `many-html` and `click-html`).
- `docs/designissues/2026-12-03-gpu-compositor-layers.md`, section 11.4: the five interface needs of
  an HTML slot for layers (a plan target with `group := some (reservedId node)`; one
  `.group (some id) base children` node; the full affine with `transform-origin`; values as
  `TreeMap Nat (Transform × Option Float)`; ancestor clips outside the group). Section 11.5: scroll,
  fixed and sticky boxes. Section 11.8: raster origins on whole pixels.
- `docs/designissues/2026-12-04-ident-demo-release-and-general-picture.md`, section 5.6: the cost on
  the gate documents, and the order of work, of which this is item 1.
- `docs/designissues/2026-12-03-bubblepopview-frame-path.md`: the frame path on the phone.
- `docs/designissues/2026-11-14-layout-flex.md`: names stacking contexts in the flex layout.

## 3. How the engine handles `transform` and `opacity` of an HTML box today

Read on the tree of 624fdac2c.

### 3.1 `transform`

- Value. The cascade puts `transform` and `transform-origin` in `PositionStyle`
  (`formal/lean4/L4Factoidal/Rendering/BoxPosition.lean:238`; `transform` is a step list,
  `CSS.BoxTransform.TransformStep`). A percentage in `translate` stays a percentage;
  `CSS.BoxTransform.matrixOf steps w h` resolves it against the border box size. 3D functions are
  read as their 2D projection.
- Containing block. `PositionStyle.containsAbsolutes` (`BoxPosition.lean:321`) is true for a
  positioned box or a non-empty step list. The layout then places the pending absolutely positioned
  descendants inside that box (`Layout.lean:3838`), so they are in its fragment and move with it.
  A fixed-position descendant stays pending up to the root. So the engine does not make a
  transformed element the containing block of fixed-position descendants. This is a deviation from
  CSS Transforms 1 (section 4 below).
- Layout. After the box geometry is known, `transformBlockResult`
  (`formal/lean4/L4Factoidal/Rendering/Layout.lean:3120`; used at `:3708` for a replaced element and
  `:3854` for a block box, before the relative shift) and `transformInlineBorderBox` (`:2325`, an
  atomic inline) compute `about (matrixOf steps w h) (x+ox, y+oy)` and call `Result.transformed`
  (`formal/lean4/L4Factoidal/Rendering/Fragment.lean:149`).
- Display list. `Result.transformed` wraps the fragment's nodes in one `.group none t nodes`
  (`Scene.Node.group`, `formal/lean4/L4Factoidal/Rendering/Scene.lean:349`). It replaces each box by
  the bounding box of its transformed border box (`BoxTransform.bounds`), moves the glyph positions
  and the pending boxes' origins, and keeps the height and the floats (theorem
  `Result.transformed_flow`). The group has no id, so `WebPaint.patch` cannot find it.
- Paint. The scene compile draws the group's children under its matrix. Hit testing
  (`labs/demos/foafnaut/WebHit.lean:97`) uses the boxes, which are axis-aligned bounds.
- Stacking. The pending-box sort by `z-index` (`Layout.lean:3590`) is a part of CSS 2 Appendix E.
  There is no separate reordering for a stacking context made by a transform.

### 3.2 `opacity`

- Style keeps only `opacityZero` (`Style.lean:331`). A value between 0 and 1 throws "partial CSS
  opacity needs group compositing" (`Style.lean:2278`; issue 1385). So HTML group opacity is not
  drawn today. A value of 0 makes the box not painted (`transparent`, `Style.lean:3267`).
- The scene has group opacity for SVG only: `OpacityScope {path, opacity, instances}`
  (`Scene.lean:324`) on each primitive under the group, keyed by the SVG element path
  (`Primitive.element`, empty for HTML paint).

### 3.3 Slots, `paintable`, `fadeTag`, and the two layout reasons

- `WebPaint.animatedSlots` (`labs/demos/foafnaut/WebPaint.lean:598`) marks each animated
  `transform` item (`slotMark`, `:477`) and each opacity item (`opacityMark`, `:478`). It does not
  check the namespace, so HTML items are marked too. The layout key holds the mark, not the value,
  so the key does not change from frame to frame.
- `WebPaint.prepare` (`:207`) makes a `Plan` (`:82`) of `Target`s (`:49`). An element is a target
  only if `paintable` (`:137`) is true: an SVG `g`, `text`, shape or `image` whose ancestors are
  `svg`, `g` or `a`, and that no `use` references. An opacity target needs `fadeTag` (`:679`),
  which is also SVG only. Every other slot element goes to `Plan.unpaintable`.
- `WebPaint.state` (`:318`) and `WebPaint.patch` (`:462`) set the matrix of the group whose id is
  `reservedId node` (`:164`) and the opacity scopes (`placeScope`, `:363`). `plainTransform`
  (`:555`) refuses `%`, `em`, `var()` and 3D functions.
- `htmlOpacityKeyText` (`labs/demos/foafnaut/WebDocument.lean:4029`) puts "0" or "1" in the key
  for an HTML opacity, so the key changes only when the box becomes painted or not painted.
- `unpaintableSlot` (`WebDocument.lean:5726`): if `Plan.unpaintable` is not empty and there are
  slot values, the render entry lays out again with the full values. This is the reason of all 48
  layouts of `many-html` and of 17 of `click-html`.
- `nonSlotValue:<property>:<kind>` (`renderWhy`, `WebDocument.lean:3043`): on a composited frame,
  an animated value that is not marked as a slot changed. With the namespace-free marks of today it
  does not occur on the two pages.

## 4. What the specifications require

For each requirement: the source, then what a frame with no layout must still get right.

1. The transform does not change the layout of the box in the flow. CSS Transforms 1, section 3
   (the transform rendering model): the transform is applied after layout; it does not change the
   layout of the element or of its siblings. Frame with no layout: the kept layout is correct for
   all boxes; only the paint of the element and its descendants changes. `Result.transformed_flow`
   states this for the engine's layout.
2. A transform other than `none` makes a stacking context. CSS Transforms 1, section 3; CSS 2
   Appendix E and CSS Positioned Layout 3 (painting order and stacking contexts). Frame with no
   layout: the paint order must be that of a layout with a value other than `none`.
3. A transform other than `none` makes the element the containing block for its absolutely
   positioned and fixed-position descendants (CSS Transforms 1, section 3; its padding box is
   used). Frame with no layout: the descendants must be placed as for a value other than `none`,
   and they must move with the element.
4. While an animation of `transform` is current, the element acts as if it had
   `will-change: transform`: Web Animations 1, "Side effects of animation"; CSS Will Change 1,
   section 2: a value of `will-change` that names a property makes the same stacking context and
   containing block as a value other than the initial one. So during the animation, the element is
   a stacking context and a containing block for every animation value, `none` included. Frame
   with no layout: one layout made with any value other than `none` is correct for the whole
   animation.
5. The transform changes the scrollable overflow area of its scroll container. CSS Overflow 3,
   section 2.2 (scrollable overflow): the border boxes of descendants, as transformed, are in it;
   CSS Transforms 1 refers to it. Frame with no layout: the scroll extent of the scroll container
   (for the viewport, `Laid.scrollRows`) must be computed from the transformed boxes of the frame.
   The area extends only in the directions of positive scroll.
6. `getBoundingClientRect()` and `getClientRects()` give the transformed border boxes; hit testing
   (`elementFromPoint`, pointer events) uses the transformed area. `offsetWidth`, `offsetHeight`,
   `clientWidth` and `clientHeight` ignore the transform. CSSOM View 1, "Extensions to the Element
   Interface" and "Extensions to the HTMLElement Interface". Frame with no layout: the boxes for
   reads and hits are the kept boxes mapped by the matrices of the frame; the sizes stay the kept
   ones.
7. `opacity` below 1 makes a stacking context and applies to the element with its descendants as
   one group, composited at the end (CSS Color 4, "Transparency: the opacity property"; Compositing
   and Blending 1, section 3.2). Frame with no layout: the group must exist in the kept display list
   for every value below 1, and a value of 1 must draw the same as no group.
8. `opacity: 0` keeps the element in hit testing (it is not `visibility: hidden`). Frame with no
   layout: hit testing does not change with the opacity value. (The engine's `transparent` flag is
   for paint only; this must be checked in stage 2.)

## 5. Design

### 5.1 What an HTML paint slot is

An HTML paint slot is an HTML element with an animated `transform` or `opacity` whose value the
frame applies to the kept layout, with no new layout. It is the same kind of record as the SVG
slot: a `WebPaint.Target` in the `Plan`, and a scene node with a reserved id that `WebPaint.patch`
changes.

- Layout of a slot element. The cascade gives each slot element the step list
  `[.matrix 1 0 0 1 0 0]` (identity, but not empty). So `containsAbsolutes` is true, the element is
  a containing block and a stacking context, as requirement 4 says, and the layout is the same for
  every value of the animation.
- Display list. For a slot element, `transformBlockResult` and `transformInlineBorderBox` make
  `.group (some (slotGroupId node)) identity nodes`, not `.group none t nodes`. The id is the
  string of `WebPaint.reservedId`, moved to `Rendering` so that the layout can make it.
- Slot frame. The layout records, for each slot element, a `SlotFrame`: the node, the border box
  `(x, y, w, h)` and the origin `(ox, oy)` in the coordinates of the parent group. This is all that
  is needed to compute `about (matrixOf steps w h) (x+ox, y+oy)` for a new value with no layout.
- Descendants follow because they are children of the group. Absolutely positioned descendants
  are in the group, because the slot element contains them.
- Frame. `WebPaint.state` computes the matrix of each HTML target from its slot frame and the
  value of the frame, then `patch` sets it in the group. `%` in `translate` resolves against `w`
  and `h` of the slot frame, so it is accepted.
- Group opacity (stage 2). An HTML element with an opacity slot, or with a static opacity in
  (0, 1), gives an `OpacityScope` on each primitive under it. The scope path is the DOM path of the
  element from the root element of the document; HTML paint sets `Primitive.element` to the path of
  its element. The SVG scopes of an inline `svg` under that element then have longer paths, and
  `placeScope` keeps the order outermost first. On the plain path the scope is drawn as the SVG
  scopes are drawn today. With layers, a layer for a group with opacity composes the raster with
  the opacity of the frame; an opacity in (0, 1) that cannot be a layer takes the `isolation`
  fallback (`labs/demos/foafnaut/WebLayers.lean:442`).

### 5.2 Eligibility and refusal reasons

An HTML element with an animated `transform` is a slot unless one of these holds. Each refusal is
named; the render reason becomes `unpaintableSlot:<reason>`, and the frame lays out as today.
No rule names a page, an element or an id.

- `notTransformable`: the element is not a transformable element (CSS Transforms 1, terminology:
  a non-atomic inline box, `display: contents`, a table column). The value has no effect, so this
  is not a refusal: the slot is accepted with no paint (no layout, no patch). Stage 1 checks that
  the layout path ignores the value for these elements too.
- `tableInternal`: `display` is a table-internal value. The engine's table layout does not apply
  `transform` to these boxes; refuse until it does.
- `fixedDescendant`: the element has a fixed-position descendant. The layout path places it
  outside the group (section 3.1), so it would not follow the slot matrix. Refuse until the layout
  path makes the element its containing block (question 1 of section 7).
- `stickyDescendant`: a `position: sticky` descendant. Its offset depends on the scroll position
  and the containing block; refuse in stage 1.
- `scrollContainerAncestor`: an ancestor other than the viewport is a scroll container (`overflow`
  other than `visible` and `clip`). The rule of section 5.3 is for the viewport only in stage 1.
- `transform3d`: a 3D function in any value of the animation. The engine reads 3D as 2D on the
  layout path; the slot path could do the same, but the result is not CSS Transforms 2. Refuse
  until 3D has a design.
- `unresolvedLength`: a value has `var()`, `env()`, or a length that the slot frame cannot resolve.
  `%` is resolved (box size). `em` and `rem` are resolved from the kept computed `font-size` when
  `font-size` is not animated on the element or on an ancestor; otherwise refuse. `calc()` is
  accepted when the animation engine gives its parts as numbers, `%` and lengths of these kinds.
- `importantOverride`: an `!important` declaration of the property wins over the animation
  (`importantOverAnimation`, `WebDocument.lean:3510`). The value then does not change; not a slot.
- `noBox`: the element has no box (`display: none`, or not rendered). No paint and no layout.

For `opacity` (stage 2): the same list, without `transform3d` and `unresolvedLength`, plus
`groupOpacityUnsupported` while issue 1385 is open.

### 5.3 Rule for the scrollable overflow area

Stage 1 (viewport only, because of `scrollContainerAncestor`): in a slot frame, the scroll extent
is `max(keptExtentWithoutSlots, max over slot elements of the bottom of the mapped bounds of the
boxes in the slot subtree)`. `keptExtentWithoutSlots` is computed once with the layout, from the
boxes that are not in a slot subtree. The mapped bounds use the matrix chain of the frame
(`BoxTransform.bounds` of each box under the product of the matrices of its slot ancestors). Only
the positive direction counts (CSS Overflow 3, section 2.2). The cost is linear in the number of
boxes in slot subtrees; on `many-html` that is 1,000 boxes. A host that shows a scrollbar reads
the new extent from the reply, as it reads `scrollRows` today.

### 5.4 Rule for layout reads during the animation

Today `paintKeptOps` (`formal/lean4/L4Factoidal/WasmVM/Hosts/Page.lean:1873`: ops 17, 18, 21, 38)
lets a script read the kept layout after its own paint-only write. During a CSS animation there is
no script write; the reads must give the values at the animation time of the script turn:

- Op 17 (border and client boxes, `getBoundingClientRect`) of a node in a slot subtree: the kept
  box (made with identity) mapped by the matrix chain of the turn's values. Of a node outside: the
  kept box.
- Op 21 (used content size; `offsetWidth`, `clientWidth`): the kept answer. It is exact
  (requirement 6).
- Op 18 (an SVG element's bounding box in its user space): the kept answer. A transform of an HTML
  ancestor does not change it.
- Op 38 (scroll size) of the viewport: the rule of section 5.3. Of another node: not reached in
  stage 1 (`scrollContainerAncestor`).
- Op 35 (hit test, `elementFromPoint`): the point mapped by the inverse of each slot matrix on the
  way down, as `WebHit.target` would do with mapped boxes. A matrix with no inverse (scale 0) has no
  hit inside it.

The mapping is computed on demand, by the read or the hit test, not in each frame.

## 6. Stages

Each stage is one commit, on `main` after its checks. Before and after numbers come from
`python3 tools/frame-budget.py measure --lib LIB --instructions --out M.json` (Linux, with the
load average) and the gate `python3 tools/frame-budget.py gate --measured M.json` with
`tools/frame-budget/budgets.json`.

The Web Platform Tests directories that must not lose a subtest in stages 1 to 3:
`css/css-transforms/`, `css/css-animations/`, `css/css-transitions/`, `css/cssom-view/` (and
`css/css-color/` for stage 2). Command, from `skills/wpt-runs/SKILL.md` section 8 (not run for this
record):

```
gh workflow run branch-wpt.yml --repo danbri/factoidal-builds -f core_ref=<branch> -f names=/css/css-transforms/,/css/css-animations/,/css/css-transitions/,/css/cssom-view/,sample:40
```

The WPT desktop host does not send `compositor: true`, but its turn `animated` items go through
`animatedSlots`, so the slot path is used in WPT runs too. The comparison is subtest by subtest
against the run of the parent commit.

### Stage 1a: name the refusal

- Change: `Plan.unpaintable` (`WebPaint.lean:82`) becomes `List (Nat × String)`; `prepare`
  (`:207`) gives the reason (`svgNotPaintable`, `htmlElement`, `referencedByUse`, ...). The render
  entry (`WebDocument.lean:5726`) writes `unpaintableSlot:<reason of the first>`.
- Sketch: `structure Plan where ... unpaintable : List (Nat × String) := []`.
- Tests: `#guard` on `prepare` for an HTML `div` (reason `htmlElement`) and an SVG `rect` under
  `use` (`referencedByUse`). Frame budget: reasons of `many-html` read `unpaintableSlot:htmlElement`.
  No number changes.
- Done (commit after 20e70dce1). The reasons as built: from `prepare` (`WebPaint.paintRefusal`)
  `htmlElement`, `svgNotPaintable`, `referencedByUse`, and `noSourcePath`, `duplicateId`,
  `noRootElement`; from `WebDocument.layOutDOMIn` `scriptAndCssSlot` (an element with a script slot
  and a CSS slot), `importantOverride` (`importantOverAnimation`), `noHtmlCascade` (an opacity slot
  of a page with no HTML cascade). `WebPaint.unpaintableWhy` makes the render reason. The reader
  that compares a whole cause, `tools/ios/replay-layout-count.py --forbid`, matches each
  `unpaintableSlot:<reason>` for `--forbid unpaintableSlot` (test in
  `tools/ios/test_replay_layout_count.py`). No other reader in the tree reads the text (search of
  `*.lean`, `*.py`, `*.ts`, `*.rs`, `*.sh`, `*.json`).

### Stage 1b: `transform` slot for an HTML box

Files and definitions:

- `formal/lean4/L4Factoidal/Rendering/Fragment.lean:149`: `Result.transformed` gets
  `(id : Option String := none)`; `Result` gets `slotFrames : Array SlotFrame := #[]`.
- `formal/lean4/L4Factoidal/Rendering/BoxPosition.lean:238`: `PositionStyle` gets
  `slotGroup : Bool := false` (not in `sameSteps`, so it does not change the layout key).
- `formal/lean4/L4Factoidal/Rendering/Layout.lean:3120` and `:2325`: the two transform functions
  take the node and, for `s.pos.slotGroup`, give the group its id and record the slot frame.
- `labs/demos/foafnaut/WebDocument.lean:3472` (beside `svgOpacitySlots`): new
  `htmlTransformSlots`; `layOutDOMIn` (`:3547`, after `Generated.styled`) applies it to the
  eligible nodes. `Laid` (`:3083`) gets `slotFrames` and `extentWithoutSlots`.
- `labs/demos/foafnaut/WebPaint.lean:137`: new `htmlPaintable` (section 5.2); `prepare` (`:207`)
  makes HTML targets; `state` (`:318`) computes the HTML matrix from the slot frame; `plainTransform`
  (`:555`) accepts `%` (and resolved `em`, `rem`) for HTML targets.
- `labs/demos/foafnaut/WebHit.lean:97`: `target` takes the boxes mapped by the frame's matrices
  when the laid page has slot frames.

Sketch:

```lean
structure SlotFrame where
  node : Nat
  x : Float
  y : Float
  w : Float
  h : Float
  ox : Float   -- transform-origin, resolved, from the border box's left
  oy : Float

def slotGroupId (node : Nat) : String := "\x01paint" ++ toString node

def Result.transformed (t : Transform) (r : Result) (id : Option String := none) : Result := ...
  -- nodes := #[.group id t r.nodes.toList]; boxes, runs, pending as today

private def htmlTransformSlots (eligible : List Nat) (styles : Array Computed) : Array Computed :=
  eligible.foldl (init := styles) fun acc n =>
    acc.modify n fun s => {s with pos := {s.pos with
      transform := [.matrix 1 0 0 1 0 0], slotGroup := true}}

def slotMatrix (f : SlotFrame) (steps : List TransformStep) : Transform :=
  CSS.BoxTransform.about .float (CSS.BoxTransform.matrixOf steps f.w f.h) (f.x + f.ox) (f.y + f.oy)
```

Tests:

- `#guard`: for a `div` with `transform: translate(10%, 2px)` the slot matrix of a 50x20 box is
  the matrix of `transformBlockResult` for the same box. A `div` with a fixed-position child gives
  `fixedDescendant`; with `overflow: auto` on its parent, `scrollContainerAncestor`; with
  `translate3d`, `transform3d`; with `var(--x)`, `unresolvedLength`.
- Picture compare: the slot path against the layout path (the render entry with slots turned off)
  on `many-html` at frames 30 and 40, and on `click-html` at frame 66. Rule: the rule of the layers
  picture gate (share of pixels that differ by more than 16 levels under 0.5%, longest row 32 px or
  less) as the floor; the expected result is 0 differing pixels, because both paths draw the same
  group matrix; any difference is reported with its cause. Also on a set of pages with refusals
  (fixed child, scroll container, 3D, `var()`): each refused page draws as today and has the named
  reason.
- Frame budget: `many-html` `layoutsSteady` 48 to 0 (`max` 51 to 0, `xfail` removed, target 0
  met); instructions for each steady render call 2,888.2 M to at most 600 M (1.25 times the
  480.9 M of `many-svg`; fitted on `many-svg`). `click-html` `layoutsTransition` stays near 19,
  because the opacity item is still not a slot; its reasons change to
  `unpaintableSlot:groupOpacityUnsupported`.
- WPT: the four directories, no subtest lost.

Stage 1b as built (branch `wip/1391-html-paint-slots`, 2026-12-04). Differences from the text above,
each with its reason:

- The slot frame is not recorded by the layout (`Result.slotFrames` is not added). `WebPaint.htmlFrames`
  reads it after the layout from the scene and the boxes: the transform above the group with the
  reserved id (`slotGroupsIn`, a work-list loop) and the first laid box of the node (the border box).
  Reason: no change to the result of every layout function and to their theorems. Cost: a group under a
  transform other than a positive scale and a translation cannot be read back from the boxes, which are
  bounds; it is refused (`transformedAncestor`).
- Formal changes: `Layout.slotGroupId` (in `Fragment.lean`); `Result.transformed` takes
  `(id : Option String := none)` (theorems `transformed_flow` and `transformed_sources` take the id; new
  theorem `transformed_id`: the boxes, runs, pending boxes, height and floats do not depend on the id);
  `PositionStyle.slotGroup`; `Layout.transformGroupId`; `transformInlineBorderBox` and
  `transformBlockResult` take the node. An empty fragment with an id still gets its group (the frame
  needs it).
- `htmlTransformSlots` and `htmlPaintable` are `WebDocument.htmlSlotStyles` and
  `WebPaint.htmlSlotRefusal`. `prepare` does not make HTML targets; `htmlFrames` does. Refusals added to
  section 5.2: `noSlotGroup` (a box but no group), `transformedAncestor` (above), `noSlotBox` (a group but
  no box), `unsupportedValue` (another token in the value), and from stage 1a the others.
- Values: the compositor gives `px`, number and angle values as matrices (as for SVG), and a value with
  `%` as steps (`Slots.steps`, `WebDocument.htmlTransformSteps`), resolved against the box of the frame.
  `em`, `vw` and `var()` in keyframes reach the frame as `px` (the animation engine computes them), so
  they are slots (fixture `html-slot-em.html`). `calc()` is refused (`unresolvedLength`, fixture
  `html-slot-refuse-calc.html`). `%` is a slot only on composited frames (the request with
  `timelineMs`); a frame whose values come from the request keeps the matrix rule of SVG.
- Question 2 of section 7 is in: on the layout path an HTML element with a current `transform`
  animation and the value `none` gets the identity step list.
- Mapped boxes are computed in each slot frame (`WebPaint.mapBoxes`, in the render entry), not on
  demand: the scroll extent needs them in each frame. The hit test (`WebHit`) is not changed; it gets the
  mapped boxes. `keptExtentWithoutSlots` is not kept: the extent is a `Thunk` over all mapped boxes.
  Cost on `many-html`: 23.3 M instructions for each call (`htmlBoxMatrices` 15.6 M, `mapBoxes` 7.7 M).
- Layers (stage 3 not started): `WebLayerCount.index` does not make layers for HTML targets, and a frame
  with layers and an HTML slot target adds the fallback reason `html-slot` (`WebLayers.frameOf`). A page
  whose only targets are HTML slots keeps the outcome `no-layers`.
- The request field `"htmlPaintSlots":false` (in `layoutFields`) gives the layout path. Default: on.

Checks (Linux, library sha256 `5d37b0d8…4e7d`; load 2.2 to 4.0):

- Picture compare, `python3 tools/ios/test_html_paint_slots.py --lib LIB`: `many-html` frames 30 and 40
  and the slot fixtures: 0 pixels differ. `click-html` frame 66: 7 pixels differ, largest 18 levels, all on
  the edge of the moving circle (share over 16 levels 0.000%, longest row 1 px; the gate rule passes).
  Likely cause, not proved: the layout path reads the transition value as text, rounded to six
  significant digits (`Value.toTextPrecise`), the slot path uses the numbers; a shift of less than
  0.001 px moves a coverage sample at an edge. Each refusal fixture: 0 pixels differ, reason named.
- Frame budget: `many-html` `layoutsSteady` 48 to 0; one steady render call 2,888.2 M to 505.8 M (main
  thread 492.1 M, worker tasks 13.7 M): JSON parse 58.9 M, `stackAt` 306.6 M, rest of the composited
  frame 38.0 M, style, box layout and layout entry 0, slot paint (`state`, `patch`) 14.0 M, scene 21.3 M,
  tile table 6.7 M, scene write 10.2 M, rest of `plainArtifact` 16.2 M, rest of the call 19.9 M (of it the
  mapped boxes, 23.3 M with their matrices, partly counted under other rows). `click-html`
  `layoutsTransition` 19 to 2 (`documentChanged` 1, `valueEnd:opacity` 1): the 17 layouts of the
  transition were for the `transform` value; the `opacity` item gave no layout (its key text does not
  change in the transition), so the expectation above (about 19) was wrong. One transition render call
  13.5 M to 8.6 M (tile table 4.6 M).
- Frame budget gate (`measure --instructions`, engine checks measured with `--ir`): 105 checks, 87 pass,
  0 fail, 18 expected failures, 0 not run (before: 104 checks, 85 pass, 0 fail, 19 expected failures).
- Layers picture gate on the page set: scale 3 and scale 2 each 6 pass, 0 fail, 8 pages make no layer,
  with the same fallback reasons and counts on every page as the run before stage 1b.
- Not tested: the hit test of a click on a moving HTML slot (the render entry gives `WebHit` the mapped
  boxes and the scene with the identity matrices); the scroll extent of a slot that moves below the
  page; Web Platform Tests (not run).

### Stage 1c: layout reads and hits during an HTML slot animation

- Files: `formal/lean4/L4Factoidal/WasmVM/Hosts/Page.lean:1873` (`paintKeptOps`), `:1944`
  (`Host.paintKept`): the answer of op 17 and op 35 for a node in a slot subtree, with the slot
  frames and the turn's values (section 5.4). The kept answers of ops 18 and 21 stay.
- Sketch: `def Host.slotRect (h : Host) (node : Nat) (values : Std.TreeMap Nat Transform) : Option Rect`.
- Tests: a fixture whose script reads `getBoundingClientRect()` and `offsetWidth` of an animated
  `div` in `requestAnimationFrame`: the slot answer equals the layout answer at the same time
  (`#guard` on the pure function; a page run that compares both paths). Theorem `paintKept_op`
  is restated with the new ops.
- WPT: `css/cssom-view/`, no subtest lost.

### Stage 2a: HTML group opacity in the layout path (issue 1385)

- Files: `formal/lean4/L4Factoidal/Rendering/Style.lean:331` (`opacity : Float := 1` beside
  `opacityZero`), `:2278` (accept the value); `Layout.lean` (a box with opacity below 1 gives an
  `OpacityScope` to the primitives of its fragment, path = DOM path); `Scene.lean:324` (no change in
  shape); HTML paint sets `Primitive.element`.
- Tests: `#guard` on the scope of a `div` with `opacity: 0.5` and a child; a picture compare with
  Chrome on `css/css-color/` opacity reftests; `click-html` end state drawn at 0.4.
- Number: no layout count changes; issue 1385 closes when its expected failures pass.

### Stage 2b: `opacity` slot for an HTML element

- Files: `WebPaint.lean:679` (`fadeTag` takes an HTML element with a box), `:363` (`placeScope` as
  today); `WebDocument.lean:4029` (`htmlOpacityKeyText` stays for 0 against not 0 until requirement
  8 is checked); the slot layout gives the element an opacity scope at 0.5 so that the group exists
  for every value below 1.
- `valueStart` and `valueEnd`: when the end value of a transition gives the same stacking context
  and containing block as the slot layout (a transform other than `none`; an opacity below 1), the
  end value is painted with no layout. Otherwise one layout.
- Tests: `#guard` on the scope of a slot `div`; the picture compare of stage 1b on `click-html` at
  frames 62 to 73. Frame budget: `click-html` `layoutsTransition` 19 to 1 (the class change;
  `max` 20 to 1, `xfail` removed, target 1 met).
- WPT: the four directories and `css/css-color/`, no subtest lost.

### Stage 3: HTML slots as compositor layers

- Files: `labs/demos/foafnaut/WebLayerCount.lean:50` (`isLayer` takes a group with an id; check that
  the HTML group is taken), `labs/demos/foafnaut/WebLayers.lean` (the `isolation` fallback for
  opacity); `tools/ios/layers-gate-pages.json` (add `many-html` and `click-html`).
- Tests: the layers picture gate (`tools/ios/test_gate_pages.py`) on the page set with the two
  pages; fallback frames by reason.
- Numbers: textures and footprint for `many-html` (1,000 small layers or one layer for the flex
  box: section 7, question 9).

## 7. Risks and open questions

Each has a proposed answer. Questions 1, 2 and 8 need the coordinator; none needs the owner.

1. Fixed-position descendants. The layout path does not make a transformed element their
   containing block, against CSS Transforms 1. Proposed: a separate issue to repair the layout
   path; the slot path refuses `fixedDescendant` until then.
2. An animation value of `none`. The layout path makes the element a containing block only while
   the value is not `none`; the slot layout makes it one for the whole animation, as Web Animations
   1 requires. The two paths then differ on a page with an absolute descendant and a `none`
   keyframe. Proposed: in stage 1b, the layout path applies the same rule (a current transform
   animation counts as a non-empty step list), so the paths agree and both follow the
   specification.
3. `Compositor.stackAt` is 306.8 M of the 481 M of `many-svg` (of it `Easing.solveT` 231.9 M for
   1,000 easing evaluations). Proposed: a new item of issue 1391 after stage 1b; it is the next
   cost on both pages.
4. 3D functions. Proposed: refuse (`transform3d`) until a 3D design exists.
5. `em`, `rem`, `var()`, `calc()`. Proposed: as in section 5.2.
6. Scroll containers other than the viewport. Proposed: refuse in stage 1; a later stage maps their
   overflow area with the rule of section 5.3 and the scroll offsets of section 11.5 of the layers
   record.
7. The opacity scope path of inline `svg` under an HTML element. Today the SVG path starts at the
   root element of its document. Proposed: check in stage 2a whether an inline `svg` path starts at
   the HTML root element; if not, make it so, so that prefixes order the scopes.
8. Default for all content. Proposed: the slot path is on for all content after the picture compare
   passes on the frame budget page set and the layers gate page set (the rule of 2026-12-03: a gate
   that decides a default runs on a set of pages). A request field turns the slot path off for
   comparison runs.
9. 1,000 slots in one flex box as layers. Proposed: stage 3 measures it; if 1,000 textures cost more
   than a raster of the scene, the layer rule takes the common ancestor; this is a layers question,
   not a slot question.
10. Cost of mapping boxes. Proposed: only on demand (reads, hits, scroll extent); the scroll extent
    is the only one in each frame, linear in the boxes of slot subtrees.
11. `opacity: 0` and hit testing (requirement 8). Proposed: check in stage 2b whether `transparent`
    removes the box from hit testing; if it does, that is a defect of its own, with its own issue.

## 8. Theorems

Statements only. Read with `docs/designissues/2026-11-10-theorems-as-contributions.md`: each says
what it says, and is not a design rule.

1. Slot paint equals new layout. For an element that `htmlPaintable` accepts and a value `v`, the
   scene of the slot layout with `v` patched in is the scene of a layout with `v`, up to the group
   id.
   Says: the slot path draws what the layout path draws. Does not say: that the layout path is
   correct CSS.

   ```lean
   theorem slot_patch_eq_layout (dom : Dom) (styles : Array Computed) (n : Nat) (v : List TransformStep)
       (h : htmlPaintable dom styles n = true) :
       eraseIds (patch (planOf dom styles) {n ↦ slotMatrix (frameOf dom styles n) v} (layoutSlot dom styles n)) =
       eraseIds (layoutWith dom (styles.setTransform n v))
   ```

2. An identity group draws its children. Drawing `.group id identity cs` gives the same picture as
   drawing `cs`.

   ```lean
   theorem group_identity (id : Option String) (cs : List Node) : draw (.group id identity cs) = drawAll cs
   ```

3. Mapped boxes equal laid out boxes. For an eligible element, the kept boxes mapped by the slot
   matrix chain are the boxes of a layout with the values.

   ```lean
   theorem slot_boxes (dom styles n v) (h : htmlPaintable dom styles n = true) :
       (layoutSlot dom styles n).boxes.map (mapUnder (slotMatrix (frameOf dom styles n) v)) =
       (layoutWith dom (styles.setTransform n v)).boxes
   ```

4. The flow does not depend on the value: `Result.transformed_flow` (exists) gives that a transform
   keeps the height and the floats of the fragment; with theorem 1 it gives that the boxes outside
   the slot subtree do not change.
5. The sizes are kept. Op 21 answers the same for every value of a slot.

   ```lean
   theorem slot_size_kept (h : Host) (node : Nat) (v w : Values) : usedSize (h.withValues v) node = usedSize (h.withValues w) node
   ```

6. Opacity 1 adds no scope: `placeScope_one` (exists, `WebPaint.lean`).

## Appendix: measurement scripts

`LIB` is the release engine library; `S/slots` is a scratch folder outside the tree. Each
callgrind run went alone, in the background, with `timeout 1200`.

`runpages.py` (frame loop of each page, no callgrind):

```python
# usage: runpages.py LIB OUTDIR PAGE...  : frame loop of each page (no callgrind); writes OUTDIR/PAGE.json
# (metrics, reported, layoutReasons, per-frame render classes) and OUTDIR/PAGE.recording.json
import sys, json, os
from pathlib import Path
WT = '<checkout>'
sys.path.insert(0, WT + '/tools')
import frame_budget_lib as fb
lib, out = sys.argv[1], Path(sys.argv[2]); out.mkdir(parents=True, exist_ok=True)
pages = json.load(open(WT + '/tools/frame-budget/pages.json'))
pl = pages['pages'] if isinstance(pages, dict) else pages
libh = fb.replay_module().load(lib)
for name in sys.argv[3:]:
    page = [p for p in pl if p['name'] == name][0]
    metrics, reported, notrun, recording, info = fb.run_page(libh, page, root=WT)
    (out / (name + '.recording.json')).write_text(json.dumps(recording))
    res = {"page": name, "load": open('/proc/loadavg').read().split()[:3], "metrics": metrics,
           "reported": reported, "notrun": notrun, "layoutReasons": info["layoutReasons"],
           "frames": info["frames"], "turns": info["turns"]}
    (out / (name + '.json')).write_text(json.dumps(res, indent=1))
    print(json.dumps(res))
```

`gated.py` (one gated layout render call, main thread):

```python
# usage: gated.py LIB RECORDING FROM_MS OUTDIR : one gated render call (the first layout at or after FROM_MS),
# main thread only (frame_budget_lib.layout_render_metrics). Prints the metrics and the dump path.
import sys, json
from pathlib import Path
WT = '<checkout>'
sys.path.insert(0, WT + '/tools')
import frame_budget_lib as fb
lib, rec, from_ms, out = sys.argv[1], json.load(open(sys.argv[2])), int(sys.argv[3]), Path(sys.argv[4])
m, nr, detail = fb.layout_render_metrics(lib, rec, {"layoutRender": {"fromMs": from_ms}}, ['lean_mark_mt'], out, timeout=1200)
dumps = sorted(out.glob('callgrind.out.*'), key=lambda p: int(p.suffix[1:]))
print(json.dumps({"metrics": m, "notrun": nr, "detail": detail, "dump": str(dumps[-1]) if dumps else None}))
```

`phases.py` (split by inclusive cost; argument 2 is the number of calls in the dump):

```python
# usage: phases.py CALLGRIND_OUT CALLS : split of a render call by phase (inclusive costs of named functions),
# for the layout path and the slot path. Prints M instructions for each call and the share.
import re, subprocess, sys
out = subprocess.run(["callgrind_annotate", "--inclusive=yes", "--threshold=100", sys.argv[1]],
                     capture_output=True, text=True).stdout
calls = int(sys.argv[2])
inc = {}
for line in out.splitlines():
    m = re.match(r"\s*([\d,]+) \(\s*[\d.]+%\)\s+\S*?:(.+?)(?: \[.*\])?$", line)
    if m: inc.setdefault(m.group(2).strip(), int(m.group(1).replace(",", "")))
def get(pat):
    return max([v for k, v in inc.items() if re.search(pat, k)] or [0])
main = get(r"^web_document_compile_bin$"); workers = get(r"task_manager::run_task")
total = main + workers
lay = get(r"^l_WebDocument_layOutDOMIn$")
styled = get(r"Rendering_Generated_styled$")
withAnim = get(r"Rendering_CSS_withAnimated$")
boxes = get(r"Rendering_Layout_renderStyled$")
comp = get(r"^l_WebDocument_compositedFrame$")
stack = get(r"Compositor_stackAt$")
plain = get(r"^l_WebDocument_plainArtifact$")
toScene = get(r"^l_WebRenderSVG_toScene$")
write = get(r"^l_NativeSVG_Scene_artifactWith$")
tilesOf = get(r"^l_NativeSVG_tilesOf$")
patch = get(r"^l_WebPaint_patch$")
state = get(r"^l_WebPaint_state$")
parse = get(r"^JSON_parseValueR'2$") or get(r"JSON_parseValueR")
kept = get(r"^l_WebDocument_Engine_layOutKept$")
rows = [
 ("request JSON parse (JSON.parseValueR)", parse),
 ("animation values (Compositor.stackAt)", stack),
 ("rest of compositedFrame (matrices, key items, text of the values)", comp - stack),
 ("style: cascade of the document (Generated.styled; of it CSS.withAnimated %.1f M)" % (withAnim/1e6/calls), styled),
 ("layout of the boxes and display list (Layout.renderStyled)", boxes),
 ("rest of layOutDOMIn (slots, SVG reader, important checks)", lay - styled - boxes),
 ("layout memo and key outside layOutDOMIn (Engine.layOutKept less layOutDOMIn)", kept - lay),
 ("paint of slot values (WebPaint.state, WebPaint.patch)", state + patch),
 ("scene from the display tree (WebRenderSVG.toScene)", toScene),
 ("tile table (NativeSVG.tilesOf)", tilesOf),
 ("scene write (Scene.artifactWith less tilesOf)", write - tilesOf),
 ("rest of plainArtifact (cull and other)", plain - toScene - write),
 ("tile lists on worker tasks", workers),
]
rest = total - sum(v for _, v in rows)
rows.append(("rest of the call (request and reply, key, other)", rest))
print("engine instructions for each call: %.1f M (main thread %.1f M, worker tasks %.1f M); %d calls" % (total/1e6/calls, main/1e6/calls, workers/1e6/calls, calls))
for n, v in rows: print("%5.1f%%  %8.1f M  %s" % (100*v/total, v/1e6/calls, n))
```
