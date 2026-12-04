# A style change that moves no box makes no layout (2026-12-04)

Status: design, not built. Tracking:
https://github.com/danbri/factoidal-core/issues/1397 (a style change that moves no box makes no
layout). Parent: https://github.com/danbri/factoidal-core/issues/1395 (cost of a frame with a new
layout). Author of the design: the coordinator session (Claude), from the measurements of section
9.21 of `docs/designissues/2026-12-03-bubblepopview-frame-path.md` and a read of the code on `main`
at 96bc944b5. No owner decision is recorded here.

## 1. Result wanted

A script change that moves no box, for example a class whose rule sets only `color`, makes no box
layout. The cost of its frame is in proportion to the primitives that changed, not to the size of
the document.

## 2. Measured today

Method: section 9.21 of the frame path record (Linux, callgrind on the main thread of one engine
call; M = million instructions). One `<p>` gets a class whose rule sets `color`.

- Status page (`web-render/fixtures/status.html`, 47 elements, 14,693 primitives): the render call
  is 586.9 M, and 135 M on the workers. Scene from the display tree 195.3 M, scene write 122.9 M,
  cull and rest 87.0 M, layout as JSON text 54.7 M, box layout 47.5 M, tile table 46.3 M, style
  4.7 M.
- Long text page (`tools/ios/fixtures/long-text.html`, 16,703 words): 2,795.0 M. Layout as JSON
  text 1,345.5 M, box layout 1,021.0 M, scene, tiles and paint 336.0 M, style 20.8 M.
- A frame where nothing changed: 5 to 15 ms.

The `frameWork` record of the frame gives `layouts` 1 and `paintOnly` 0.

## 3. Today's path (read on `main` at 96bc944b5)

1. The DOM edits of the script reach the render call as the request field `commands`.
   `prepareDOMIn` takes the kept parse and applies each command
   (`labs/demos/foafnaut/WebDocument.lean`, near line 356).
2. `WebPaint.slotKey` takes out of the key only `setAttribute` of `transform` or `opacity` on
   paintable SVG elements (`labs/demos/foafnaut/WebPaint.lean`). A `class` write stays in
   `commands`, so the layout key is new and `renderWhy` gives `documentChanged`.
3. The layout memo misses. `layOut` runs `layOutDOMIn`: the cascade of the whole document
   (`Generated.styled`), `importantOverAnimation`, and the box layout of the whole document
   (`renderWithStyles`). `frameWork.layouts` goes up by 1.
4. The answer is made from the new layout: on the plain path (`plainArtifact`) and on the
   composite path the key holds the layout's number, which is new, so the scene is built, culled,
   compiled and written again from all primitives.
5. `frameWork.paintOnly` counts only paint slots: `transform` and `opacity` of SVG elements set by
   script, by a CSS animation or by SMIL. A colour is not a paint slot, and no HTML element has
   one.

## 4. What exists and is reused

- `labs/demos/foafnaut/WebRepaint.lean` (hover and `:active` with no layout, issues 1268 and 1292
  of `danbri/factoidal`): `sameShape` compares every field of `Computed` except the colours (a new
  field of `Computed` stops the build until it is sorted there); `plan` finds the nodes whose style
  changed; `recolor` gives the new colours to the paints of a kept scene, and answers `none` for
  SVG, replaced elements, tables, gradients and background images, or when one old colour would
  map to two new ones.
- `WebDocument.restyle`, `frameWith`, `frameWith_eq` and the named assumption `RestyleSound`
  (`labs/demos/foafnaut/WebDocument.lean`, near line 4484): a frame with a pointer state takes the
  layout with no pointer state and recolours it; when `recolor` refuses, it lays out. The theorem
  `frameWith_eq` says that the frame is the layout of its key if `RestyleSound` holds;
  `RestyleSound` is tested (`WebDocumentTests.lean`, `keptAgree`: `run` against `runUncached`), not
  proved.
- `CSS.restyleWith` (`formal/lean4/L4Factoidal/Rendering/Style.lean`): the styles of the subtrees
  of named roots, from base styles. `Page.Reads.styleWrites` and `styleSubtrees`
  (`formal/lean4/L4Factoidal/WasmVM/Hosts/Page.lean`): the script session knows which elements got
  a style-relevant write.
- Cost theorems: `FrameCost.hover_never_layouts`, `paint_never_layouts`,
  `hover_geometry_layouts` (`formal/lean4/L4Factoidal/FrameCost/Theorems.lean`).
- Kept compile for the path of the Deno host (`layers:true`, `reuseLeaf`, `samePrimitive_eq`,
  `reuseByValue_eq` in `WebPaint.lean`; `have:{page:id}` byte patches). The plain path and the
  composite path (iOS) have none: K1 and K3 of
  https://github.com/danbri/factoidal-core/issues/1389 (data kept between frames and on the GPU).

Related records: `2026-11-09-web-fonts-and-paint-only.md` (paint slots), `2026-11-09-partial-frames.md`
(kept compile and damage rectangles for `layers`), `2026-11-16-incremental-equals-full.md` (the
theorem "the kept run equals the full run", with its open lemmas), `2026-11-08-cost-theorems.md`,
`2026-11-11-engine-state-cells.md`, `2026-12-03-css-compositor.md`. Related issues:
https://github.com/danbri/factoidal-core/issues/1124 (kept display list),
https://github.com/danbri/factoidal-core/issues/398 (scene state kept on the GPU).

## 5. Design

The pointer state is one cause of a style change that the engine already handles with no layout.
The design gives the same treatment to a second cause: attribute writes by script.

### Stage 1: class and style writes through the recolour path

In the engine frame (`Engine.frameKept`), when the layout memo misses for key K:

1. Find a kept layout L whose key is equal to K in every part except `commands`, and whose
   `commands` are a prefix of those of K.
2. The added commands must all be writes of the `class` or `style` attribute (`setAttribute`,
   `className`, `classList` changes as the session sends them) on HTML elements that are in the
   document of L. Any other command (a node added or removed, text changed, another attribute, an
   element in the SVG namespace) ends this path: the frame lays out as today.
3. Apply the added commands to the document of L. The node ids do not change.
4. Compute the styles of the new document. First version: the cascade of the whole document
   (`CSS.computeFor`, the function that `restyle` uses; 4.7 M on the status page and 20.8 M on the
   long page). The generated content (`::before`, `::after`, markers, counters) of the new document
   must be equal in structure and text to that of L; if not, the frame lays out.
5. `WebRepaint.recolor L.dom old new L.scene`. On `some scene`: the frame is
   `{L with dom, scene, styles, state}`; the boxes and the glyph runs are the same objects as in L.
   On `none`: the frame lays out as today.
6. Counting: a new field `restyled` in `frameWork` goes up by 1; `layouts` does not. When the path
   refuses, `layoutWhy` gives the reason (`restyleRefused:` and one of `command`, `generated`,
   `shape`, `paintSource`, `colourMap`), so that a phone record and the replay tools show why a
   frame laid out.

Rules that keep the result equal to the full path:

- The cascade is of the whole document in the first version, so a class that changes the match of
  a descendant, a sibling or a `:has()` selector is covered with no special case. `restyleWith` on
  the subtrees of the written elements is a later cost cut, and only with its own equality check
  (`restyleWith` is not proved equal to the whole cascade today).
- `sameShape` decides. A custom property that changes is not compared itself: its effect is
  compared on each element that uses it. A change of `--x` that reaches a `width` is refused by
  the `width` of that element.
- A write that starts a CSS transition or a CSS animation is not special in stage 1: the values of
  the animation engine reach the frame as they do today. Stage 3 handles a colour that changes in
  each frame.

Named assumption, in the form of `RestyleSound`:

```lean
def CommandRestyleSound : Prop :=
  ∀ h key base laid added, layOut h {key with commands := base.commands} = .ok base →
    commandRestyle base added = some laid → layOut h {key with commands := base.commands ++ added} = .ok laid
```

(The field names follow `LayoutKey` as the implementer finds it.) A theorem in the form of
`frameWith_eq` then says: with a valid memo, `RestyleSound` and `CommandRestyleSound`, the frame
is the layout of its key. The assumption is tested, not proved; the record
`2026-11-16-incremental-equals-full.md` holds the plan for the proofs.

Checks of stage 1:

- Differential test (`WebDocumentTests.lean`, `keptAgree`: the answer of `run` equals the answer of
  `runUncached`, byte for byte), on sequences of (page, commands, one more write). Cases that must
  take the path, with `layouts` 0 for the frame: `color`; `background-color`; `border-color`; a
  class on an ancestor with a descendant selector; a custom property that reaches a colour; the
  `style` attribute with a colour. Cases that must refuse and lay out, each with its reason: a
  class that changes `padding`; an underline that comes or goes; an SVG element; a table cell; a
  gradient background; generated content that changes; a custom property that reaches a `width`;
  a command that adds a node.
- Cost theorem in the form of `FrameCost.hover_never_layouts`: a frame of `commandRestyle` makes
  no layout.
- `tools/frame-budget.py`: the render call after the class change on the status page and on the
  long text page, instructions on the main thread, with a budget. Each budget is fitted on that
  page and the budget file says so.
- `tools/ios/replay-frame-loop.py --compare`: the pictures of the two paths are equal on the two
  pages.

Expected gain of stage 1, from the table of section 2 (an estimate, not measured): the box layout
goes (47.5 M of 586.9 M on the status page; 1,021 M of 2,795 M on the long page). The layout text
goes with the change of issue 1395 that makes the hosts ask for layout sections, if the sections
are kept by the boxes object and not by the layout's number (a new frame of this path has a new
number and the same boxes). The scene work stays until stage 2: on the status page that is about
450 M on the main thread and 135 M on the workers. So stage 1 is the larger part for a page with
much text, and stage 2 for a page with many primitives.

### Stage 2: the scene in proportion to the change

1. `recolor` also gives the source nodes whose paints changed.
2. The plain path and the composite path keep, for each leaf of the display tree, its compiled
   primitive record and its tile lists (K1 of issue 1389; `reuseLeaf`, `samePrimitive_eq` and
   `reuseByValue_eq` exist for the `layers:true` path). A colour change moves no primitive: the
   tile table and the tile lists of the frame are those of the kept frame.
3. Only the primitives of the changed nodes are compiled and written. The answer is the kept bytes
   with the colour records of those primitives replaced. For a host that sends `have`, the answer
   is a byte patch (K3 of issue 1389); the iOS host does not send `have` today.

Check: byte equality with the full path (`--document-bin-check` on the two pages) and the frame
budget of stage 1 with a lower budget. Expected render call after stage 2 on the status page: the
cascade and the recolour (below 30 M); not measured.

### Stage 3: a colour that changes in each frame

A transition or an animation of `color`, `background-color` or `border-color` gives a new value in
each frame. Today each such frame lays out (`nonSlotValue`). With stages 1 and 2 the frame takes
the recolour path with the animated value in place of the declared value. This stage needs the
values of the animation engine in the render (`Host.compositorSnapshot`, record
`2026-12-03-css-compositor.md`) for colour properties. Check: the `transitions` page of
`tools/ios/layers-gate-pages.json` makes 0 layouts while its `background-color` transition runs.

### Stage 4: one layout for the turn and the render

A script turn that reads a measure (`offsetWidth`, `getBoundingClientRect`) lays the document out
in the session (`Page.measureNow`); the render then lays the same document out again (2.2 G and
2.6 G instructions in frame 87 of the app page, section 9.21). The two layouts have different
homes today (the session's measure and the engine's layout memo). This stage is not designed: the
first step is to find if the two can have one key.

## 6. What this design does not cover

- A change that moves boxes in a small part of the document (text that changes, a node added). It
  needs layout of a subtree with a check that the size of the subtree's box did not change. Not
  designed here.
- `opacity`, `transform`, `filter` and `visibility` changes: compositor layers
  (https://github.com/danbri/factoidal-core/issues/1383) and group opacity
  (https://github.com/danbri/factoidal-core/issues/1385).
- The cost that grows with the number of commands since the page was loaded (each render applies
  every command to the kept parse). Not measured; it gets a count in the phone record before any
  design.
- Proofs of `RestyleSound` and `CommandRestyleSound`.

## 7. Order

After the three commits of issue 1395 that have a measured cause and a small change
(`importantOverAnimation` computed one time; the ancestor filter key as a machine word; layout
sections for the Rust hosts). Stage 1 is one agent and one lab build. Stage 2 follows K1 of issue
1389.
