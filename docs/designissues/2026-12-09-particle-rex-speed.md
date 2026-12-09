# Particle Rex: where a frame's engine time goes on the phone path, and four repairs

Date: 2026-12-09. Issue: https://github.com/danbri/factoidal-core/issues/1561 (Particle Rex too slow
on both phones, worst on the moto g06). Page: `tools/ios/pages/particle-rex/index.html`, shown as
`foafnaut://offline` in the iOS and Android apps. Branch: `wip/1561-rex`.

Owner, 2026-12-09, verbatim: "The offline Rex game is still too slow on both devices but very
noticably so on moto. We will need to investigate and improve."

The phones were not reachable from the cloud session. All numbers are from a Linux VM (4 vCPU) with
the native engine library, and are instruction counts unless a line says ms. Instruction counts do
not change with machine load; times do.

## 1. Result

| Path | Before | After | Change |
| --- | --- | --- | --- |
| Layers (default of both phone apps): one whole frame on the engine thread | 59.6 M | 52.8 M | -11% |
| Plain (layers off, or a frame that falls back): one whole frame | 2,632 M | 1,448 M to 1,529 M (3 runs, section 5) | -42% to -45% |

"One whole frame" is the input calls that are due, the presentation turn and the render call, as
the view host (`tools/ios/view-host`) makes them for one display tick. Measure:
`python3 tools/frame-budget.py measure --lib LIB --instructions` on pages `particle-rex-layers` and
`particle-rex-plain` (section 4). The page is at 360 x 800 points, scale 2 (the moto g06 in
portrait): a canvas of 720 x 1600 pixels.

What it means for the moto g06 (an estimate, not a phone measurement): the Android record gives a
script turn of 10 to 13 ms on the moto where Linux gives about 3 ms
(`docs/designissues/2026-12-07-foafnaut-android.md`, section 15), so about 3 to 4 times. At about
6 G instructions a second on this VM, 52.8 M is about 9 ms here and 26 to 35 ms on the moto: still
above one 16.7 ms period, before the host's decode, the GPU pass and the sound thread. So the
repairs here are not enough for 60 Hz on the moto. Section 3 names what is left.

## 2. Method

1. First run, with the request of `tools/ios/replay-frame-loop.py` (no `compositeLayers`): frame
   70.5 ms median on the VM, render 30.6 ms, turn 37.9 ms, 1.18 MB of tile words a frame.
   Callgrind of 90 frames: `WebDocument.canvasImageNodes` made the whole canvas straight RGBA with
   `Canvas.straight` each frame: 30.5% of all instructions.
2. Then the request contract of the phones: both apps have layers on by default
   (`BubblePopView.m`, `-BubblePopLayers`; `FoafnautActivity.java`, `layers` 1), and native-core
   `LayerRequest::augment` adds `compositeLayers` 1, `compositeCanvas` and `gpuCanvas`. Then the
   canvas draws are kept as ops for the phone's GPU (`PageCanvas.Record`, `PageCanvas.Gpu`) and
   the CPU raster does not run. So on the phones the plain path is the fallback, not the steady
   path. The record of step 1 measured the wrong path first; the repairs of section 3.1 are for
   the fallback and for a host with layers off.
3. Each later measure is of whole frames with the phones' fields, on the engine thread only
   (valgrind `--separate-threads=yes`), frames 24 to 40, after a tap at 300 ms starts play.

Canvas calls of one frame in play (a counting wrapper on `CanvasRenderingContext2D.prototype` in a
scratch copy of the page): about 440 `fillRect` (the particles), 12 `drawImage`, 2 path fills with
84 `lineTo`, 3 `fillText`; about 318 ops reach the GPU list.

## 3. Costs, causes and repairs

### 3.1 Plain path: the canvas pixels (repaired)

- `Canvas.straight`: premultiplied to straight RGBA, one pixel at a time through a closure per
  channel, about 800 instructions a pixel. Repair: rows copied with `copySlice`, then only pixels
  with opacity below 255 changed (`straightenFrom`). For opacity 255 the old formula gives the same
  byte (`(v * 255 + 127) / 255 = v`). The old form is `Canvas.straightRef`; `#guard`s in
  `PageCanvas/Tests.lean` compare both on opacities 0, 1, 128, 254 and 255, every channel value at
  each opacity, and rectangles inside, on the edge and outside. Commit df3deda2.
- `SVG.paintTailOf` pushed each pixel through `Rendering.Bitmap.word` (a closure per byte read,
  about 240 instructions a pixel). Repair: `SVG.bitmapWord` with 32-bit operations, `#guard`s
  against `Bitmap.word`. Commit df3deda2.
- Left: each pixel is still a `Nat` in the tile word array (`paintTailOf`, then `wordBytes`): about
  150 instructions a pixel. The pixel words are the straight RGBA bytes, so the tile section could
  append the bytes. Not done: `tilesOfListingsRows` and the opacity words work on `Array Nat`.

### 3.2 Layers path: the ops for the GPU (repaired)

`Gpu.addOp` (in the render call, `WebDocument.lean` `Gpu.plan`) pushed the 48 words of an op from
list literals of boxed numbers: about 64 heap objects an op. `Raster.edgeBox` folded a tuple of
four boxed floats per edge. Repair: one push call per word (`addOp`; the old form `addOpRef`), and
`edgeBoxGo`, a tail call with four `Float` arguments (old form `edgeBoxRef`; the theorem
`edgeBox_within` is unchanged). `#guard`s compare the encoding of every prefix of a GPU canvas
command list. Layers frame 59.6 M to 56.2 M. Commit 7a7baf4d.

### 3.3 Both paths: the document text of each render call (repaired)

The view host sends the document with each render call (`render_frame` in
`tools/ios/view-host/src/lib.rs`): 169 KB for Particle Rex. `lean_mk_string` in
`web_render_shim.c` checked its UTF-8 at each call: 5.6% of a layers frame. Repair: a plain session
keeps its last document string and gives it again when the bytes are equal (`session_text`,
`memcmp`). Layers frame 56.2 M to 52.8 M. Commit 0ee31ca9. Not changed: a task session (desktop
`--engine-mode tasks`) still makes a new string each call.

### 3.4 Left on the layers path (not repaired here)

Engine thread, one frame, 52.7 M instructions, by the symbol of each instruction:

| Part | M a frame | Share |
| --- | --- | --- |
| BubblePopJS (interpreter and register machine) | 19.9 | 38% |
| Allocation and reference counts (`mi_*`, `lean_dec_ref_cold`, `lean_del_core_other`) | 13.2 | 25% |
| Runtime arrays, closures, numbers (`lean_byte_array_push`, `lean_copy_expand_array`, `lean_apply_*`) | 6.1 | 12% |
| Canvas state and the canvas calls (`PageCanvas` apart from `Gpu`) | 5.0 | 9% |
| Other (libc, Python driver) | 3.6 | 7% |
| Strings | 2.3 | 4% |
| Memory copy | 1.2 | 2% |
| Canvas ops for the GPU (`PageCanvas.Gpu`) | 1.1 | 2% |

The script turn is about 75% of the frame. The game script itself (physics, particles, about 440
canvas calls a frame through the canvas prelude) is the largest part; its speed is the work of
https://github.com/danbri/factoidal-core/issues/471 (BubblePopJS JIT tiers). Not measured here: the
host's decode of the answer (about 126 KB a frame: ops 61 KB, edges 35 KB, tables 16 KB, layout
13 KB), the GPU pass of about 318 ops on the Mali-G52, and the share of the moto's two fast cores.

### 3.5 The sound thread (not repaired here)

The sound render thread (a Lean task on the phones, not on the frame's critical path, but CPU time
and heat on the moto's two fast cores) took about 12 M instructions a frame of page time while the
game's sound ran, in the first harness that counted all threads. Two causes found:
`WebAudio.Kernels.delayStep` copies the whole delay ring (`lean_copy_float_array`) on the first
write of each quantum, about 3.8 M a frame, because `Render.runStep` reads the node out of
`acc.nodes` while the array still holds it, and `renderAcc` starts with `nodes := st.nodes` while
`st` is still used. `Oscillator.partialSumSin` is about 3.2 M a frame. Each repair touches
definitions that theorems unfold (`delay_state_wf`, `renderQuantumCounts` = `renderQuantumWith`),
so it is a separate change.

## 4. The gate

`tools/frame-budget/pages.json`: pages `particle-rex-layers` and `particle-rex-plain` with
`compositeHost` "layers" or "plain". Driver `tools/frame-budget/callgrind-canvas-frames.py` loads
the page as the view host loads the offline page (stylesheet and web fonts of the folder, the
bundled fonts), taps at 300 ms, and measures frames 24 to 40 (layers) or 24 to 32 (plain) on the
driver's thread. Metric `instructionsPerCanvasFrame` (and `canvasAnswerBytesMax`, reported).
Budgets in `tools/frame-budget/budgets.json` (section 5). Time: about 2 minutes (layers) and about
7 minutes (plain) under callgrind on this VM.

The game uses `Math.random`, so the count moves between runs: layers 52.81 M to 52.86 M in 3 runs
(0.1%); plain 1,448 M to 1,529 M (5.6%: more than the 5% that the skill allows; filed as
https://github.com/danbri/factoidal-core/issues/1597, frame-budget: particle-rex-plain count moves
5.6% between runs). Check of the gate: with the library before the repairs both pages are `FAIL`
(59.6 M and 2,632 M); with the library of 0ee31ca9 both are `XFAIL`.

## 5. Budgets

| Page | Metric | Runs | max (largest + 5%) | target |
| --- | --- | --- | --- | --- |
| particle-rex-layers | instructionsPerCanvasFrame | 52,861,777; 52,851,532; 52,810,293 | 55,505,000 | 25,000,000 (xfail, issue 1561) |
| particle-rex-plain | instructionsPerCanvasFrame | 1,499,487,286; 1,529,007,572; 1,447,655,754 | 1,605,458,000 | 300,000,000 (xfail, issue 1561) |

Targets: 25 M is about 4 ms on this VM and about 12 to 16 ms on the moto (section 1), so that the
engine part of a frame fits one 60 Hz period. 300 M for the plain path keeps a fallback frame on the
moto under about 0.2 s.

## 6. Commands

```sh
# the engine library (16 to 40 minutes on 4 vCPU; LAB_CCACHE=1 for later builds)
LAB_TESTS=0 bash labs/demos/foafnaut/build-web-render.sh --native
LIB=labs/demos/foafnaut/.build/web-render/engines/libweb-render.so
# the gate (all pages; the two Particle Rex pages take about 9 minutes of it)
python3 tools/frame-budget.py gate --lib $LIB --ir labs/demos/foafnaut/.build/web-render/ir --instructions
# only the Particle Rex pages: a pages file with the two entries of tools/frame-budget/pages.json
python3 tools/frame-budget.py measure --lib $LIB --pages REX.json --instructions --out rex.json
# the same driver with no wait, as a check
python3 tools/frame-budget/callgrind-canvas-frames.py $LIB PAGE.json --free
```

## 7. The cost grows with play time (added 2026-12-09, evening)

Phone report of the coordinator on https://github.com/danbri/factoidal-core/issues/1561: on the
iPhone the game starts at 57 frames a second, falls to 20, and stops responding after about 70 s.

Linux, library of 0ee31ca9, the phones' request (layers on), 360 x 800 points at scale 2, a tap
each 1.5 s (harness: whole frames as in section 4, for 1,200 to 6,000 frames, with the process
memory each 30 frames):

| Game time | Turn | Render | Process memory |
| --- | --- | --- | --- |
| 2 s | 12 ms | 1.5 ms | 229 MB |
| 20 s | 50 ms | 12.6 ms | 864 MB |
| 43 s | 115 ms | 44 ms | 1,904 MB |

Script instructions a turn do not grow. On the title screen with no input the same happens more
slowly (memory about 15 MB a second; turn 8 ms at 2.6 s, 26 ms at 17.9 s), so the cause is in the
engine and not in the game's state.

Causes, measured:

1. BubblePopJS has no collector (`docs/bubblepopjs-heap.md` section 2.6, designed, not built).
   Every object that the page or the engine's canvas prelude makes stays. Issue
   https://github.com/danbri/factoidal-core/issues/1599 (no collector; a heap-sized copy each turn).
2. Each frame callback copies the heap's environment array and its object array once, and frees
   the old copies: 49% of the CPU samples after about 20 s of play (`lean_copy_expand_array` from
   `JS.callClosure` and `JS.Natives.callNativeMap`; `lean_del_core_other`). gdb at the copy: the
   object array has reference count 3. The session and its heap are exclusive where the
   callback enters (`LeanJSWorkers.engine`, count 1 for the agents, the page and the heap), so
   two other objects hold the arrays themselves. Not found yet; two candidates tried and
   rejected (the heap record kept in `callClosure` after `set`, and the page kept by
   `{ a with page := f a.page }`: the compiler already reuses that cell).

Repair here: the canvas prelude empties its command array, string list, string map and tail list
in place at each flush (`tools/wasmvm/quickjs/prelude.js`, `make2dSource`), in place of new ones.
Measured, play, at 17.9 s: memory 695 MB against 809 MB; turn 40.8 ms against 52.5 ms.
`tools/ios/test_offline_page_draws.py`: 16 pass, 0 fail. This slows the growth; it does not stop
it. The repairs that stop it are the collector and the removal of the second holder (issue 1599).
