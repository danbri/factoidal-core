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
In the issue text, the library v10c used 3,139 M.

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
