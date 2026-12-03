#!/usr/bin/env python3
"""render-phases.py CALLGRIND_OUT CALLS: instructions of each phase of a render call.

CALLGRIND_OUT is the file that tools/ios/perf/callgrind-render.sh writes (callgrind.out.1) and
CALLS the number of calls it counted. The phases are inclusive costs of named engine functions:
on the main thread `web_document_compile_bin` and what it calls, on the worker tasks the tile
listing. The rows add up to the total. First use and method: frame path record, section 9.15
(docs/designissues/2026-12-03-bubblepopview-frame-path.md). A function that is renamed gives a
row of 0: check the last line ("rows sum to") against the first."""
import re, subprocess, sys
out = subprocess.run(["callgrind_annotate", "--inclusive=yes", "--threshold=100", sys.argv[1]],
                     capture_output=True, text=True).stdout
calls = int(sys.argv[2])
inc = {}
for line in out.splitlines():
    m = re.match(r"\s*([\d,]+) \(\s*[\d.]+%\)\s+\S*?:(.+?)(?: \[.*\])?$", line)
    if m:
        inc.setdefault(m.group(2).strip(), int(m.group(1).replace(",", "")))
def get(pat, exact=False):
    best = 0
    for k, v in inc.items():
        if (k == pat) if exact else re.search(pat, k):
            best = max(best, v)
    return best
main = get("web_document_compile_bin", True)
workers = get(r"task_manager::run_task")
answer = get(r"^l_WebDocument_answerWith")
comp = get(r"^l_WebDocument_compositedFrame$")
# (`Compositor.stackAt` since A5, 2026-12-03; `valuesAt` before)
values = max(get(r"Compositor_valuesAt$"), get(r"Compositor_stackAt$"))
patch = get(r"WebPaint_patchNodes")
plain = get(r"^l_WebDocument_plainArtifact$")
toScene = get(r"^l_WebRenderSVG_toScene$")
flatten = get(r"^l_NativeSVGCurves_flatten$")
write = get(r"^l_NativeSVG_Scene_artifactWith$")
tilesOf = get(r"^l_NativeSVG_tilesOf$")
listing = get(r"^l_NativeSVG_Primitive_tileListing$")
bands = get(r"^l_NativeSVG_Primitive_edgeBands$")
parse = get(r"JSON_parseValueR")
total = main + workers
rows = [
    ("animation values (Compositor.stackAt, valuesAt before A5)", values),
    ("values put into the display tree, rest of compositedFrame", comp - values),
    ("tile lists on worker tasks (tileListing; edgeBands %.1f M)" % (bands / 1e6 / calls), workers),
    ("tile table (tilesOf)", tilesOf),
    ("scene from the display tree (toScene: compile, flatten %.1f M)" % (flatten / 1e6 / calls), toScene),
    ("scene write (Scene.artifactWith less tilesOf)", write - tilesOf),
    ("rest of plainArtifact (cull and other)", plain - toScene - write),
    ("request and reply outside these (JSON parse of the request %.1f M)" % (parse / 1e6 / calls), main - comp - plain),
]
print("engine instructions for each call: %.1f M (main thread %.1f M, worker tasks %.1f M); %d calls"
      % (total / 1e6 / calls, main / 1e6 / calls, workers / 1e6 / calls, calls))
for name, v in rows:
    print("%5.1f%%  %6.2f M  %s" % (100 * v / total, v / 1e6 / calls, name))
print("check: rows sum to %.1f M" % (sum(v for _, v in rows) / 1e6 / calls))
