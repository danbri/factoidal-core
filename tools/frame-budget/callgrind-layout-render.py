#!/usr/bin/env python3
"""The process that `tools/frame-budget.py measure --instructions` runs under callgrind for the
metric `instructionsLayoutRender` (pages with `layoutRender`).

usage: callgrind-layout-render.py LIB RECORDING FROM_MS
Replays the recording as tools/ios/perf/callgrind-loop.py does (session start, then for each frame
its inputs, its presentation turn and its render call, with `"stats": true`). From the first frame
whose `animationTime` is FROM_MS or later, each render call is gated: the driver writes `ready`
(its process id, written whole and then renamed), waits for `go`, makes the call, writes `ran`
with `layout` or `other` (the answer's `frameClass`), and waits for `next`. It stops after the
first render call whose work is a layout and writes `done`. Files in the current directory.

The controller (frame_budget_lib.layout_render_metrics) zeroes the counters before each gated call
and dumps them after it; valgrind runs with `--collect-atstart=no
--toggle-collect=web_document_compile*`, so a dump holds the instructions of one engine call on the
calling thread only (no sound thread, no tile listing tasks): the method of section 9.21 of
docs/designissues/2026-12-03-bubblepopview-frame-path.md."""
import ctypes, json, os, sys, time

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import frame_budget_lib as fb  # noqa: E402

lib = ctypes.CDLL(sys.argv[1])
rec = json.load(open(sys.argv[2]))
from_ms = int(sys.argv[3])
lib.web_session_new.restype = ctypes.c_void_p
lib.web_session_call_bin.restype = ctypes.c_void_p
lib.web_session_call_bin.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p,
                                     ctypes.c_uint32, ctypes.c_uint32, ctypes.POINTER(ctypes.c_uint32)]
lib.web_session_call.restype = ctypes.c_void_p
lib.web_session_call.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p,
                                 ctypes.c_uint32, ctypes.c_uint32]
lib.web_render_free.argtypes = [ctypes.c_void_p]
doc = open(rec["html"], "rb").read()
w, h = rec["width"], rec["height"]
s = lib.web_session_new()
n = ctypes.c_uint32(0)


def query(html, request):
    p = lib.web_session_call(s, html, json.dumps(request).encode(), w, h)
    if not p:
        return {}
    text = ctypes.string_at(p).decode()
    lib.web_render_free(p)
    try:
        return json.loads(text)
    except ValueError:
        return {}


def render(req):
    p = lib.web_session_call_bin(s, doc, json.dumps(req).encode(), w, h, ctypes.byref(n))
    head = {}
    if p:
        raw = ctypes.string_at(p, n.value)
        lib.web_render_free(p)
        head, _ = fb.split_packet(raw)
    return head


def gated(fn):
    open("ready.tmp", "w").write("%d\n" % os.getpid())
    os.rename("ready.tmp", "ready")
    while not os.path.exists("go"):
        time.sleep(0.05)
    os.remove("go")
    head = fn()
    kind = "layout" if fb.frame_class_name(head.get("frameClass")) == "layout" else "other"
    print(json.dumps({"call": kind, "layoutWhy": head.get("layoutWhy"), "frameClass": head.get("frameClass")}),
          flush=True)
    open("ran.tmp", "w").write(kind)
    os.rename("ran.tmp", "ran")
    while not os.path.exists("next"):
        time.sleep(0.05)
    os.remove("next")
    return kind


session = None
if "start" in rec:
    session = query(doc, rec["start"]).get("session")
strip = lambda r: {k: v for k, v in r.items() if k not in ("turn", "composited", "inputs")}
found = False
for r in rec["requests"]:
    for act in r.get("inputs", []):
        query(b"", dict(act, session=session))
    if "turn" in r:
        query(b"", dict(r["turn"], session=session))
    req = dict(strip(r), stats=True)
    if r.get("animationTime", 0) >= from_ms:
        print(json.dumps({"animationTime": r.get("animationTime")}), flush=True)
        if gated(lambda: render(req)) == "layout":
            found = True
            break
    else:
        render(req)
open("done", "w").write("layout" if found else "none")
os._exit(0)
