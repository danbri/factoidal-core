#!/usr/bin/env python3
"""The process that tools/ios/perf/callgrind-render.sh runs under callgrind.

usage: callgrind-loop.py LIB RECORDING FIRST LAST CALLS
It sends three warm-up render calls, writes the file `ready` (its process id), waits for the file
`go`, sends CALLS render calls, writes `ran`, and waits for `quit`. The files are in the current
directory.

A recording of compositor frames (requests with `timelineMs`, `replay-frame-loop.py --compositor
yes`) needs the page's script session: the render computes the animated values from the session's
snapshot. For such a recording the loop first starts the session (`start`) and sends the
presentation turns of the frames before FIRST (`turn` of each request), with no render; the render
calls then are those of the host. Other recordings are sent with no session, as before.

The input calls of a frame (`inputs` of a request: WebDriver `actions` calls, `tools/frame-budget.py`
pages with `actions`) are sent before its turn, as the measure sends them. Until 2026-12-03 they
were not sent: the render calls after an input (a click that starts a transition) were measured
on a page that had no input (found with page `click-svg` of the generality check,
docs/designissues/2026-12-03-css-compositor.md)."""
import ctypes, json, sys, time, os
lib = ctypes.CDLL(sys.argv[1])
lib.web_session_new.restype = ctypes.c_void_p
lib.web_session_call_bin.restype = ctypes.c_void_p
lib.web_session_call_bin.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p,
                                     ctypes.c_uint32, ctypes.c_uint32, ctypes.POINTER(ctypes.c_uint32)]
lib.web_render_free.argtypes = [ctypes.c_void_p]
rec = json.load(open(sys.argv[2]))
first, last, calls = int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
doc = open(rec["html"], "rb").read()
w, h = rec["width"], rec["height"]
strip = lambda r: {k: v for k, v in r.items() if k not in ("turn", "composited", "inputs")}
reqs = [json.dumps(strip(r)).encode() for r in rec["requests"][first:last]]
s = lib.web_session_new()
n = ctypes.c_uint32(0)
if "start" in rec and any("timelineMs" in r for r in rec["requests"][first:last]):
    lib.web_session_call.restype = ctypes.c_void_p
    lib.web_session_call.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p,
                                     ctypes.c_uint32, ctypes.c_uint32]
    def query(html, request):
        p = lib.web_session_call(s, html, json.dumps(request).encode(), w, h)
        if not p: return {}
        text = ctypes.string_at(p).decode()
        lib.web_render_free(p)
        return json.loads(text)
    session = query(doc, rec["start"]).get("session")
    for r in rec["requests"][:first]:
        for act in r.get("inputs", []): query(b"", dict(act, session=session))
        if "turn" in r: query(b"", dict(r["turn"], session=session))
def call(i):
    p = lib.web_session_call_bin(s, doc, reqs[i % len(reqs)], w, h, ctypes.byref(n))
    lib.web_render_free(p)
for i in range(3): call(i)
open("ready", "w").write(str(os.getpid()))
while not os.path.exists("go"): time.sleep(0.05)
for i in range(3, 3 + calls): call(i)
open("ran", "w").write("x")
while not os.path.exists("quit"): time.sleep(0.05)
os._exit(0)
