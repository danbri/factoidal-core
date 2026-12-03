#!/usr/bin/env python3
"""The process that tools/frame-budget.py runs under callgrind to count the instructions of
presentation turns (the script session turn that BubblePopView sends when the clock reaches
`nextWake`, with `compositor: true`; tools/ios/replay-frame-loop.py sends the same request).

usage: callgrind-turns.py LIB HTML WIDTH HEIGHT ZOOM ADVANCE STEP CALLS
It starts a script session, runs one turn of ADVANCE milliseconds (to bring the page clock near
the frames that are measured), runs three warm-up turns of STEP milliseconds, writes the file
`ready` (its process id), waits for the file `go`, runs CALLS turns of STEP milliseconds, writes
`ran`, and waits for `quit`. The files are in the current directory (the protocol of
tools/ios/perf/callgrind-loop.py)."""
import ctypes, json, os, sys, time

lib = ctypes.CDLL(sys.argv[1])
html = open(sys.argv[2], "rb").read()
width, height, zoom, advance, step, calls = (int(x) for x in sys.argv[3:9])
lib.web_session_new.restype = ctypes.c_void_p
lib.web_session_call.restype = ctypes.c_void_p
lib.web_session_call.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p,
                                 ctypes.c_uint32, ctypes.c_uint32]
lib.web_render_free.argtypes = [ctypes.c_void_p]
session = lib.web_session_new()


def call(document, request):
    ptr = lib.web_session_call(session, document, json.dumps(request).encode(), width, height)
    text = ctypes.string_at(ptr).decode() if ptr else "null"
    if ptr:
        lib.web_render_free(ptr)
    value = json.loads(text)
    return value if isinstance(value, dict) else {}


start = call(html, {"op": "scriptSession", "action": "start", "engine": "bubblepop", "url": "about:blank",
                    "width": width, "height": height, "zoomUnit": zoom})
script = start.get("session")
if script is None:
    sys.exit("the page has no script session")


def turn(ms):
    return call(b"", {"op": "scriptSession", "action": "presentation", "session": script,
                      "ms": ms, "full": True, "zoomUnit": zoom, "compositor": True})


turn(advance)
for _ in range(3):
    turn(step)
open("ready", "w").write(str(os.getpid()))
while not os.path.exists("go"):
    time.sleep(0.05)
for _ in range(calls):
    turn(step)
open("ran", "w").write("x")
while not os.path.exists("quit"):
    time.sleep(0.05)
os._exit(0)
