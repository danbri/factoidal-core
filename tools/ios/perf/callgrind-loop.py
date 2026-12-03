#!/usr/bin/env python3
"""The process that tools/ios/perf/callgrind-render.sh runs under callgrind.

usage: callgrind-loop.py LIB RECORDING FIRST LAST CALLS
It sends three warm-up render calls, writes the file `ready` (its process id), waits for the file
`go`, sends CALLS render calls, writes `ran`, and waits for `quit`. The files are in the current
directory."""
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
reqs = [json.dumps(r).encode() for r in rec["requests"][first:last]]
s = lib.web_session_new()
n = ctypes.c_uint32(0)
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
