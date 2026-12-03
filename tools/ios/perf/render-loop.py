#!/usr/bin/env python3
"""Send recorded render requests again in a loop, with no script turn, and print the time of a call.

usage: render-loop.py LIB RECORDING FIRST LAST SECONDS [--no-change]
  RECORDING is a file written by tools/ios/replay-frame-loop.py --record.
  FIRST LAST select the recorded requests (LAST not included). --no-change sends only the first.
  CALLS=N in the environment sends N calls and ignores SECONDS.
Output: one JSON line with the number of calls, the median, 10th and 90th percentile and largest
time in ms, and the sizes of the last packet (head JSON, sections, WGSL text, request).
Record: docs/designissues/2026-12-03-bubblepopview-frame-path.md."""
import ctypes, json, struct, sys, time, os
lib = ctypes.CDLL(sys.argv[1])
lib.web_session_new.restype = ctypes.c_void_p
lib.web_session_free.argtypes = [ctypes.c_void_p]
lib.web_session_call_bin.restype = ctypes.c_void_p
lib.web_session_call_bin.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p,
                                     ctypes.c_uint32, ctypes.c_uint32, ctypes.POINTER(ctypes.c_uint32)]
lib.web_render_free.argtypes = [ctypes.c_void_p]
rec = json.load(open(sys.argv[2]))
first, last, seconds = int(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5])
same = "--no-change" in sys.argv
doc = open(rec["html"], "rb").read()
w, h = rec["width"], rec["height"]
reqs = [json.dumps(r).encode() for r in rec["requests"][first:last]]
s = lib.web_session_new()
print("pid", os.getpid(), flush=True)
n = ctypes.c_uint32(0)
times = []
sizes = None
t0 = time.perf_counter()
i = 0
CALLS = int(os.environ.get("CALLS", "0"))
while (i < CALLS) if CALLS else (time.perf_counter() - t0 < seconds):
    r = reqs[0] if same else reqs[i % len(reqs)]
    t = time.perf_counter()
    p = lib.web_session_call_bin(s, doc, r, w, h, ctypes.byref(n))
    times.append((time.perf_counter() - t) * 1e3)
    if sizes is None or i % len(reqs) == len(reqs) - 1:
        pk = ctypes.string_at(p, n.value)
        total, jl, cnt = struct.unpack_from("<III", pk, 0)
        ls = struct.unpack_from(f"<{cnt}I", pk, 12)
        head = json.loads(pk[12 + 4 * cnt:12 + 4 * cnt + jl])
        sizes = {"packet": n.value, "headJson": jl, "sections": list(ls),
                 "wgsl": len(head.get("wgsl", "")), "webRender": len(json.dumps(head.get("webRender", ""))),
                 "keys": {k: (len(json.dumps(v))) for k, v in head.items()}, "request": len(r), "doc": len(doc)}
    lib.web_render_free(p)
    i += 1
times.sort()
print(json.dumps({"calls": len(times), "median": times[len(times)//2], "p10": times[len(times)//10],
                  "p90": times[len(times)*9//10], "max": times[-1], "sizes": sizes}), flush=True)
os._exit(0)
