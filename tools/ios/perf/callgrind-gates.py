#!/usr/bin/env python3
"""The process that tools/ios/perf/callgrind-gates.sh runs under callgrind.

usage: callgrind-gates.py LIB RECORDING TARGETS
LIB is the engine library (libweb-render.so of a lab build), RECORDING a file written by
tools/ios/replay-frame-loop.py --record, TARGETS request indexes separated by commas ("0" is the
first script turn, the turn of the app's first second). REPO (environment) is the repository root
that the recording's "html" path is relative to.

Gates, in order: web_session_new, the start query, then for each index in TARGETS the turn and the
render call of that request. Requests before the largest target are sent without a gate. At each
gate the process writes `ready` (its process id and a label), waits for `go`, makes the call, writes
`ran` and waits for `next` (the files are in the current directory). The shell script zeroes the
counts before `go` and dumps them after `ran`. One JSON line for each gated call on standard output.
A recording whose file name contains "layers" sends the render calls with compositeLayers 1 (the
request of the iOS host on the layers path)."""
import ctypes, json, os, sys, time
lib = ctypes.CDLL(sys.argv[1])
rec = json.load(open(sys.argv[2]))
targets = {int(x) for x in sys.argv[3].split(",")}
lib.web_session_new.restype = ctypes.c_void_p
lib.web_session_call_bin.restype = ctypes.c_void_p
lib.web_session_call_bin.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p,
                                     ctypes.c_uint32, ctypes.c_uint32, ctypes.POINTER(ctypes.c_uint32)]
lib.web_session_call.restype = ctypes.c_void_p
lib.web_session_call.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p,
                                 ctypes.c_uint32, ctypes.c_uint32]
lib.web_render_free.argtypes = [ctypes.c_void_p]
doc = open(os.path.join(os.environ.get("REPO", "."), rec["html"]), "rb").read()
w, h = rec["width"], rec["height"]
n = ctypes.c_uint32(0)
S = [None]


def query(html, request):
    p = lib.web_session_call(S[0], html, json.dumps(request).encode(), w, h)
    if not p:
        return {}
    text = ctypes.string_at(p).decode()
    lib.web_render_free(p)
    try:
        return json.loads(text)
    except ValueError:
        return {"raw": text[:2000]}


COMPOSITE = "layers" in os.path.basename(sys.argv[2])
HAVE = set()
SHADERS = [0]


def render(req):
    if COMPOSITE:
        # the layers request of the iOS host (replay-frame-loop.py CompositeHost, no CPU pixels)
        req = dict(req, compositeLayers=1, compositeHave=sorted(HAVE), compositeShaders=SHADERS[0],
                   layerLimits={"textureDimension": 8192})
    p = lib.web_session_call_bin(S[0], doc, json.dumps(req).encode(), w, h, ctypes.byref(n))
    head = {}
    if p:
        raw = ctypes.string_at(p, n.value)
        end = raw.find(b"\n")
        try:
            head = json.loads(raw[:end] if end > 0 else raw[:4096])
        except ValueError:
            head = {}
        head["bytes"] = n.value
        lib.web_render_free(p)
        if head.get("compositeAbi") == "lean-composite-v1":
            if "rasterWgsl" in head:
                SHADERS[0] = head["shaderVersion"]
            for r in head.get("rasters") or []:
                HAVE.add(r["id"])
            for i in head.get("release") or []:
                HAVE.discard(i)
            head = {k: head.get(k) for k in ("compositeAbi", "compositeOps", "compositeSame", "frameClass",
                                             "layoutWhy", "bytes")} | {"rasters": len(head.get("rasters") or [])}
        elif COMPOSITE:
            head = {"fallback": head.get("compositeFallback"), "bytes": n.value}
    return head


def gate(label, fn):
    open("ready.tmp", "w").write(f"{os.getpid()} {label}\n")
    os.rename("ready.tmp", "ready")
    while not os.path.exists("go"):
        time.sleep(0.05)
    t = time.perf_counter()
    out = fn()
    ms = (time.perf_counter() - t) * 1e3
    open("ran", "w").write("x")
    while not os.path.exists("next"):
        time.sleep(0.05)
    os.remove("next")
    return out, ms


def new():
    S[0] = lib.web_session_new()
    return {}


_, ms = gate("session.new", new)
print(json.dumps({"call": "session.new", "msUnderCallgrind": round(ms, 1)}), flush=True)
a, ms = gate("session.start", lambda: query(doc, rec["start"]))
print(json.dumps({"call": "session.start", "msUnderCallgrind": round(ms, 1), "answer": a}), flush=True)
session = a.get("session")
strip = lambda r: {k: v for k, v in r.items() if k not in ("turn", "composited", "inputs", "rendered")}
for i, r in enumerate(rec["requests"]):
    if i > max(targets):
        break
    for act in r.get("inputs", []):
        query(b"", dict(act, session=session))
    if "turn" in r:
        turn = dict(r["turn"], session=session)
        if i in targets:
            a, ms = gate(f"{i}.turn", lambda: query(b"", turn))
            print(json.dumps({"frame": i, "call": "turn", "msUnderCallgrind": round(ms, 1), "answer": a}),
                  flush=True)
        else:
            query(b"", turn)
    if r.get("rendered") is False:
        continue
    req = dict(strip(r), stats=True)
    if i in targets:
        head, ms = gate(f"{i}.render", lambda: render(req))
        print(json.dumps({"frame": i, "call": "render", "msUnderCallgrind": round(ms, 1), "head": head}),
              flush=True)
    else:
        render(req)
open("done", "w").write("x")
os._exit(0)
