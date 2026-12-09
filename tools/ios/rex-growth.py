#!/usr/bin/env python3
"""Cost against play time of a canvas page in the phones' engine contract (issue
https://github.com/danbri/factoidal-core/issues/1599, BubblePopJS heap growth and the copy of a
heap-sized array at each turn).

usage: rex-growth.py LIB [--seconds S] [--tap-ms MS] [--plain] [--every N] [--html PAGE]

Loads the page as tools/frame-budget/callgrind-canvas-frames.py does (the offline page of the view
hosts: stylesheets, web fonts, bundled fonts, script session), then runs whole frames of 17 ms for
S seconds of game time (default 120). A tap (press, release 100 ms later) each MS ms (default
1500; 0 for no input). Each N frames (default 60) one JSON line: game time, process memory (RSS,
MB), mean presentation turn and render call over those frames (ms, wall clock of this process),
and the session's heap size when the engine reports it. The last line is a summary with the
ratio of the late turn mean to the early one."""
import ctypes
import hashlib
import json
import resource
import sys
import time
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
FONTS = REPO / "third_party" / "fonts"


def rss_mb():
    for line in Path("/proc/self/status").read_text().splitlines():
        if line.startswith("VmRSS:"):
            return int(line.split()[1]) / 1024.0
    return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024.0


def arg(name, default, cast=float):
    a = sys.argv
    return cast(a[a.index(name) + 1]) if name in a else default


def main():
    lib = ctypes.CDLL(sys.argv[1])
    seconds, tap_ms, every = arg("--seconds", 120.0), arg("--tap-ms", 1500.0), arg("--every", 60, int)
    layers = "--plain" not in sys.argv
    html_path = REPO / arg("--html", "tools/ios/pages/particle-rex/index.html", str)
    lib.web_session_new.restype = ctypes.c_void_p
    lib.web_session_call.restype = ctypes.c_void_p
    lib.web_session_call.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p, ctypes.c_uint32, ctypes.c_uint32]
    lib.web_session_call_bin.restype = ctypes.c_void_p
    lib.web_session_call_bin.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p, ctypes.c_uint32,
                                         ctypes.c_uint32, ctypes.POINTER(ctypes.c_uint32)]
    lib.web_session_font_call_bin.restype = ctypes.c_void_p
    lib.web_session_font_call_bin.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_uint32,
                                              ctypes.c_char_p, ctypes.c_char_p, ctypes.c_uint32]
    lib.web_render_free.argtypes = [ctypes.c_void_p]
    session = lib.web_session_new()
    width, height, zoom = 720, 1600, 200
    folder, source = html_path.parent, html_path.read_bytes()
    url = "foafnaut://offline"

    def call(document, request):
        p = lib.web_session_call(session, document, json.dumps(request).encode(), width, height)
        if not p:
            return {}
        value = json.loads(ctypes.string_at(p).decode())
        lib.web_render_free(p)
        return value if isinstance(value, dict) else {}

    def render(request):
        n = ctypes.c_uint32(0)
        p = lib.web_session_call_bin(session, source, json.dumps(request).encode(), width, height, ctypes.byref(n))
        packet = ctypes.string_at(p, n.value)
        lib.web_render_free(p)
        _, json_len, count = __import__("struct").unpack_from("<III", packet, 0)
        start = 12 + 4 * count
        return json.loads(packet[start:start + json_len])

    def font(data, family=b"", mode=2):
        sha = hashlib.sha256(data).hexdigest()
        p = lib.web_session_font_call_bin(session, data, len(data), family, sha.encode(), mode)
        if p:
            lib.web_render_free(p)
        return sha

    def fetch(address):
        base = url.rstrip("/") + "/"
        if not address.startswith(base):
            return None
        path = folder / address[len(base):].split("?")[0].split("#")[0]
        return path.read_bytes() if path.is_file() else None

    layout = {"url": url, "liberal": True}
    sheets = []
    for sheet in call(source, {"op": "inspect", "url": url, "webFontHint": True}).get("stylesheets", []):
        data = fetch(sheet["url"])
        if data is not None:
            sheets.append({"nodeId": sheet["nodeId"], "url": sheet["url"], "source": data.decode()})
    layout["resources"] = sheets
    web_fonts = []
    for face in call(source, dict(layout, op="fontFaces")).get("faces", []):
        for address in face.get("sources", []):
            data = fetch(address)
            if data is not None:
                web_fonts.append({"url": address, "sha256": font(data)})
                break
    if web_fonts:
        layout["webFonts"] = web_fonts
    layout["zoomUnit"] = zoom
    for f in call(source, dict(layout, op="bundledFonts", commands=[])).get("fonts", []):
        data = (FONTS / f["path"]).read_bytes()
        font(data, f["family"].encode(), int(f["mode"]))
    start = call(source, {"op": "scriptSession", "action": "start", "url": url, "engine": "bubblepop",
                          "width": width, "height": height, "zoomUnit": zoom, "layout": layout,
                          "instructionsPerMs": 1e12})
    script = start.get("session")
    if script is None:
        sys.exit("the page has no script session: %s" % start.get("error"))
    commands, animated = start.get("commands"), start.get("animated")
    clock = start.get("clock", 0) or 0
    initial, wake, full = clock, start.get("nextWake"), False
    have, images, shaders, canvas_shaders = set(), set(), 0, 0
    step = 17
    frames = int(seconds * 1000 / step)
    turns, renders, rows = [], [], []
    next_tap, release_at = (300.0 if tap_ms > 0 else None), None
    for index in range(frames):
        now = index * step
        elapsed = now + initial
        if next_tap is not None and now >= next_tap:
            call(b"", {"op": "scriptSession", "action": "actions", "session": script, "zoomUnit": zoom,
                       "actions": [{"type": "pointer", "id": "touch1", "parameters": {"pointerType": "touch"},
                                    "actions": [{"type": "pointerMove", "x": 180, "y": 400},
                                                {"type": "pointerDown", "button": 0}]}]})
            release_at, next_tap = now + 100, next_tap + tap_ms
        if release_at is not None and now >= release_at:
            call(b"", {"op": "scriptSession", "action": "actions", "session": script, "zoomUnit": zoom,
                       "actions": [{"type": "pointer", "id": "touch1", "parameters": {"pointerType": "touch"},
                                    "actions": [{"type": "pointerUp", "button": 0}]}]})
            release_at = None
        if index == 0 or (wake is not None and elapsed >= wake):
            t0 = time.perf_counter()
            turn = call(b"", {"op": "scriptSession", "action": "presentation", "session": script,
                              "ms": max(0, elapsed - clock), "zoomUnit": zoom, "full": not full, "compositor": True})
            turns.append((time.perf_counter() - t0) * 1000)
            if isinstance(turn.get("commands"), list) and (turn.get("changed") is True or not full):
                commands = turn["commands"]
            full = True
            wake, clock = turn.get("nextWake"), turn.get("clock", clock)
            if isinstance(turn.get("animated"), list):
                animated = turn["animated"]
        request = dict(layout, op="render", nativeAnimation=True, layoutSections=True, animationTime=now,
                       checks=False, zoomUnit=zoom, timelineMs=elapsed)
        if layers:
            request.update(compositeLayers=1, compositeCanvas=True, gpuCanvas=True, canvasImages=sorted(images),
                           canvasShaders=canvas_shaders, compositeHave=sorted(have), compositeShaders=shaders,
                           rasterShaderKinds=[],
                           layerLimits={"textureDimension": 8192, "layerBytes": 256 << 20, "pageBytes": 512 << 20})
        else:
            request["compositeLayers"] = 0
        if commands is not None:
            request["commands"] = commands
        if animated is not None:
            request["animated"] = animated
        t0 = time.perf_counter()
        head = render(request)
        renders.append((time.perf_counter() - t0) * 1000)
        if head.get("error"):
            sys.exit("engine error at frame %d: %s" % (index, head["error"]))
        if "compositeAbi" in head:
            shaders = head.get("shaderVersion", shaders)
            canvas_shaders = head.get("canvasShaderVersion", canvas_shaders)
            for r in head.get("rasters", []):
                have.add(r["id"])
            for gone in head.get("release", []):
                have.discard(gone)
            for img in head.get("canvasImages", []) or []:
                images.add(img["id"])
        if (index + 1) % every == 0:
            row = {"gameMs": now, "rssMB": round(rss_mb(), 1),
                   "turnMs": round(sum(turns) / max(1, len(turns)), 2), "turns": len(turns),
                   "renderMs": round(sum(renders) / max(1, len(renders)), 2)}
            rows.append(row)
            print(json.dumps(row), flush=True)
            turns, renders = [], []
    if len(rows) >= 4:
        q = max(1, len(rows) // 4)
        early = sum(r["turnMs"] for r in rows[:q]) / q
        late = sum(r["turnMs"] for r in rows[-q:]) / q
        print(json.dumps({"summary": True, "earlyTurnMs": round(early, 2), "lateTurnMs": round(late, 2),
                          "turnRatio": round(late / max(early, 1e-9), 2),
                          "rssFirstMB": rows[0]["rssMB"], "rssLastMB": rows[-1]["rssMB"]}), flush=True)


main()
