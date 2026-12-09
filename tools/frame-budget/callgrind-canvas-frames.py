#!/usr/bin/env python3
"""Whole frames of a canvas page as the iOS and Android view hosts ask for them, for
tools/frame-budget.py (pages with `compositeHost`; issue
https://github.com/danbri/factoidal-core/issues/1561, Particle Rex too slow on both phones).

usage: callgrind-canvas-frames.py LIB PAGE_JSON [--free]

PAGE_JSON is one page of tools/frame-budget/pages.json. The page is loaded as the view host loads
a page of a folder (`tools/ios/view-host/src/subresources.rs`, the offline page): `inspect`, the
stylesheets and web fonts of the page's folder, the bundled fonts, then the script session. Each
frame of `step` ms: the input calls that are due (`actions`, WebDriver input sources as the hosts
send touches), a presentation turn when the page's `nextWake` is due, and one render call. With
`compositeHost` "layers" the render request has the fields that native-core
`LayerRequest::augment` adds when layers are on (the default of both phone apps):
`compositeLayers` 1, `compositeCanvas`, `gpuCanvas`, and the rasters, canvas images and shader
versions that the host holds; the engine then keeps the canvas draws as ops for the host's GPU
(`PageCanvas.Gpu`). With "plain" the request has `compositeLayers` 0: the canvas is rastered on
the CPU and sent as an image in the scene (`WebDocument.canvasImageNodes`).

The frames `canvasFrames` [FIRST, LAST) are the measured window: the driver writes `ready` (its
process id) before frame FIRST, waits for `go`, writes `ran` after frame LAST - 1 and waits for
`quit` (the protocol of tools/ios/perf/callgrind-loop.py). Run it with valgrind
`--separate-threads=yes`: the first thread is the host's engine thread; the sound render thread
(a Lean task) is a thread of its own and is not counted.

Standard output, one JSON line at the end: frames in the window, how many were composite frames,
and the largest answer in bytes. With --free the driver runs with no wait (a check run)."""
import ctypes
import hashlib
import json
import os
import sys
import time
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
FONTS = REPO / "third_party" / "fonts"


def main():
    lib_path, page = sys.argv[1], json.loads(Path(sys.argv[2]).read_text())
    free = "--free" in sys.argv[3:]
    lib = ctypes.CDLL(lib_path)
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
    pw, ph = (int(x) for x in page["points"].split("x"))
    scale = page["scale"]
    width, height, zoom = int(-(-pw * scale // 1)), int(-(-ph * scale // 1)), int(round(scale * 100))
    html_path = REPO / page["html"]
    folder, source = html_path.parent, html_path.read_bytes()
    url = page.get("url", "foafnaut://page")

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
        return json.loads(packet[start:start + json_len]), len(packet)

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
        if hashlib.sha256(data).hexdigest() != f["sha256"]:
            sys.exit("bundled font checksum mismatch: " + f["path"])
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
    layers = page["compositeHost"] == "layers"
    have, images, shaders, canvas_shaders = set(), set(), 0, 0
    pending = sorted(page.get("actions", []), key=lambda x: x["atMs"])
    first, last = page["canvasFrames"]
    composite, biggest = 0, 0
    for index in range(last):
        if index == first and not free:
            Path("ready").write_text(str(os.getpid()))
            while not Path("go").exists():
                time.sleep(0.05)
        now = index * page["step"]
        elapsed = now + initial
        while pending and pending[0]["atMs"] <= now:
            act = pending.pop(0)
            call(b"", {"op": "scriptSession", "action": "actions", "session": script, "zoomUnit": zoom,
                       "actions": act["actions"]})
        if index == 0 or (wake is not None and elapsed >= wake):
            turn = call(b"", {"op": "scriptSession", "action": "presentation", "session": script,
                              "ms": max(0, elapsed - clock), "zoomUnit": zoom, "full": not full, "compositor": True})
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
        head, size = render(request)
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
        if index >= first:
            composite += "compositeAbi" in head
            biggest = max(biggest, size)
    if not free:
        Path("ran").write_text("x")
    print(json.dumps({"frames": last - first, "compositeFrames": composite, "answerBytesMax": biggest}), flush=True)
    if not free:
        while not Path("quit").exists():
            time.sleep(0.05)
    os._exit(0)


main()
