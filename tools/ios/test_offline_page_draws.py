#!/usr/bin/env python3
"""The offline page (`foafnaut://offline`, Particle Rex) and a small canvas page draw their canvas
pixels through the engine requests of the iOS view host (issue
https://github.com/danbri/factoidal-core/issues/1473).

    python3 tools/ios/test_offline_page_draws.py --lib labs/demos/foafnaut/.build/web-render/engines/libweb-render.so

The steps are those of `tools/ios/view-host/src/subresources.rs` (`inspect`, the stylesheets of
the page's folder, `fontFaces`, the font bytes through `web_session_font_call_bin`) and of the view
host's frame loop (`scriptSession` `start`, `presentation` turns at the page's `nextWake`, `render`
with no `layers` field, `cpu: true` for the pixels). The phone does not run this; the engine
requests are the same.

Cause that this test would have found (2026-12-07, build 0cebe6ba9 on the iPhone: a white page):
the engine gave Canvas 2D pixels only as `gpu` commands of a turn, for a host that blits them at the
`canvases` rectangles of a `layers:true` answer (the Deno host). The Rust desktop host and the iOS
view host do neither, so no canvas of any page was drawn. Now the engine draws each drawn canvas as
an image in the frame of such a host (`WebDocument.canvasImageNodes`).

Check: at 2 s of page time the frame has more than MIN_SHARE of its pixels in colours other than
its most common colour (Chromium, same page, 402x874 at scale 3: 0.55%), and the console has the
game's start line and no script error. Exit 0 when every check passes.
"""
import argparse
import ctypes
import hashlib
import json
import struct
import sys
import tempfile
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
OFFLINE = HERE / "pages" / "particle-rex"
MIN_SHARE = 0.002

MINI = """<!DOCTYPE html><html><head><meta name="viewport" content="width=device-width,initial-scale=1">
<style>html,body{height:100%;margin:0;overflow:hidden}canvas{display:block;width:100%;height:100%}</style>
</head><body><canvas id="c"></canvas><p>after</p><script>
const c=document.getElementById("c"),x=c.getContext("2d");
function f(){requestAnimationFrame(f);c.width=innerWidth;c.height=innerHeight;
x.fillStyle="#c03";x.fillRect(10,10,100,100);}
requestAnimationFrame(f);
</script></body></html>"""

results = []


def check(what, ok, detail=""):
    results.append(bool(ok))
    print(("PASS " if ok else "FAIL ") + what + (f" ({detail})" if detail else ""), flush=True)


class Engine:
    def __init__(self, path, width, height):
        lib = ctypes.CDLL(path)
        lib.web_session_new.restype = ctypes.c_void_p
        lib.web_session_free.argtypes = [ctypes.c_void_p]
        lib.web_session_call.restype = ctypes.c_void_p
        lib.web_session_call.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p,
                                         ctypes.c_uint32, ctypes.c_uint32]
        lib.web_session_call_bin.restype = ctypes.c_void_p
        lib.web_session_call_bin.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p,
                                             ctypes.c_uint32, ctypes.c_uint32,
                                             ctypes.POINTER(ctypes.c_uint32)]
        lib.web_render_free.argtypes = [ctypes.c_void_p]
        lib.web_session_font_call_bin.restype = ctypes.c_void_p
        lib.web_session_font_call_bin.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_uint32,
                                                  ctypes.c_char_p, ctypes.c_char_p, ctypes.c_uint32]
        self.lib, self.width, self.height = lib, width, height
        self.session = lib.web_session_new()

    def call(self, source, request):
        p = self.lib.web_session_call(self.session, source, json.dumps(request).encode(),
                                      self.width, self.height)
        if not p:
            return {}
        text = ctypes.string_at(p).decode()
        self.lib.web_render_free(p)
        value = json.loads(text)
        return value if isinstance(value, dict) else {}

    def font(self, data):
        sha = hashlib.sha256(data).hexdigest()
        p = self.lib.web_session_font_call_bin(self.session, data, len(data), b"", sha.encode(), 2)
        if p:
            self.lib.web_render_free(p)
        return sha

    def render(self, source, request):
        n = ctypes.c_uint32(0)
        p = self.lib.web_session_call_bin(self.session, source, json.dumps(request).encode(),
                                          self.width, self.height, ctypes.byref(n))
        packet = ctypes.string_at(p, n.value)
        self.lib.web_render_free(p)
        _, json_len, count = struct.unpack_from("<III", packet, 0)
        lengths = struct.unpack_from(f"<{count}I", packet, 12)
        start = 12 + 4 * count
        head = json.loads(packet[start:start + json_len])
        sections, at = [], start + json_len
        for length in lengths:
            sections.append(packet[at:at + length])
            at += length
        return head, sections

    def close(self):
        self.lib.web_session_free(self.session)


def run_page(lib, source, folder, url, at_ms, points=(402, 874), scale=3, out=None):
    """Logs, errors and (share of pixels apart from the most common colour) at `at_ms`."""
    width, height = points[0] * scale, points[1] * scale
    zoom = scale * 100
    engine = Engine(lib, width, height)
    try:
        def fetch(address):
            base = url.rstrip("/") + "/"
            if folder is None or not address.startswith(base):
                return None
            path = folder / address[len(base):].split("?")[0].split("#")[0]
            return path.read_bytes() if path.is_file() else None

        layout = {"url": url, "liberal": True}
        inspection = engine.call(source, {"op": "inspect", "url": url, "webFontHint": True})
        sheets = []
        for sheet in inspection.get("stylesheets", []):
            data = fetch(sheet["url"])
            if data is not None:
                sheets.append({"nodeId": sheet["nodeId"], "url": sheet["url"], "source": data.decode()})
        layout["resources"] = sheets
        fonts = []
        for face in engine.call(source, dict(layout, op="fontFaces")).get("faces", []):
            for address in face.get("sources", []):
                data = fetch(address)
                if data is not None:
                    fonts.append({"url": address, "sha256": engine.font(data)})
                    break
        if fonts:
            layout["webFonts"] = fonts
        layout["zoomUnit"] = zoom
        start = engine.call(source, {"op": "scriptSession", "action": "start", "url": url,
                                     "engine": "bubblepop", "width": width, "height": height,
                                     "zoomUnit": zoom, "layout": layout, "instructionsPerMs": 1e12})
        session = start.get("session")
        logs, errors = list(start.get("logs") or []), list(start.get("errors") or [])
        commands, animated = start.get("commands"), start.get("animated")
        clock = start.get("clock", 0) or 0
        initial, wake, full_sent = clock, start.get("nextWake"), False
        gpu_turns = 0
        for t in range(0, at_ms + 1, 16):
            elapsed = t + initial
            if session is not None and (t == 0 or (wake is not None and elapsed >= wake)):
                turn = engine.call(b"", {"op": "scriptSession", "action": "presentation",
                                         "session": session, "ms": max(0, elapsed - clock),
                                         "zoomUnit": zoom, "full": not full_sent, "compositor": True})
                logs += turn.get("logs") or []
                errors += turn.get("errors") or []
                if turn.get("error"):
                    errors.append(str(turn["error"]))
                if "gpu" in turn:
                    gpu_turns += 1
                if isinstance(turn.get("commands"), list) and (turn.get("changed") is True or not full_sent):
                    commands = turn["commands"]
                full_sent = True
                wake, clock = turn.get("nextWake"), turn.get("clock", clock)
                if isinstance(turn.get("animated"), list):
                    animated = turn["animated"]
        request = dict(layout, op="render", cpu=True, nativeAnimation=True, layoutSections=True,
                       animationTime=at_ms, checks=False, zoomUnit=zoom, timelineMs=at_ms + initial)
        if commands is not None:
            request["commands"] = commands
        if animated is not None:
            request["animated"] = animated
        head, sections = engine.render(source, request)
        pixels = sections[head["pixelsSection"]] if "pixelsSection" in head else b""
        if out is not None and pixels:
            write_png(out, head.get("width", width), head.get("height", height), pixels)
        colours = Counter(pixels[i:i + 4] for i in range(0, len(pixels), 4))
        total = max(1, len(pixels) // 4)
        share = 1 - colours.most_common(1)[0][1] / total if colours else 0.0
        return logs, errors, share, gpu_turns, head.get("error")
    finally:
        # a session with a running audio task may not return from web_session_free (skill
        # foafnaut-ios, presentation turns); this page starts no audio context before a tap
        engine.close()


def write_png(path, w, h, rgba):
    import zlib
    raw = b"".join(b"\x00" + rgba[y * w * 4:(y + 1) * w * 4] for y in range(h))

    def chunk(kind, data):
        return struct.pack(">I", len(data)) + kind + data + struct.pack(">I", zlib.crc32(kind + data) & 0xffffffff)
    Path(path).write_bytes(b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", struct.pack(">IIBBBBB", w, h, 8, 6, 0, 0, 0))
                           + chunk(b"IDAT", zlib.compress(raw, 6)) + chunk(b"IEND", b""))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lib", required=True, help="the engine library (libweb-render.so)")
    ap.add_argument("--png", help="folder for the frames that the checks read")
    args = ap.parse_args()
    out = Path(args.png) if args.png else None
    if out is not None:
        out.mkdir(parents=True, exist_ok=True)

    logs, errors, share, gpu_turns, error = run_page(
        args.lib, (OFFLINE / "index.html").read_bytes(), OFFLINE, "foafnaut://offline", 2000,
        out=out / "offline-2000.png" if out else None)
    check("the offline page starts its game", any(line.startswith("particleRex start") for line in logs),
          "; ".join(logs[:2]))
    check("the offline page has no script error", not errors and not error, "; ".join(errors[:3]) or error or "")
    check("the offline page frame at 2 s is not one colour", share > MIN_SHARE,
          f"{share * 100:.3f}% of pixels apart from the most common colour, minimum {MIN_SHARE * 100:.1f}%")
    check("a host with no gpuReplay gets no canvas pixel commands in its turns", gpu_turns == 0,
          f"{gpu_turns} turns had gpu")

    with tempfile.TemporaryDirectory() as tmp:
        _, errors, share, _, error = run_page(
            args.lib, MINI.encode(), Path(tmp), "https://example.org/canvas.html", 500,
            out=out / "canvas-500.png" if out else None)
    check("a small canvas page draws its square", share > 0.01 and not errors and not error,
          f"{share * 100:.3f}% of pixels apart from the most common colour")

    print(f"{sum(results)} pass, {len(results) - sum(results)} fail (out of {len(results)})")
    return 0 if all(results) else 1


if __name__ == "__main__":
    sys.exit(main())
