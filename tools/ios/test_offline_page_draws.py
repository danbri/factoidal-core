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
# The pinned OFL set that the iOS app and the Android APK bundle as `fonts`
# (tools/ios/signing/prepare-inputs.sh, tools/android/build_android_lib.py).
FONTS = HERE.parent.parent / "third_party" / "fonts"
MIN_SHARE = 0.002

MINI = """<!DOCTYPE html><html><head><meta name="viewport" content="width=device-width,initial-scale=1">
<style>html,body{height:100%;margin:0;overflow:hidden}canvas{display:block;width:100%;height:100%}</style>
</head><body><canvas id="c"></canvas><p>after</p><script>
const c=document.getElementById("c"),x=c.getContext("2d");
function f(){requestAnimationFrame(f);c.width=innerWidth;c.height=innerHeight;
x.fillStyle="#c03";x.fillRect(10,10,100,100);}
requestAnimationFrame(f);
</script></body></html>"""

# Canvas text with an emoji and a symbol, with the font lists of Particle Rex (issue
# https://github.com/danbri/factoidal-core/issues/1502): the page measures its own pixels with
# getImageData, as the game does (`rasterEmoji`, `scanPixels`), and logs them.
EMOJI = r"""<!DOCTYPE html><html><body><canvas id="c" width="200" height="100"></canvas><script>
const c=document.getElementById("c"),x=c.getContext("2d");
function scan(ch,font){x.clearRect(0,0,200,100);x.font=font;x.textBaseline="middle";x.textAlign="center";
x.fillStyle="#888";x.fillText(ch,100,50);const d=x.getImageData(0,0,200,100).data;let n=0,col=0,s=0;
for(let i=0;i<d.length;i+=4)if(d[i+3]>60){n++;s=(s+i)%1e9;if(Math.abs(d[i]-d[i+1])>24||Math.abs(d[i+1]-d[i+2])>24)col++;}
return [n,col,s];}
const EF='60px "Apple Color Emoji","Segoe UI Emoji","Noto Color Emoji","Twemoji Mozilla",sans-serif';
const MF='700 40px Silkscreen,"Courier New",ui-monospace,monospace';
const r={dino:scan("\u{1F996}",EF),tofu:scan("\u0378",EF),note:scan("\u266A",MF),noteTofu:scan("\u0378",MF)};
x.font=EF;r.width=x.measureText("\u{1F996}").width;
console.log("emoji "+JSON.stringify(r));
x.clearRect(0,0,200,100);x.font=EF;x.fillText("🦖",60,50);x.font=MF;x.fillText("♪",150,50);
</script></body></html>"""

# A canvas that changes in each frame, with page text before and after it: the composite frame
# must send the drawn rectangle of each frame (`pixelUpdates`) and compose to the plain picture.
MOVING = """<!DOCTYPE html><html><head><style>body{margin:0;font:16px sans-serif}
canvas{display:block;width:300px;height:150px}</style></head><body><p>before</p>
<canvas id="c" width="300" height="150"></canvas><p>after</p><script>
const c=document.getElementById("c"),x=c.getContext("2d");let n=0;
function f(){requestAnimationFrame(f);n++;x.fillStyle="#fff";x.fillRect(0,0,300,150);
x.fillStyle="#c03";x.fillRect((n*7)%260,40,40,40);}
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

    def font(self, data, family=b"", mode=2):
        sha = hashlib.sha256(data).hexdigest()
        p = self.lib.web_session_font_call_bin(self.session, data, len(data), family, sha.encode(), mode)
        if p:
            self.lib.web_render_free(p)
        return sha

    def bundled_fonts(self, source, request):
        """The view host's `prepare_fonts` (native-core `FontPlan`): `bundledFonts`, then each
        named file of the pinned set, checked by SHA-256, with its mode. Answers the families."""
        answer = self.call(source, dict(request, op="bundledFonts", commands=[]))
        loaded = []
        for font in answer.get("fonts", []):
            data = (FONTS / font["path"]).read_bytes()
            if hashlib.sha256(data).hexdigest() != font["sha256"]:
                raise SystemExit("bundled font checksum mismatch: " + font["path"])
            self.font(data, font["family"].encode(), int(font["mode"]))
            loaded.append(font["family"])
        return loaded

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


def run_page(lib, source, folder, url, at_ms, points=(402, 874), scale=3, out=None, fonts=None,
             composite=None):
    """Logs, errors and (share of pixels apart from the most common colour) at `at_ms`.
    `fonts`: a list that gets the families of the bundled fonts loaded before the scripts
    start, as the view host loads them (`bpk_view_document_start`, issue 1502). `composite`: a
    dict that gets the composite frames of the page canvases (contract 9.11 of the layers
    record), one each 256 ms, with the textures a host keeps, and the plain picture at `at_ms`."""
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
        web_fonts = []
        for face in engine.call(source, dict(layout, op="fontFaces")).get("faces", []):
            for address in face.get("sources", []):
                data = fetch(address)
                if data is not None:
                    web_fonts.append({"url": address, "sha256": engine.font(data)})
                    break
        if web_fonts:
            layout["webFonts"] = web_fonts
        layout["zoomUnit"] = zoom
        # The bundled fonts before the scripts start (`bpk_view_document_start`): a canvas
        # script that draws text at start finds its fallback faces held.
        loaded = engine.bundled_fonts(source, layout)
        if fonts is not None:
            fonts.extend(loaded)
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
            if composite is not None and t > 0 and t % 256 == 0:
                composite_frame(engine, source, layout, zoom, t, initial, commands, animated, composite)
        request = dict(layout, op="render", cpu=True, nativeAnimation=True, layoutSections=True,
                       animationTime=at_ms, checks=False, zoomUnit=zoom, timelineMs=at_ms + initial)
        if commands is not None:
            request["commands"] = commands
        if animated is not None:
            request["animated"] = animated
        head, sections = engine.render(source, request)
        pixels = sections[head["pixelsSection"]] if "pixelsSection" in head else b""
        if composite is not None:
            composite["plain"] = (head.get("width", width), head.get("height", height), pixels)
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


def composite_frame(engine, source, layout, zoom, t, initial, commands, animated, state):
    """One render as a host with compositor layers and pixel rasters asks for it
    (`compositeLayers`, `compositeCanvas`, `compositeHave`; `compositeCpu` gives the CPU pixels
    of scene rasters), and the textures kept by raster id, as `native-renderer` keeps them."""
    textures = state.setdefault("textures", {})
    request = dict(layout, op="render", nativeAnimation=True, layoutSections=True, animationTime=t,
                   checks=False, zoomUnit=zoom, timelineMs=t + initial, compositeLayers=1,
                   compositeCanvas=True, compositeCpu=True, compositeHave=sorted(textures),
                   compositeShaders=state.get("shaders", 0))
    if commands is not None:
        request["commands"] = commands
    if animated is not None:
        request["animated"] = animated
    head, sections = engine.render(source, request)
    state.setdefault("bytes", []).append(sum(len(x) for x in sections))
    if "compositeAbi" not in head:
        state.setdefault("fallbacks", []).append(head.get("compositeFallback") or head.get("error"))
        return
    state["shaders"] = head.get("shaderVersion", 0)
    for raster in head.get("rasters", []):
        if "bytesSection" in raster:
            state["pixelRasters"] = state.get("pixelRasters", 0) + 1
            state["canvasBytes"] = raster["width"] * raster["height"] * 4
            data = bytearray(sections[raster["bytesSection"]])
        else:
            data = bytearray(sections[raster["pixelsSection"]])
        textures[raster["id"]] = (raster["width"], raster["height"], data)
    for update in head.get("pixelUpdates", []):
        state["updates"] = state.get("updates", 0) + 1
        w, h, data = textures[update["id"]]
        part, uw = sections[update["bytesSection"]], update["width"]
        for row in range(update["height"]):
            at = 4 * ((update["y"] + row) * w + update["x"])
            data[at:at + 4 * uw] = part[4 * uw * row:4 * uw * (row + 1)]
    for gone in head.get("release", []):
        textures.pop(gone, None)
    ops = sections[head["compositeSection"]]
    state["frame"] = (head["width"], head["height"],
                      [struct.unpack_from("<II7f", ops, 64 * k) for k in range(head["compositeOps"])])
    state["composites"] = state.get("composites", 0) + 1


def compose(state):
    """The picture of the last composite frame: each op's texture over white, sampled at the
    nearest texel (axis-aligned ops; premultiplied source over)."""
    width, height, ops = state["frame"]
    out = bytearray(b"\xff" * (width * height * 4))
    for _, raster, a, b, c, d, e, f, opacity in ops:
        tw, th, tex = state["textures"][raster]
        for y in range(max(0, int(f)), min(height, int(f + d * th + 0.999))):
            v = int((y + 0.5 - f) / d)
            if not 0 <= v < th:
                continue
            for x in range(max(0, int(e)), min(width, int(e + a * tw + 0.999))):
                u = int((x + 0.5 - e) / a)
                if not 0 <= u < tw:
                    continue
                k = 4 * (v * tw + u)
                sa = tex[k + 3] * opacity / 255
                if sa <= 0:
                    continue
                o = 4 * (y * width + x)
                for ch in range(3):
                    out[o + ch] = min(255, round(tex[k + ch] * opacity + out[o + ch] * (1 - sa)))
    return bytes(out)


def differ(a, b):
    """Share of pixels whose RGB differs by more than 16 levels in a channel."""
    n = len(a) // 4
    bad = sum(1 for i in range(n) if max(abs(a[4 * i + c] - b[4 * i + c]) for c in range(3)) > 16)
    return bad / max(1, n)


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

    # the families of the bundled fonts loaded before the scripts start, over all pages of this
    # run: one library holds a font once, so a later page loads only what the earlier did not
    families = []
    logs, errors, share, gpu_turns, error = run_page(
        args.lib, (OFFLINE / "index.html").read_bytes(), OFFLINE, "foafnaut://offline", 2000,
        out=out / "offline-2000.png" if out else None, fonts=families)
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

    with tempfile.TemporaryDirectory() as tmp:
        logs, errors, share, _, error = run_page(
            args.lib, EMOJI.encode(), Path(tmp), "https://example.org/emoji.html", 200,
            out=out / "emoji-200.png" if out else None, fonts=families)
    line = next((l for l in logs if l.startswith("emoji ")), None)
    check("the emoji page runs", line is not None and not errors and not error,
          "; ".join(errors[:2]) or error or "")
    got = json.loads(line[len("emoji "):]) if line else {}
    check("the bundled fonts loaded before the scripts start include a colour emoji face",
          any(f.startswith("Noto Color Emoji") for f in families), ", ".join(families))
    dino, tofu = got.get("dino", [0, 0, 0]), got.get("tofu", [0, 0, 0])
    note, note_tofu = got.get("note", [0, 0, 0]), got.get("noteTofu", [0, 0, 0])
    # Particle Rex's own test (`makeSprite`): more than 8 coloured pixels is a colour glyph
    check("canvas fillText draws U+1F996 in colour (getImageData)", dino[1] > 8,
          f"{dino[0]} drawn, {dino[1]} coloured")
    check("canvas fillText draws U+266A from a face that has it, not the missing glyph",
          note[0] > 40 and note[2] != note_tofu[2], f"{note[0]} drawn; sum {note[2]} against {note_tofu[2]}")
    check("canvas measureText of U+1F996 has a width", (got.get("width") or 0) > 20, str(got.get("width")))

    # Contract 9.11 (issue 1502): the game's canvas as a kept pixel raster, at scale 1 (the CPU
    # compose of this test is Python): the first composite frame makes the canvas texture from its
    # bytes, later frames send only the drawn rectangle, and the composed picture is the plain one.
    state = {}
    run_page(args.lib, (OFFLINE / "index.html").read_bytes(), OFFLINE, "foafnaut://offline", 2048,
             scale=1, composite=state)
    check("canvas page frames are composite frames", state.get("composites", 0) >= 6 and not state.get("fallbacks"),
          f"{state.get('composites', 0)} composite, fallbacks {state.get('fallbacks')}")
    check("the game's canvas texture is made once from its bytes",
          state.get("pixelRasters") == 1, f"{state.get('pixelRasters')} pixel rasters")
    if "frame" in state and "plain" in state:
        w, h, plain = state["plain"]
        picture = compose(state)
        if out is not None:
            write_png(out / "offline-composite-2048.png", w, h, picture)
        share = differ(picture, plain)
        check("the composed canvas page is the plain frame", share < 0.01,
              f"{share * 100:.3f}% of pixels differ by more than 16 levels, maximum 1%")
    moving = {}
    with tempfile.TemporaryDirectory() as tmp:
        run_page(args.lib, MOVING.encode(), Path(tmp), "https://example.org/moving.html", 2048,
                 scale=1, composite=moving)
    check("a canvas drawn in each frame is sent as rectangles after its first frame",
          moving.get("pixelRasters") == 1 and moving.get("updates", 0) >= 6 and not moving.get("fallbacks"),
          f"{moving.get('pixelRasters')} pixel rasters, {moving.get('updates', 0)} updates, "
          f"fallbacks {moving.get('fallbacks')}")
    if "frame" in moving and "plain" in moving:
        w, h, plain = moving["plain"]
        share = differ(compose(moving), plain)
        check("the composed moving canvas page is the plain frame", share < 0.01,
              f"{share * 100:.3f}% of pixels differ by more than 16 levels, maximum 1%")
    sizes = state.get("bytes", [])
    # The game fills its whole canvas in each frame (`drawSky`), so its drawn rectangle is the
    # canvas: a later frame carries at most one copy of the canvas bytes and no scene of it.
    check("a composite canvas frame after the first carries at most the canvas bytes and 64 KiB",
          len(sizes) > 2 and max(sizes[1:]) <= state.get("canvasBytes", 0) + 65536,
          f"bytes per frame {sizes}; canvas {state.get('canvasBytes')}")

    print(f"{sum(results)} pass, {len(results) - sum(results)} fail (out of {len(results)})")
    return 0 if all(results) else 1


if __name__ == "__main__":
    sys.exit(main())
