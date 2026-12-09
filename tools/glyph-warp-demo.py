#!/usr/bin/env python3
"""Glyph warp demo frames (issue https://github.com/danbri/factoidal-core/issues/1562): a page of
the pages folder, drawn by the Foafnaut engine with every glyph of its text pulled towards a point
that moves on a path of sin and cos of time (render request field `glyphWarp`,
`labs/demos/foafnaut/WebGlyphWarp.lean`).

    python3 tools/glyph-warp-demo.py --lib labs/demos/foafnaut/.build/web-render/engines/libweb-render.so \
        --page portfolio.html --out warp.gif [--frames 48] [--size 600x800] [--strength 0.9] [--radius 90]

The page is laid out once; each frame is one render call with a new `glyphWarp` (CPU pixels). The
output is an animated GIF (needs Pillow) and, with --png DIR, the frames as PNG files. Each frame
also prints its render time and the share of pixels that differ from the frame with no warp.
"""
import argparse
import math
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PAGES = ROOT / "labs/demos/foafnaut/pages"
sys.path.insert(0, str(ROOT / "tools/ios"))
import test_offline_page_draws as host  # noqa: E402


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lib", required=True)
    ap.add_argument("--page", default="portfolio.html")
    ap.add_argument("--out", default="warp.gif")
    ap.add_argument("--png")
    ap.add_argument("--frames", type=int, default=48)
    ap.add_argument("--size", default="600x800")
    ap.add_argument("--strength", type=float, default=0.9)
    ap.add_argument("--radius", type=float, default=90.0)
    ap.add_argument("--swirl", type=float, default=0.0, help="radians at the centre, times sin(t)")
    ap.add_argument("--waves", type=float, default=0.0, help="lobes around the centre")
    ap.add_argument("--wave-amp", type=float, default=0.0)
    ap.add_argument("--noise-amp", type=float, default=0.0)
    ap.add_argument("--noise-scale", type=float, default=40.0)
    ap.add_argument("--mode", type=int, default=0, help="0 point field, 1 contours, 2 segments")
    ap.add_argument("--spread", type=float, default=0.0)
    ap.add_argument("--spin", type=float, default=0.0)
    ap.add_argument("--hue", type=float, default=0.0)
    ap.add_argument("--weight", type=float, default=0.0)
    ap.add_argument("--file", help="an HTML file to draw in place of --page")
    ap.add_argument("--y-centre", type=float, default=0.35, help="centre of the path, share of the height")
    ap.add_argument("--y-amp", type=float, default=0.25, help="half the path's height, share of the height")
    args = ap.parse_args()
    width, height = (int(v) for v in args.size.split("x"))
    path = Path(args.file) if args.file else PAGES / args.page
    source = path.read_bytes()
    url = "https://danbri.github.io/factoidal/web/hub/foafnaut/pages/" + args.page
    engine = host.Engine(args.lib, width, height)
    frames = []
    try:
        layout = {"url": url, "liberal": True}
        inspection = engine.call(source, {"op": "inspect", "url": url, "webFontHint": True})
        sheets = []
        for sheet in inspection.get("stylesheets", []):
            name = sheet["url"].rsplit("/", 1)[-1]
            if (PAGES / name).is_file():
                sheets.append({"nodeId": sheet["nodeId"], "url": sheet["url"], "source": (PAGES / name).read_text()})
        layout["resources"] = sheets
        layout["zoomUnit"] = 100
        engine.bundled_fonts(source, layout)
        base = dict(layout, op="render", cpu=True, checks=False)
        head, sections = engine.render(source, base)
        plain = sections[head["pixelsSection"]]
        for k in range(args.frames):
            t = 2 * math.pi * k / args.frames
            # a Lissajous path over the upper part of the page
            x = width * (0.5 + 0.35 * math.sin(t))
            y = height * (args.y_centre + args.y_amp * math.sin(2 * t))
            seconds = 4.0 * k / args.frames
            warp = {"x": round(x, 2), "y": round(y, 2), "strength": args.strength, "radius": args.radius,
                    "swirl": round(args.swirl * math.sin(t), 4), "waves": args.waves, "waveAmp": args.wave_amp,
                    "waveSpeed": 3.0, "noiseAmp": args.noise_amp, "noiseScale": args.noise_scale,
                    "noiseSpeed": 0.8, "t": round(seconds, 4), "mode": args.mode, "spread": args.spread,
                    "spin": args.spin, "hue": args.hue, "weight": args.weight}
            start = time.perf_counter()
            head, sections = engine.render(source, dict(base, glyphWarp=warp))
            ms = (time.perf_counter() - start) * 1000
            if "pixelsSection" not in head:
                sys.exit("no pixels: " + str(head.get("error")))
            pixels = sections[head["pixelsSection"]]
            w, h = head.get("width", width), head.get("height", height)
            n = len(pixels) // 4
            moved = sum(1 for i in range(0, len(pixels), 64) if pixels[i:i + 3] != plain[i:i + 3]) / max(1, n // 16)
            print(f"frame {k:3d} centre ({x:6.1f}, {y:6.1f}) render {ms:7.1f} ms, pixels changed {moved * 100:5.1f}%", flush=True)
            frames.append((w, h, bytes(pixels), x, y))
    finally:
        engine.close()
    if args.png:
        Path(args.png).mkdir(parents=True, exist_ok=True)
        for k, (w, h, px, _, _) in enumerate(frames):
            host.write_png(Path(args.png) / f"warp-{k:03d}.png", w, h, px)
    try:
        from PIL import Image, ImageDraw
    except ImportError:
        print("Pillow is not installed: no GIF written")
        return 0
    images = []
    for w, h, px, x, y in frames:
        im = Image.frombytes("RGBA", (w, h), px).convert("RGB")
        ImageDraw.Draw(im).ellipse((x - 4, y - 4, x + 4, y + 4), fill=(200, 30, 60))
        images.append(im.quantize(colors=128))
    images[0].save(args.out, save_all=True, append_images=images[1:], duration=60, loop=0)
    print(f"wrote {args.out}: {len(images)} frames")
    return 0


if __name__ == "__main__":
    sys.exit(main())
