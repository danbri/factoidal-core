#!/usr/bin/env python3
"""Linux check of one Foafnaut portfolio page (issue
https://github.com/danbri/factoidal-core/issues/1570; record
docs/designissues/2026-12-09-portfolio.md, section 5).

    portfolio-check.py --native-engine LIB --demo ID [--out DIR] [--chrome] [--record]

Draws pages/portfolio/ID.html with the native engine (tools/layout-diff/ours-capture.ts) at a
desktop width (1000 CSS px) and a phone width (390 CSS px, scale 3), then checks: the first
screen has at least 3 colours that each cover 0.5% of it (not blank), the page's scripts
reported no error, and the page drew at least 10 elements. With --chrome it also captures the
page in Chromium (tools/layout-diff/chrome-capture.mjs) and runs tools/layout-diff.py compare.
With --record it writes the result into pages/portfolio/evidence.json (update-capture, and
update-layout with --chrome). The engine commit comes from BUILD-INFO.json beside LIB.
Exit 0 when the check passes. Needs deno on PATH.
"""
import argparse, collections, json, subprocess, sys, tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PAGES = ROOT / "labs/demos/foafnaut/pages/portfolio"
VARIANTS = [
    {"name": "desktop", "width": 1000, "height": 800, "scale": 1, "text": 100},
    {"name": "phone", "width": 390, "height": 844, "scale": 3, "text": 100, "mobile": True},
]


def colours(png):
    from PIL import Image
    im = Image.open(png).convert("RGB")
    im = im.resize((max(1, im.width // 4), max(1, im.height // 4)))
    counts = collections.Counter((r // 16, g // 16, b // 16) for r, g, b in im.getdata())
    n = im.width * im.height
    return sum(1 for c in counts.values() if c >= 0.005 * n)


def engine_commit(lib):
    info = Path(lib).resolve().parent / "BUILD-INFO.json"
    if info.exists():
        return json.loads(info.read_text()).get("commitFull", "unknown")
    return "unknown"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--native-engine", required=True)
    ap.add_argument("--demo", required=True)
    ap.add_argument("--out")
    ap.add_argument("--chrome", action="store_true")
    ap.add_argument("--record", action="store_true")
    a = ap.parse_args()
    page = PAGES / f"{a.demo}.html"
    if not page.exists():
        sys.exit(f"{page}: no such page")
    out = Path(a.out or tempfile.mkdtemp(prefix="portfolio-"))
    ours = out / "ours"
    cmd = ["deno", "run", "-A", "--unstable-ffi", str(ROOT / "tools/layout-diff/ours-capture.ts"),
           "--native-engine", a.native_engine, "--page", a.demo, "--url", page.as_uri(),
           "--variants", json.dumps(VARIANTS), "--out", str(ours)]
    run = subprocess.run(cmd, capture_output=True, text=True, timeout=600)
    lines = [json.loads(l) for l in run.stdout.splitlines() if l.startswith("{")]
    result = {"demo": a.demo, "engine_commit": engine_commit(a.native_engine), "variants": {}, "pass": True}
    if run.returncode != 0 or len(lines) != len(VARIANTS):
        print(run.stdout, run.stderr, file=sys.stderr)
        result["pass"] = False
    for line in lines:
        v = line["variant"]
        png = ours / a.demo / v / "screenshot.png"
        boxes = json.loads((ours / a.demo / v / "boxes.json").read_text())
        c = colours(png) if png.exists() else 0
        errs = boxes.get("scriptErrors", [])
        ok = c >= 3 and line.get("errors", 1) == 0 and line.get("elements", 0) >= 10
        result["variants"][v] = {"colours": c, "elements": line.get("elements"), "script_errors": errs, "pass": ok}
        result["pass"] = result["pass"] and ok
    if a.chrome:
        manifest = out / "pages.json"
        manifest.write_text(json.dumps({"variants": VARIANTS, "pages": [
            {"id": a.demo, "file": str(page.relative_to(ROOT)), "variants": [v["name"] for v in VARIANTS]}]}))
        ref = out / "chrome"
        subprocess.run(["node", str(ROOT / "tools/layout-diff/chrome-capture.mjs"), "--pages", str(manifest),
                        "--snapshots", str(out), "--out", str(ref)], check=True, timeout=600)
        subprocess.run([sys.executable, str(ROOT / "tools/layout-diff.py"), "compare", "--ref", str(ref),
                        "--ours", str(ours), "--out", str(out / "diff")], check=True, timeout=600)
        result["layout_summary"] = str(out / "diff/summary.json")
    print(json.dumps(result, indent=1))
    if a.record:
        rec = out / "capture.json"
        rec.write_text(json.dumps({k: v for k, v in result.items() if k != "layout_summary"}))
        ev = [sys.executable, str(ROOT / "tools/portfolio-evidence.py")]
        subprocess.run(ev + ["update-capture", "--demo", a.demo, "--capture-json", str(rec)], check=True)
        if a.chrome:
            subprocess.run(ev + ["update-layout", "--demo", a.demo, "--summary", result["layout_summary"]], check=True)
    return 0 if result["pass"] else 1


if __name__ == "__main__":
    sys.exit(main())
