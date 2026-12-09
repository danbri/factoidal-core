#!/usr/bin/env python3
"""Linux check of one Foafnaut portfolio page (issue
https://github.com/danbri/factoidal-core/issues/1570; record
docs/designissues/2026-12-09-portfolio.md, section 5).

    portfolio-check.py --native-engine LIB --demo ID [--out DIR] [--chrome] [--record]

Draws pages/portfolio/ID.html with the native engine (tools/layout-diff/ours-capture.ts) at a
desktop width (1000 CSS px) and a phone width (390 CSS px), scale 1, with a 4,000 px viewport (the engine allows 4,096) so that the
picture holds the whole page, then checks: the first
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
    {"name": "desktop", "width": 1000, "height": 4000, "scale": 1, "text": 100},
    {"name": "phone", "width": 390, "height": 4000, "scale": 1, "text": 100, "mobile": True},
]


def colours(png):
    from PIL import Image
    im = Image.open(png).convert("RGB")
    im = im.resize((max(1, im.width // 4), max(1, im.height // 4)))
    counts = collections.Counter((r // 16, g // 16, b // 16) for r, g, b in im.getdata())
    n = im.width * im.height
    return sum(1 for c in counts.values() if c >= 0.005 * n)


def pictures(out, demo):
    """img/DEMO-VARIANT.png: ours and Chrome side by side, 380 px each. (The owner, 2026-12-09: no
    numbers on the pages, show things working; the boxes that differ are listed in the record.)"""
    from PIL import Image, ImageChops
    dest = PAGES / "img"
    dest.mkdir(exist_ok=True)
    for v in VARIANTS:
        a = Image.open(out / "ours" / demo / v["name"] / "screenshot.png").convert("RGB")
        b = Image.open(out / "chrome" / demo / v["name"] / "screenshot.png").convert("RGB")
        w, h = min(a.width, b.width), min(a.height, b.height)
        # Crop at the element with id "compare-end" (the pictures section, so a picture does not hold
        # itself), else at the end of the content (rows of more than one colour) in either picture.
        def end(side, im):
            boxes = json.loads((out / side / demo / v["name"] / "boxes.json").read_text())
            for e in boxes["elements"]:
                if e.get("id") == "compare-end":
                    return int(e["y"] * v["scale"])
            for y in range(h - 1, 0, -8):
                row = im.crop((0, y, w, y + 1)).getcolors(w)
                if row and len(row) > 1:
                    return y + 16
            return h
        h = min(h, max(end("ours", a), end("chrome", b)))
        a, b = a.crop((0, 0, w, h)), b.crop((0, 0, w, h))
        # The third panel: Chrome's picture, faded, with a red outline on each box of ours whose width or
        # height differs from Chrome's box of the same element by more than 4 CSS px (the measure of the
        # claim; elements joined by path, as tools/layout-diff.py does). Pixels are not compared: the
        # two engines rasterise glyphs differently, so every line of text would differ.
        from PIL import ImageDraw
        def boxes(side):
            data = json.loads((out / side / demo / v["name"] / "boxes.json").read_text())
            return {e["path"]: e for e in data["elements"]}
        ref, ours_b = boxes("chrome"), boxes("ours")
        d = Image.blend(b, Image.new("RGB", b.size, "white"), 0.55)
        draw = ImageDraw.Draw(d)
        k = v["scale"]
        for path, r in ref.items():
            o = ours_b.get(path)
            if path in ("html", "html/body[0]") or r["w"] <= 0 or r["h"] <= 0 or r.get("visibility") == "hidden" or o is None:
                continue
            if abs(o["w"] - r["w"]) > 4 or abs(o["h"] - r["h"]) > 4:
                x0, y0 = o["x"] * k, o["y"] * k
                if y0 < h:
                    draw.rectangle([x0, y0, x0 + max(1, o["w"] * k), y0 + max(1, o["h"] * k)], outline=(220, 30, 30), width=3)
        pw = 380
        ph = round(h * pw / w)
        sheet = Image.new("RGB", (pw * 2 + 10, ph), "white")
        for k, im in enumerate((a, b)):
            sheet.paste(im.resize((pw, ph), Image.LANCZOS), (k * (pw + 10), 0))
        sheet = sheet.convert("P", palette=Image.ADAPTIVE, colors=128)
        sheet.save(dest / f"{demo}-{v['name']}.png", optimize=True)


def text_runs(out, demo):
    """Text runs: each span that is the child of a p of class "text". For each variant, the runs whose
    width and height are within 4 CSS px of Chrome's, and the language of those that are not."""
    res = {}
    for v in VARIANTS:
        def load(side):
            data = json.loads((out / side / demo / v["name"] / "boxes.json").read_text())
            return {e["path"]: e for e in data["elements"]}
        ref, ours = load("chrome"), load("ours")
        n, ok, bad = 0, 0, []
        for path, r in ref.items():
            parent = ref.get(path.rsplit("/", 1)[0])
            if r["tag"] != "span" or not parent or parent.get("cls") != "text":
                continue
            n += 1
            o = ours.get(path)
            if o and abs(o["w"] - r["w"]) <= 4 and abs(o["h"] - r["h"]) <= 4:
                ok += 1
            else:
                bad.append({"path": path, "ref": [r["w"], r["h"]], "ours": [o["w"], o["h"]] if o else None})
        res[v["name"]] = {"runs": n, "agree": ok, "differ": bad}
    return res


def drawings(out, demo):
    """Each svg element inside a div of class "art": the share of its pixels (inside Chrome's box of the
    svg, at the variant's scale) whose colour differs by more than 32 levels (largest channel) from
    every pixel within 1 px in Chrome's picture. Anti-aliased edges of the two rasterisers differ
    by less than that or within 1 px; a missing, moved or recoloured shape does not."""
    from PIL import Image, ImageChops
    res = {}
    for v in VARIANTS:
        def load(side):
            data = json.loads((out / side / demo / v["name"] / "boxes.json").read_text())
            return {e["path"]: e for e in data["elements"]}
        ref, ours = load("chrome"), load("ours")
        a = Image.open(out / "ours" / demo / v["name"] / "screenshot.png").convert("RGB")
        b = Image.open(out / "chrome" / demo / v["name"] / "screenshot.png").convert("RGB")
        k = v["scale"]
        items = []
        for path, r in ref.items():
            parent = ref.get(path.rsplit("/", 1)[0])
            if r["tag"] != "svg" or not parent or parent.get("cls") != "art":
                continue
            o = ours.get(path)
            box = (int(r["x"] * k), int(r["y"] * k), int((r["x"] + r["w"]) * k), int((r["y"] + r["h"]) * k))
            if o is None or abs(o["y"] - r["y"]) > 4 or abs(o["x"] - r["x"]) > 4:
                items.append({"path": path, "share": None, "note": "box moved"})
                continue
            ca, cb = a.crop(box), b.crop(box)
            diff = None
            for dx in (-1, 0, 1):
                for dy in (-1, 0, 1):
                    d1 = ImageChops.difference(ca, ImageChops.offset(cb, dx, dy))
                    r1, g1, b1 = d1.split()
                    m = ImageChops.lighter(ImageChops.lighter(r1, g1), b1)
                    diff = m if diff is None else ImageChops.darker(diff, m)
            bad = sum(1 for c in diff.getdata() if c > 32)
            items.append({"path": path, "share": bad / max(1, ca.width * ca.height), "pixels": ca.width * ca.height})
        res[v["name"]] = items
    return res


def answers(out, demo):
    """The texts of the elements marked data-capture-text (boxes.js), ours against Chrome's."""
    res = {}
    for v in VARIANTS:
        o = json.loads((out / "ours" / demo / v["name"] / "boxes.json").read_text()).get("texts", {})
        c = json.loads((out / "chrome" / demo / v["name"] / "boxes.json").read_text()).get("texts", {})
        res[v["name"]] = {"n": len(c), "same": sum(1 for k in c if o.get(k) == c[k]),
                          "chrome": c, "ours": o}
    return res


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
    xml = PAGES / f"{a.demo}.xml"
    out = Path(a.out or tempfile.mkdtemp(prefix="portfolio-"))
    ours = out / "ours"
    drawn = page
    if xml.exists():
        # An XML page: the engine runs its stylesheet (tools/portfolio-xslt.ts), and the HTML result
        # is drawn beside copies of the style sheet and pictures. Chrome opens the XML file itself.
        import shutil
        site = out / "site"
        shutil.copytree(PAGES, site, dirs_exist_ok=True)
        drawn = site / f"{a.demo}.html"
        subprocess.run(["deno", "run", "-A", "--unstable-ffi", str(ROOT / "tools/portfolio-xslt.ts"), "--native-engine",
                        a.native_engine, "--xml", str(xml), "--out", str(drawn)], check=True, timeout=600)
        page = xml
    elif not page.exists():
        sys.exit(f"{page}: no such page")
    cmd = ["deno", "run", "-A", "--unstable-ffi", str(ROOT / "tools/layout-diff/ours-capture.ts"),
           "--native-engine", a.native_engine, "--page", a.demo, "--url", drawn.as_uri(),
           "--variants", json.dumps(VARIANTS), "--out", str(ours)]
    run = subprocess.run(cmd, capture_output=True, text=True, timeout=600)
    lines = [json.loads(l) for l in run.stdout.splitlines() if l.startswith("{")]
    result = {"demo": a.demo, "engine_commit": engine_commit(a.native_engine), "variants": {}, "pass": True}
    if run.returncode != 0 or len(lines) != len(VARIANTS):
        print(run.stdout, run.stderr, file=sys.stderr)
        result["pass"] = False
    for line in lines:
        v = line["variant"]
        if "error" in line:
            result["variants"][v] = {"error": line["error"], "pass": False}
            result["pass"] = False
            continue
        png = ours / a.demo / v / "screenshot.png"
        boxes = json.loads((ours / a.demo / v / "boxes.json").read_text())
        c = colours(png) if png.exists() else 0
        errs = boxes.get("scriptErrors", [])
        ok = c >= 3 and line.get("errors", 1) == 0 and line.get("elements", 0) >= 10
        result["variants"][v] = {"colours": c, "elements": line.get("elements"), "script_errors": errs, "pass": ok}
        result["pass"] = result["pass"] and ok
    if a.chrome and xml.exists():
        manifest = out / "pages.json"
        manifest.write_text(json.dumps({"variants": VARIANTS[:1], "pages": [
            {"id": a.demo, "file": str(xml.relative_to(ROOT)), "variants": [VARIANTS[0]["name"]]}]}))
        ref = out / "chrome"
        subprocess.run(["node", str(ROOT / "tools/layout-diff/chrome-capture.mjs"), "--pages", str(manifest),
                        "--snapshots", str(out), "--out", str(ref), "--no-hinting"], check=True, timeout=600)
        cb = json.loads((ref / a.demo / VARIANTS[0]["name"] / "boxes.json").read_text())
        made = any(e["tag"] == "h1" for e in cb["elements"]) and any(e["tag"] == "table" for e in cb["elements"])
        result["chrome_version"] = cb["renderer"].split(" ", 1)[1]
        result["chrome_result"] = ("Chrome ran the stylesheet." if made else
                                   "Chrome did not make the page (no heading and no table in its document).")
        from PIL import Image
        im = Image.open(ref / a.demo / VARIANTS[0]["name"] / "screenshot.png").convert("RGB").crop((0, 0, 1000, 500))
        if a.record:
            im.resize((760, 380), Image.LANCZOS).save(PAGES / "img" / f"{a.demo}-chrome.png", optimize=True)
    elif a.chrome:
        manifest = out / "pages.json"
        manifest.write_text(json.dumps({"variants": VARIANTS, "pages": [
            {"id": a.demo, "file": str(page.relative_to(ROOT)), "variants": [v["name"] for v in VARIANTS]}]}))
        ref = out / "chrome"
        subprocess.run(["node", str(ROOT / "tools/layout-diff/chrome-capture.mjs"), "--pages", str(manifest),
                        "--snapshots", str(out), "--out", str(ref), "--no-hinting"], check=True, timeout=600)
        subprocess.run([sys.executable, str(ROOT / "tools/layout-diff.py"), "compare", "--ref", str(ref),
                        "--ours", str(ours), "--out", str(out / "diff")], check=True, timeout=600)
        result["layout_summary"] = str(out / "diff/summary.json")
        result["runs"] = text_runs(out, a.demo)
        result["drawings"] = drawings(out, a.demo)
        result["answers"] = answers(out, a.demo)
    if "evidence:sparql-claim" in page.read_text():
        # Page 3b: the engine's SPARQL answers against rdflib, and the picture of foafnaut://sparql.
        sp = out / "sparql"
        subprocess.run(["deno", "run", "-A", "--unstable-ffi", str(ROOT / "tools/portfolio-sparql.ts"), "--native-engine",
                        a.native_engine, "--out", str(sp)], check=True, timeout=600)
        cmp = subprocess.run([sys.executable, str(ROOT / "tools/portfolio-sparql-check.py"), str(sp / "sparql.json")],
                             check=True, capture_output=True, text=True, timeout=600)
        res = json.loads(cmp.stdout)
        data = json.loads((sp / "sparql.json").read_text())
        for q, ex in zip(res["queries"], data["examples"]):
            q["query"] = ex["query"]
        result["sparql"] = res
        result["pass"] = result["pass"] and all(q["same"] for q in res["queries"])
        pv = [{"name": "desktop", "width": 1000, "height": 1500, "scale": 1, "text": 100}]
        subprocess.run(["deno", "run", "-A", "--unstable-ffi", str(ROOT / "tools/layout-diff/ours-capture.ts"),
                        "--native-engine", a.native_engine, "--page", "sparql-page", "--url", (sp / "sparql-page.html").as_uri(),
                        "--variants", json.dumps(pv), "--out", str(sp / "cap")], check=True, timeout=600)
        if a.record:
            from PIL import Image
            im = Image.open(sp / "cap" / "sparql-page" / "desktop" / "screenshot.png").convert("RGB")
            im.resize((760, round(im.height * 760 / im.width)), Image.LANCZOS).convert(
                "P", palette=Image.ADAPTIVE, colors=128).save(PAGES / "img" / f"{a.demo}-page.png", optimize=True)
    print(json.dumps(result, indent=1))
    if a.record:
        rec = out / "capture.json"
        rec.write_text(json.dumps({k: v for k, v in result.items() if k != "layout_summary"}))
        ev = [sys.executable, str(ROOT / "tools/portfolio-evidence.py")]
        subprocess.run(ev + ["update-capture", "--demo", a.demo, "--capture-json", str(rec)], check=True)
        if a.chrome and f"evidence:layout-pictures-{a.demo}" in page.read_text():
            pictures(out, a.demo)
            subprocess.run(ev + ["update-layout", "--demo", a.demo, "--summary", result["layout_summary"]], check=True)
    return 0 if result["pass"] else 1


if __name__ == "__main__":
    sys.exit(main())
