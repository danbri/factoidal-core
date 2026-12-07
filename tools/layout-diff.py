#!/usr/bin/env python3
"""Layout differential: Foafnaut's layout and pixels against a reference browser (issue 1473).

    layout-diff.py compare --ref CAPTURE_DIR --ours CAPTURE_DIR --out DIR [--tol 4] [--threshold 32] [--no-ssim]
    layout-diff.py run --native-engine LIB --snapshots REALPAGES_DIR --out DIR [--only id,id]
                       [--variants a,b] [--ref CAPTURE_DIR] [--jobs 2]

Capture format (tools/layout-diff/CAPTURE.md): CAPTURE_DIR/<page>/<variant>/screenshot.png (the
first screen in device px) and boxes.json (tools/layout-diff/boxes.js: every element's
getBoundingClientRect in CSS px in document coordinates, its path, display, visibility and
position, plus scrollWidth and scrollHeight). Producers: chrome-capture.mjs (Chromium on Linux),
tools/ios/safari-capture.py (Mobile Safari on the Mac), ours-capture.ts (Foafnaut). The reference
is replaceable: compare reads any two capture directories.

What is compared, for each (page, variant) present in both directories:
- Boxes. Elements are joined by path (names from the root with the index among siblings of the
  same name). An element of the reference is drawn when its box has width and height above 0 and
  its visibility is not hidden. It agrees when the element of the same path has each of x, y,
  width, height within --tol CSS px. box agreement = agreeing / drawn in the reference.
  Each element that does not agree gets a class (CLASSES below); an element is a first
  mismatch when its parent agrees, so a shift that only follows from a mismatch above is not
  counted again (origins: see compare_boxes). size agreement = drawn elements whose width and
  height agree within --tol, whatever their position. The classes are ranked by origins.
- Pixels. The two first screens at the variant's scale (the smaller size where they differ): the
  share of pixels whose largest channel difference is above --threshold, and the longest row of
  such pixels; and the survey's layout similarity (realpages/visual.ts, SSIM at 1/16).
Output: DIR/<page>/<variant>.json, DIR/summary.json, DIR/summary.md.
"""
import argparse, collections, json, os, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)

CLASSES = {
    "shown-hidden-in-ref": "drawn by us, not drawn by the reference (display:none, visibility:hidden or 0x0 there)",
    "hidden-shown-in-ref": "drawn by the reference, 0x0 or hidden in ours",
    "absent": "the path is not in our tree (the DOM differs: parser or script)",
    "size-and-position": "both the size and the position differ",
    "width": "width differs, position agrees",
    "height": "height differs, position and width agree",
    "position-y": "size agrees, vertical position differs",
    "position-x": "size agrees, horizontal position differs",
}


def drawn(e):
    """Drawn: a box above 0x0, visibility not hidden, and not content of a closed <details>
    (boxes.js closedDetails: Chromium lays such content out for a script that asks)."""
    return (e is not None and e.get("w", 0) > 0 and e.get("h", 0) > 0 and e.get("visibility") not in ("hidden", "collapse")
            and not e.get("closedDetails"))


def classify(r, o, tol):
    """The class of a reference element r against our element o (None when they agree)."""
    if o is None:
        return "absent" if drawn(r) else None
    rd, od = drawn(r), drawn(o)
    if not rd and not od:
        return None
    if not rd and od:
        return "shown-hidden-in-ref"
    if rd and not od:
        return "hidden-shown-in-ref"
    dx, dy = abs(r["x"] - o["x"]), abs(r["y"] - o["y"])
    dw, dh = abs(r["w"] - o["w"]), abs(r["h"] - o["h"])
    pos, size = dx > tol or dy > tol, dw > tol or dh > tol
    if not pos and not size:
        return None
    if pos and size:
        return "size-and-position"
    if size:
        return "width" if dw > tol else "height"
    return "position-y" if dy > tol else "position-x"


def compare_boxes(ref, ours, tol):
    rmap = {e["path"]: e for e in ref.get("elements", [])}
    omap = {e["path"]: e for e in ours.get("elements", [])}
    drawn_ref = [e for e in ref.get("elements", []) if drawn(e)]
    status = {path: classify(r, omap.get(path), tol) for path, r in rmap.items()}
    children = collections.defaultdict(list)
    for path in rmap:
        if "/" in path:
            children[path.rsplit("/", 1)[0]].append(path)

    def size_ok(path):
        r, o = rmap[path], omap.get(path)
        return drawn(r) and drawn(o) and abs(r["w"] - o["w"]) <= tol and abs(r["h"] - o["h"]) <= tol

    agree = sum(1 for e in drawn_ref if status[e["path"]] is None)
    size_agree = sum(1 for e in drawn_ref if size_ok(e["path"]))
    # Origins: the mismatches that are not a consequence of another one. A shown/hidden/absent
    # element is an origin when its parent is not in the same state. A size mismatch is an origin
    # when every child that both renderers draw has the size of the reference (the difference
    # starts in this box, not in a child). A position-only mismatch is an origin when the parent
    # agrees in position and size and no earlier sibling has another size or position.
    origin = collections.Counter()
    firsts = []
    for path, cls in status.items():
        if cls is None:
            continue
        parent = path.rsplit("/", 1)[0] if "/" in path else None
        pcls = status.get(parent) if parent else None
        if cls in ("shown-hidden-in-ref", "hidden-shown-in-ref", "absent"):
            is_origin = pcls != cls
        elif cls in ("width", "height", "size-and-position"):
            is_origin = all(size_ok(c) for c in children.get(path, []) if drawn(rmap[c]) and drawn(omap.get(c)))
        else:
            sibs = children.get(parent, []) if parent else []
            earlier = sibs[:sibs.index(path)] if path in sibs else []
            is_origin = pcls is None and all(status[c] is None or not drawn(rmap[c]) for c in earlier)
        if not is_origin:
            continue
        origin[cls] += 1
        r, o = rmap[path], omap.get(path)
        err = 0.0 if o is None else max(abs(r["x"] - o["x"]), abs(r["y"] - o["y"]), abs(r["w"] - o["w"]), abs(r["h"] - o["h"]))
        area = max(r.get("w", 0) * r.get("h", 0), (o or {}).get("w", 0) * (o or {}).get("h", 0))
        firsts.append({"path": path, "class": cls, "tag": r.get("tag"), "id": r.get("id"), "cls": r.get("cls"),
                       "ref": [r.get(k) for k in ("x", "y", "w", "h")] + [r.get("display")],
                       "ours": None if o is None else [o.get(k) for k in ("x", "y", "w", "h")] + [o.get("display")],
                       "score": round(area ** 0.5 + err, 1)})
    firsts.sort(key=lambda m: -m["score"])
    shown = [m for m in firsts if m["class"] == "shown-hidden-in-ref"]
    by_display = collections.Counter(f"{m['class']}:{m['ref'][4]}" for m in firsts)
    return {
        "elements_ref": len(rmap), "elements_ours": len(omap), "drawn_ref": len(drawn_ref),
        "joined": sum(1 for p in rmap if p in omap), "agree": agree,
        "box_agreement": round(agree / len(drawn_ref), 4) if drawn_ref else None,
        "size_agreement": round(size_agree / len(drawn_ref), 4) if drawn_ref else None,
        "first_mismatches": dict(origin.most_common()),
        "origins_by_display": dict(by_display.most_common(20)),
        "top": firsts[:12], "shown_hidden_in_ref": shown[:12],
        "scroll_ref": [ref.get("scrollWidth"), ref.get("scrollHeight")],
        "scroll_ours": [ours.get("scrollWidth"), ours.get("scrollHeight")],
    }


def compare_pixels(a_path, b_path, threshold):
    from PIL import Image
    import numpy as np
    a = np.asarray(Image.open(a_path).convert("RGB"), dtype=np.int16)
    b = np.asarray(Image.open(b_path).convert("RGB"), dtype=np.int16)
    h, w = min(a.shape[0], b.shape[0]), min(a.shape[1], b.shape[1])
    if h == 0 or w == 0:
        return {"pixel_diff": None}
    d = np.abs(a[:h, :w] - b[:h, :w]).max(axis=2) > threshold
    longest = 0
    for row in d:
        if not row.any():
            continue
        # longest run of True in the row
        padded = np.concatenate(([0], row.view(np.int8), [0]))
        edges = np.flatnonzero(np.diff(padded))
        runs = edges[1::2] - edges[0::2]
        longest = max(longest, int(runs.max()))
    return {"pixel_diff": round(float(d.mean()), 4), "longest_row": longest,
            "size_ref": [int(b.shape[1]), int(b.shape[0])], "size_ours": [int(a.shape[1]), int(a.shape[0])]}


def ssim_all(pairs):
    if not pairs:
        return []
    deno = os.environ.get("DENO", "deno")
    r = subprocess.run([deno, "run", "--allow-read", os.path.join(HERE, "layout-diff", "ssim.ts")],
                       input=json.dumps(pairs), capture_output=True, text=True, timeout=1800)
    if r.returncode != 0:
        sys.stderr.write(r.stderr[-2000:])
        return [None] * len(pairs)
    return json.loads(r.stdout.strip().splitlines()[-1])


def pct(v):
    return "-" if v is None else f"{v * 100:.1f}%"


def compare(ref_dir, ours_dir, out_dir, tol=4.0, threshold=32, ssim=True):
    rows = []
    for page in sorted(os.listdir(ref_dir)):
        pdir = os.path.join(ref_dir, page)
        if not os.path.isdir(pdir):
            continue
        for variant in sorted(os.listdir(pdir)):
            rb = os.path.join(pdir, variant, "boxes.json")
            ob = os.path.join(ours_dir, page, variant, "boxes.json")
            if not os.path.exists(rb):
                continue
            row = {"page": page, "variant": variant}
            if not os.path.exists(ob):
                row["error"] = "no capture of ours"
                rows.append(row)
                continue
            ref, ours = json.load(open(rb)), json.load(open(ob))
            row["renderer_ref"], row["renderer_ours"] = ref.get("renderer"), ours.get("renderer")
            if ours.get("error"):
                row["box_error"] = ours["error"]
            row.update(compare_boxes(ref, ours, tol))
            rp, op = os.path.join(pdir, variant, "screenshot.png"), os.path.join(ours_dir, page, variant, "screenshot.png")
            if os.path.exists(rp) and os.path.exists(op):
                row.update(compare_pixels(op, rp, threshold))
                row["_pngs"] = [op, rp]
            rows.append(row)
    if ssim:
        withp = [r for r in rows if "_pngs" in r]
        for r, s in zip(withp, ssim_all([r["_pngs"] for r in withp])):
            r["layout_similarity"] = s
    for r in rows:
        r.pop("_pngs", None)
    os.makedirs(out_dir, exist_ok=True)
    for r in rows:
        d = os.path.join(out_dir, r["page"])
        os.makedirs(d, exist_ok=True)
        json.dump(r, open(os.path.join(d, r["variant"] + ".json"), "w"), indent=1, ensure_ascii=False)
    classes, by_display = collections.Counter(), collections.Counter()
    for r in rows:
        classes.update(r.get("first_mismatches", {}))
        by_display.update(r.get("origins_by_display", {}))
    by_variant = collections.defaultdict(list)
    for r in rows:
        if r.get("box_agreement") is not None:
            by_variant[r["variant"]].append(r)
    summary = {"tol_css_px": tol, "threshold": threshold, "pairs": len(rows),
               "classes": dict(classes.most_common()), "classes_by_display": dict(by_display.most_common(30)),
               "variants": {v: {"pages": len(rs),
                                "box_agreement_mean": round(sum(r["box_agreement"] for r in rs) / len(rs), 4),
                                "size_agreement_mean": round(sum(r["size_agreement"] for r in rs) / len(rs), 4),
                                "pixel_diff_mean": round(sum(r.get("pixel_diff") or 0 for r in rs) / len(rs), 4)}
                            for v, rs in sorted(by_variant.items())},
               "rows": [{k: r.get(k) for k in ("page", "variant", "box_agreement", "size_agreement", "drawn_ref", "joined", "pixel_diff",
                                               "longest_row", "layout_similarity", "error", "box_error")} for r in rows]}
    json.dump(summary, open(os.path.join(out_dir, "summary.json"), "w"), indent=1)
    named = next((r for r in rows if r.get("renderer_ours")), {})
    lines = [f"# Layout differential: {named.get('renderer_ours', '')} against {named.get('renderer_ref', '')}", "",
             f"Box tolerance {tol} CSS px; pixel threshold {threshold} levels (largest channel).", "",
             "| Page | Variant | Box agreement | Size agreement | Drawn (ref) | Pixel diff | Longest row | Similarity | Top mismatches |",
             "|---|---|---|---|---|---|---|---|---|"]
    for r in rows:
        top = "; ".join(f"{m['class']} {m['tag']}{('#' + m['id']) if m.get('id') else ''}" for m in r.get("top", [])[:3])
        err = r.get("error") or r.get("box_error") or ""
        lines.append(f"| {r['page']} | {r['variant']} | {pct(r.get('box_agreement'))} | {pct(r.get('size_agreement'))} | {r.get('drawn_ref', '-')} | "
                     f"{pct(r.get('pixel_diff'))} | {r.get('longest_row', '-')} | {r.get('layout_similarity', '-')} | {err or top} |")
    lines += ["", "## By variant", ""]
    for v, s in summary["variants"].items():
        lines.append(f"- {v}: {s['pages']} pages, mean box agreement {pct(s['box_agreement_mean'])}, mean size agreement {pct(s['size_agreement_mean'])}, mean pixel diff {pct(s['pixel_diff_mean'])}")
    lines += ["", "## First mismatches by class (all pairs)", ""]
    for c, n in classes.most_common():
        lines.append(f"- {c}: {n} ({CLASSES.get(c, '')})")
    lines += ["", "## Origins by class and the reference's display (top 30)", ""]
    for c, n in by_display.most_common(30):
        lines.append(f"- {c}: {n}")
    open(os.path.join(out_dir, "summary.md"), "w").write("\n".join(lines) + "\n")
    return summary


def run(a):
    """Capture ours for every page of the manifest (one process per page: replay.ts holds one
    snapshot), then compare with --ref when given."""
    manifest = json.load(open(a.pages))
    variants = {v["name"]: v for v in manifest["variants"]}
    only = set(a.only.split(",")) if a.only else None
    want = set(a.variants.split(",")) if a.variants else None
    ours = os.path.join(a.out, "ours")
    deno = os.environ.get("DENO", "deno")
    procs, failures = [], 0
    for p in manifest["pages"]:
        if only and p["id"] not in only:
            continue
        vs = [variants[n] for n in p.get("variants", list(variants)) if not want or n in want]
        # A variant of the reference that the manifest does not name (safari-t100 at the viewport
        # Safari measured): drawn by us at the reference's viewport, scale and text size.
        if a.ref and os.path.isdir(os.path.join(a.ref, p["id"])):
            for name in sorted(os.listdir(os.path.join(a.ref, p["id"]))):
                bp = os.path.join(a.ref, p["id"], name, "boxes.json")
                if name in variants or not os.path.exists(bp) or (want and name not in want):
                    continue
                b = json.load(open(bp))
                if b.get("viewport") and b.get("scale"):
                    vs.append({"name": name, "width": b["viewport"]["width"], "height": b["viewport"]["height"],
                               "scale": b["scale"], "text": b.get("text", 100), "mobile": True})
        if not vs:
            continue
        env = dict(os.environ)
        cmd = [deno, "run", "-A", "--unstable-ffi", "--no-check"]
        if "snapshot" in p:
            env["REALPAGES_REPLAY"] = os.path.join(a.snapshots, p["snapshot"])
            cmd += ["--preload", os.path.join(ROOT, "labs/demos/foafnaut/realpages/replay.ts")]
            url = p["url"]
        else:
            url = os.path.join(ROOT, p["file"])
        cmd += [os.path.join(HERE, "layout-diff", "ours-capture.ts"), "--native-engine", a.native_engine,
                "--page", p["id"], "--url", url, "--variants", json.dumps(vs), "--out", ours]
        log = open(os.path.join(a.out, f"ours-{p['id']}.log"), "w")
        procs.append((p["id"], subprocess.Popen(["timeout", str(a.page_timeout)] + cmd, env=env, stdout=log, stderr=subprocess.STDOUT)))
        while len([q for _, q in procs if q.poll() is None]) >= a.jobs:
            procs[[i for i, (_, q) in enumerate(procs) if q.poll() is None][0]][1].wait()
    for pid, q in procs:
        if q.wait() != 0:
            failures += 1
            print(f"{pid}: exit {q.returncode} (log {os.path.join(a.out, 'ours-' + pid + '.log')})")
    if a.ref:
        s = compare(a.ref, ours, os.path.join(a.out, "diff"), a.tol, a.threshold, not a.no_ssim)
        print(json.dumps(s["variants"], indent=1))
    return failures


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    c = sub.add_parser("compare")
    c.add_argument("--ref", required=True)
    c.add_argument("--ours", required=True)
    c.add_argument("--out", required=True)
    r = sub.add_parser("run")
    r.add_argument("--native-engine", required=True)
    r.add_argument("--snapshots", required=True)
    r.add_argument("--out", required=True)
    r.add_argument("--pages", default=os.path.join(HERE, "layout-diff", "pages.json"))
    r.add_argument("--only")
    r.add_argument("--variants")
    r.add_argument("--ref")
    r.add_argument("--jobs", type=int, default=2)
    r.add_argument("--page-timeout", type=int, default=900)
    for p in (c, r):
        p.add_argument("--tol", type=float, default=4.0)
        p.add_argument("--threshold", type=int, default=32)
        p.add_argument("--no-ssim", action="store_true")
    a = ap.parse_args()
    if a.cmd == "compare":
        s = compare(a.ref, a.ours, a.out, a.tol, a.threshold, not a.no_ssim)
        print(json.dumps(s["variants"], indent=1))
        return 0
    os.makedirs(a.out, exist_ok=True)
    return 1 if run(a) else 0


if __name__ == "__main__":
    sys.exit(main())
