#!/usr/bin/env python3
"""Picture compare of the HTML `transform` paint slots against the layout path.

Record: docs/designissues/2026-12-04-html-paint-slots.md (stage 1b); issue
https://github.com/danbri/factoidal-core/issues/1391 (compositor: animations that still lay out).

For each case, `tools/ios/replay-frame-loop.py` runs the page two times with a fixed clock: the slot
path (the default) and the layout path (`{"htmlPaintSlots":false}` in each render request). The CPU
pixels of the named frames must agree. The floor is the rule of the layers picture gate (share of
pixels that differ by more than 16 levels under 0.5%, longest row of such pixels 32 px or less); the
expected result is 0 pixels that differ, and the line says how many differ. A refusal case also
checks that the slot path names its reason (`layoutWhy` of a steady frame is
`unpaintableSlot:<reason>`). A slot case checks that the slot path makes no layout after the first
frames (`frameClass.layout` 0 from frame `--steady`).

Expected failure: `transform-fixed-containing-block` (issue
https://github.com/danbri/factoidal-core/issues/1418, a transformed element is not the containing
block of its fixed-position descendants). The run goes red when that case passes.

Usage (from the repository root, after `labs/demos/foafnaut/build-web-render.sh --native`):

    python3 tools/ios/test_html_paint_slots.py [--lib LIB] [--only NAME,...] [--keep DIR]

Exit code: 0 every case as expected, 1 otherwise.
"""
import argparse
import json
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
LOOP = os.path.join(ROOT, "tools", "ios", "replay-frame-loop.py")
FIX = "tools/ios/fixtures/"
CLICK = [{"atMs": 1000, "actions": [{"type": "pointer", "id": "mouse1", "parameters": {"pointerType": "mouse"},
                                     "actions": [{"type": "pointerMove", "x": 80, "y": 150, "origin": "viewport"},
                                                 {"type": "pointerDown", "button": 0},
                                                 {"type": "pointerUp", "button": 0}]}]}]

# name, page, frames to run, frames to compare, what the slot path must say:
#   "slot": no layout from frame `steady` on; "unpaintableSlot:<reason>": that reason in a steady frame;
#   "picture": the pictures only (click-html: its `opacity` item is not a slot, stage 2b of the record,
#   so the transition frames still lay out)
CASES = [
    {"name": "many-html", "html": FIX + "css-many-html-animations.html", "frames": 41, "compare": [30, 40],
     "expect": "slot", "steady": 4},
    {"name": "click-html", "html": FIX + "css-click-transition-html.html", "frames": 67, "compare": [66],
     "expect": "picture", "actions": CLICK},
    {"name": "percent", "html": FIX + "html-slot-percent.html", "frames": 41, "compare": [20, 40],
     "expect": "slot", "steady": 4},
    {"name": "refuse-table", "html": FIX + "html-slot-refuse-table.html", "frames": 21, "compare": [20],
     "expect": "unpaintableSlot:tableInternal"},
    {"name": "refuse-fixed", "html": FIX + "html-slot-refuse-fixed.html", "frames": 21, "compare": [20],
     "expect": "unpaintableSlot:fixedDescendant"},
    {"name": "refuse-sticky", "html": FIX + "html-slot-refuse-sticky.html", "frames": 21, "compare": [20],
     "expect": "unpaintableSlot:stickyDescendant"},
    {"name": "refuse-scroller", "html": FIX + "html-slot-refuse-scroller.html", "frames": 21, "compare": [20],
     "expect": "unpaintableSlot:scrollContainerAncestor"},
    {"name": "refuse-3d", "html": FIX + "html-slot-refuse-3d.html", "frames": 21, "compare": [20],
     "expect": "unpaintableSlot:transform3d"},
    {"name": "refuse-calc", "html": FIX + "html-slot-refuse-calc.html", "frames": 21, "compare": [20],
     "expect": "unpaintableSlot:unresolvedLength"},
    # `em` in keyframes arrives in the frame as px: a slot, not a refusal
    {"name": "em-slot", "html": FIX + "html-slot-em.html", "frames": 21, "compare": [20],
     "expect": "slot", "steady": 4},
    {"name": "refuse-transformed-ancestor", "html": FIX + "html-slot-refuse-transformed-ancestor.html",
     "frames": 21, "compare": [20], "expect": "unpaintableSlot:transformedAncestor"},
]

# the fixed box of transform-fixed-containing-block.html: its containing block is the transformed
# element (margin 80px 100px), so the viewport corner keeps the page background #f4efe6
XFAIL_1418 = {"name": "transform-fixed-containing-block", "html": FIX + "transform-fixed-containing-block.html",
              "issue": "https://github.com/danbri/factoidal-core/issues/1418"}

POINTS = "402x778"
SCALE = 3


def run(lib, case, out, extra):
    log = out + ".jsonl"
    cmd = [sys.executable, LOOP, "--lib", lib, "--html", os.path.join(ROOT, case["html"]),
           "--frames", str(case["frames"]), "--points", POINTS, "--scale", str(SCALE), "--step", "17",
           "--stats", "--pixels", out, "--pixel-frames", ",".join(str(f) for f in case["compare"])]
    if extra:
        cmd += ["--request-extra", json.dumps(extra)]
    if case.get("actions"):
        path = out + ".actions.json"
        with open(path, "w") as f:
            json.dump(case["actions"], f)
        cmd += ["--actions", path]
    with open(log, "w") as f, open(out + ".err", "w") as e:
        rc = subprocess.run(cmd, stdout=f, stderr=e, timeout=1800).returncode
    if rc != 0:
        raise SystemExit(f"{case['name']}: replay-frame-loop.py exit {rc} (log {out}.err)")
    frames = []
    for line in open(log):
        j = json.loads(line)
        if "frame" in j:
            frames.append(j)
    return frames


def pixels(directory, index):
    head = json.load(open(f"{directory}/{index:04d}.json"))
    data = open(f"{directory}/{index:04d}.{head['pixelsSection']}.bin", "rb").read()
    return head["width"], head["height"], data


def differ(a, b, index):
    import numpy
    w, h, x = pixels(a, index)
    w2, h2, y = pixels(b, index)
    if (w, h, len(x)) != (w2, h2, len(y)):
        return None
    u = numpy.frombuffer(x, dtype=numpy.uint8).astype(numpy.int16).reshape(h, w, 4)
    v = numpy.frombuffer(y, dtype=numpy.uint8).astype(numpy.int16).reshape(h, w, 4)
    delta = numpy.abs(u - v).max(axis=2)
    exact = int(numpy.count_nonzero(delta))
    big = delta > 16
    share = float(numpy.count_nonzero(big)) / (w * h)
    longest = 0
    for row in big:
        run_, best = 0, 0
        for bit in row.tolist():
            run_ = run_ + 1 if bit else 0
            best = max(best, run_)
        longest = max(longest, best)
    return {"exact": exact, "share": share, "longest": longest, "largest": int(delta.max())}


def check_case(lib, case, tmp):
    slot_dir = os.path.join(tmp, case["name"] + "-slot")
    layout_dir = os.path.join(tmp, case["name"] + "-layout")
    slot = run(lib, case, slot_dir, None)
    run(lib, case, layout_dir, {"htmlPaintSlots": False})
    ok = True
    notes = []
    for index in case["compare"]:
        d = differ(slot_dir, layout_dir, index)
        if d is None:
            ok = False
            notes.append(f"frame {index}: picture sizes differ")
            continue
        passed = d["share"] < 0.005 and d["longest"] <= 32
        ok = ok and passed
        notes.append(f"frame {index}: {d['exact']} pixels differ (largest {d['largest']} levels; "
                     f"over 16: share {d['share'] * 100:.3f}%, longest row {d['longest']} px)"
                     + ("" if passed else " FAIL"))
    if case["expect"] == "slot":
        late = [f for f in slot if f["frame"] >= case["steady"]]
        layouts = sum((f.get("frameClass") or {}).get("layout", 0) for f in late)
        whys = sorted({f.get("layoutWhy") for f in late if f.get("layoutWhy")})
        notes.append(f"layouts from frame {case['steady']}: {layouts} {whys if whys else ''}".rstrip())
        ok = ok and layouts == 0
    elif case["expect"].startswith("unpaintableSlot:"):
        whys = [f.get("layoutWhy") for f in slot[2:] if f.get("layoutWhy")]
        named = case["expect"] in whys
        notes.append(f"reason {case['expect']}: {'named' if named else 'NOT named'} "
                     f"(reasons seen: {sorted(set(whys))})")
        ok = ok and named
    return ok, notes


def check_1418(lib, tmp):
    """True when the fixed box is drawn inside the transformed element (issue 1418 repaired)."""
    case = dict(XFAIL_1418, frames=2, compare=[1])
    out = os.path.join(tmp, case["name"])
    run(lib, case, out, None)
    w, h, data = pixels(out, 1)
    def at(cx, cy):
        x, y = int(cx * SCALE), int(cy * SCALE)
        k = (y * w + x) * 4
        return tuple(data[k:k + 3])
    corner = at(20, 20)          # inside the fixed box if it is placed against the viewport
    inside = at(120, 100)        # inside the fixed box if it is placed against the transformed element
    background = (0xf4, 0xef, 0xe6)
    red = (0xc2, 0x45, 0x3d)
    return corner == background and inside == red, f"corner {corner}, inside {inside}"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lib", default=os.path.join(ROOT, "labs/demos/foafnaut/.build/web-render/engines/libweb-render.so"))
    ap.add_argument("--only", help="names of cases, comma separated")
    ap.add_argument("--keep", help="write the runs to this directory (default: a temporary one)")
    args = ap.parse_args()
    only = set(args.only.split(",")) if args.only else None
    tmp = args.keep or tempfile.mkdtemp(prefix="html-paint-slots-")
    os.makedirs(tmp, exist_ok=True)
    passed = failed = 0
    for case in CASES:
        if only and case["name"] not in only:
            continue
        ok, notes = check_case(args.lib, case, tmp)
        passed += ok
        failed += not ok
        print(f"{'PASS' if ok else 'FAIL'} {case['name']}: " + "; ".join(notes), flush=True)
    unexpected = 0
    xfails = 0
    if not only or XFAIL_1418["name"] in only:
        fixed, note = check_1418(args.lib, tmp)
        if fixed:
            unexpected = 1
            print(f"XPASS {XFAIL_1418['name']}: {note}; issue {XFAIL_1418['issue']} looks repaired: "
                  "make this a plain assertion and remove the fixedDescendant refusal", flush=True)
        else:
            xfails = 1
            print(f"XFAIL {XFAIL_1418['name']}: {note} (expected failure, {XFAIL_1418['issue']})", flush=True)
    print(f"{passed} pass, {failed} fail, {xfails} expected failure, {unexpected} unexpected pass "
          f"(out of {passed + failed + xfails + unexpected})")
    return 1 if failed or unexpected else 0


if __name__ == "__main__":
    sys.exit(main())
