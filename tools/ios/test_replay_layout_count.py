#!/usr/bin/env python3
"""Test of `tools/ios/replay-layout-count.py` on hand-made frame lines (no engine library).

Usage: python3 tools/ios/test_replay_layout_count.py
Prints "N pass, M fail (out of T)"; exit 1 on a failure.
"""
import json
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
TOOL = os.path.join(HERE, "replay-layout-count.py")
RESULTS = []


def check(name, ok):
    RESULTS.append((name, bool(ok)))
    print(("PASS " if ok else "FAIL ") + name)


def frame(n, t, layout, why=None, ms=10.0):
    return json.dumps({"frame": n, "animationTime": t, "frameMs": ms,
                       "frameClass": {"layout": layout, "kept": 1 - layout}, "layoutWhy": why})


def run(lines, *args):
    with tempfile.NamedTemporaryFile("w", suffix=".jsonl", delete=False) as f:
        f.write("\n".join(lines) + "\n")
        path = f.name
    try:
        p = subprocess.run([sys.executable, TOOL, path, "--json", *args], capture_output=True, text=True)
        out = json.loads(p.stdout) if p.stdout.strip() else None
        return p.returncode, out
    finally:
        os.unlink(path)


def main():
    lines = ["summary line, not JSON",
             frame(0, 0, 1, "firstFrame", 140.0),
             frame(1, 16, 0),
             frame(2, 1216, 1, "nonSlotValue:opacity", 40.0),
             frame(3, 8112, 1, "valueStart:transform"),
             frame(4, 21216, 1, "valueStart:transform"),
             frame(5, 27008, 1, "valueStart:transform"),
             frame(6, 30000, 0)]
    rc, c = run(lines)
    check("frames counted (7)", c and c["frames"] == 7)
    check("layout render calls (5)", c and c["layouts"] == 5)
    check("by part 2/1/1/1", c and c["byPart"] == [2, 1, 1, 1])
    check("by cause", c and c["byWhy"] == {"firstFrame": 1, "nonSlotValue:opacity": 1, "valueStart:transform": 3})
    check("frames above 33 ms (2)", c and c["slow"] == 2)
    check("no limit: exit 0", rc == 0)
    rc, _ = run(lines, "--max-layouts", "5")
    check("at the limit: exit 0", rc == 0)
    rc, _ = run(lines, "--max-layouts", "4")
    check("above the limit: exit 1", rc == 1)
    rc, _ = run(lines, "--forbid", "nonSlotValue:opacity")
    check("a forbidden cause: exit 1", rc == 1)
    rc, _ = run([l for l in lines if "opacity" not in l], "--max-layouts", "15", "--forbid", "nonSlotValue:opacity")
    check("acceptance form passes without the opacity layout", rc == 0)
    # the cause with the element kind: a forbidden SVG cause does not match the HTML one
    kinds = [frame(0, 0, 1, "firstFrame"), frame(1, 1216, 1, "nonSlotValue:opacity:html")]
    rc, _ = run(kinds, "--forbid", "nonSlotValue:opacity:svg")
    check("an HTML opacity layout passes --forbid nonSlotValue:opacity:svg", rc == 0)
    rc, _ = run(kinds + [frame(2, 1600, 1, "nonSlotValue:opacity:svg")], "--forbid", "nonSlotValue:opacity:svg")
    check("an SVG opacity layout fails --forbid nonSlotValue:opacity:svg", rc == 1)
    # the reason of an unpaintable slot (from 2026-12-04): `--forbid unpaintableSlot` matches every
    # reason; a forbidden reason matches only itself
    named = [frame(0, 0, 1, "firstFrame"), frame(1, 200, 1, "unpaintableSlot:htmlElement")]
    rc, _ = run(named, "--forbid", "unpaintableSlot")
    check("--forbid unpaintableSlot matches unpaintableSlot:htmlElement", rc == 1)
    rc, _ = run(named, "--forbid", "unpaintableSlot:fixedDescendant")
    check("--forbid unpaintableSlot:fixedDescendant passes unpaintableSlot:htmlElement", rc == 0)
    rc, _ = run(["not JSON"])
    check("no frame line: exit 2", rc == 2)
    p = subprocess.run([sys.executable, TOOL, "--help"], capture_output=True, text=True)
    check("--help names the acceptance replay", p.returncode == 0 and "--max-layouts 67" in p.stdout
          and "--forbid nonSlotValue:opacity:svg" in p.stdout)
    fails = sum(1 for _, ok in RESULTS if not ok)
    print("%d pass, %d fail (out of %d)" % (len(RESULTS) - fails, fails, len(RESULTS)))
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
