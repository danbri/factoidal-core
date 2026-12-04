#!/usr/bin/env python3
"""Raster gate of the compositor layers path (item 7 of section 13.7 and section 13.9 of
docs/designissues/2026-12-03-gpu-compositor-layers.md; https://github.com/danbri/factoidal-core/issues/1383).

For each page of `tools/ios/layers-gate-pages.json` that has an entry in
`tools/ios/perf/raster-budgets.json`, runs `raster-seconds.py` (no GPU, scale 3, 16 ms steps,
`--in-flight 1`) against an engine library and checks:

1. rest: no raster in a second at rest whose second before was also at rest
   (`restRastersAfterRest` = 0; a rest frame has the same op geometry as the frame before and no
   change of the page's commands). Same rule for every page, no budget.
2. steady: from `steadyFrom` (seconds) to the end of the run, at most `steadyRastersPerSecond`
   rasters in each second. `steadyFrom` is read from the page source (the end of its last finite
   animation); the entry says so in `why`.
3. allocated peak: `allocatedBytesPeak` with one frame of frees pending (`--in-flight 1`) at or
   under `allocatedPeakMB` (10^6 bytes). The budget is the measured value of one library, plus a
   margin; the entry names the library and the measured value.
4. held at rest: from `restFrom` (default `steadyFrom`) to the end of the run, the bytes of the
   rasters held at the end of each second (`heldBytesEnd`) at or under `restHeldMB` (10^6 bytes).
   What the host keeps for a page that does not change (section 13.11).

usage: raster-gate.py --lib LIB [--pages a,b] [--out DIR]
Prints one line for each check and "N pass, M fail (out of T)". Exit code 0 when all pass, 1 when
one fails, 2 when the library is missing (NOT RUN).
"""
import argparse
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(HERE)))
SECONDS = os.path.join(HERE, "raster-seconds.py")
PAGES = os.path.join(ROOT, "tools", "ios", "layers-gate-pages.json")
BUDGETS = os.path.join(HERE, "raster-budgets.json")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lib", required=True)
    ap.add_argument("--pages", help="comma-separated page names (default: every page with a budget)")
    ap.add_argument("--out", help="keep the raster-seconds output of each page in this directory")
    args = ap.parse_args()
    if not os.path.exists(args.lib):
        print(f"NOT RUN: no engine library at {args.lib}")
        return 2
    pages = {p["name"]: p for p in json.load(open(PAGES))}
    budgets = json.load(open(BUDGETS))["pages"]
    only = set(args.pages.split(",")) if args.pages else None
    results = []

    def check(name, ok, detail):
        results.append(bool(ok))
        print(("PASS " if ok else "FAIL ") + name + "  " + detail, flush=True)

    for name, budget in budgets.items():
        if only and name not in only:
            continue
        page = pages.get(name)
        if page is None:
            check(f"{name}: page in layers-gate-pages.json", False, "no such page")
            continue
        cmd = [sys.executable, SECONDS, "--lib", args.lib, "--html", os.path.join(ROOT, page["html"]),
               "--points", page.get("points", "402x778"), "--scale", "3", "--step", "16",
               "--seconds", str(budget["seconds"]), "--in-flight", "1"]
        run = subprocess.run(cmd, capture_output=True, text=True, timeout=3600)
        if run.returncode != 0:
            check(f"{name}: raster-seconds", False, run.stderr[-300:])
            continue
        if args.out:
            os.makedirs(args.out, exist_ok=True)
            with open(os.path.join(args.out, name + ".jsonl"), "w") as f:
                f.write(run.stdout)
        lines = [json.loads(x) for x in run.stdout.splitlines()]
        summary = lines[-1]["summary"]
        rows = [x for x in lines if "second" in x]
        check(f"{name}: rest", summary["restRastersAfterRest"] == 0,
              f"{summary['restRastersAfterRest']} rasters in seconds at rest after a second at rest")
        steady_from = budget.get("steadyFrom")
        if steady_from is not None:
            limit = budget.get("steadyRastersPerSecond", 0)
            over = [(x["second"], x["rasters"]) for x in rows
                    if x["second"] >= steady_from and x["second"] < budget["seconds"] and x["rasters"] > limit]
            check(f"{name}: steady from {steady_from} s", not over,
                  f"at most {limit} rasters a second; seconds over: {over}")
        rest_from = budget.get("restFrom", steady_from)
        if budget.get("restHeldMB") is not None and rest_from is not None:
            held = [(x["second"], x["heldBytesEnd"]) for x in rows
                    if x["second"] >= rest_from and x["second"] < budget["seconds"]]
            top = max(held, key=lambda x: x[1]) if held else (None, 0)
            check(f"{name}: held at rest from {rest_from} s", held and top[1] / 1e6 <= budget["restHeldMB"],
                  f"{top[1] / 1e6:.1f} MB at second {top[0]}, budget {budget['restHeldMB']} MB")
        peak_mb = summary["allocatedBytesPeak"] / 1e6
        check(f"{name}: allocated peak (in-flight 1)", peak_mb <= budget["allocatedPeakMB"],
              f"{peak_mb:.1f} MB at {summary['allocatedBytesPeakMs']} ms, budget {budget['allocatedPeakMB']} MB; "
              f"held peak {summary['heldBytesPeak'] / 1e6:.1f} MB; {summary['rasters']} rasters")
    passed = sum(results)
    print(f"{passed} pass, {len(results) - passed} fail (out of {len(results)})")
    return 0 if passed == len(results) else 1


if __name__ == "__main__":
    sys.exit(main())
