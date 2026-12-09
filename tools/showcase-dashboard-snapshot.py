#!/usr/bin/env python3
"""Write the data snapshot of the test results dashboard (issue
https://github.com/danbri/factoidal-core/issues/1562) into
`labs/demos/foafnaut/pages/showcase-dashboard.html`, between the lines
`// snapshot:begin` and `// snapshot:end`.

The page is held by the engine (`WebShowcase`) and shown with no network, so its data is in the
page. Inputs come from branch `wpt-scores` of danbri/factoidal-builds:

    git -C BUILDS fetch --depth 1 origin wpt-scores
    git -C BUILDS show FETCH_HEAD:runs.csv > runs.csv
    git -C BUILDS show FETCH_HEAD:runs/RUN_ID/meta.json > meta.json
    python3 tools/showcase-dashboard-snapshot.py --runs runs.csv --meta meta.json

`--meta` is the meta.json of one full WPT run: its directory table gives the bars. The lines are
all valid full runs of `runs.csv` of the suites `wpt` and `test262` on linux-x86_64.
"""
import argparse
import csv
import json
import sys
from pathlib import Path

PAGE = Path(__file__).resolve().parent.parent / "labs/demos/foafnaut/pages/showcase-dashboard.html"
BEGIN, END = "// snapshot:begin", "// snapshot:end"
TOP = 24


def series(rows, suite):
    out = []
    for r in rows:
        if r["suite"] != suite or r["valid"] != "true" or r["kind"] != "full" or r["platform"] != "linux-x86_64":
            continue
        out.append([r["started_utc"][:16].replace("T", " "), round(float(r["share_pct"]), 3),
                    int(r["passed"]), int(r["denominator"])])
    out.sort()
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--runs", required=True)
    ap.add_argument("--meta", required=True)
    args = ap.parse_args()
    rows = list(csv.DictReader(open(args.runs, newline="")))
    meta = json.load(open(args.meta))
    row = meta["row"]
    dirs = [[name, d["chrome"], d["passed"]] for name, d in meta["directories"].items() if d.get("chrome")]
    dirs.sort(key=lambda d: -d[1])
    snapshot = {
        "run": row["run_id"], "commit": row["factoidal_commit"][:9], "wpt": row["wpt_commit"][:9],
        "passed": int(row["passed"]), "denominator": int(row["denominator"]),
        "share": float(row["share_pct"]), "directories": dirs[:TOP], "directoryCount": len(dirs),
        "wptRuns": series(rows, "wpt"), "test262Runs": series(rows, "test262"),
    }
    if not snapshot["wptRuns"] or not snapshot["directories"]:
        sys.exit("snapshot: no WPT runs or no directories in the inputs")
    text = PAGE.read_text()
    head, rest = text.split(BEGIN, 1)
    _, tail = rest.split(END, 1)
    PAGE.write_text(head + BEGIN + "\nconst SNAPSHOT = " + json.dumps(snapshot, separators=(",", ":")) +
                    ";\n" + END + tail)
    print("snapshot: run %s, %d directories (top %d), %d WPT runs, %d Test262 runs" % (
        row["run_id"], len(dirs), TOP, len(snapshot["wptRuns"]), len(snapshot["test262Runs"])))


if __name__ == "__main__":
    main()
