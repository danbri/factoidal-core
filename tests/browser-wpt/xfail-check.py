#!/usr/bin/env python3
"""xfail-check.py: expected failures of WPT subtests, each with the issue that tracks it.

A list file (JSON) holds {"issue": URL, "file": WPT file, "subtests": [names], "why": text}
records. Given the result directory of `wpt-score.py run` (its part*.jsonl), this prints one
line per listed subtest:

  xfail  <file> | <subtest> (<issue>)   the subtest still fails, as listed
  XPASS  <file> | <subtest> (<issue>)   it passes now: change the list and update the issue
  MISSING <file> | <subtest>            the run has no result for it

and the line "N xfail, M XPASS, K missing (out of T)". The exit code is 1 when a listed
subtest passes or has no result, else 0. Rule: skills/test-suites/SKILL.md, "Expected failures".

  python3 tests/browser-wpt/xfail-check.py --list tests/browser-wpt/xfail-1531.json --run DIR
"""
import argparse, glob, json, os, sys


def results(run):
    out = {}
    for f in glob.glob(os.path.join(run, "part*.jsonl")):
        for line in open(f):
            try:
                r = json.loads(line)
            except ValueError:
                continue
            out[r["file"]] = {s["name"]: s.get("status") for s in r.get("subtests") or []}
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--list", required=True)
    ap.add_argument("--run", required=True)
    a = ap.parse_args()
    got = results(a.run)
    xfail = xpass = missing = total = 0
    for rec in json.load(open(a.list)):
        subs = got.get(rec["file"], {})
        for name in rec["subtests"]:
            total += 1
            st = subs.get(name)
            if st is None:
                missing += 1
                print(f"MISSING {rec['file']} | {name}")
            elif st == "PASS":
                xpass += 1
                print(f"XPASS  {rec['file']} | {name} ({rec['issue']})")
            else:
                xfail += 1
                print(f"xfail  {rec['file']} | {name} ({rec['issue']})")
    print(f"{xfail} xfail, {xpass} XPASS, {missing} missing (out of {total})")
    sys.exit(1 if xpass or missing else 0)


if __name__ == "__main__":
    main()
