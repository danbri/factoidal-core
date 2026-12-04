#!/usr/bin/python3
# Usage: thread-cpu-by-part.py CONSOLE_FILE [...]
# CPU time by thread group (the "threadCpu" object of the one-second records of BubblePopView,
# launch argument -BubblePopThreadCpu 1), as ms of CPU for each second of the run, by part of
# the run. Also the named threads that used the most CPU in each part.
# The parts (0-5 s, 5-20 s, 20-25 s, 25 s on) are those of the reports on the ident page (a 30 s
# animation); they are fitted on that page. First use: phone build 13, record section 9.27 of
# docs/designissues/2026-12-03-bubblepopview-frame-path.md.
import json
import sys

PARTS = (("0-5 s", 0, 5), ("5-20 s", 5, 20), ("20-25 s", 20, 25), ("25 s on", 25, 1e9))
GROUPS = ("main", "sound", "gpu", "unnamed", "named", "sum", "process")


def records(path):
    out = []
    t = 0.0
    with open(path, "rb") as f:
        for raw in f:
            line = raw.decode("utf-8", "replace")
            i = line.find('{"bubblepopFrames"')
            if i < 0:
                continue
            try:
                r = json.loads(line[i:])
            except ValueError:
                continue
            r["_t"] = t
            t += float(r.get("seconds", 1.0))
            out.append(r)
    return out


def main(paths):
    for path in paths:
        recs = records(path)
        with_tc = [r for r in recs if isinstance(r.get("threadCpu"), dict)]
        print("== %s records %d with threadCpu %d" % (path.split("/")[-1], len(recs), len(with_tc)))
        for name, lo, hi in PARTS:
            part = [r for r in with_tc if lo <= r["_t"] < hi]
            if not part:
                continue
            secs = sum(float(r.get("seconds", 1.0)) for r in part)
            row = []
            for g in GROUPS:
                row.append("%s %.0f" % (g, sum(float(r["threadCpu"].get(g, 0)) for r in part) / secs))
            threads = max(int(r["threadCpu"].get("threads", 0)) for r in part)
            walk = max(int(r["threadCpu"].get("walkUs", 0)) for r in part)
            tops = {}
            for r in part:
                for t in r["threadCpu"].get("top", []):
                    tops[t["name"]] = tops.get(t["name"], 0.0) + float(t["ms"])
            top = sorted(tops.items(), key=lambda kv: -kv[1])[:5]
            print("  %-8s ms of CPU for each second: %s  threads %d walkUsMax %d"
                  % (name, "  ".join(row), threads, walk))
            print("           named threads (ms for each second): %s"
                  % ", ".join("%s %.0f" % (n, v / secs) for n, v in top))


if __name__ == "__main__":
    if len(sys.argv) < 2:
        sys.exit("usage: thread-cpu-by-part.py CONSOLE_FILE [...]")
    main(sys.argv[1:])
