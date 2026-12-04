#!/usr/bin/python3
# Usage: record-rows.py CONSOLE_FILE [...]
# For each run of BubblePopView: the field names of one one-second record, one row for each of
# the first 6 seconds and for seconds 12 to 16 (frames, served, longest frame, engine time, CPU,
# footprint, textures), the memory owners of the last record (launch argument
# -BubblePopMemoryOwners 1), and the largest footprint with its second.
# The seconds 12 to 16 are where the ident page has its memory peak and its fallback frames;
# that range is fitted on that page. First use: phone build 13, record section 9.27 of
# docs/designissues/2026-12-03-bubblepopview-frame-path.md.
import json
import sys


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


def g(r, k):
    v = r.get(k)
    if isinstance(v, float):
        return "%.1f" % v
    return "-" if v is None else str(v)


def main(paths):
    for path in paths:
        recs = records(path)
        print("== %s records %d" % (path.split("/")[-1], len(recs)))
        if not recs:
            continue
        mid = recs[min(10, len(recs) - 1)]
        print("  fields: " + " ".join(k for k in mid if not k.startswith("_")))
        keys = ("bubblepopFrames", "compositeSame", "frameMsMax", "frameMsMedian", "engineMsMean", "cpuMs",
                "footprintMb", "textureMb", "layoutCalls", "scriptTurns", "fallbackFrames", "thermal")
        print("  t    " + " ".join(keys))
        for r in recs:
            if r["_t"] < 6 or 12 <= r["_t"] < 16:
                print("  %-4.0f " % r["_t"] + " ".join(g(r, k) for k in keys))
        last = recs[-1]
        if "memoryOwners" in last:
            print("  memoryOwners (last record): " + json.dumps(last["memoryOwners"], sort_keys=True))
            print("  unmappedMb (last record): " + g(last, "unmappedMb"))
        peak = max(recs, key=lambda r: float(r.get("footprintMb", 0) or 0))
        print("  largest footprintMb %s at %.0f s; last %s" % (g(peak, "footprintMb"), peak["_t"], g(last, "footprintMb")))
        if "memoryOwners" in peak:
            print("  memoryOwners at the largest footprint: " + json.dumps(peak["memoryOwners"], sort_keys=True))


if __name__ == "__main__":
    if len(sys.argv) < 2:
        sys.exit("usage: record-rows.py CONSOLE_FILE [...]")
    main(sys.argv[1:])
