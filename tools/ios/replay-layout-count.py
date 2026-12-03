#!/usr/bin/env python3
"""Count the render calls that laid out in a frame replay, by time and by cause.

Input: the JSON lines of `tools/ios/replay-frame-loop.py ... --stats` (one line per frame, with
`frameClass.layout` and `layoutWhy`, the cause that `WebDocument.renderWhy` gives: `firstFrame`,
`nonSlotValue:<property>`, `valueStart:<property>`, `valueEnd:<property>`, `unpaintableSlot`,
and the others). Output: the layout render calls in all, by part of the page time (0-5, 5-20,
20-25 and 25+ s, the parts of the Foafnaut ident pages), by cause, and the frames above 33 ms.

With `--max-layouts N` and `--forbid CAUSE` (any number), the exit code is 1 when the replay has
more than N layout render calls or one with a forbidden cause, else 0. Exit 2: no frame line.

Acceptance replay of the opacity slot (https://github.com/danbri/factoidal-core/issues/1391,
branch `wip/opacity-slot`), from the repository root, for each ident page:

    FOAFNAUT_AUDIO_SINK=null python3 tools/ios/replay-frame-loop.py --lib LIB \\
        --html tools/ios/pages/foafnaut-ident-sound-noconv.html --points 402x778 --scale 3 \\
        --frames 2600 --step 16 --composite --frame-work --stats > sound.jsonl
    python3 tools/ios/replay-layout-count.py sound.jsonl --max-layouts 15 --forbid nonSlotValue:opacity

Build 9 library (before the opacity slot): 217 layout render calls on the sound page, 251 on the
cut-paper page. With the opacity slot: 15 on each (14 `valueStart:transform`, 1 `firstFrame`).
"""
import argparse
import collections
import json
import sys

PARTS = [(0, 5000), (5000, 20000), (20000, 25000), (25000, 10 ** 12)]
PART_NAMES = "0-5/5-20/20-25/25+ s"


def count(lines):
    """The counts of an iterable of JSON text lines (see the module doc)."""
    by_part = [0] * len(PARTS)
    by_why = collections.Counter()
    why_part = collections.defaultdict(lambda: [0] * len(PARTS))
    times = collections.defaultdict(list)
    frames = slow = 0
    for line in lines:
        try:
            r = json.loads(line)
        except ValueError:
            continue
        if not isinstance(r, dict) or "frame" not in r or "animationTime" not in r:
            continue
        frames += 1
        if (r.get("frameMs") or 0) > 33:
            slow += 1
        fc = r.get("frameClass")
        layouts = fc.get("layout", 0) if isinstance(fc, dict) else 0
        if not layouts:
            continue
        t = r["animationTime"]
        k = next(i for i, (a, b) in enumerate(PARTS) if a <= t < b)
        why = r.get("layoutWhy") or "?"
        by_part[k] += 1
        by_why[why] += 1
        why_part[why][k] += 1
        times[why].append(t)
    return {"frames": frames, "layouts": sum(by_part), "byPart": by_part, "byWhy": dict(by_why),
            "whyPart": {w: v for w, v in why_part.items()}, "times": dict(times), "slow": slow}


def report(c):
    out = ["frames %d, layout render calls %d (by part %s: %s), frames above 33 ms %d"
           % (c["frames"], c["layouts"], PART_NAMES, " / ".join(map(str, c["byPart"])), c["slow"])]
    for why, n in sorted(c["byWhy"].items(), key=lambda kv: -kv[1]):
        ts = c["times"][why]
        shown = ts if len(ts) <= 16 else ts[:8] + ["..."] + ts[-4:]
        out.append("  %s: %d (%s); times (ms) %s" % (why, n, " / ".join(map(str, c["whyPart"][why])), shown))
    return "\n".join(out)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0],
                                 formatter_class=argparse.RawDescriptionHelpFormatter, epilog=__doc__)
    ap.add_argument("file", help="JSON lines of replay-frame-loop.py --stats ('-' for standard input)")
    ap.add_argument("--max-layouts", type=int, default=None, help="exit 1 above this many layout render calls")
    ap.add_argument("--forbid", action="append", default=[], metavar="CAUSE",
                    help="exit 1 when a layout render call has this layoutWhy (repeatable)")
    ap.add_argument("--json", action="store_true", help="print the counts as one JSON object")
    a = ap.parse_args()
    src = sys.stdin if a.file == "-" else open(a.file)
    with src:
        c = count(src)
    print(json.dumps(c) if a.json else report(c))
    if c["frames"] == 0:
        print("no frame line", file=sys.stderr)
        return 2
    bad = []
    if a.max_layouts is not None and c["layouts"] > a.max_layouts:
        bad.append("%d layout render calls, more than %d" % (c["layouts"], a.max_layouts))
    for why in a.forbid:
        if c["byWhy"].get(why):
            bad.append("%d with %s" % (c["byWhy"][why], why))
    for b in bad:
        print("FAIL: " + b, file=sys.stderr)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
