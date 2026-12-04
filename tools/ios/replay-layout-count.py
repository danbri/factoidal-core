#!/usr/bin/env python3
"""Count the render calls that laid out in a frame replay, by time and by cause.

Input: the JSON lines of `tools/ios/replay-frame-loop.py ... --stats` (one line per frame, with
`frameClass.layout` and `layoutWhy`, the cause that `WebDocument.renderWhy` gives: `firstFrame`,
`nonSlotValue:<property>`, `valueStart:<property>`, `valueEnd:<property>`,
`unpaintableSlot:<reason>` (from 2026-12-04: the reason of the first slot that the layout can not
paint, `WebPaint.Plan.unpaintable`; before, `unpaintableSlot` alone), and the others). Output: the layout render calls in all, by part of the page time (0-5, 5-20,
20-25 and 25+ s, the parts of the Foafnaut ident pages), by cause, and the frames above 33 ms.

With `--max-layouts N` and `--forbid CAUSE` (any number; a cause is matched as a whole, except
that `--forbid unpaintableSlot` also matches each `unpaintableSlot:<reason>`), the exit
code is 1 when the replay has more than N layout render calls or one with a forbidden cause, else
0. Exit 2: no frame line.

Acceptance replay of the opacity slot (https://github.com/danbri/factoidal-core/issues/1391,
branch `wip/opacity-slot`), from the repository root, for each ident page:

    FOAFNAUT_AUDIO_SINK=null python3 tools/ios/replay-frame-loop.py --lib LIB \\
        --html tools/ios/pages/foafnaut-ident-sound-noconv.html --points 402x778 --scale 3 \\
        --frames 2600 --step 16 --composite --frame-work --stats > sound.jsonl
    python3 tools/ios/replay-layout-count.py sound.jsonl --max-layouts 67

Measured with the opacity slot (library of dbbfa6b9a): sound page 67 layout render calls (build 9
library: 217), cut-paper page 77 (build 9: 251). Of these, `nonSlotValue:opacity` 52 and 62, all
in the fade of the HTML paragraph `p.hint` (sound page 1,216 to 2,016 ms, cut-paper 22,032 to
23,008 ms) and one at 16 ms; `valueStart:transform` 14; `firstFrame` 1. The one at 16 ms is for
SVG elements: frame 0 takes its values from the request (the slot's value as text in the key),
frame 1 from the compositor (the slot mark in the key), so the keys differ. The slot is for SVG
elements only (`WebPaint.fadeTag`). The target of
15 that came before this run was wrong: it took every `nonSlotValue:opacity` layout of build 9 as
one of an SVG element. A library of dbbfa6b9a names no element kind in the cause, so its check
is the count only: `--max-layouts 67` (sound page), `--max-layouts 77` (cut-paper page).

From the commit after dbbfa6b9a, the cause names the element kind (`nonSlotValue:<property>:svg`
or `nonSlotValue:<property>:html`). Then add `--forbid nonSlotValue:opacity:svg`: no layout for the
opacity of an SVG element.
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
        hits = sum(n for cause, n in c["byWhy"].items()
                   if cause == why or (why == "unpaintableSlot" and cause.startswith("unpaintableSlot:")))
        if hits:
            bad.append("%d with %s" % (hits, why))
    for b in bad:
        print("FAIL: " + b, file=sys.stderr)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
