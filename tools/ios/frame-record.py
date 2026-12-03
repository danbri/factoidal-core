#!/usr/bin/env python3
"""Summarise the frame record of BubblePopView (tools/ios/BubblePopView.m) from a console log.

Usage:

    python3 tools/ios/frame-record.py FILE [--compare OTHER] [--min-frames 3] [--json]

FILE is the standard error of the app (for example the output of
`tools/ios/build-device.sh console SECONDS`). A line may have a prefix before its `{`.

The tool keeps the `bubblepopFrames` records with `animated` > 0 and `bubblepopFrames` >=
`--min-frames`, and prints the filter. For each numeric field it prints median, minimum,
maximum and count over the kept records; for `thermal` and `lowPower` the count of each value.
It lists the `bubblepopIdle` and `bubblepopIdleEnded` lines. It reads the record before
2026-12-03 (ten fields) and the record with the time split, CPU and heat fields.

`--compare OTHER` prints, for each numeric field, the median in FILE, the median in OTHER and
the ratio OTHER / FILE. `--json` prints the same as one JSON object.

Exit status: 1 when FILE (or OTHER) has no `bubblepopFrames` record, 2 on a usage error, else 0.
Python standard library only.
"""
import argparse
import json
import statistics
import sys

# The fields of the record, in the order of the format string in BubblePopView.m
# (tools/ios/test_frame_record.py checks that the two agree).
FRAME_FIELDS = (
    "bubblepopFrames", "seconds", "fps", "frameMsMedian", "frameMsMax", "presentationMsMean",
    "renderMsMean", "animated", "width", "height", "ticks", "renders", "turns", "skipped",
    "engineMsMean", "decodeMsMean", "planMsMean", "uploadMsMean", "acquireMsMean",
    "encodeMsMean", "submitMsMean", "presentMsMean", "dataBytes", "tileBytes", "gpuPassMs",
    "tickMsMedian",
    "displayHz", "cpuMs", "cpuShare", "thermal", "lowPower",
)
# Fields whose values are counted, not summarised as numbers.
STATE_FIELDS = ("thermal", "lowPower")
IDLE_KEYS = ("bubblepopIdle", "bubblepopIdleEnded")


def json_lines(text):
    """Every JSON object in `text` that starts at the first `{` of a line."""
    decoder = json.JSONDecoder()
    for line in text.splitlines():
        start = line.find("{")
        if start < 0:
            continue
        try:
            value, _ = decoder.raw_decode(line[start:])
        except ValueError:
            continue
        if isinstance(value, dict):
            yield value


def is_number(value):
    return isinstance(value, (int, float)) and not isinstance(value, bool)


def read_log(text, min_frames):
    """The records of one log: all frame records, the kept ones, and the idle lines."""
    frames, idle = [], []
    for value in json_lines(text):
        if "bubblepopFrames" in value:
            frames.append(value)
        elif any(key in value for key in IDLE_KEYS):
            idle.append(value)
    kept = [r for r in frames
            if is_number(r.get("animated")) and r["animated"] > 0
            and is_number(r.get("bubblepopFrames")) and r["bubblepopFrames"] >= min_frames]
    return frames, kept, idle


def field_order(records):
    """FRAME_FIELDS first, then any other field in the order in which it first appears."""
    order = list(FRAME_FIELDS)
    for record in records:
        for key in record:
            if key not in order:
                order.append(key)
    return order


def summarise(frames, kept, idle, min_frames):
    numbers, states = {}, {}
    for key in field_order(kept):
        values = [r[key] for r in kept if key in r]
        if key in STATE_FIELDS:
            counts = {}
            for v in values:
                name = json.dumps(v) if not isinstance(v, str) else v
                counts[name] = counts.get(name, 0) + 1
            if counts:
                states[key] = counts
            continue
        values = [v for v in values if is_number(v)]
        if values:
            numbers[key] = {"median": statistics.median(values), "min": min(values),
                            "max": max(values), "count": len(values)}
    return {
        "filter": "animated > 0 and bubblepopFrames >= %d" % min_frames,
        "records": len(frames),
        "kept": len(kept),
        "fields": numbers,
        "states": states,
        "idle": idle,
    }


def number_text(value):
    if isinstance(value, int):
        return str(value)
    return ("%.3f" % value).rstrip("0").rstrip(".")


def print_summary(name, summary):
    print("%s: %d records, %d kept (filter: %s)" % (name, summary["records"], summary["kept"],
                                                     summary["filter"]))
    if summary["fields"]:
        print("%-20s %12s %12s %12s %6s" % ("field", "median", "min", "max", "count"))
        for key, s in summary["fields"].items():
            print("%-20s %12s %12s %12s %6d" % (key, number_text(s["median"]), number_text(s["min"]),
                                               number_text(s["max"]), s["count"]))
    for key, counts in summary["states"].items():
        print("%s: %s" % (key, ", ".join("%s %d" % (v, n) for v, n in sorted(counts.items()))))
    for line in summary["idle"]:
        print(json.dumps(line, separators=(",", ":")))


def compare(a, b):
    """For each numeric field of either summary: median of a, median of b, and b / a."""
    rows = {}
    keys = list(a["fields"]) + [k for k in b["fields"] if k not in a["fields"]]
    for key in keys:
        ma = a["fields"].get(key, {}).get("median")
        mb = b["fields"].get(key, {}).get("median")
        ratio = mb / ma if is_number(ma) and is_number(mb) and ma != 0 else None
        rows[key] = {"median": ma, "otherMedian": mb, "ratio": ratio}
    return rows


def print_compare(rows):
    print("%-20s %12s %12s %8s" % ("field", "median", "other", "ratio"))
    for key, r in rows.items():
        cell = lambda v: "-" if v is None else number_text(v)
        ratio = "-" if r["ratio"] is None else "%.3f" % r["ratio"]
        print("%-20s %12s %12s %8s" % (key, cell(r["median"]), cell(r["otherMedian"]), ratio))


def load(path, min_frames):
    try:
        with open(path, encoding="utf-8", errors="replace") as handle:
            text = handle.read()
    except OSError as error:
        print("frame-record: %s" % error, file=sys.stderr)
        sys.exit(2)
    frames, kept, idle = read_log(text, min_frames)
    if not frames:
        print("frame-record: %s has no bubblepopFrames record" % path, file=sys.stderr)
        sys.exit(1)
    return summarise(frames, kept, idle, min_frames)


def main(argv=None):
    parser = argparse.ArgumentParser(description="Summarise the BubblePopView frame record.")
    parser.add_argument("file")
    parser.add_argument("--compare", metavar="OTHER")
    parser.add_argument("--min-frames", type=int, default=3)
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args(argv)
    summary = load(args.file, args.min_frames)
    other = load(args.compare, args.min_frames) if args.compare else None
    if args.json:
        out = {"file": args.file, "summary": summary}
        if other is not None:
            out["other"] = {"file": args.compare, "summary": other}
            out["compare"] = compare(summary, other)
        print(json.dumps(out, indent=1))
        return 0
    print_summary(args.file, summary)
    if other is not None:
        print()
        print_summary(args.compare, other)
        print()
        print_compare(compare(summary, other))
    return 0


if __name__ == "__main__":
    sys.exit(main())
