#!/usr/bin/env python3
"""Linux test of tools/ios/frame-record.py and of the record format in tools/ios/BubblePopView.m.

No Xcode. Reads the format string of the bubblepopFrames line out of BubblePopView.m, fills it
as printf would, and checks that the line is JSON with the field names that the reader knows.
Then runs the reader on the old record (two lines from a phone run) and on new lines.
Prints "N pass, M fail (out of T)" and exits 1 on a failure.
"""
import importlib.util
import json
import os
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
READER = os.path.join(HERE, "frame-record.py")
VIEW = os.path.join(HERE, "BubblePopView.m")
RESULTS = []

# Two lines of the old record (ten fields), from a run on an iPhone.
OLD = [
    '{"bubblepopFrames":7,"seconds":1.086,"fps":6.4,"frameMsMedian":122.4,"frameMsMax":292.6,'
    '"presentationMsMean":74.3,"renderMsMean":70.8,"animated":140,"width":1206,"height":2334}',
    '{"bubblepopFrames":7,"seconds":1.121,"fps":6.2,"frameMsMedian":133.2,"frameMsMax":221.8,'
    '"presentationMsMean":67.5,"renderMsMean":85.4,"animated":140,"width":1206,"height":2334}',
]


def check(name, ok, detail=""):
    ok = bool(ok)
    RESULTS.append(ok)
    print(("PASS " if ok else "FAIL ") + name + ("" if ok else "  " + detail))


def close(got, want):
    """True when `got` has the keys of `want` with values within 1e-9."""
    return all(isinstance(got.get(k), (int, float)) and abs(got[k] - v) < 1e-9 for k, v in want.items())


def load_reader():
    spec = importlib.util.spec_from_file_location("frame_record", READER)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def record_format(source):
    """The printf format of the bubblepopFrames line in BubblePopView.m, as the C compiler joins
    its string literals, or None."""
    start = source.find('fprintf(stderr, "{\\"bubblepopFrames\\"')
    if start < 0:
        return None
    pieces = []
    for match in re.finditer(r'"((?:[^"\\]|\\.)*)"', source[start:]):
        pieces.append(match.group(1))
        if match.group(1).endswith("\\n"):
            break
    text = "".join(pieces)
    return text.replace('\\"', '"').replace("\\n", "\n")


def fill(fmt, values):
    """printf of `fmt` with the value of each field name, for %d %u %ld %lu %.Nf %s."""
    names = re.findall(r'"(\w+)":"?%', fmt)
    python = re.sub(r"%l?[ud]|%ld", "%d", fmt)
    args = tuple(values[name] for name in names)
    return python % args, names


def sample(names):
    values = {}
    for i, name in enumerate(names):
        values[name] = i + 3
    values.update({"seconds": 1.004, "fps": 58.8, "frameMsMedian": 9.5, "cpuShare": 0.41,
                   "thermal": "fair", "lowPower": "false", "animated": 12})
    return values


def run(args):
    r = subprocess.run([sys.executable, READER] + args, capture_output=True, text=True)
    return r.returncode, r.stdout, r.stderr


def write(directory, name, lines):
    path = os.path.join(directory, name)
    with open(path, "w", encoding="utf-8") as handle:
        handle.write("\n".join(lines) + "\n")
    return path


def main():
    reader = load_reader()
    with open(VIEW, encoding="utf-8") as handle:
        source = handle.read()
    fmt = record_format(source)
    check("BubblePopView.m has the bubblepopFrames format string", fmt is not None)
    if fmt is None:
        fmt = ""
    names = re.findall(r'"(\w+)":', fmt)
    check("field names in BubblePopView.m and FRAME_FIELDS of the reader agree",
          names == list(reader.FRAME_FIELDS), "%s against %s" % (names, list(reader.FRAME_FIELDS)))
    check("the first ten fields are the old record's, in the same order",
          names[:10] == list(json.loads(OLD[0]).keys()), str(names[:10]))
    conversions = re.findall(r"%[.0-9]*l?[dusf]", fmt)
    check("one printf conversion for each field", len(conversions) == len(names),
          "%d conversions, %d fields" % (len(conversions), len(names)))

    line, filled_names = fill(fmt, sample(names))
    try:
        new_record = json.loads(line)
    except ValueError as error:
        new_record = None
        check("a line printed by the format string is JSON", False, "%s: %r" % (error, line))
    else:
        check("a line printed by the format string is JSON", True)
    check("the printed line ends with one newline", line.endswith("}\n") and line.count("\n") == 1)
    if new_record is not None:
        check("thermal is a string and lowPower a JSON boolean",
              new_record.get("thermal") == "fair" and new_record.get("lowPower") is False,
              str(new_record))

    with tempfile.TemporaryDirectory() as tmp:
        old_path = write(tmp, "old.log", ["2026-12-03 10:00:01 BubblePopView[412] " + OLD[0],
                                          "noise without json", OLD[1]])
        rc, out, err = run([old_path, "--json"])
        check("old record: exit 0", rc == 0, err)
        summary = json.loads(out)["summary"] if rc == 0 else {}
        fields = summary.get("fields", {})
        check("old record: both lines kept, the prefix before { is skipped",
              summary.get("kept") == 2 and summary.get("records") == 2, out[:300])
        check("old record: fps median 6.3, min 6.2, max 6.4, count 2",
              close(fields.get("fps", {}), {"median": 6.3, "min": 6.2, "max": 6.4, "count": 2}),
              str(fields.get("fps")))
        check("old record: no new field is invented", "cpuMs" not in fields and not summary.get("states"))

        new_lines = []
        for i, (thermal, low) in enumerate([("nominal", "false"), ("fair", "false"), ("fair", "true")]):
            values = sample(names)
            values.update({"cpuMs": 400.0 + 100 * i, "thermal": thermal, "lowPower": low})
            new_lines.append(fill(fmt, values)[0].rstrip("\n"))
        small = sample(names)
        small["bubblepopFrames"] = 2
        still = sample(names)
        still["animated"] = 0
        new_lines.append(fill(fmt, small)[0].rstrip("\n"))
        new_lines.append(fill(fmt, still)[0].rstrip("\n"))
        new_lines.append('{"bubblepopIdle":{"seconds":0.512,"cpuMs":31.0,"thermal":"nominal"}}')
        new_lines.append('{"bubblepopIdleEnded":{"seconds":12.250,"cpuMs":0.4}}')
        new_path = write(tmp, "new.log", new_lines)
        rc, out, err = run([new_path, "--json"])
        check("new record: exit 0", rc == 0, err)
        summary = json.loads(out)["summary"] if rc == 0 else {}
        fields = summary.get("fields", {})
        check("new record: filter keeps 3 of 5 (bubblepopFrames 2 and animated 0 left out)",
              summary.get("records") == 5 and summary.get("kept") == 3, out[:300])
        check("new record: the filter is stated",
              summary.get("filter") == "animated > 0 and bubblepopFrames >= 3", str(summary.get("filter")))
        check("new record: cpuMs median 500, min 400, max 600",
              fields.get("cpuMs") == {"median": 500.0, "min": 400.0, "max": 600.0, "count": 3},
              str(fields.get("cpuMs")))
        check("new record: every numeric field of the format is summarised",
              set(fields) == set(n for n in names if n not in reader.STATE_FIELDS), str(sorted(fields)))
        check("new record: thermal and lowPower are counted",
              summary.get("states") == {"thermal": {"nominal": 1, "fair": 2},
                                        "lowPower": {"false": 2, "true": 1}},
              str(summary.get("states")))
        check("new record: both idle lines are listed",
              [list(x)[0] for x in summary.get("idle", [])] == ["bubblepopIdle", "bubblepopIdleEnded"],
              str(summary.get("idle")))
        rc, out, err = run([new_path, "--min-frames", "1"])
        check("--min-frames 1 keeps 4 records", rc == 0 and "5 records, 4 kept" in out, out[:200])
        check("text output names the filter and lists the idle lines",
              "filter: animated > 0 and bubblepopFrames >= 1" in out and '"bubblepopIdleEnded"' in out,
              out[-400:])

        rc, out, err = run([old_path, "--compare", new_path, "--json"])
        rows = json.loads(out).get("compare", {}) if rc == 0 else {}
        check("--compare: fps 6.3 against 58.8, ratio 9.333",
              close(rows.get("fps", {}), {"median": 6.3, "otherMedian": 58.8, "ratio": 58.8 / 6.3}),
              str(rows.get("fps")))
        check("--compare: a field only in OTHER has no ratio",
              rows.get("cpuMs", {}).get("median") is None and rows.get("cpuMs", {}).get("ratio") is None,
              str(rows.get("cpuMs")))
        rc, out, err = run([old_path, "--compare", new_path])
        check("--compare text output has a ratio column", rc == 0 and "ratio" in out and "9.333" in out,
              out[-300:])

        empty = write(tmp, "empty.log", ["no record here", '{"bubblepopTouch":"down"}'])
        rc, out, err = run([empty])
        check("a file with no record: exit 1 and a message", rc == 1 and "no bubblepopFrames" in err,
              "rc %d %s" % (rc, err))
        rc, out, err = run([old_path, "--compare", empty])
        check("--compare with a file with no record: exit 1", rc == 1, "rc %d" % rc)

    # Mutation: the name check must see a renamed field.
    renamed = fmt.replace('"cpuMs"', '"cpuMillis"')
    check("mutation: a renamed field makes the name check fail",
          re.findall(r'"(\w+)":', renamed) != list(reader.FRAME_FIELDS))

    n_fail = RESULTS.count(False)
    print("%d pass, %d fail (out of %d)" % (RESULTS.count(True), n_fail, len(RESULTS)))
    sys.exit(1 if n_fail else 0)


if __name__ == "__main__":
    main()
