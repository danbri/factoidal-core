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
    # The unnamed %s before the closing brace: the fields that only some records have
    # (BubblePopView.m, flushRecordAt:), empty here.
    extra = len(re.findall(r"%(?:\.\d+)?[dfs]", python)) - len(names)
    return python % (args + ("",) * extra), names


def sample(names):
    values = {}
    for i, name in enumerate(names):
        values[name] = i + 3
    values.update({"seconds": 1.004, "fps": 58.8, "frameMsMedian": 9.5, "cpuShare": 0.41,
                   "thermal": "fair", "lowPower": "false", "animated": 12, "shaderTest": "none",
                   "gpuLoop": "false", "gpuPassOrderMs": 0.0, "frameLatency": 2, "preferredHz": 60,
                   "frameTime": "target", "timeSteps": 0, "timeStepMsMin": 0, "timeStepMsMax": 0})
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
    check("the format ends with the %s of the fields that only some records have",
          fmt.endswith('"frameLatency":%u%s}\n'), repr(fmt[-40:]))
    if fmt.endswith("%s}\n"):
        conversions = conversions[:-1]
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
            values.update({"cpuMs": 400.0 + 100 * i, "thermal": thermal, "lowPower": low,
                           "gpuPassSamples": i + 1, "gpuPassMs": 10.0 * (i + 1)})
            new_lines.append(fill(fmt, values)[0].rstrip("\n"))
        small = sample(names)
        small.update({"bubblepopFrames": 2, "gpuPassSamples": 4})
        still = sample(names)
        still.update({"animated": 0, "gpuPassSamples": 5})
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
        check("new record: thermal, lowPower, shaderTest, gpuLoop and frameTime are counted",
              summary.get("states") == {"thermal": {"nominal": 1, "fair": 2},
                                        "lowPower": {"false": 2, "true": 1},
                                        "shaderTest": {"none": 3}, "gpuLoop": {"false": 3},
                                        "frameTime": {"target": 3}},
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

        # gpuPassMs as a series: only from records where gpuPassSamples went up.
        def series(rows, **fixed):
            lines = []
            for row in rows:
                values = sample(names)
                values.update(fixed)
                values.update(row)
                line = fill(fmt, values)[0].rstrip("\n")
                more = {k: v for k, v in row.items() if k not in names}
                if more:
                    record = json.loads(line)
                    record.update(more)
                    line = json.dumps(record, separators=(",", ":"))
                lines.append(line)
            return lines

        constant = write(tmp, "constant.log", series(
            [{"gpuPassSamples": 1, "gpuPassMs": 107.743} for _ in range(6)]))
        rc, out, err = run([constant, "--json"])
        summary = json.loads(out)["summary"] if out else {}
        check("constant gpuPassMs with one sample: exit 1 (data defect)", rc == 1, "rc %d" % rc)
        check("constant gpuPassMs: the defect is named",
              summary.get("defects") == ["gpuPassMs: one sample only, not valid as a series"]
              and "one sample only" in err, str(summary.get("defects")) + err)
        check("constant gpuPassMs: only the record with the new sample counts",
              summary.get("fields", {}).get("gpuPassMs", {}).get("count") == 1,
              str(summary.get("fields", {}).get("gpuPassMs")))
        rc, out, err = run([constant])
        check("constant gpuPassMs: text output prints the defect line",
              rc == 1 and "gpuPassMs: one sample only, not valid as a series" in out, out[-300:])

        rising = write(tmp, "rising.log", series(
            [{"gpuPassSamples": n, "gpuPassMs": ms}
             for n, ms in [(1, 100.0), (1, 100.0), (3, 90.0), (3, 90.0), (5, 80.0)]]))
        rc, out, err = run([rising, "--json"])
        gpu = json.loads(out)["summary"]["fields"].get("gpuPassMs", {}) if rc == 0 else {}
        check("rising samples: exit 0, gpuPassMs from the 3 records with a new sample, median 90",
              rc == 0 and gpu.get("count") == 3 and gpu.get("median") == 90.0, "rc %d %s" % (rc, gpu))

        nosamples = write(tmp, "zero.log", series([{"gpuPassSamples": 0, "gpuPassMs": -1}] * 3))
        rc, out, err = run([nosamples, "--json"])
        summary = json.loads(out)["summary"] if rc == 0 else {}
        check("no GPU sample: exit 0, note, no gpuPassMs field",
              rc == 0 and summary.get("notes") == ["gpuPassMs: no sample"]
              and "gpuPassMs" not in summary.get("fields", {}), str(summary.get("notes")))

        # The record of commit d5747adae: gpuPassMs and no gpuPassSamples.
        early = json.loads(OLD[0])
        early.update({"acquireMsMean": 25.0, "cpuShare": 0.85, "gpuPassMs": 107.743})
        early_path = write(tmp, "early.log", [json.dumps(early)] * 3)
        rc, out, err = run([early_path, "--json"])
        summary = json.loads(out)["summary"] if rc == 0 else {}
        check("record with gpuPassMs and no gpuPassSamples: exit 0, gpuPassMs left out with a note",
              rc == 0 and "gpuPassMs" not in summary.get("fields", {})
              and summary.get("notes") == ["gpuPassMs: the record has no gpuPassSamples, so gpuPassMs is left out"],
              str(summary.get("notes")))

        # Limit verdict: medians of the records after the first 3 s (seconds 1.004 each, so the
        # first 3 records are left out).
        def verdict(rows):
            path = write(tmp, "verdict.log", series(rows, gpuPassSamples=0))
            code, text, _ = run([path, "--json"])
            return json.loads(text)["summary"] if code == 0 else {}

        warm = [{"acquireMsMean": 0.02, "cpuShare": 0.99}] * 3
        summary = verdict(warm + [{"acquireMsMean": a, "cpuShare": 0.8} for a in (20.0, 37.0, 30.0)])
        check("verdict: GPU or display when the median wait for the drawable is above 2 ms",
              summary.get("limit") == "limit: GPU or display (wait for the drawable 30 ms)"
              and summary.get("limitRecords") == 3, str(summary.get("limit")))
        summary = verdict([{"acquireMsMean": 40.0, "cpuShare": 0.5}] * 3 +
                          [{"acquireMsMean": 0.5, "cpuShare": c} for c in (0.95, 0.92, 0.97)])
        check("verdict: CPU when the wait is short and cpuShare >= 0.9",
              summary.get("limit") == "limit: CPU (main thread)", str(summary.get("limit")))
        summary = verdict([{"acquireMsMean": 0.5, "cpuShare": 0.5}] * 6)
        check("verdict: not clear otherwise", summary.get("limit") == "limit: not clear",
              str(summary.get("limit")))
        summary = verdict(warm + [{"acquireMsMean": 0.5, "cpuShare": 0.5}] * 3)
        check("verdict: the first 3 s are left out (a long wait there does not count)",
              summary.get("limit") == "limit: not clear", str(summary.get("limit")))
        check("old record: the verdict is not clear (no acquireMsMean)",
              run([old_path, "--json"])[1].count('"limit": "limit: not clear"') == 1)

        # Scale: shown, and --compare warns when the records differ.
        scale2 = write(tmp, "scale2.log", series([{"gpuPassSamples": 0}] * 3, scale=2.0))
        scale3 = write(tmp, "scale3.log", series([{"gpuPassSamples": 0}] * 3, scale=3.0))
        rc, out, err = run([scale2, "--compare", scale3])
        check("--compare warns when the records differ in scale",
              rc == 0 and "warning: the records differ in scale: 2 against 3" in out, out[:400])
        rc, out, err = run([scale3, "--compare", scale3])
        check("--compare gives no scale warning for one scale", rc == 0 and "warning" not in out, out[:200])
        rc, out, err = run([scale2])
        check("the scale is shown", rc == 0 and "\nscale " in out, out[-600:])

        # shaderTest: a test shader run gets a note, and --compare warns.
        flat = write(tmp, "flat.log", series([{"gpuPassSamples": 0}] * 3, shaderTest="flat"))
        rc, out, err = run([flat, "--json"])
        summary = json.loads(out)["summary"] if rc == 0 else {}
        check("shaderTest flat: exit 0, counted, and noted as not a frame rate of the product",
              rc == 0 and summary.get("states", {}).get("shaderTest") == {"flat": 3}
              and summary.get("notes") == ["gpuPassMs: no sample",
                                           "shaderTest: flat: test shader change; not a frame "
                                           "rate of the product"], str(summary.get("notes")))
        rc, out, err = run([scale3, "--compare", flat])
        check("--compare warns when the records differ in shaderTest",
              rc == 0 and "warning: the records differ in shaderTest: none against flat" in out,
              out[:600])
        rc, out, err = run([scale3])
        check("shaderTest none: no shaderTest note", rc == 0 and "test shader change" not in out,
              out[-400:])
        split = series([{"gpuPassSamples": 0, "gpuPassRejects": 9, "gpuPassRejectZero": 1,
                         "gpuPassRejectMax": 7, "gpuPassRejectOrder": 1}] * 3)
        rc, out, err = run([write(tmp, "split.log", split), "--json"])
        fields = json.loads(out)["summary"]["fields"] if rc == 0 else {}
        check("the reject reasons are summarised",
              [fields.get(k, {}).get("median") for k in
               ("gpuPassRejectZero", "gpuPassRejectMax", "gpuPassRejectOrder")] == [1, 7, 1],
              str({k: v for k, v in fields.items() if "Reject" in k}))

        check("gpuLoop, gpuPassOrderMs and frameLatency are the last three fields of the record",
              names[-3:] == ["gpuLoop", "gpuPassOrderMs", "frameLatency"], str(names[-3:]))
        rc, out, err = run([write(tmp, "order.log", series([{"gpuPassSamples": 0,
                                                              "gpuPassOrderMs": 2.5}] * 3)), "--json"])
        fields = json.loads(out)["summary"]["fields"] if rc == 0 else {}
        check("gpuPassOrderMs is summarised as a number",
              fields.get("gpuPassOrderMs", {}).get("median") == 2.5, str(fields.get("gpuPassOrderMs")))

        # gpuLoop: warm-up records with turns and a busy CPU, then loop records.
        warmup = [{"gpuPassSamples": 0, "turns": 30, "cpuShare": 0.99, "acquireMsMean": 0.1,
                   "fps": 12.0}] * 4
        def loop_rows(fps, acquire, share=0.99):
            return [{"gpuPassSamples": 0, "gpuLoop": "true", "turns": 0, "engineMsMean": 0,
                     "presentationMsMean": 0, "fps": fps, "acquireMsMean": acquire,
                     "cpuShare": share, "displayHz": 120}] * 4
        gpu_bound = write(tmp, "loop-gpu.log", series(warmup + loop_rows(40.0, 20.0)))
        rc, out, err = run([gpu_bound, "--json"])
        summary = json.loads(out)["summary"] if rc == 0 else {}
        check("gpuLoop: only the loop records are kept, and the filter says so",
              rc == 0 and summary.get("records") == 8 and summary.get("kept") == 4
              and summary.get("filter", "").endswith("and gpuLoop true (the log has GPU loop records)")
              and summary.get("states", {}).get("gpuLoop") == {"true": 4}, str(summary.get("filter")))
        check("gpuLoop: the note and the frame interval are printed",
              reader.GPU_LOOP in summary.get("notes", [])
              and "gpuLoop: frame interval 25 ms (1000 / median fps)" in summary.get("notes", []),
              str(summary.get("notes")))
        check("gpuLoop: GPU pass verdict when fps < 0.9 displayHz and the wait is long",
              summary.get("limit") == "limit (GPU loop): GPU pass (frame interval 25 ms; wait for "
              "the drawable 20 ms)", str(summary.get("limit")))
        rc, out, err = run([write(tmp, "loop-display.log", series(warmup + loop_rows(119.0, 6.0))),
                            "--json"])
        summary = json.loads(out)["summary"] if rc == 0 else {}
        check("gpuLoop: display verdict when fps >= 0.9 displayHz",
              summary.get("limit") == "limit (GPU loop): display (119 fps on a 120 Hz display)",
              str(summary.get("limit")))
        rc, out, err = run([write(tmp, "loop-cpu.log", series(warmup + loop_rows(50.0, 0.5))),
                            "--json"])
        summary = json.loads(out)["summary"] if rc == 0 else {}
        check("gpuLoop: never a CPU verdict, even with cpuShare 0.99 and a short wait",
              summary.get("limit") == "limit (GPU loop): not clear", str(summary.get("limit")))
        rc, out, err = run([gpu_bound])
        check("gpuLoop: text output prints the note", rc == 0 and reader.GPU_LOOP in out, out[-500:])
        rc, out, err = run([scale3, "--compare", gpu_bound])
        check("--compare warns when the records differ in gpuLoop",
              rc == 0 and "warning: the records differ in gpuLoop: false against true" in out,
              out[:600])
        rc, out, err = run([old_path, "--compare", gpu_bound])
        check("--compare: a record without gpuLoop counts as false",
              rc == 0 and "differ in gpuLoop: false against true" in out, out[:600])
        rc, out, err = run([gpu_bound, "--compare", gpu_bound])
        check("--compare: no gpuLoop warning for two loop runs",
              rc == 0 and "differ in gpuLoop" not in out, out[:600])

        # frameLatency: summarised as a number; --compare warns when two runs differ.
        lat1 = write(tmp, "lat1.log", series([{"gpuPassSamples": 0, "frameLatency": 1}] * 3))
        lat2 = write(tmp, "lat2.log", series([{"gpuPassSamples": 0, "frameLatency": 2}] * 3))
        rc, out, err = run([lat2, "--json"])
        summary = json.loads(out)["summary"] if rc == 0 else {}
        check("frameLatency is summarised as a number and listed",
              summary.get("fields", {}).get("frameLatency", {}).get("median") == 2
              and summary.get("frameLatencies") == [2], str(summary.get("fields", {}).get("frameLatency")))
        rc, out, err = run([lat1, "--compare", lat2])
        check("--compare warns when the records differ in frameLatency",
              rc == 0 and "warning: the records differ in frameLatency: 1 against 2" in out, out[:600])
        rc, out, err = run([lat2, "--compare", lat2])
        check("--compare: no frameLatency warning for one value",
              rc == 0 and "differ in frameLatency" not in out, out[:600])
        rc, out, err = run([old_path, "--compare", lat2])
        check("--compare: a record without frameLatency counts as 1",
              rc == 0 and "differ in frameLatency: 1 against 2" in out, out[:600])
        rc, out, err = run([old_path, "--compare", lat1])
        check("--compare: no frameLatency warning between a record without the field and 1",
              rc == 0 and "differ in frameLatency" not in out, out[:600])
        rc, out, err = run([lat1, "--compare", lat2, "--json"])
        rows = json.loads(out).get("compare", {}) if rc == 0 else {}
        check("--compare: frameLatency 1 against 2, ratio 2",
              close(rows.get("frameLatency", {}), {"median": 1, "otherMedian": 2, "ratio": 2.0}),
              str(rows.get("frameLatency")))

        # preferredHz (launch argument -BubblePopDisplayHz) and the rate summary: served frames are
        # compared with the ticks that the display gave, never with a fixed 60.
        check("preferredHz follows displayHz in the record",
              names[names.index("displayHz") + 1:names.index("displayHz") + 2] == ["preferredHz"]
              if "displayHz" in names else False, str(names))
        hz90 = write(tmp, "hz90.log", series([{"gpuPassSamples": 0, "preferredHz": 90, "ticks": 90,
                                               "seconds": 1.0, "bubblepopFrames": 80,
                                               "compositeSameFrames": 5}] * 4))
        rc, out, err = run([hz90, "--json"])
        summary = json.loads(out)["summary"] if rc == 0 else {}
        rate = summary.get("rate", {})
        check("rate: ticks/s 90, served/s 85 (frames + compositeSame), served/tick 85/90",
              close(rate, {"ticksPerSecond": 90.0, "servedPerSecond": 85.0,
                           "servedPerTick": 85.0 / 90.0, "seconds": 4.0, "ticks": 360, "served": 340}),
              str(rate))
        check("preferredHz is listed and summarised as a number",
              summary.get("preferredHzs") == [90]
              and summary.get("fields", {}).get("preferredHz", {}).get("median") == 90,
              str(summary.get("preferredHzs")))
        rc, out, err = run([hz90])
        check("text output prints the rate line",
              rc == 0 and "rate: preferredHz 90, ticks/s 90, served/s 85, served/tick 0.944" in out,
              out[-600:])
        hz120 = write(tmp, "hz120.log", series([{"gpuPassSamples": 0, "preferredHz": 120,
                                                 "ticks": 120, "seconds": 1.0,
                                                 "bubblepopFrames": 120}] * 3))
        rc, out, err = run([hz120, "--json"])
        rate = (json.loads(out)["summary"] if rc == 0 else {}).get("rate", {})
        check("120 ticks and 120 frames in 1 s: served/tick 1, not 2 (no fixed 60)",
              close(rate, {"servedPerTick": 1.0, "ticksPerSecond": 120.0}),
              str(rate))
        rc, out, err = run([lat2, "--compare", hz90])
        check("--compare warns when the records differ in preferredHz",
              rc == 0 and "warning: the records differ in preferredHz: 60 against 90" in out, out[:600])
        rc, out, err = run([old_path, "--compare", lat2])
        check("--compare: a record without preferredHz counts as 60",
              rc == 0 and "differ in preferredHz" not in out, out[:600])
        phone = os.path.join(os.path.dirname(READER), "perf", "phone-records.py")
        r = subprocess.run([sys.executable, phone, hz90], capture_output=True, text=True)
        check("phone-records.py prints ticks/s, served/tick and preferredHz",
              r.returncode == 0 and "ticks/s 90.0  served/tick 0.94  preferredHz 90" in r.stdout,
              r.stdout[:600] + r.stderr[-300:])

        # Frame time fields (launch argument -BubblePopFrameTime): steps of the animation time.
        check("the frame time fields follow preferredHz, in order",
              names[names.index("preferredHz") + 1:names.index("preferredHz") + 7] ==
              ["tickIntervalMs", "callbackLateMsMax", "timeStepMsMin", "timeStepMsMax", "timeSteps",
               "frameTime"] if "preferredHz" in names else False, str(names))
        uneven = write(tmp, "uneven.log", series([
            {"gpuPassSamples": 0, "frameTime": "callback", "timeSteps": 58, "timeStepMsMin": 14,
             "timeStepMsMax": 21, "callbackLateMsMax": 6.4, "tickIntervalMs": 16.7},
            {"gpuPassSamples": 0, "frameTime": "callback", "timeSteps": 59, "timeStepMsMin": 16,
             "timeStepMsMax": 17, "callbackLateMsMax": 1.2, "tickIntervalMs": 16.7},
            {"gpuPassSamples": 0, "frameTime": "callback", "timeSteps": 1, "timeStepMsMin": 40,
             "timeStepMsMax": 40, "callbackLateMsMax": 0.5, "tickIntervalMs": 16.7},
            {"gpuPassSamples": 0, "frameTime": "callback", "timeSteps": 60, "timeStepMsMin": 15,
             "timeStepMsMax": 18, "callbackLateMsMax": 2.0, "tickIntervalMs": 16.7}]))
        rc, out, err = run([uneven, "--json"])
        summary = json.loads(out)["summary"] if rc == 0 else {}
        steps = summary.get("steps", {})
        check("steps: 2 of 3 seconds uneven (a record with 1 step is not counted), spread max 7",
              close(steps, {"seconds": 3, "uneven": 2, "share": 2 / 3, "spreadMax": 7,
                            "callbackLateMsMax": 6.4}), str(steps))
        check("frameTime is counted as a state",
              summary.get("states", {}).get("frameTime") == {"callback": 4},
              str(summary.get("states", {}).get("frameTime")))
        check("a spread of exactly 1 ms is even; above 2 ms is uneven",
              not (17 - 16 > reader.UNEVEN_STEP_MS) and (18 - 15 > reader.UNEVEN_STEP_MS))
        rc, out, err = run([uneven])
        check("text output prints the steps line",
              rc == 0 and "steps: 2 of 3 seconds with (max - min) step above 2 ms (share 0.667);"
              " largest (max - min) 7 ms; callbackLateMsMax 6.4 ms" in out, out[-700:])
        rc, out, err = run([old_path, "--json"])
        steps = (json.loads(out)["summary"] if rc == 0 else {}).get("steps", {})
        check("a record without the frame time fields: no steps counted",
              steps.get("seconds") == 0 and steps.get("share") is None, str(steps))
        r = subprocess.run([sys.executable, phone, uneven], capture_output=True, text=True)
        check("phone-records.py prints the steps for each part",
              r.returncode == 0 and "uneven 2 of 3 s  spreadMax 7  callbackLateMsMax 6.4"
              "  tickIntervalMs 16.7  frameTime callback" in r.stdout, r.stdout[:900] + r.stderr[-300:])
        r = subprocess.run([sys.executable, phone, old_path], capture_output=True, text=True)
        check("phone-records.py: no steps line for a record without the fields",
              r.returncode == 0 and "steps of the animation time" not in r.stdout, r.stdout[:600])

        # The start line (BubblePopStartup.h): kept as the summary's `start` and printed.
        start_line = ('{"bubblepopStart":{"beforeMain":350.0,"mainToPageRead":150.0,"pageReadToView":20.0,'
                      '"audioSession":80.0,"engineStart":100.0,"toFirstDraw":200.0,"sessionStart":100.0,'
                      '"firstTurn":400.0,"toRenderCall":50.0,"renderCall":300.0,"toPresented":null,'
                      '"totalMs":1750.0,"totalFrom":"process","firstRender":{"engine":40.5,"submit":6.25},'
                      '"missing":["presented"]}}')
        started = write(tmp, "start.log", ["2026-12-04 BubblePopView[1] " + start_line] +
                        series([{"gpuPassSamples": 0}] * 3))
        rc, out, err = run([started, "--json"])
        summary = json.loads(out)["summary"] if rc == 0 else {}
        check("start line: kept as `start`, not in the idle lines",
              (summary.get("start") or {}).get("firstTurn") == 400.0
              and not any("bubblepopStart" in x for x in summary.get("idle", [])), str(summary.get("start")))
        rc, out, err = run([started])
        check("start line: text output",
              rc == 0 and "start: beforeMain 350, mainToPageRead 150," in out
              and "toPresented -; total 1750 ms from process; missing presented" in out
              and "start: first render engine 40.5, submit 6.25" in out, out[-900:])
        rc, out, err = run([lat2, "--json"])
        check("no start line: start is None", rc == 0 and json.loads(out)["summary"].get("start") is None)

        # Fields that only some records have: frameClass (counts added), the sound fields.
        extra = [{"gpuPassSamples": 0, "frameClass": {"layout": 1, "paint": 59}, "audioState": "running",
                  "audioContexts": 1, "sinkFramesRead": 48000, "sinkUnderruns": 0}] * 3
        rc, out, err = run([write(tmp, "extra.log", series(extra)), "--json"])
        summary = json.loads(out)["summary"] if rc == 0 else {}
        check("frameClass: the counts of the kept records are added",
              summary.get("frameClasses") == {"layout": 3, "paint": 177}, str(summary.get("frameClasses")))
        check("audioState is counted as a state; sinkFramesRead is a number",
              summary.get("states", {}).get("audioState") == {"running": 3}
              and summary.get("fields", {}).get("sinkFramesRead", {}).get("median") == 48000,
              str(summary.get("states")))
        rc, out, err = run([write(tmp, "extra.log", series(extra))])
        check("frameClass: text output prints the counts",
              rc == 0 and "frameClass: layout 3, paint 177" in out, out[-500:])
        # Memory: first, last, max and growth for each minute (seconds 1.004 for each record).
        mem = [{"gpuPassSamples": 0, "footprintMb": 100.0 + 2 * i, "threads": 12 + (i == 1)}
               for i in range(4)]
        rc, out, err = run([write(tmp, "mem.log", series(mem)), "--json"])
        memory = json.loads(out)["summary"].get("memory", {}) if rc == 0 else {}
        fp = memory.get("footprintMb", {})
        check("memory: footprintMb first 100, last 106, max 106, 6 MB in 3.012 s for each minute",
              fp.get("first") == 100 and fp.get("last") == 106 and fp.get("max") == 106
              and abs(fp.get("perMinute", 0) - 6 * 60 / 3.012) < 1e-6, str(memory))
        check("memory: threads max 13, no footprintPeakMb when no record has it",
              memory.get("threads", {}).get("max") == 13 and "footprintPeakMb" not in memory, str(memory))
        rc, out, err = run([write(tmp, "mem.log", series(mem))])
        check("memory: text output prints a line for footprintMb",
              rc == 0 and "footprintMb: first 100, last 106, max 106, per minute 119.522" in out, out[-600:])
        one = [{"gpuPassSamples": 0, "footprintMb": 50.0}]
        rc, out, err = run([write(tmp, "mem1.log", series(one)), "--json"])
        memory = json.loads(out)["summary"].get("memory", {}) if rc == 0 else {}
        check("memory: one record gives no growth", memory.get("footprintMb", {}).get("perMinute", 0) is None,
              str(memory))
        # Compositor layer fields (-BubblePopLayers 1): totals, peaks and reasons over all records.
        lay = [{"gpuPassSamples": 0, "compositeFrames": 50, "compositeSameFrames": 2, "fallbackFrames": 3,
                "rastersMade": 4 - 2 * i, "rasterPx": 1000, "compositeErrors": 0,
                "textureBytes": 4000, "textureBytesPeak": 4000 + i, "compositeOpsMean": 12.5,
                "compositeOpsMax": 13 + i, "gpuRasterMs": 2.5, "gpuCompositeMs": 0.8,
                "fallbackReasons": {"opacity-layer": 2, "marks": 1}} for i in range(3)]
        rc, out, err = run([write(tmp, "layers.log", series(lay)), "--json"])
        summary = json.loads(out)["summary"] if rc == 0 else {}
        layers = summary.get("layers", {})
        check("layers: counts added, peaks the largest, reasons added by reason",
              layers.get("compositeFrames") == 150 and layers.get("rastersMade") == 6
              and layers.get("compositeSameFrames") == 6 and layers.get("textureBytesPeak") == 4002
              and layers.get("compositeOpsMax") == 15
              and layers.get("fallbackReasons") == {"marks": 3, "opacity-layer": 6}, str(layers))
        check("layers: gpuCompositeMs is summarised as a number",
              summary.get("fields", {}).get("gpuCompositeMs", {}).get("median") == 0.8,
              str(summary.get("fields", {}).get("gpuCompositeMs")))
        rc, out, err = run([write(tmp, "layers.log", series(lay))])
        check("layers: text output prints the totals and the reasons",
              rc == 0 and "layers: compositeFrames 150," in out
              and "fallbackReasons: marks 3, opacity-layer 6" in out, out[-700:])
        rc, out, err = run([lat2, "--json"])
        summary = json.loads(out)["summary"] if rc == 0 else {}
        check("a record with no layer field: layers is empty", summary.get("layers") == {},
              str(summary.get("layers")))
        check("a record with no frameClass: frameClasses is empty, no audioState",
              summary.get("frameClasses") == {} and "audioState" not in summary.get("states", {}),
              str(summary.get("frameClasses")))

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
