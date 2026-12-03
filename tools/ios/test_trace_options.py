#!/usr/bin/env python3
"""Checks of -BubblePopTrace and -BubblePopSnapshotAt of BubblePopView (issue 1386, stage 0).

On any machine: the view reads both options from the launch arguments, builds the frame record
with BubblePopFrameTraceRecord and the snapshot times with BubblePopSnapshotTimes
(BubblePopTrace.h), keeps window.png without the option; trace_to_perfetto.py draws a record with
the fields of BubblePopTrace.h as spans on the tracks "frame total" and "engine session", and a
presentation turn record on the track "scripts".
On a Mac (clang with Foundation): compiles and runs test_trace_options.m, and feeds the record
that it writes to trace_to_perfetto.py.
Prints one line per check and "N pass, M fail (out of T)"; exit 1 when a check fails.
"""
import importlib.util
import json
import os
import platform
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CONVERTER = os.path.join(HERE, "..", "..", "labs", "demos", "foafnaut", "tools", "trace_to_perfetto.py")
results = []


def check(what, ok):
    results.append(bool(ok))
    print(("PASS " if ok else "FAIL ") + what)


spec = importlib.util.spec_from_file_location("trace_to_perfetto", CONVERTER)
perfetto = importlib.util.module_from_spec(spec)
spec.loader.exec_module(perfetto)

view = open(os.path.join(HERE, "BubblePopView.m"), encoding="utf-8").read()
header = open(os.path.join(HERE, "BubblePopTrace.h"), encoding="utf-8").read()
check("the view imports BubblePopTrace.h", '#import "BubblePopTrace.h"' in view)
check("both options are read from the launch arguments only",
      "volatileDomainForName:NSArgumentDomain" in view.split("- (void)readTraceOptions")[1].split("\n}\n")[0])
check("the view builds frame records with BubblePopFrameTraceRecord", "BubblePopFrameTraceRecord(" in view)
check("the view parses snapshot times with BubblePopSnapshotTimes", "BubblePopSnapshotTimes(" in view)
check("without the option the picture is window.png (pull-window.sh)", '@"window.png"' in view)
check("no fixed 3000 ms snapshot test left in the view", "time > 3000" not in view)

# The record form of BubblePopTrace.h, as the header builds it.
keys = re.findall(r'@"(\w+)": @\(', header.split("BubblePopFrameTraceRecord")[1])
check("the header record has t, frame, totalMs, sessionMs",
      all(k in keys for k in ["t", "frame", "totalMs", "sessionMs"]))
check("the header record type is native-html-frame", '@"type": @"native-html-frame"' in header)


def tracks(records):
    events = perfetto.events(records, 1)
    return {perfetto.TRACKS[e["tid"] - 1]: e for e in events if e["ph"] == "X"}


frame = {"type": "native-html-frame", "t": 1234.57, "frame": 7, "totalMs": 12.35, "sessionMs": 9.88,
         "turnMs": 1.5, "pageClockMs": 4021, "result": 1, "scale": 3.0}
spans = tracks([frame])
check("trace_to_perfetto draws the frame total", "frame total" in spans
      and spans["frame total"]["ts"] == round((1234.57 - 12.35) * 1000))
check("trace_to_perfetto draws the render call as the engine session", "engine session" in spans
      and spans["engine session"]["dur"] == round(9.88 * 1000))
check("the page clock is in the span's args", spans.get("frame total", {}).get("args", {}).get("pageClockMs") == 4021)
turn = {"type": "native-html-script", "cause": "presentation", "t": 1220.0, "leanMs": 1.5, "advanceMs": 16}
check("a presentation turn record is drawn on scripts", "scripts" in tracks([turn]))
check("the view writes the turn record with leanMs", '@"native-html-script"' in view and '@"leanMs"' in view)

if platform.system() == "Darwin":
    with tempfile.TemporaryDirectory() as tmp:
        exe = os.path.join(tmp, "test_trace_options")
        built = subprocess.run(["clang", "-fobjc-arc", "-framework", "Foundation", "-I", HERE,
                                os.path.join(HERE, "test_trace_options.m"), "-o", exe])
        check("test_trace_options.m compiles", built.returncode == 0)
        if built.returncode == 0:
            out = os.path.join(tmp, "record.json")
            run = subprocess.run([exe, out])
            check("test_trace_options.m passes", run.returncode == 0)
            if os.path.exists(out):
                record = json.load(open(out))
                check("the record of the header is drawn by trace_to_perfetto",
                      {"frame total", "engine session"} <= set(tracks([record])))
else:
    print("SKIP test_trace_options.m (needs a Mac: clang with Foundation)")

print(f"{sum(results)} pass, {len(results) - sum(results)} fail (out of {len(results)})")
sys.exit(0 if all(results) else 1)
