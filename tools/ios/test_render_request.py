#!/usr/bin/env python3
"""The fixed fields of the iOS host's render request are the same in the three places that build it.

The places (keep them equal; this test reads their source):
  tools/ios/BubblePopView.m        the app (`NSMutableDictionary *request = [@{@"cpu": ...`)
  tools/ios/replay-frame-loop.py   the replay of the app on Linux (`request = {"cpu": False, ...`)
  tools/frame_budget_lib.py        the frame budget gate (`run_page`, the same form)
A field that one of them sends and another does not makes the Linux numbers those of another
request: on 2026-12-04 the app did not send `layoutSections`, and each render call with a new
layout wrote the layout as decimal text (1,345 M of 2,795 M instructions on long-text.html, issue
https://github.com/danbri/factoidal-core/issues/1395).
Prints one line per check and "N pass, M fail (out of T)"; exit 1 when a check fails.
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
TOOLS = os.path.dirname(HERE)
results = []


def check(what, ok):
    results.append(bool(ok))
    print(("PASS " if ok else "FAIL ") + what)


def objc_fields(text):
    m = re.search(r'NSMutableDictionary \*request = \[@\{(.*?)\} mutableCopy\];', text, re.S)
    if not m:
        return None
    return dict(re.findall(r'@"(\w+)":\s*@?\(?([^,}]+?)\)?\s*(?:,|$)', m.group(1)))


def py_fields(text):
    m = re.search(r'request = \{("cpu": False.*?)\}', text, re.S)
    if not m:
        return None
    return dict(re.findall(r'"(\w+)":\s*([^,}]+?)\s*(?:,|$)', m.group(1)))


view = open(os.path.join(HERE, "BubblePopView.m"), encoding="utf-8").read()
replay = open(os.path.join(HERE, "replay-frame-loop.py"), encoding="utf-8").read()
budget = open(os.path.join(TOOLS, "frame_budget_lib.py"), encoding="utf-8").read()
fv, fr, fb = objc_fields(view), py_fields(replay), py_fields(budget)
check("the app's render request is found", fv is not None)
check("the replay's render request is found", fr is not None)
check("the frame budget's render request is found", fb is not None)
if fv and fr and fb:
    names = set(fv)
    check("the replay sends the fields of the app (%s)" % sorted(names), set(fr) == names)
    check("the frame budget sends the fields of the app", set(fb) == names)
    for name in ("layoutSections", "nativeAnimation"):
        check("the app sends %s true" % name, fv.get(name) in ("YES",))
        check("the replay sends %s true" % name, fr.get(name) == "True")
        check("the frame budget sends %s true" % name, fb.get(name) == "True")
    for name in ("cpu", "checks"):
        check("%s is false in all three" % name,
              fv.get(name) == "NO" and fr.get(name) == "False" and fb.get(name) == "False")


def mutate(text, old, new):
    return text.replace(old, new, 1)


# The test fails when a place drops the field (mutation checks of the parser).
cut = objc_fields(mutate(view, '@"layoutSections": @YES,', ""))
check("mutation: the app without layoutSections is seen", cut is not None and "layoutSections" not in cut)
cut = py_fields(mutate(replay, '"layoutSections": True, ', ""))
check("mutation: the replay without layoutSections is seen", cut is not None and "layoutSections" not in cut)

print(f"{sum(results)} pass, {len(results) - sum(results)} fail (out of {len(results)})")
sys.exit(0 if all(results) else 1)
