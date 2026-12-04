#!/usr/bin/env python3
"""Checks that the layers picture gate covers the page that the iOS test app bundles.

The page list of the gate is tools/ios/layers-gate-pages.json (read by layers_run in
labs/demos/foafnaut/native-desktop/src/gpu.rs). The app bundles DEFAULT_PAGE of
tools/ios/build_device_lib.py. A check fails when that page is not in the list, when its entry is
not marked "bundled": true, or when it has fewer than 4 samples with the exact rule or none of
them at 32 s or later. On every page, a sample with the edge rule must give a "why" text (the
edge rule passes a layer drawn 1 px off; it is for samples at which a layer is in motion, and
the why names the motion). A sample is a number (rule exact) or
{"at": S, "rule": "exact" | "edges", "why": TEXT}; every html path exists.
Prints one line per check and "N pass, M fail (out of T)"; exit 1 when a check fails.
"""
import ast
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, "..", ".."))
results = []


def check(what, ok):
    results.append(bool(ok))
    print(("PASS " if ok else "FAIL ") + what)


def default_page():
    """DEFAULT_PAGE of build_device_lib.py, read from its source (no import: the module needs
    the iOS toolchain paths)."""
    tree = ast.parse(open(os.path.join(HERE, "build_device_lib.py"), encoding="utf-8").read())
    for node in tree.body:
        if isinstance(node, ast.Assign) and any(getattr(t, "id", "") == "DEFAULT_PAGE" for t in node.targets):
            call = node.value
            # os.path.join(HERE, "pages", "<file>")
            parts = [a.value for a in call.args if isinstance(a, ast.Constant)]
            return os.path.relpath(os.path.join(HERE, *parts), ROOT)
    return None


pages = json.load(open(os.path.join(HERE, "layers-gate-pages.json"), encoding="utf-8"))
bundled = default_page()
check(f"DEFAULT_PAGE of build_device_lib.py is read ({bundled})", bundled is not None)
def at(x):
    return x["at"] if isinstance(x, dict) else x


def rule(x):
    return x.get("rule", "exact") if isinstance(x, dict) else "exact"


entries = [p for p in pages if os.path.normpath(p["html"]) == os.path.normpath(bundled or "")]
check("the bundled page is in the gate's page list", len(entries) == 1)
if entries:
    e = entries[0]
    check("its entry is marked bundled", e.get("bundled") is True)
    exact = [at(x) for x in e["samples"] if rule(x) == "exact"]
    check(f"it has at least 4 samples with the exact rule ({len(exact)})", len(exact) >= 4)
    check("one exact sample is at 32 s or later", any(t >= 32 for t in exact))
check("no other entry is marked bundled",
      all(p.get("bundled") is not True for p in pages if p not in entries))
for p in pages:
    check(f"{p['name']}: no page-level rule (the rule is a property of a sample)", "rule" not in p)
    check(f"{p['name']}: every sample has a time and rule exact or edges",
          all(isinstance(at(x), (int, float)) and rule(x) in ("exact", "edges") for x in p["samples"]))
    check(f"{p['name']}: every edges sample gives a why",
          all(isinstance(x, dict) and str(x.get("why", "")).strip() for x in p["samples"] if rule(x) == "edges"))
    check(f"{p['name']}: html exists", os.path.isfile(os.path.join(ROOT, p["html"])))

passed = sum(results)
print(f"{passed} pass, {len(results) - passed} fail (out of {len(results)})")
sys.exit(0 if passed == len(results) else 1)
