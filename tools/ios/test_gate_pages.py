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

Expected failures: a sample object may carry `"expectedFailure": {"scale": X, "issue": URL}`
(gpu.rs `apply_expected`): at scale X the picture failure of that sample is expected, and the
page fails when the sample passes (a stale mark, with a text that names the issue). Checked here:
each mark has a number scale, a full issue URL and a why; the bundled page has none. The two
outcomes are unit tests of gpu.rs; with cargo on PATH this script runs them
(`cargo test gpu::layers_run::expected_failure`, about 1 minute after a gate build) and reports
one check for each: an expected failure that fails is a pass of the set; one that passes is a
failure of the set whose text names the issue. Without cargo those two are NOT RUN (exit 2 when
no check fails).

Prints one line per check and "N pass, M fail (out of T)"; exit 1 when a check fails.
"""
import ast
import json
import os
import shutil
import subprocess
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
    for x in p["samples"]:
        mark = x.get("expectedFailure") if isinstance(x, dict) else None
        if mark is None:
            continue
        check(f"{p['name']} {at(x)} s: expectedFailure has a number scale and a full issue URL, and the sample a why",
              isinstance(mark.get("scale"), (int, float))
              and str(mark.get("issue", "")).startswith("https://github.com/danbri/factoidal-core/issues/")
              and str(x.get("why", "")).strip())
for e in entries:
    check("the bundled page has no expected failure",
          not any(isinstance(x, dict) and "expectedFailure" in x for x in e["samples"]))
finite = [p for p in pages if p["name"] == "finite-animation"]
check("finite-animation: no expected failure (issue 1396 fixed by the edge word of the scissor), "
      "and the 3 s sample has rule exact",
      len(finite) == 1
      and not [x for x in finite[0]["samples"] if isinstance(x, dict) and "expectedFailure" in x]
      and [rule(x) for x in finite[0]["samples"] if at(x) == 3] == ["exact"])

CRATE = os.path.join(ROOT, "labs", "demos", "foafnaut", "native-desktop")
CASES = [("expected_failure_that_fails_is_taken_out",
          "an expected failure that fails: the set passes (the sample is taken out of the failures)"),
         ("expected_failure_that_passes_is_stale_and_names_the_issue",
          "an expected failure that passes: the set fails, with a text that names the issue"),
         ("expected_failure_of_another_scale_does_not_apply", "a mark of scale 3 changes nothing at scale 2"),
         ("page_set_reads_an_expected_failure_and_the_gate_file_has_none", "the gate reads a mark, and this file has none")]
not_run = False
if shutil.which("cargo"):
    # CARGO_TARGET_DIR from the environment, when set, is the gate's build directory (no new build)
    proc = subprocess.run(["cargo", "test", "--locked", "-j", "1", "--", "gpu::layers_run::expected_failure",
                           "gpu::layers_run::page_set_reads"], cwd=CRATE, capture_output=True, text=True)
    for name, what in CASES:
        ok = f"test gpu::layers_run::{name} ... ok" in proc.stdout
        check(f"{what} (gpu.rs {name})", ok)
    if proc.returncode != 0:
        print(proc.stdout[-3000:] + proc.stderr[-3000:])
else:
    not_run = True
    print("NOT RUN the gate outcome cases (no cargo on PATH): " + ", ".join(n for n, _ in CASES))

passed = sum(results)
print(f"{passed} pass, {len(results) - passed} fail (out of {len(results)})")
sys.exit(1 if passed != len(results) else 2 if not_run else 0)
