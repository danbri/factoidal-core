#!/usr/bin/env python3
"""Checks of the script session start request of BubblePopView.

On any machine: the view builds the start request only with BubblePopStartRequest
(BubblePopStart.h), passes permitAudioWithoutActivation and documentURL to it, and has no literal
dangerouslyPermitAudio; the test app (Probe.m) sets the permit for its bundled page.
On a Mac (clang with Foundation): compiles and runs test_start_request.m, which checks the
request with the permit off and on, and the document URL.
Prints one line per check and "N pass, M fail (out of T)"; exit 1 when a check fails.
"""
import os
import platform
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
results = []


def check(what, ok):
    results.append(ok)
    print(("PASS " if ok else "FAIL ") + what)


view = open(os.path.join(HERE, "BubblePopView.m"), encoding="utf-8").read()
probe = open(os.path.join(HERE, "Probe.m"), encoding="utf-8").read()
check("the view builds the start request with BubblePopStartRequest", "BubblePopStartRequest(" in view)
check("the view passes permitAudioWithoutActivation", "self.permitAudioWithoutActivation)" in view)
check("the view has no literal dangerouslyPermitAudio value", '@"dangerouslyPermitAudio"' not in view)
check("the view sends its documentURL", "BubblePopStartRequest(self.documentURL," in view)
check("the view has no fixed start URL", 'BubblePopStartRequest(@"about:blank"' not in view)
check("the test app sets the permit for its bundled page",
      "view.permitAudioWithoutActivation = YES;" in probe)

if platform.system() == "Darwin":
    with tempfile.TemporaryDirectory() as tmp:
        exe = os.path.join(tmp, "test_start_request")
        built = subprocess.run(["clang", "-fobjc-arc", "-framework", "Foundation", "-I", HERE,
                                os.path.join(HERE, "test_start_request.m"), "-o", exe])
        check("test_start_request.m compiles", built.returncode == 0)
        if built.returncode == 0:
            run = subprocess.run([exe])
            check("test_start_request.m passes", run.returncode == 0)
else:
    print("SKIP test_start_request.m (needs a Mac: clang with Foundation)")

print(f"{sum(results)} pass, {len(results) - sum(results)} fail (out of {len(results)})")
sys.exit(0 if all(results) else 1)
