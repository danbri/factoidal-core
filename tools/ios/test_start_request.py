#!/usr/bin/env python3
"""Checks of the script session start request of BubblePopView.

On any machine: the view builds the start request only with BubblePopStartRequest
(BubblePopStart.h), passes permitAudioWithoutActivation and documentURL to it, and has no literal
dangerouslyPermitAudio; the test app (Probe.m) sets the permit for its bundled page. The display
rate option -BubblePopDisplayHz: the view reads it through BubblePopDisplay.h, uses it for the
animation display link and the record; the header is compiled with cc and run on every machine.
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

# The display rate option -BubblePopDisplayHz (BubblePopDisplay.h).
check("the view reads the launch argument BubblePopDisplayHz",
      'kDisplayHzKey = @"BubblePopDisplayHz"' in view and "[self readDisplayHz];" in view)
check("the view chooses the rate with BubblePopDisplayHzUsed",
      "_displayHz = BubblePopDisplayHzUsed(requested, value != nil, &refused);" in view)
check("the view prints the start line bubblepopDisplayHz with requested, used and refused",
      '{\\"bubblepopDisplayHz\\":{\\"requested\\":%ld,\\"used\\":%d%s}}\\n' in view
      and '",\\"refused\\":true,\\"allowed\\":[60,80,90,120]"' in view)
check("the animation display link asks for _displayHz",
      "CAFrameRateRangeMake(kDisplayMinimumHz, kDisplayMaximumHz, (float)_displayHz)" in view)
check("the GPU loop still asks for the maximum",
      "CAFrameRateRangeMake(kDisplayMinimumHz, kDisplayMaximumHz, kDisplayMaximumHz)" in view)
check("no fixed preferred rate is left (kDisplayPreferredHz)", "kDisplayPreferredHz" not in view)
check("the record has preferredHz after displayHz",
      '\\"displayHz\\":%ld,\\"preferredHz\\":%d,' in view
      and "_gpuLoop ? (int)kDisplayMaximumHz : _displayHz," in view)

DISPLAY_TEST = r"""
#include <stdio.h>
#include "BubblePopDisplay.h"
int main(void) {
    struct { long requested; int present; int used; int refused; } cases[] = {
        {0, 0, 60, 0}, {60, 1, 60, 0}, {80, 1, 80, 0}, {90, 1, 90, 0}, {120, 1, 120, 0},
        {0, 1, 60, 1}, {30, 1, 60, 1}, {75, 1, 60, 1}, {144, 1, 60, 1}, {-90, 1, 60, 1},
        {90, 0, 60, 0},
    };
    int bad = 0;
    for (unsigned i = 0; i < sizeof cases / sizeof cases[0]; i++) {
        int refused = -1;
        int used = BubblePopDisplayHzUsed(cases[i].requested, cases[i].present, &refused);
        if (used != cases[i].used || refused != cases[i].refused) {
            printf("case %ld present %d: used %d refused %d\n", cases[i].requested, cases[i].present,
                   used, refused);
            bad++;
        }
    }
    if (BubblePopDisplayHzUsed(75, 1, 0) != 60) bad++;
    printf("%u cases\n", (unsigned)(sizeof cases / sizeof cases[0]));
    return bad ? 1 : 0;
}
"""
with tempfile.TemporaryDirectory() as tmp:
    src = os.path.join(tmp, "display_test.c")
    with open(src, "w", encoding="utf-8") as handle:
        handle.write(DISPLAY_TEST)
    exe = os.path.join(tmp, "display_test")
    built = subprocess.run(["cc", "-std=c99", "-Wall", "-Werror", "-I", HERE, src, "-o", exe])
    check("BubblePopDisplay.h compiles as plain C", built.returncode == 0)
    if built.returncode == 0:
        run = subprocess.run([exe], capture_output=True, text=True)
        check("BubblePopDisplayHzUsed: 60, 80, 90, 120 used; 0, 30, 75, 144, -90 refused to 60; "
              "no argument 60 (" + run.stdout.strip() + ")", run.returncode == 0)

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
