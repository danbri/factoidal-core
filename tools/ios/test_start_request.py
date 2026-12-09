#!/usr/bin/env python3
"""BubblePopView startup, clock, and touch transport checks.

The default checks compile the display, clock and startup-marker code as C.
On macOS, Foundation also exercises the native touch action builder.
Use --runtime to also test the production Rust document runtime against a
recording engine transport, with Cargo dependencies already cached.
"""
import argparse
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
results = []
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--runtime", action="store_true", help="run the portable Rust transport tests")
parser.add_argument("--lib", help="an engine library (libweb-render.so): also draw the offline page "
                    "through the view host's engine requests (test_offline_page_draws.py)")
args = parser.parse_args()


def check(what, ok, detail=""):
    results.append(bool(ok))
    print(("PASS " if ok else "FAIL ") + what + ("" if ok or not detail else "  " + detail))


view = open(os.path.join(HERE, "BubblePopView.m"), encoding="utf-8").read()
probe = open(os.path.join(HERE, "Probe.m"), encoding="utf-8").read()
check("the test app sets the permit for its bundled page",
      "view.permitAudioWithoutActivation = YES;" in probe)

check("the view gives the host the Application Support Foafnaut directory for cookies",
      "bpk_view_set_profile_dir(_host," in view and "NSApplicationSupportDirectory" in view
      and '@"Foafnaut"' in view)

# The long-press link menu is drawn by Lean (issue 1473; owner, 2026-12-07: "Lean, so it is
# portable"): no UIKit action sheet for it; the view passes the press and does only the platform
# part of a row (pasteboard, share sheet) that the engine asks for (bpk_view_host_action).
long_press = view[view.index("- (void)pageLongPress:"):view.index("- (void)takeHostAction {")]
check("a long press opens the engine's touch menu and shows no UIKit sheet",
      "bpk_view_context_menu(_host, at.x, at.y)" in long_press and "UIAlertController" not in long_press
      and "bpk_view_context_choose" not in view and "chooseMenuItem" not in view)
host_action = view[view.index("- (void)takeHostAction {"):]
host_action = host_action[:host_action.index("\n}\n") + 3]
check("bit 256 of bpk_view_input runs the engine's copy or share action",
      "static const uint32_t kBrowserHostAction = 256;" in view
      and "if (bits & kBrowserHostAction) [self takeHostAction];" in view
      and "bpk_view_host_action(_host)" in host_action
      and "UIPasteboard.generalPasteboard.string = action[@\"copy\"];" in host_action
      and "UIActivityViewController alloc] initWithActivityItems:items" in host_action)
# Paste (issue 1473): the view reads the pasteboard only when the engine asks (host action
# {"paste":MODE}); iOS shows the person a paste notice at each read.
reads = [line for line in view.splitlines() if "UIPasteboard.generalPasteboard.string" in line
         and "UIPasteboard.generalPasteboard.string =" not in line]
# Issue 1555: a paste that a system control starts (paste:, UIPasteControl) reads with no prompt;
# the view keeps that text for the engine's paste host action. Only the engine's menu row reads in
# the host action.
paste_action = view[view.index("- (void)paste:(id)sender {"):]
paste_action = paste_action[:paste_action.index("\n}\n") + 3]
check("the view reads UIPasteboard in two places: paste: and the engine's paste host action",
      len(reads) == 2 and "granted ? _grantedPaste : UIPasteboard.generalPasteboard.string;" in host_action
      and "[self grantPaste:UIPasteboard.generalPasteboard.string];" in paste_action
      and "bpk_view_paste(_host, [action[@\"paste\"] UTF8String]" in host_action)
check("Command-V, C, X and A reach the engine as key facts through the standard edit actions",
      "[self editKey:UIKeyboardHIDUsageKeyboardV];" in paste_action
      and "action == @selector(paste:)" in view and "canPerformAction:(SEL)action withSender:" in view)
check("the keyboard bar has the system paste key (UIPasteControl) with the view as its target",
      "[[UIPasteControl alloc] initWithConfiguration:pasteLook]" in view and "pasteKey.target = self;" in view
      and "bar.items = @[ paste, space, hide ];" in view
      and "- (void)pasteItemProviders:(NSArray<NSItemProvider *> *)itemProviders {" in view
      and "initWithAcceptableTypeIdentifiers:" in view)
check("a kept paste is used once and only for a short time",
      "_pasteGranted && CACurrentMediaTime() - _grantedPasteAt < 5.0" in host_action
      and host_action.count("_grantedPaste = nil;") == 1 and "_pasteGranted = NO;" in host_action)
check("the view host exports bpk_view_paste and asks for the pasteboard with bit 256",
      "unsafe extern \"C\" fn bpk_view_paste(" in open(os.path.join(HERE, "view-host", "src", "lib.rs")).read()
      and "view.host_action = Some(json!({\"paste\":mode}));" in open(os.path.join(HERE, "view-host", "src", "lib.rs")).read())
check("the tabs control has no UIKit sheet: the engine draws the list of tabs",
      "UIAlertController" not in view and "showTabList" not in view and "kBrowserTabList" not in view)
host_lib = open(os.path.join(HERE, "view-host", "src", "lib.rs"), encoding="utf-8").read()
check("the view host exports bpk_view_host_action and sets bit 256 for copy and share",
      "unsafe extern \"C\" fn bpk_view_host_action(view: &mut ViewHost) -> *mut c_char" in host_lib
      and "const INPUT_HOST_ACTION: u32 = 256;" in host_lib
      and "view.host_action = Some(json!({\"copy\":text}));" in host_lib
      and "view.host_action = Some(json!({\"share\":url}));" in host_lib
      and "bpk_view_context_choose" not in host_lib)

# Pan, fling and pinch on the page in browser mode (issue 1473): the engine decides the scroll
# (wheelMotion) and the text zoom (textZoom); the view only measures the fingers.
check("browser mode installs a one-finger pan and a pinch recognizer",
      "[self installPageGestures:browserChrome];" in view
      and "_pagePan.maximumNumberOfTouches = 1;" in view and "UIPinchGestureRecognizer alloc" in view)
check("a pan sends its movement to the engine (bpk_view_scroll_by)",
      "bpk_view_scroll_by(_host, dy, [self gestureZoomUnit])" in view
      and "[pan setTranslation:CGPointZero inView:self];" in view)
check("the fling is the engine's: the view gives the release speed and each tick's targetTimestamp",
      "_flinging = _host && bpk_view_fling_start(_host, velocity, now) != 0;" in view
      and "double velocity = [pan velocityInView:self].y / 1000.0;" in view
      and "[self stepFlingTo:link.targetTimestamp];" in view
      and "bpk_view_fling_step(_host, target, [self gestureZoomUnit])" in view
      and "_navigationLoading || _flinging ||" in view)
# Browser decisions are in Lean (WebHistory.flingStep): no deceleration arithmetic in the view.
check("the view has no fling arithmetic (no decay rate, no pow or log of a rate, no stop speed)",
      "kFlingRatePerMs" not in view and "kFlingStopPointsPerMs" not in view
      and "pow(kFling" not in view and "_flingVelocity" not in view and "endFlingAtEdge" not in view)
check("a touch during a fling stops it and is not sent to the page",
      "if (_flinging) {\n        _flinging = NO;\n        if (_host) bpk_view_fling_stop(_host);" in view
      and view.count("if (_flingStopTouch && [touches containsObject:_flingStopTouch])") == 3)
check("a pan or fling asks for 120 Hz and the animation rate comes back after it",
      "kScrollPreferredHz = 120;" in view
      and "CAFrameRateRangeMake(kScrollMinimumHz, kScrollPreferredHz, kScrollPreferredHz)" in view
      and "[self setScrollRate:YES];" in view and view.count("[self setScrollRate:NO];") >= 3)
check("the rubber band: the view sends the gesture phase and keeps frames while the page is pulled",
      "bpk_view_scroll_phase(_host, 1);" in view and "bpk_view_scroll_phase(_host, 3);" in view
      and "if (_host && bpk_view_pulled(_host) && !_flinging &&" in view)
check("the end of a pinch asks the engine for the text zoom (bpk_view_pinch)",
      "bpk_view_pinch(_host, pinch.scale, focusY, width, height, [self gestureZoomUnit])" in view
      and "UIGestureRecognizerStateEnded || !_host" in view)

# Script network of a network page (fetch, XMLHttpRequest; issue 1473): each drawn frame gives the
# replies to the engine in a net turn, and a pending request keeps the display link running.
check("each frame asks bpk_view_script_network after the presentation turn",
      "[self updateScriptNetworkAt:turnTime width:width height:height zoomUnit:zoomUnit];" in view
      and "bpk_view_script_network(_host, advance, width, height, zoomUnit, &pending)" in view)
check("a pending script request keeps the display link running",
      "_flinging || _scriptNetworkPending ||" in view
      and "_scriptNetworkPending = pending != 0;" in view)
check("a committed document forgets the pending bit",
      "_scriptSession = nil;\n    _scriptNetworkPending = NO;" in view)

# The display rate option -BubblePopDisplayHz (BubblePopDisplay.h).
check("the view reads the launch argument BubblePopDisplayHz",
      'kDisplayHzKey = @"BubblePopDisplayHz"' in view and "[self readDisplayHz];" in view)
check("the view chooses the rate with BubblePopDisplayHzUsed",
      "_displayHz = BubblePopDisplayHzUsed(requested, value != nil, &refused);" in view)
check("the view prints the start line bubblepopDisplayHz with requested, used and refused",
      '{\\"bubblepopDisplayHz\\":{\\"requested\\":%ld,\\"used\\":%d%s}}\\n' in view
      and '",\\"refused\\":true,\\"allowed\\":[60,80,90,120]"' in view)
check("the animation display link asks for _displayHz",
      "CAFrameRateRangeMake(kDisplayMinimumHz, kDisplayMaximumHz, (float)_displayHz)" in view
      and "_displayLink.preferredFrameRateRange = [self frameRateRange];" in view)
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

# The frame time option -BubblePopFrameTime (BubblePopFrameTime.h).
check("the view reads the launch argument BubblePopFrameTime",
      'kFrameTimeKey = @"BubblePopFrameTime"' in view and "[self readFrameTime];" in view
      and "_frameTimeMode = BubblePopFrameTimeMode(text.UTF8String, &refused);" in view)
check("the frame time comes from frameTimeMs with the tick's targetTimestamp",
      "uint64_t turnTime = [self turnTimeMs];\n    uint64_t time = [self frameTimeMs];" in view
      and "_tickTarget = link.targetTimestamp;" in view
      and "BubblePopFrameTimeMs(_frameTimeMode, _frameOrigin, CACurrentMediaTime(),\n        _tickTarget, _lastFrameTimeMs)" in view)
check("script turns and the GPU loop start use the callback rule from the same origin",
      "[self updatePresentationAt:turnTime width:width height:height zoomUnit:zoomUnit];" in view
      and "[self startGpuLoopIfDueAt:[self turnTimeMs]];" in view
      and "BubblePopFrameTimeMs(kBubblePopFrameTimeCallback, _frameOrigin," in view)
check("one origin, taken once at the first presented frame",
      view.count("_frameOrigin = ") == 1
      and "if (!(_frameOrigin > 0)) _frameOrigin = CACurrentMediaTime();" in view)
check("no frame path reads bpk_view_elapsed", "bpk_view_elapsed(_host)" not in view)
check("the record has the frame time fields after preferredHz",
      '\\"preferredHz\\":%d,"\n        "\\"tickIntervalMs\\":%.1f,\\"callbackLateMsMax\\":%.1f,'
      '\\"timeStepMsMin\\":%d,"\n        "\\"timeStepMsMax\\":%d,\\"timeSteps\\":%d,\\"frameTime\\":\\"%s\\","' in view)

FRAME_TIME_TEST = r"""
#include <stdio.h>
#include "BubblePopFrameTime.h"
static int bad = 0;
static void eq(const char *what, unsigned long long got, unsigned long long want) {
    if (got != want) { printf("%s: %llu, want %llu\n", what, got, want); bad++; }
}
int main(void) {
    int refused = -1;
    eq("no argument: target", BubblePopFrameTimeMode(NULL, &refused), kBubblePopFrameTimeTarget);
    eq("no argument: not refused", refused, 0);
    eq("target", BubblePopFrameTimeMode("target", &refused), kBubblePopFrameTimeTarget);
    eq("callback", BubblePopFrameTimeMode("callback", &refused), kBubblePopFrameTimeCallback);
    eq("callback: not refused", refused, 0);
    eq("Target (case): refused to target", BubblePopFrameTimeMode("Target", &refused), kBubblePopFrameTimeTarget);
    eq("Target: refused", refused, 1);
    eq("empty: refused", (BubblePopFrameTimeMode("", &refused), refused), 1);
    double o = 1000.0;
    /* no origin: 0 */
    eq("no origin", BubblePopFrameTimeMs(kBubblePopFrameTimeTarget, 0, 5.0, 5.01, 0), 0);
    /* target: rounded to nearest; a late callback does not change it */
    eq("target 16.7 ms", BubblePopFrameTimeMs(kBubblePopFrameTimeTarget, o, o + 0.0040, o + 0.0167, 0), 17);
    eq("target, callback 9 ms late", BubblePopFrameTimeMs(kBubblePopFrameTimeTarget, o, o + 0.0130, o + 0.0167, 0), 17);
    /* callback: truncated, depends on when the callback runs */
    eq("callback 4.9 ms", BubblePopFrameTimeMs(kBubblePopFrameTimeCallback, o, o + 0.0049, o + 0.0167, 0), 4);
    eq("callback 13.6 ms", BubblePopFrameTimeMs(kBubblePopFrameTimeCallback, o, o + 0.0136, o + 0.0167, 0), 13);
    /* target in the past (a frame not from a tick): now, rounded */
    eq("target past: now", BubblePopFrameTimeMs(kBubblePopFrameTimeTarget, o, o + 0.0506, o + 0.0333, 0), 51);
    /* never back */
    eq("floor", BubblePopFrameTimeMs(kBubblePopFrameTimeTarget, o, o + 0.0100, o + 0.0120, 30), 30);
    /* a lazy session begins after a static document has been visible for five seconds */
    eq("late start", BubblePopPageTimeMs(5000, 5000, 7), 7);
    eq("late start, next frame", BubblePopPageTimeMs(5025, 5000, 7), 32);
    eq("late start, earlier frame sample", BubblePopPageTimeMs(4999, 5000, 7), 7);
    eq("page clock saturates", BubblePopPageTimeMs(UINT64_MAX, 5000, 6000), UINT64_MAX);
    /* 120 Hz targets: steps of 8 or 9 ms, never 0 and never 16 */
    unsigned long long last = 0; int steps = 0;
    for (int k = 1; k <= 240; k++) {
        double target = o + k / 120.0;
        double now = target - 1.0 / 120.0 + (k % 7) * 0.001;   /* callbacks 0 to 6 ms late */
        unsigned long long t = BubblePopFrameTimeMs(kBubblePopFrameTimeTarget, o, now, target, last);
        if (k > 1 && (t - last < 8 || t - last > 9)) { printf("120 Hz step %llu at %d\n", t - last, k); bad++; }
        last = t; steps++;
    }
    /* the same callbacks with the callback rule give uneven steps */
    last = 0; unsigned long long lo = 1000, hi = 0;
    for (int k = 1; k <= 240; k++) {
        double target = o + k / 120.0;
        double now = target - 1.0 / 120.0 + (k % 7) * 0.001;
        unsigned long long t = BubblePopFrameTimeMs(kBubblePopFrameTimeCallback, o, now, target, last);
        if (k > 1) { if (t - last < lo) lo = t - last; if (t - last > hi) hi = t - last; }
        last = t;
    }
    if (hi - lo <= 2) { printf("callback rule: spread %llu, expected above 2\n", hi - lo); bad++; }
    printf("%d steps at 120 Hz; callback spread %llu ms\n", steps, hi - lo);
    return bad ? 1 : 0;
}
"""
with tempfile.TemporaryDirectory() as tmp:
    src = os.path.join(tmp, "frame_time_test.c")
    with open(src, "w", encoding="utf-8") as handle:
        handle.write(FRAME_TIME_TEST)
    exe = os.path.join(tmp, "frame_time_test")
    built = subprocess.run(["cc", "-std=c99", "-Wall", "-Werror", "-I", HERE, src, "-o", exe, "-lm"])
    check("BubblePopFrameTime.h compiles as plain C", built.returncode == 0)
    if built.returncode == 0:
        run = subprocess.run([exe], capture_output=True, text=True)
        check("BubblePopFrameTime: modes, rounding, late session origin, floor; 120 Hz target steps"
              " 8 or 9 ms, callback rule uneven (" + run.stdout.strip().replace("\n", "; ") + ")",
              run.returncode == 0)

# The start line (BubblePopStartup.h): marks set in the view and in Probe.m, printed once.
check("the view sets each start mark",
      all("BubblePopStartupMark(%s);" % m in view for m in (
          "kStartupViewCreate", "kStartupAudioReady", "kStartupEngineReady", "kStartupFirstDraw",
          "kStartupSessionStarted", "kStartupFirstTurnDone", "kStartupRenderCall", "kStartupSubmitted")))
check("the test app sets the main and pageRead marks",
      "BubblePopStartupMark(kStartupMain);" in probe and "BubblePopStartupMark(kStartupPageRead);" in probe
      and '#import "BubblePopStartup.h"' in probe)
check("the process start comes from the kernel (sysctl KERN_PROC_PID, p_starttime)",
      "KERN_PROC_PID" in view and "info.kp_proc.p_starttime" in view
      and "BubblePopStartupProcessMedia(" in view)
check("the presented mark is the first tick at or after the submit, and the line prints once",
      "link.timestamp >= BubblePopStartupMarks[kStartupSubmitted]" in view
      and "if (_startPrinted) return;" in view and view.count("[self printStartLine];") == 2)

STARTUP_TEST = r"""
#include <stdio.h>
#include "BubblePopStartup.h"
double BubblePopStartupMarks[kStartupMarks];
void BubblePopStartupMark(int which) { (void)which; }
int main(int argc, char **argv) {
    double m[kStartupMarks] = {0};
    double split[kStartupSplit] = {40.5, 1, 2, 3, 4, 5, 6.25, 7};
    char buf[1536];
    int which = argc > 1 ? argv[1][0] - '0' : 0;
    if (which == 0) {           /* all marks, process from the kernel */
        double t[kStartupMarks] = {100.0, 100.35, 100.50, 100.52, 100.60, 100.70, 100.90, 101.00,
                                   101.40, 101.45, 101.75, 101.76};
        for (int i = 0; i < kStartupMarks; i++) m[i] = t[i];
        BubblePopStartupLine(m, split, buf, sizeof buf);
    } else if (which == 1) {    /* no process start, no presented, a mark out of order */
        double t[kStartupMarks] = {0, 100.35, 100.50, 100.52, 100.60, 100.70, 100.90, 100.80,
                                   101.40, 101.45, 101.75, 0};
        for (int i = 0; i < kStartupMarks; i++) m[i] = t[i];
        BubblePopStartupLine(m, NULL, buf, sizeof buf);
    } else if (which == 2) {    /* process media: 0.4 s before now on the wall clock */
        printf("%.3f %.3f %.3f\n", BubblePopStartupProcessMedia(1000.0, 1000.4, 50.0),
               BubblePopStartupProcessMedia(0, 1000.4, 50.0), BubblePopStartupProcessMedia(2000, 1000.4, 50.0));
        return 0;
    } else {                    /* a small buffer: the length is reported, no overflow */
        double t[kStartupMarks] = {100.0, 100.35, 100.50, 100.52, 100.60, 100.70, 100.90, 101.00,
                                   101.40, 101.45, 101.75, 101.76};
        char small[32];
        int n = BubblePopStartupLine(t, split, small, sizeof small);
        printf("%d %d\n", n, (int)strlen(small));
        return 0;
    }
    printf("%s\n", buf);
    return 0;
}
"""
with tempfile.TemporaryDirectory() as tmp:
    src = os.path.join(tmp, "startup_test.c")
    with open(src, "w", encoding="utf-8") as handle:
        handle.write(STARTUP_TEST.replace("#include <stdio.h>", "#include <stdio.h>\n#include <string.h>"))
    exe = os.path.join(tmp, "startup_test")
    built = subprocess.run(["cc", "-std=c99", "-Wall", "-Wextra", "-Werror", "-I", HERE, src, "-o", exe])
    check("BubblePopStartup.h compiles as plain C (-Wall -Wextra)", built.returncode == 0)
    if built.returncode == 0:
        def line(arg):
            r = subprocess.run([exe, arg], capture_output=True, text=True)
            return r.returncode, r.stdout.strip()
        rc, out = line("0")
        try:
            full = json.loads(out)["bubblepopStart"]
        except (ValueError, KeyError):
            full = {}
        want = {"beforeMain": 350.0, "mainToPageRead": 150.0, "pageReadToView": 20.0, "audioSession": 80.0,
                "engineStart": 100.0, "toFirstDraw": 200.0, "sessionStart": 100.0, "firstTurn": 400.0,
                "toRenderCall": 50.0, "renderCall": 300.0, "toPresented": 10.0, "totalMs": 1760.0}
        check("start line: every phase and the total (all marks)",
              rc == 0 and all(abs((full.get(k) or -1) - v) < 0.06 for k, v in want.items())
              and full.get("totalFrom") == "process" and full.get("missing") == []
              and full.get("firstRender", {}).get("engine") == 40.5
              and full.get("firstRender", {}).get("submit") == 6.25
              and abs(full.get("firstRender", {}).get("outsideStages", 0) - 231.25) < 0.06, out)
        rc, out = line("1")
        try:
            part = json.loads(out)["bubblepopStart"]
        except (ValueError, KeyError):
            part = {}
        check("start line: missing marks are named; their phases and a phase out of order are null",
              rc == 0 and part.get("beforeMain", 0) is None and part.get("toPresented", 0) is None
              and part.get("sessionStart", 0) is None and abs(part.get("firstTurn", 0) - 600.0) < 0.06
              and part.get("missing") == ["process", "presented"] and part.get("totalFrom") == "main"
              and abs(part.get("totalMs", 0) - 1400.0) < 0.06 and "firstRender" not in part, out)
        rc, out = line("2")
        check("process start on the media clock: 0.4 s before now; 0 when unknown or later",
              rc == 0 and out == "49.600 0.000 0.000", out)
        rc, out = line("3")
        n, written = (int(x) for x in out.split()) if rc == 0 and len(out.split()) == 2 else (0, 99)
        check("start line: a small buffer gets the full length and no overflow",
              n > 300 and written == 31, out)

# UITextInput in the address field (BubblePopTextIndex.h, issue 1473): UIKit counts UTF-16 code
# units, the engine counts Unicode scalar values; the view converts with the two functions.
check("the view adopts UITextInput", "@interface BubblePopView () <UITextInput>" in view)
check("the view asks for the web search keyboard (space bar and Go)",
      "return UIKeyboardTypeWebSearch;" in view and "return UIReturnKeyGo;" in view)
check("the view sets the selection and replaces a range through the engine",
      "bpk_view_address_select(_host" in view and "bpk_view_address_field(_host)" in view)
check("the view tells inputDelegate about a change that the text input system did not make",
      "[self.inputDelegate textDidChange:self];" in view and "[self.inputDelegate selectionDidChange:self];" in view)
TEXT_INDEX_TEST = r"""
#include <stdio.h>
#include "BubblePopTextIndex.h"
int main(void) {
    /* "a", U+1F600 (a surrogate pair), "b", U+00E9 */
    const uint16_t t[] = {0x61, 0xD83D, 0xDE00, 0x62, 0xE9};
    size_t n = 5;
    int bad = 0;
    size_t want16[] = {0, 1, 3, 4, 5, 5};
    for (size_t k = 0; k < 6; k++) bad |= BubblePopUTF16Offset(t, n, k) != want16[k];
    size_t wantScalar[] = {0, 1, 1, 2, 3, 4, 4};
    for (size_t k = 0; k < 7; k++) bad |= BubblePopScalarIndex(t, n, k) != wantScalar[k];
    /* a lone high surrogate at the end counts as one scalar */
    const uint16_t lone[] = {0x61, 0xD83D};
    bad |= BubblePopUTF16Offset(lone, 2, 2) != 2 || BubblePopScalarIndex(lone, 2, 2) != 2;
    for (size_t k = 0; k <= 4; k++) bad |= BubblePopScalarIndex(t, n, BubblePopUTF16Offset(t, n, k)) != k;
    printf("%d\n", bad);
    return bad;
}
"""
with tempfile.TemporaryDirectory() as tmp:
    src = os.path.join(tmp, "text_index_test.c")
    with open(src, "w", encoding="utf-8") as handle:
        handle.write(TEXT_INDEX_TEST)
    exe = os.path.join(tmp, "text_index_test")
    built = subprocess.run(["cc", "-std=c99", "-Wall", "-Wextra", "-Werror", "-I", HERE, src, "-o", exe])
    check("BubblePopTextIndex.h compiles as plain C (-Wall -Wextra)", built.returncode == 0)
    if built.returncode == 0:
        run = subprocess.run([exe], capture_output=True, text=True)
        check("UTF-16 offsets and scalar indexes convert both ways (emoji, a lone surrogate)",
              run.returncode == 0, run.stdout.strip())

if platform.system() == "Darwin":
    with tempfile.TemporaryDirectory() as tmp:
        exe = os.path.join(tmp, "test_touch_input")
        built = subprocess.run(["clang", "-fobjc-arc", "-Wall", "-Wextra", "-Werror", "-framework",
                                "Foundation", "-I", HERE, os.path.join(HERE, "test_touch_input.m"), "-o", exe])
        check("the Foundation touch wire test compiles", built.returncode == 0)
        if built.returncode == 0:
            run = subprocess.run([exe])
            check("the Foundation touch wire cases pass", run.returncode == 0)
else:
    print("SKIP Foundation touch wire test (requires macOS)")

# The asynchronous host (issue 1505): the display link posts a tick and never calls the engine;
# the methods of the asynchronous part make no bpk_view_* call (the render thread owns the view).
async_part = view[view.find("#pragma mark - Asynchronous host (issue 1505)"):]
async_part = async_part[:async_part.find("\n@end")]
check("the asynchronous host part exists and calls no bpk_view_ function",
      "bpk_async_tick(" in async_part and "bpk_view_" not in async_part.replace("bpk_view_*", ""))
check("the display link takes the asynchronous host first",
      "- (void)displayFrame:(CADisplayLink *)link {\n    if ([self asyncLoop]) {\n        [self asyncTick:link];" in view)
check("in the asynchronous host a touch, a key, a pan, a pinch and a long press are posted",
      all(f in view for f in ("bpk_async_touch(", "bpk_async_key(", "bpk_async_pan(", "bpk_async_pinch(",
                              "bpk_async_long_press(", "bpk_async_address_select(", "bpk_async_paste(")))
host_async = open(os.path.join(HERE, "view-host", "src", "async_view.rs"), encoding="utf-8").read()
for name in ("create", "destroy", "tick", "touch", "pan", "key", "long_press", "pinch", "device",
             "invalidate", "address_select", "paste", "address_field", "host_action"):
    if f"bpk_async_{name}(" not in host_async:
        check(f"view host exports bpk_async_{name}", False)

# Issue 1553: with -BubblePopTrace 1 the async host wrote no frame records; the option now turns
# the trace of the Rust frame loop on, before the render thread starts. Scripted touches
# (-BubblePopTaps) go to the async loop by the path of real touches.
trace_options = view[view.index("- (void)readTraceOptions {"):]
trace_options = trace_options[:trace_options.index("\n}\n") + 3]
check("-BubblePopTrace 1 turns on the frame trace of the async host's frame loop",
      "bpk_view_set_trace(_host, 1)" in trace_options
      and "extern void bpk_view_set_trace(ViewHost *, uint32_t on);" in view
      and view.index("[self readTraceOptions];") < view.index("- (BOOL)startAsync {"))
check("-BubblePopStartPage offline names the start page to the view host (phone.sh run --start rex)",
      'bpk_view_set_start_page(_host, "offline")' in trace_options
      and "extern int32_t bpk_view_set_start_page(ViewHost *, const char *name);" in view)
pointer = view[view.index("- (void)pointer:(BubblePopTouchKind)kind at:(CGPoint)point"):]
pointer = pointer[:pointer.index("\n}\n") + 3]
scripted = view[view.index("- (void)scriptedTouch:(NSDictionary *)e {"):]
scripted = scripted[:scripted.index("\n}\n") + 3]
scripted_pan = view[view.index("- (BOOL)scriptedPan:(BubblePopTouchKind)kind"):]
scripted_pan = scripted_pan[:scripted_pan.index("\n}\n") + 3]
check("a scripted drag in the async host cancels the page touch and scrolls through the pan path",
      "[self scriptedPan:kind at:at now:now]" in view
      and "BubblePopTouchCancel" in scripted_pan and "bpk_async_pan(_async, 1, 0, 0, now)" in scripted_pan
      and "bpk_async_pan(_async, 2, dy, 0, now)" in scripted_pan
      and "bpk_async_pan(_async, 3, 0, _scriptPanVelocity, now)" in scripted_pan)
check("a scripted touch takes the path of a real touch to the async loop",
      "[self pointer:kind at:" in scripted and "scripted:YES]" in scripted
      and "bpk_async_touch(_async, (uint32_t)kind, point.x, point.y, timestamp, taps)" in pointer
      and "[self wakeAsync];" in pointer)

if args.runtime:
    import tomllib

    host = Path(HERE) / "view-host"
    host_manifest = (host / "Cargo.toml").read_text(encoding="utf-8")
    dependencies = tomllib.loads(host_manifest)["dependencies"]
    core = (host / dependencies["bubblepop-native-core"]["path"]).resolve()
    # Use the host's pinned Serde and SHA-2 declarations and the actual production modules.
    serde_lines = "\n".join(line for line in host_manifest.splitlines()
                            if line.startswith(("serde = ", "serde_json = ", "sha2 = ")))
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "Cargo.toml").write_text(f'''[package]
name = "bubblepop-ios-runtime-transport-tests"
version = "0.0.0"
edition = "2024"
[lib]
path = "lib.rs"
[dependencies]
bubblepop-native-core = {{ path = {json.dumps(str(core))} }}
{serde_lines}
''', encoding="utf-8")
        source = json.dumps(str(host / "src" / "document_runtime.rs"))
        browser = json.dumps(str(host / "src" / "browser_host.rs"))
        fonts = json.dumps(str(host / "src" / "fonts.rs"))
        subresources = json.dumps(str(host / "src" / "subresources.rs"))
        cookies = json.dumps(str(host / "src" / "cookies.rs"))
        # Script network (fetch, XMLHttpRequest; issue 1473): the queue, the threads and the
        # net turns, with a fake byte transport in place of network.rs.
        script_network = json.dumps(str(host / "src" / "script_network.rs"))
        profile = json.dumps(str(host / "src" / "profile.rs"))
        tabs = json.dumps(str(host / "src" / "tabs.rs"))
        build_id = json.dumps(str(host / "src" / "build_id.rs"))
        offline_page = json.dumps(str(host / "src" / "offline_page.rs"))
        # The facts of a failed network wire (kind, raw error number, resolver text).
        wire_fact = json.dumps(str(host / "src" / "wire_fact.rs"))
        # The engine thread (crash of 2026-12-07): engine calls run on a thread with a large
        # stack; its tests run a call deeper than an iOS thread stack from a 512 KiB caller.
        engine_thread = json.dumps(str(host / "src" / "engine_thread.rs"))
        # The asynchronous frame loop (issue 1505): the UI thread never waits for a tick; inputs
        # and ticks keep their order; the idle rule (a fake loop in place of frame_loop.rs).
        async_loop = json.dumps(str(host / "src" / "async_loop.rs"))
        # Its tick and wake rules (issue 1553) are in the pure policy module.
        frame_policy = json.dumps(str(host / "src" / "frame_policy.rs"))
        # The text size facts of each frame request (issue 1568), used by browser_host.rs.
        text_facts = json.dumps(str(host / "src" / "text_facts.rs"))
        # The decision on the wgpu surface before a frame (moto g06, 2026-12-08: the soft
        # keyboard changed the size; a second wgpu surface for the same window failed).
        surface_step = json.dumps(str(host / "src" / "surface_step.rs"))
        # The browser adapter (issue 1473) has no GPU or C ABI part either: the same
        # transport crate compiles and tests it. So do the bundled font files: bundledFonts is
        # asked with the chrome, files load from the directory with the SHA-256 check, a wrong
        # checksum is refused and the plan is kept (fonts.rs tests).
        (root / "lib.rs").write_text(f"use bubblepop_native_core::Result;\n"
                                    f"#[path = {source}]\nmod document_runtime;\n"
                                    f"#[path = {browser}]\nmod browser_host;\n"
                                    f"#[path = {fonts}]\nmod fonts;\n"
                                    f"#[path = {subresources}]\nmod subresources;\n"
                                    f"#[path = {cookies}]\nmod cookies;\n"
                                    f"#[path = {script_network}]\nmod script_network;\n"
                                    f"#[path = {profile}]\nmod profile;\n"
                                    f"#[path = {tabs}]\nmod tabs;\n"
                                    f"#[path = {build_id}]\nmod build_id;\n"
                                    f"#[path = {offline_page}]\nmod offline_page;\n"
                                    f"#[path = {wire_fact}]\nmod wire_fact;\n"
                                    f"#[allow(dead_code)]\n#[path = {engine_thread}]\nmod engine_thread;\n"
                                    f"#[allow(dead_code)]\n#[path = {async_loop}]\nmod async_loop;\n"
                                    f"#[allow(dead_code)]\n#[path = {frame_policy}]\nmod frame_policy;\n"
                                    f"#[allow(dead_code)]\n#[path = {text_facts}]\nmod text_facts;\n"
                                    f"#[allow(dead_code)]\n#[path = {surface_step}]\nmod surface_step;\n",
                                    encoding="utf-8")
        run = subprocess.run(["cargo", "test", "--lib", "--offline", "-j2", "--manifest-path",
                              str(root / "Cargo.toml")])
        check("UIKit runtime, browser adapter, profile, tabs, bundled font, persistent cookie and "
              "script network tests pass", run.returncode == 0)

if args.lib:
    # The offline page and a small canvas page must draw pixels, not one colour (issue 1473).
    env = dict(os.environ, FOAFNAUT_AUDIO_SINK=os.environ.get("FOAFNAUT_AUDIO_SINK", "null"))
    run = subprocess.run([sys.executable, os.path.join(HERE, "test_offline_page_draws.py"), "--lib", args.lib],
                         env=env)
    check("the offline page and a canvas page draw their canvases", run.returncode == 0)

print(f"{sum(results)} pass, {len(results) - sum(results)} fail (out of {len(results)})")
sys.exit(0 if all(results) else 1)
