#!/usr/bin/env python3
"""Frame budget gate: measure what the Foafnaut engine does for the frames of a page, and fail
when a budget is exceeded.

Owner, 2026-12-03, verbatim: "We do not want to end up with graphics this slow and janky ever
again so a checklist and some built-in code based tooling would be invaluable here."
Findings: docs/designissues/2026-12-03-bubblepopview-frame-path.md.
Tracking: https://github.com/danbri/factoidal-core/issues/1381 (BubblePopView frame path).

The tool needs an engine library that somebody built (`libweb-render.so`, from
`labs/demos/foafnaut/build-web-render.sh --native`, or the library of a factoidal-builds
release). It builds nothing. It sends the engine the same calls in the same order as
`tools/ios/replay-frame-loop.py` (and so as `tools/ios/BubblePopView.m`): a script session start,
a presentation turn whenever the clock reaches `nextWake`, and a binary render request for each
frame, with a fixed time step.

Commands (run from the repository root; LIB is the engine library):

  frame-budget.py measure --lib LIB [--pages tools/frame-budget/pages.json] [--instructions]
                          [--ir DIR] [--budgets FILE] [--out FILE]
      Print one JSON object with every metric of every page. `--out` also writes it to FILE.
      `--instructions` adds the callgrind metrics (three valgrind jobs, one after the other;
      about 3 minutes). `--ir DIR` adds the static counts over the generated C of the render
      modules (`labs/demos/foafnaut/.build/web-render/ir` after a build; 61 C files).
  frame-budget.py gate --lib LIB [the same options] [--require-all] [--measured FILE]
      Measure (or read FILE, a `measure` output), then compare with the budgets
      (`tools/frame-budget/budgets.json`). One line for each check:
          PASS|FAIL|XFAIL|STALE|NOT RUN  page  metric  value  (max N, target M)  [issue URL]
      Exit 0 only when no line is FAIL or STALE. A check that needs valgrind or the IR directory
      and was not run is NOT RUN; with `--require-all` a NOT RUN line makes the exit code 1.
      Nothing prints PASS for a check that did not run.
        PASS     value at or below `max`, and no `xfail`
        FAIL     value above `max` (a regression, or a budget not met)
        XFAIL    `xfail` is set and the value is above `target` (a known shortfall: the issue
                 is open, and the value did not get worse than `max`)
        STALE    `xfail` is set and the value is at or below `target`: the shortfall is gone.
                 The person who fixed it removes `xfail` and lowers `max` (`ratchet` does both).
                 This is the rule of skills/test-suites/SKILL.md, "Expected failures".
        NOT RUN  no value (no `--instructions`, no `--ir`, no valgrind, no sample frame)
  frame-budget.py compare A.json B.json
      Two `measure` outputs, one line for each metric with both values and the ratio B/A. Exit 1
      when a gated metric of B is more than 5% above A (3% for instruction counts: callgrind
      counts repeat within about 1%). `hotShare` values are shown and not gated (a share rises
      when the total falls). Times are reported and never gated.
  frame-budget.py ratchet --lib LIB [the same options] [--budgets FILE] [--write]
      Print a budgets file in which `max` is the measured value plus 5% (rounded up) for each
      metric whose value is now below its `max`, and `xfail` is null where the value is at or
      below `target`. It writes nothing unless `--write` is given. Run it after a fix lands.

Files:
  tools/frame-budget/pages.json    the pages: name, html, points (`402x778`: the view in points),
                                   scale, frames, step (ms of animation time for each frame),
                                   sampleFrames (frames whose scene is decoded), profileFrames
                                   (the frames of the callgrind window; null: no callgrind job),
                                   animatesOnly; optional `start` (fields added to the session
                                   start), `actions` (`{atMs, actions}` input calls, as touches)
                                   and `quietFrom` (ms: where `quietPresentationLayouts` starts),
                                   `layoutWindows` (`{metric: [from ms, to ms]}`: the layout
                                   render calls of each window), `scroll` (`{step, layers}`: frame
                                   k scrolls to k x step CSS px with the desktop host's fields;
                                   `layers` adds `layers:true`).
  tools/frame-budget/budgets.json  for each page and metric `{max, target, xfail, finding}`;
                                   `engine` holds the static counts; `hotWatch` the watch list.
                                   `finding` is the section of the design record above.

Metrics, and the finding that each one catches. All are lower-is-better.
  dataBytesMax, tileBytesMax, packetBytesMax, rowsMax (rows = data bytes / 16)
                    the sizes of the data section, the tile section and the whole packet over all
                    frames. Finding 4.1: four invisible ellipses were 2,159,840 data bytes of the
                    worst frame (target 100,000).
  invisibleRowsMax  over `sampleFrames`: rows of the primitives that paint nothing (record
                    opacity 0: opacity 0, singular transform, or not visible). Finding 4.1:
                    131,116 rows of 134,363 in four ellipses at frame 210.
  offCanvasRowsMax  over `sampleFrames`: rows of the primitives whose box does not meet the
                    canvas [0,width] x [0,height] in device pixels. Finding 4.1 (they are still
                    flattened and listed in the edge tiles). The space of the record box: row 0
                    of a record is the primitive's bounds in ITS OWN space, before its transform
                    (rect: x y w h; circle: cx cy r; ellipse: cx cy rx ry; line: endpoints; polygon
                    and path: the box of the points). The record holds the inverse transform; the
                    tool inverts it, then maps to pixels with the mapping of the first 8 floats
                    (`(world - min) * s + t`), as `Primitive.screenBox` does in
                    labs/demos/foafnaut/SVG.lean (see `device_box` in tools/frame_budget_lib.py).
                    A stroked primitive's box is widened by 5 stroke widths plus 1 (the miter limit
                    is not in the record), so a primitive is counted only when it is surely outside.
  tileItemsMax, tileItemsP90
                    over `sampleFrames` (the worst frame): the most items listed in one 32 px
                    tile and the 90th percentile over all tiles. Finding 4.4 (the shader tests
                    every listed item for every sample).
  presentationTurns, turnsPerFrame
                    script turns that the loop made in `frames` frames. Finding 3 and plan item 3
                    (section 7): the phone ran one turn in each frame, 70 to 89 ms each. A page
                    that animates only transform and opacity needs none after the first frame.
  quietPresentationLayouts, quietPresentationTurns
                    (pages with `quietFrom`) the layouts that the presentation turns made from
                    `quietFrom` to the first input, and how many turns that was. A turn that
                    changes nothing must cost no layout. Finding of 2026-12-03 (record
                    docs/designissues/2026-12-03-css-compositor.md, "A turn that changes
                    nothing"): with a real-time AudioContext running, the page has a turn every
                    25 ms, and each presentation turn made a layout (33 to 72 ms on the iPhone,
                    docs/designissues/2026-12-03-bubblepopview-frame-path.md section 9.12).
                    Budget: 0.
  layoutsPerInputMax, layoutsPerInputFrameMax, inputInstructionsMax
                    (pages with `actions`) the most layouts of one input call, the most of one
                    frame with input (its input calls and its presentation turn: what one touch
                    costs on the phone), and the most script instructions of one input call. The
                    same record: the ident page's `gaze()` reads the box of each of 8 eyes and
                    writes its inline transform, and each read after a write made a layout (8 for
                    each pointer move, 1.6 to 2.0 s on the iPhone). Target: 1 for a frame.
  layoutRenderCallsStart, layoutRenderCallsStory (the names of `layoutWindows`)
                    (pages with `layoutWindows`) the render calls in the window whose work was a
                    layout (`"stats": true`: the answer's `frameClass`). On the phone a layout
                    render call is 0.6 to 1 s of CPU against about 30 ms for a paint (record
                    docs/designissues/2026-12-03-css-compositor.md, "Reasons of the layouts"). The
                    measure result has the reason of each (`layoutWhy` of the render answer, a
                    closed list: `WebDocument.renderWhy`) and of each turn layout in the window
                    (`Page.Host.layoutWhy`), printed by `gate` under the times. Target: 0.
  With `--instructions` (callgrind, `--instr-atstart=no`, 3 warm-up calls, then `callgrind_control
  -i on`, the calls, `-d`; the method of tools/ios/perf/callgrind-render.sh):
  instructionsPerRenderCall
                    8 render calls over `profileFrames`, total / 8. Finding 3: 350 M.
  instructionsPerRepeatedCall
                    the SAME request (frame `profileFrames[0]`) 8 times after the warm-up, total
                    / 8. Finding 4.3: the plain path that the iOS host uses keeps nothing, so it
                    costs the same as a changed frame. Target: under 5% of the changed frame.
  layersAskedPercent
                    (pages with `"layersAsked": true`) the repeated request of
                    instructionsPerRepeatedCall again with the composite fields of BubblePopView
                    (`compositeLayers: 1`), as a percentage of it. A page with no layer must cost
                    the same with layers asked: until f563c9f2a the fallback field copied the
                    whole answer head in each frame, 316% on status.html (layers record section
                    11.6). Budget 110%.
  instructionsPerPresentationTurn
                    8 presentation turns, total / 8 (null when the page needs no turn). Finding
                    3: 716 M (keyframe values matched again in each turn, section 3).
  hotShare.PATTERN  the inclusive share, in percent, of the render-call profile of the largest
                    function whose name contains PATTERN (nothing is summed). Findings 4.2 and 3:
                    `lean_cstr_to_nat` (25.3%) and `lean::mpz::` are the 2^53 literal that Lean
                    core reads from text at every Nat to Float conversion; `l_Float_ofScientific`
                    is the same code; `WebPaint_slotKey` (9.9%) and `toTextPrecise` (3.9%) parse
                    and write each animated transform as text; `lean_byte_array_push` (11.8%) is
                    one call for each byte of the data section. The watch list is `hotWatch` in
                    the budgets file.
  With `--ir DIR` (tools/lean-literal-parse-audit.py, run three times with `--count`):
  literalParseSites     `lean_cstr_to_nat("N")` in the body of a function. Finding 4.2.
  coreConversions       calls of `Float.ofNat` or `Float.ofInt` outside init code. Finding 4.2.
  floatLiteralsParse    Float literals that read 2^53 from text (the "parse" case). Finding 4.2.
  floatLiteralsSlowCase Float literals with an exponent above 22 or a mantissa of 2^53 or more
                        (big number arithmetic at each call). Finding 4.2.
  Reported and never gated (they depend on the machine): renderMsMedian, renderMsP95,
  renderMsMax, turnMsMedian, and how many frames have an engine time (turn plus render) above
  16.7 ms, 11.1 ms and 8.3 ms (60, 90 and 120 Hz). The 1-minute load average is printed beside
  them, with a warning when it is above 1.0: read the times only when it is not.

Method limits. The scene metrics describe the data section that the engine writes, not the
GPU. A frame that the GPU cannot draw in time is outside this tool: measure it on the device
(docs/designissues/2026-12-03-bubblepopview-frame-path.md, section 7, plan item 4). The first 3
frames are left out of the times. Instruction counts repeat within about 1% on one machine.

Exit status: 0 all checks hold; 1 a check is FAIL or STALE (or NOT RUN with `--require-all`), or
`compare` found a regression; 2 a usage or input error.
"""
import argparse
import json
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import frame_budget_lib as fb  # noqa: E402

DEFAULT_PAGES = fb.REPO / "tools/frame-budget/pages.json"
DEFAULT_BUDGETS = fb.REPO / "tools/frame-budget/budgets.json"
DEFAULT_WATCH = ["lean_cstr_to_nat", "lean::mpz::", "l_Float_ofScientific", "toTextPrecise",
                 "WebPaint_slotKey", "lean_byte_array_push"]


def read_json(path):
    try:
        return json.loads(Path(path).read_text())
    except (OSError, ValueError) as e:
        sys.exit("cannot read %s: %s" % (path, e))


def measure(args):
    """The `measure` result: {lib, loadAverage1m, pages: {name: {metrics, reported, notRun}}, engine}."""
    pages = read_json(args.pages)
    budgets = read_json(args.budgets) if Path(args.budgets).exists() else {}
    watch = budgets.get("hotWatch", DEFAULT_WATCH)
    replay = fb.replay_module()
    lib = replay.load(args.lib)
    result = {"schema": 1, "lib": str(args.lib), "loadAverage1m": fb.load_average(), "pages": {},
              "instructions": bool(args.instructions)}
    for page in pages:
        print("page %s: %d frames of %d ms" % (page["name"], page["frames"], page["step"]), file=sys.stderr)
        metrics, reported, notrun, recording, info = fb.run_page(lib, page)
        if args.instructions and not page.get("profileFrames"):
            print("page %s: no profile window (profileFrames), no callgrind job" % page["name"], file=sys.stderr)
        elif args.instructions:
            print("page %s: callgrind, three jobs" % page["name"], file=sys.stderr)
            with tempfile.TemporaryDirectory(prefix="frame-budget-") as work:
                extra, extra_notrun = fb.instruction_metrics(args.lib, recording, page, info, watch, work)
            metrics.update(extra)
            notrun.update(extra_notrun)
        else:
            for name in ("instructionsPerRenderCall", "instructionsPerRepeatedCall",
                         "instructionsPerPresentationTurn"):
                notrun[name] = "run with --instructions"
            for pattern in watch:
                notrun["hotShare." + pattern] = "run with --instructions"
        result["pages"][page["name"]] = {"metrics": metrics, "reported": reported, "notRun": notrun,
                                         "animatesOnly": page.get("animatesOnly"), "frames": page["frames"]}
        if info.get("layoutReasons"):
            result["pages"][page["name"]]["layoutReasons"] = info["layoutReasons"]
    metrics, notrun = fb.static_counts(args.ir)
    result["engine"] = {"metrics": metrics, "notRun": notrun}
    load = result["loadAverage1m"]
    if load is not None and load > 1.0:
        print("warning: load average (1 minute) is %.2f, above 1.0: read the times with care" % load,
              file=sys.stderr)
    if args.out:
        Path(args.out).write_text(json.dumps(result, indent=1) + "\n")
    return result


def print_reported(result):
    load = result.get("loadAverage1m")
    print()
    print("reported, not gated (machine dependent); load average (1 minute): %s" %
          ("%.2f" % load if load is not None else "unknown"))
    if load is not None and load > 1.0:
        print("warning: load average is above 1.0, so these times include other work")
    for name, page in result["pages"].items():
        parts = []
        for key, value in page["reported"].items():
            parts.append("%s %s ms" % (key, value) if key.startswith(("render", "turn")) else
                         "%s %s of %s frames" % (key, value, page.get("frames", "?")))
        print("  " + name + ": " + ", ".join(parts))
        for metric, why in (page.get("layoutReasons") or {}).items():
            lo, hi = why["window"]
            print("    %s (%d to %d ms): %d layout render calls (%s); %d turn layouts (%s)" % (
                metric, lo, hi, why["renderLayoutCalls"],
                ", ".join("%s %d" % kv for kv in why["render"].items()) or "none",
                why["turnLayouts"], ", ".join("%s %d" % kv for kv in why["turn"].items()) or "none"))


def gate(args):
    result = read_json(args.measured) if args.measured else measure(args)
    budgets = read_json(args.budgets)
    lines, code = fb.evaluate(result, budgets, args.require_all)
    for line in lines:
        print(fb.format_line(line))
    counts = {}
    for line in lines:
        counts[line[0]] = counts.get(line[0], 0) + 1
    print("checks: %d total, %s" % (len(lines), ", ".join(
        "%d %s" % (counts.get(s, 0), s.lower()) for s in ("PASS", "FAIL", "XFAIL", "STALE", "NOT RUN"))))
    print_reported(result)
    return code


def compare(args):
    lines, regressions = fb.compare_measures(read_json(args.a), read_json(args.b))
    for line in lines:
        print(line)
    print("regressions: %d" % len(regressions))
    return 1 if regressions else 0


def ratchet(args):
    result = read_json(args.measured) if args.measured else measure(args)
    new, changes = fb.ratchet(result, read_json(args.budgets))
    text = json.dumps(new, indent=2) + "\n"
    if args.write:
        Path(args.budgets).write_text(text)
        print("wrote %s: %d change(s)" % (args.budgets, len(changes)), file=sys.stderr)
    else:
        print(text, end="")
        print("%d change(s); nothing written (use --write)" % len(changes), file=sys.stderr)
    for change in changes:
        print("  " + change, file=sys.stderr)
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)

    def common(sp):
        sp.add_argument("--lib", help="engine library (libweb-render.so)")
        sp.add_argument("--pages", default=str(DEFAULT_PAGES))
        sp.add_argument("--instructions", action="store_true", help="also run the callgrind jobs")
        sp.add_argument("--ir", help="directory of the generated C of the render modules")
        sp.add_argument("--budgets", default=str(DEFAULT_BUDGETS))
        sp.add_argument("--measured", help="read a `measure` output instead of measuring")
        sp.add_argument("--out", help="write the measure result to this file")

    for name in ("measure", "gate", "ratchet"):
        sp = sub.add_parser(name)
        common(sp)
        if name == "gate":
            sp.add_argument("--require-all", action="store_true", help="a NOT RUN check fails the gate")
        if name == "ratchet":
            sp.add_argument("--write", action="store_true")
    sp = sub.add_parser("compare")
    sp.add_argument("a")
    sp.add_argument("b")
    args = ap.parse_args(argv)
    if args.cmd in ("measure", "gate", "ratchet") and not args.lib and not getattr(args, "measured", None):
        ap.error("--lib is required")
    if args.cmd == "measure":
        print(json.dumps(measure(args), indent=1))
        return 0
    return {"gate": gate, "compare": compare, "ratchet": ratchet}[args.cmd](args)


if __name__ == "__main__":
    sys.exit(main())
