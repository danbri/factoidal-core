#!/usr/bin/python3
# Usage: phone-records.py CONSOLE_FILE [...]
#
# Summary of the one-second records ({"bubblepopFrames": ...}) that the BubblePopView test app
# prints on the phone (tools/ios/BubblePopView.m). Input: the console text of one run.
#
# For each file it prints:
#   - frame rate and frame times by part of the ident page (0-5 s, 5-20 s, 20-25 s, 25 s on);
#   - the end counts of the sound output (underruns, silent frames, footprint, thermal state);
#   - the sound run measures of chosen seconds (sinkRun.window: quantum time, frames ahead of the
#     output, loop and sleep delays);
#   - with `-BubblePopLayers 1`: frames in composite mode and fallback frames by part, fallback
#     reasons, rasters made, raster pixels, texture bytes, composite ops, GPU raster and composite
#     time (skills/rendering-performance/SKILL.md, Checklist 3).
# `fps` counts new pictures only. With layers, a tick that the engine answers with `compositeSame`
# (nothing changed, nothing is presented) is not a frame: `served/s` is frames plus those ticks for
# each second. Compare `served/s` of a layers run with `fps` of a plain run, which presents a
# picture on each tick, changed or not.
# `ticks/s` is the display link callbacks for each second, and `served/tick` is served frames over
# those ticks: the display gives the ticks, which can be fewer than `preferredHz` (launch argument
# -BubblePopDisplayHz; 60 for a record without the field). Compare served/tick between runs with
# different rates, not fps.
# A part with no record is not printed. A field that the build does not print shows as "-".
# It warns when the console has touch records (`bubblepopTouch`) and when one record covers more
# than 3 s: the parts of the run after such a point are not the parts of a run with no touch.
# It prints one row for each touch record; a record with `scripted:true` comes from the launch
# option `-BubblePopTaps`, a record without it from a finger.
import json
import statistics
import sys

PARTS = (("0-5 s", 0, 5), ("5-20 s", 5, 20), ("20-25 s", 20, 25), ("25 s on", 25, 1e9))
SOUND_SECONDS = (1, 2, 3, 5, 8, 10, 15, 20, 22, 25, 30, 35, 40, 45, 50, 55)
UNDERRUN_SECONDS = (1, 2, 5, 10, 15, 20, 25, 30, 35, 40, 45, 50, 55)


def records(path, touches=None):
    out = []
    t = 0.0
    with open(path, "rb") as f:
        for raw in f:
            line = raw.decode("utf-8", "replace")
            if touches is not None and '"bubblepopTouch"' in line:
                try:
                    touch = json.loads(line[line.find("{"):])
                except ValueError:
                    touch = {}
                touches.append((t, touch.get("bubblepopTouch"), touch.get("ms"), touch.get("layouts"),
                                bool(touch.get("scripted"))))
            i = line.find('{"bubblepopFrames"')
            if i < 0:
                continue
            try:
                r = json.loads(line[i:])
            except ValueError:
                continue
            r["_t"] = t
            t += float(r.get("seconds", 1.0))
            out.append(r)
    return out


def med(vals):
    vals = [v for v in vals if isinstance(v, (int, float))]
    return statistics.median(vals) if vals else None


def fmt(v, n=1):
    return "-" if v is None else ("%.*f" % (n, v))


def total(sel, key):
    vals = [r.get(key) for r in sel if isinstance(r.get(key), (int, float))]
    return sum(vals) if vals else None


def frames_part(rs):
    for name, a, b in PARTS:
        sel = [r for r in rs if a <= r["_t"] < b]
        if not sel:
            continue
        frames = sum(r.get("bubblepopFrames", 0) for r in sel)
        same = total(sel, "compositeSameFrames") or 0
        secs = sum(r.get("seconds", 1.0) for r in sel)
        ticks = total(sel, "ticks")
        hz = sorted({r.get("preferredHz", 60) for r in sel})
        print("  %-8s fps %s  served/s %s  ticks/s %s  served/tick %s  preferredHz %s"
              "  frameMsMax(max) %s  engineMs %s  presentationMs %s"
              "  acquireMs %s  gpuPassMs %s  cpuMs/s %s  scale %s" % (
                  name, fmt(frames / secs if secs else None),
                  fmt((frames + same) / secs if secs else None),
                  fmt(ticks / secs if ticks is not None and secs else None),
                  fmt((frames + same) / ticks if ticks else None, 2),
                  "/".join(str(h) for h in hz),
                  fmt(max((r.get("frameMsMax") or 0) for r in sel)),
                  fmt(med([r.get("engineMsMean") for r in sel]), 2),
                  fmt(med([r.get("presentationMsMean") for r in sel]), 2),
                  fmt(med([r.get("acquireMsMean") for r in sel]), 2),
                  fmt(med([r.get("gpuPassMs") for r in sel]), 1),
                  fmt(med([(r.get("cpuMs") or 0) / (r.get("seconds") or 1.0) for r in sel]), 0),
                  fmt(med([r.get("scale") for r in sel]), 0)))


def steps_part(rs):
    """For each part: seconds whose (timeStepMsMax - timeStepMsMin) is above 2 ms, of the seconds
    with at least two steps; largest spread; largest callbackLateMsMax; median tickIntervalMs; the
    frame time rule. Nothing when no record has the fields (builds before 14)."""
    if not any("timeSteps" in r for r in rs):
        return
    print("  steps of the animation time between made frames (uneven: max - min above 2 ms):")
    for name, a, b in PARTS:
        sel = [r for r in rs if a <= r["_t"] < b]
        two = [r for r in sel if (r.get("timeSteps") or 0) >= 2]
        spreads = [(r.get("timeStepMsMax") or 0) - (r.get("timeStepMsMin") or 0) for r in two]
        late = [r.get("callbackLateMsMax") for r in sel if isinstance(r.get("callbackLateMsMax"), (int, float))]
        rules = sorted({str(r.get("frameTime")) for r in sel if "frameTime" in r})
        if not sel:
            continue
        print("  %-8s uneven %d of %d s  spreadMax %s  callbackLateMsMax %s  tickIntervalMs %s"
              "  frameTime %s" % (
                  name, sum(1 for s in spreads if s > 2), len(two),
                  fmt(max(spreads) if spreads else None, 0), fmt(max(late) if late else None),
                  fmt(med([r.get("tickIntervalMs") for r in sel])), "/".join(rules) or "-"))


def sound_part(rs):
    last = rs[-1]
    run = last.get("sinkRun") or {}
    print("  end: sinkUnderruns %s audioUnderruns %s sinkSilent %s framesRead %s footprintMb %s"
          " peak %s thermal %s threads %s" % (
              last.get("sinkUnderruns"), last.get("audioUnderruns"), last.get("sinkSilent"),
              last.get("sinkFramesRead"), fmt(last.get("footprintMb")),
              fmt(last.get("footprintPeakMb")), last.get("thermal"), last.get("threads")))
    if not run:
        return
    print("  run: keepAhead %s maxAsk %s writerQos %s firstSoundMs %s plans %s planMaxMs %s"
          " batchMaxMs %s batchMaxMsgs %s maxNodes %s maxEdges %s" % (
              run.get("keepAhead"), run.get("maxAsk"), run.get("writerQos"),
              fmt((run.get("firstSoundNs") or 0) / 1e6, 0), run.get("plans"),
              fmt((run.get("planMaxNs") or 0) / 1e6, 1), fmt((run.get("batchMaxNs") or 0) / 1e6, 1),
              run.get("batchMaxMsgs"), run.get("maxNodes"), run.get("maxEdges")))
    print("  underruns by time (t: total):", " ".join(
        "%d:%s" % (round(r["_t"]), r.get("sinkUnderruns"))
        for r in rs if round(r["_t"]) in UNDERRUN_SECONDS))
    print("  t   quanta  quantumMedianMs quantumMaxMs aheadMin loopMaxMs sleepOverMaxMs takeMaxUs fps")
    for r in rs:
        t = round(r["_t"])
        if t not in SOUND_SECONDS:
            continue
        w = (r.get("sinkRun") or {}).get("window") or {}
        print("  %-3d %-7s %-15s %-12s %-8s %-9s %-14s %-9s %s" % (
            t, w.get("quanta"), fmt((w.get("quantumMedianNs") or 0) / 1e6, 3),
            fmt((w.get("quantumMaxNs") or 0) / 1e6, 2), w.get("aheadMin"),
            fmt((w.get("loopMaxNs") or 0) / 1e6, 1), fmt((w.get("sleepOverMaxNs") or 0) / 1e6, 1),
            fmt((w.get("takeMaxNs") or 0) / 1e3, 1), fmt(r.get("fps"))))
    allw = [((r.get("sinkRun") or {}).get("window") or {}) for r in rs]
    print("  windows with aheadMin 0: %d of %d; largest quantumMaxMs %s; largest loopMaxMs %s;"
          " largest sleepOverMaxMs %s" % (
              sum(1 for w in allw if w.get("aheadMin") == 0), len(allw),
              fmt(max((w.get("quantumMaxNs") or 0) for w in allw) / 1e6, 2),
              fmt(max((w.get("loopMaxNs") or 0) for w in allw) / 1e6, 1),
              fmt(max((w.get("sleepOverMaxNs") or 0) for w in allw) / 1e6, 1)))


def layers_part(rs):
    if not any("compositeFrames" in r or "fallbackFrames" in r for r in rs):
        print("  layers: no layer fields (the run did not have -BubblePopLayers 1)")
        return
    print("  layers by part: frames = composite + fallback (new pictures); same = ticks with no"
          " change, not in frames")
    for name, a, b in PARTS:
        sel = [r for r in rs if a <= r["_t"] < b]
        if not sel:
            continue
        reasons = {}
        for r in sel:
            for k, v in (r.get("fallbackReasons") or {}).items():
                if isinstance(v, (int, float)):
                    reasons[k] = reasons.get(k, 0) + v
        gpu_r = [r.get("gpuRasterMs") for r in sel if (r.get("gpuRasterMs") or -1) >= 0]
        gpu_c = [r.get("gpuCompositeMs") for r in sel if (r.get("gpuCompositeMs") or -1) >= 0]
        raster_px = total(sel, "rasterPx")
        print("  %-8s frames %s  composite %s  same %s  fallback %s  rastersMade %s  rasterMPx %s"
              "  textureMb end %s peak %s  opsMean %s opsMax %s  gpuRasterMs %s  gpuCompositeMs %s"
              "  errors %s" % (
                  name, total(sel, "bubblepopFrames"), total(sel, "compositeFrames"),
                  total(sel, "compositeSameFrames"), total(sel, "fallbackFrames"),
                  total(sel, "rastersMade"),
                  fmt(None if raster_px is None else raster_px / 1e6, 2),
                  fmt((sel[-1].get("textureBytes") or 0) / 1048576.0),
                  fmt(max((r.get("textureBytesPeak") or 0) for r in sel) / 1048576.0),
                  fmt(med([r.get("compositeOpsMean") for r in sel]), 1),
                  max((r.get("compositeOpsMax") or 0) for r in sel),
                  fmt(med(gpu_r), 2), fmt(med(gpu_c), 2), total(sel, "compositeErrors")))
        if reasons:
            print("           fallback reasons:", dict(sorted(reasons.items(), key=lambda kv: -kv[1])))


def main():
    if len(sys.argv) < 2:
        print("usage: phone-records.py CONSOLE_FILE [...]", file=sys.stderr)
        return 64
    for path in sys.argv[1:]:
        touches = []
        rs = records(path, touches)
        print("==", path.split("/")[-1], "records", len(rs))
        if not rs:
            continue
        frames_part(rs)
        steps_part(rs)
        if touches:
            ms = [m for _, _, m, _, _ in touches if isinstance(m, (int, float))]
            lay = [n for _, _, _, n, _ in touches if isinstance(n, (int, float))]
            scripted = sum(1 for x in touches if x[4])
            print("  WARNING: %d touch events (%d from -BubblePopTaps, %d from a finger), the first after"
                  " the record that ends at t=%.0f s; turn ms max %s, layouts for one event max %s. A touch"
                  " can start the page again: do not compare the parts after it with a run that has no"
                  " touch." % (len(touches), scripted, len(touches) - scripted, touches[0][0],
                               fmt(max(ms) if ms else None), max(lay) if lay else "-"))
            for t, kind, m, n, scr in touches:
                print("    touch after t=%.0f s  %-5s %8s ms  layouts %s  %s" % (
                    t, kind, fmt(m), n if n is not None else "-", "scripted" if scr else "finger"))
        for r in rs:
            if (r.get("seconds") or 0) > 3:
                print("  WARNING: one record covers %.1f s from t=%.0f s (%s frames): no frame was"
                      " made for seconds; look for touch or turn lines there" % (
                          r.get("seconds"), r["_t"], r.get("bubblepopFrames")))
        sound_part(rs)
        layers_part(rs)
        cls = {}
        for r in rs:
            for k, v in (r.get("frameClasses") or {}).items():
                if isinstance(v, (int, float)):
                    cls[k] = cls.get(k, 0) + v
        if cls:
            print("  frame classes:", cls)
    return 0


if __name__ == "__main__":
    sys.exit(main())
