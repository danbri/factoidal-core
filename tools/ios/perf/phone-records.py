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
# A part with no record is not printed. A field that the build does not print shows as "-".
import json
import statistics
import sys

PARTS = (("0-5 s", 0, 5), ("5-20 s", 5, 20), ("20-25 s", 20, 25), ("25 s on", 25, 1e9))
SOUND_SECONDS = (1, 2, 3, 5, 8, 10, 15, 20, 22, 25, 30, 35, 40, 45, 50, 55)
UNDERRUN_SECONDS = (1, 2, 5, 10, 15, 20, 25, 30, 35, 40, 45, 50, 55)


def records(path):
    out = []
    t = 0.0
    with open(path, "rb") as f:
        for raw in f:
            line = raw.decode("utf-8", "replace")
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
        secs = sum(r.get("seconds", 1.0) for r in sel)
        print("  %-8s fps %s  frameMsMax(max) %s  engineMs %s  presentationMs %s  acquireMs %s"
              "  gpuPassMs %s  cpuMs/s %s  scale %s" % (
                  name, fmt(frames / secs if secs else None),
                  fmt(max((r.get("frameMsMax") or 0) for r in sel)),
                  fmt(med([r.get("engineMsMean") for r in sel]), 2),
                  fmt(med([r.get("presentationMsMean") for r in sel]), 2),
                  fmt(med([r.get("acquireMsMean") for r in sel]), 2),
                  fmt(med([r.get("gpuPassMs") for r in sel]), 1),
                  fmt(med([(r.get("cpuMs") or 0) / (r.get("seconds") or 1.0) for r in sel]), 0),
                  fmt(med([r.get("scale") for r in sel]), 0)))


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
    print("  layers by part: frames = composite + same + fallback, of all frames of the part")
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
        rs = records(path)
        print("==", path.split("/")[-1], "records", len(rs))
        if not rs:
            continue
        frames_part(rs)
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
