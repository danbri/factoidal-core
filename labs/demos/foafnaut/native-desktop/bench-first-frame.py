#!/usr/bin/env python3
"""Measure interleaved desktop startup and optional X11 input during rendering."""

import argparse
from collections import deque
import fcntl
import hashlib
import json
import math
import os
from pathlib import Path
import selectors
import signal
import statistics
import subprocess
import sys
import time


def stop_and_reap(process):
    # Each child has its own process group. It may still have a live window.
    for sig in (signal.SIGTERM, signal.SIGKILL):
        try:
            os.killpg(process.pid, sig)
        except ProcessLookupError:
            pass
        deadline = time.monotonic() + 1
        while time.monotonic() < deadline:
            pid, status, usage = os.wait4(process.pid, os.WNOHANG)
            if pid:
                process.returncode = os.waitstatus_to_exitcode(status)
                return usage.ru_maxrss
            time.sleep(0.01)
    raise RuntimeError(f"child {process.pid} did not stop")


def x11_click(pid, window):
    if window is None:
        windows = subprocess.check_output(
            ["xdotool", "search", "--onlyvisible", "--pid", str(pid)], text=True, timeout=3
        ).splitlines()
        if len(windows) != 1:
            raise RuntimeError(f"expected one visible window from {pid}, got {windows}")
        window = windows[0]
    subprocess.run(
        ["xdotool", "mousemove", "--window", window, "30", "100", "click", "1"],
        check=True, timeout=3,
    )
    return window


def measure_window(command, environment, frame_type, timeout, expected_engine=None, clicks=0):
    tail = deque(maxlen=24)
    started = time.perf_counter()
    process = subprocess.Popen(
        command, env=environment, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT, start_new_session=True,
    )
    pending = b""
    result = None
    engine_witness = None
    window = None
    frame_times = []
    pointer_latencies = []
    input_type = frame_type.removesuffix("-frame") + "-input-latency"
    deadline = started + timeout
    try:
        with selectors.DefaultSelector() as selector:
            selector.register(process.stdout, selectors.EVENT_READ)
            while result is None or len(pointer_latencies) < clicks:
                remaining = deadline - time.perf_counter()
                if remaining <= 0 or not selector.select(remaining):
                    break
                chunk = os.read(process.stdout.fileno(), 65536)
                received = time.perf_counter()
                if not chunk:
                    break
                *lines, pending = (pending + chunk).split(b"\n")
                for line in lines:
                    tail.append(line.decode(errors="replace"))
                    if not line.startswith(b"{"):
                        continue
                    try:
                        record = json.loads(line)
                    except ValueError:
                        continue
                    if record.get("type") == frame_type:
                        if isinstance(record.get("engine"), dict):
                            engine_witness = record["engine"]
                        if record.get("presented") is not True:
                            continue
                        if result is None:
                            result = {
                                "spawnToPresentReportMs": (received - started) * 1000,
                                "firstFrameMs": record["totalMs"],
                                "width": record["width"],
                                "height": record["height"],
                            }
                            if not clicks:
                                break
                        else:
                            frame_times.append(record["totalMs"])
                            # Start only after the animated fixture has presented extra frames.
                            if clicks and window is None and len(frame_times) >= 3:
                                window = x11_click(process.pid, window)
                    if (
                        window is not None
                        and record.get("type") == input_type
                        and record.get("kind") == "pointer-up"
                        and record.get("from") == "queued"
                    ):
                        pointer_latencies.append(record["ms"])
                        if len(pointer_latencies) == clicks:
                            break
                        x11_click(process.pid, window)
    finally:
        peak_rss = stop_and_reap(process)
        process.stdout.close()
    if result is None:
        raise RuntimeError(f"no successful {frame_type} report from {command[0]}:\n" + "\n".join(tail))
    if len(pointer_latencies) != clicks:
        raise RuntimeError(
            f"got {len(pointer_latencies)} of {clicks} pointer release timings from {command[0]}:\n"
            + "\n".join(tail)
        )
    if expected_engine is not None and (
        not engine_witness or engine_witness.get("backend") != "native"
        or engine_witness.get("sha256") != expected_engine
    ):
        raise RuntimeError(f"Deno did not attest the matching native engine: {engine_witness}")
    result["peakRssMiB"] = peak_rss / (1048576 if sys.platform == "darwin" else 1024)
    if clicks:
        result.update(frameTimesMs=frame_times, pointerReleaseToPresentMs=pointer_latencies)
    return result


def summary(samples):
    ordered = sorted(samples)
    count = len(ordered)

    def percentile(q):
        return ordered[math.ceil(q * count) - 1]

    mean = statistics.mean(ordered)
    return {
        "n": count,
        "p50": percentile(0.50),
        "p95": percentile(0.95),
        "p99": percentile(0.99) if count >= 100 else None,
        "max": ordered[-1],
        "cv": statistics.pstdev(ordered) / mean if mean else None,
    }


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for label in ("rust", "deno", "engine", "window-library", "fixture"):
        parser.add_argument(f"--{label}", type=Path, required=True)
    parser.add_argument("--runs", type=int, default=5)
    parser.add_argument("--timeout", type=float, default=30)
    parser.add_argument("--x11-clicks", type=int, default=0,
                        help="click the active input-latency fixture this many times per launch")
    args = parser.parse_args()
    if args.runs < 1 or args.timeout <= 0 or args.x11_clicks < 0:
        parser.error("runs and timeout must be positive, x11-clicks cannot be negative")
    if args.x11_clicks and not os.environ.get("DISPLAY"):
        parser.error("--x11-clicks needs an X11 display")
    rust, deno, engine, window, fixture = (
        str(path.resolve(strict=True)) for path in
        (args.rust, args.deno, args.engine, args.window_library, args.fixture)
    )
    commands = {
        "deno": [
            deno, "--native-engine", engine, "--html", fixture,
            "--window-size", "480x240", "--no-splash", "--no-state",
            "--no-spare-engine-worker", "--log-all",
        ],
        "rust": [rust, engine, "--window", window, "--file", fixture],
    }
    engine_sha = digest(Path(engine))
    kinds = {"deno": "native-html-frame", "rust": "foafnaut-native-frame"}
    environment = {**os.environ, "FOAFNAUT_NATIVE_PERF": "1", "FOAFNAUT_AUDIO_SINK": "null"}
    observations = {name: [] for name in commands}
    dimensions = set()
    with open("/tmp/foafnaut-timing.lock", "a+b") as lock:
        fcntl.flock(lock.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        before = os.getloadavg()
        for index in range(args.runs + 1):
            for name in commands:
                result = measure_window(
                    commands[name], environment, kinds[name], args.timeout,
                    expected_engine=engine_sha if name == "deno" else None,
                    clicks=args.x11_clicks,
                )
                if index:
                    observations[name].append(result)
                    dimensions.add((result["width"], result["height"]))
        after = os.getloadavg()
    if len(dimensions) != 1:
        raise RuntimeError(f"frame dimensions differ: {sorted(dimensions)}")
    result_summaries = {}
    for name, rows in observations.items():
        metrics = {
            metric: summary([row[metric] for row in rows])
            for metric in ("spawnToPresentReportMs", "firstFrameMs", "peakRssMiB")
        }
        if args.x11_clicks:
            for metric in ("frameTimesMs", "pointerReleaseToPresentMs"):
                metrics[metric] = {
                    "pooled": summary([sample for row in rows for sample in row[metric]]),
                    "perRunP95": summary([summary(row[metric])["p95"] for row in rows]),
                }
        result_summaries[name] = metrics
    print(json.dumps({
        "engineSha256": engine_sha,
        "fixtureSha256": digest(Path(fixture)),
        "windowBackingPixels": next(iter(dimensions)),
        "loadBefore": before,
        "loadAfter": after,
        "commands": commands,
        "runs": observations,
        "summary": result_summaries,
    }, indent=2))


if __name__ == "__main__":
    main()
