#!/usr/bin/env python3
"""Capture the first static typography document in two Linux X11 windows."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
from urllib.parse import urlsplit
from urllib.request import urlopen

from https_acceptance import wait_for


WIDTH, HEIGHT = 480, 240
BASELINE = "023a9ce1211bef36b85b6fe97bc3244c1e12f67c"
FIXTURE = Path(__file__).resolve().parent / "fixtures/https-acceptance/typography.html"
MARKER = bytes.fromhex("2068a0")
SAMPLES = {
    "sans": "f1dddd", "serif": "dcebd8", "mono-narrow": "dde9f2",
    "mono-wide": "f0e4c8", "armenian": "ecddf1",
}


def pixel(data, x, y):
    start = (y * WIDTH + x) * 3
    return data[start:start + 3]


def page_top(data):
    for y in range(HEIGHT):
        if pixel(data, 2, y) == MARKER and pixel(data, 12, y) == MARKER:
            return y
    return None


def sample(data, colour, top):
    bg = bytes.fromhex(colour)
    points = [
        (x, y) for y in range(top + 4, HEIGHT)
        for x in range(WIDTH) if pixel(data, x, y) == bg
    ]
    if not points:
        raise ValueError(f"the fixture sample with background #{colour} was not drawn")
    xs, ys = zip(*points)
    left, right, upper, lower = min(xs), max(xs), min(ys), max(ys)
    ink = {
        (x - left, y - upper)
        for y in range(upper, lower + 1) for x in range(left, right + 1)
        if max(pixel(data, x, y)) < 150
    }
    if not ink:
        raise ValueError(f"the fixture sample with background #{colour} contains no text ink")
    return right - left + 1, (left, upper - top), ink


def metrics(data, top):
    samples = {name: sample(data, colour, top) for name, colour in SAMPLES.items()}
    for name in ("mono-narrow", "mono-wide"):
        if abs(samples[name][0] - 120) > 1:
            raise ValueError(f"{name} spans {samples[name][0]}px; expected 120px ±1")
    return samples


def differences(baseline, candidate):
    return {
        name: {
            "advanceDeltaPx": candidate[name][0] - width,
            "originDeltaPx": [b - a for a, b in zip(origin, candidate[name][1])],
            "inkDifference": len(ink ^ candidate[name][2]) / len(ink | candidate[name][2]),
        }
        for name, (width, origin, ink) in baseline.items()
    }


def write_ppm(path, data, top, bottom):
    if bottom > top:
        stride = WIDTH * 3
        path.write_bytes(f"P6\n{WIDTH} {bottom - top}\n255\n".encode()
                         + data[top * stride:bottom * stride])


def x11_pixels(pid):
    try:
        proc = subprocess.run(
            ["xdotool", "search", "--onlyvisible", "--pid", str(pid)],
            check=True, capture_output=True, timeout=3,
        )
        windows = proc.stdout.decode().split()
        if not windows:
            return None
        if len(windows) > 1:
            raise ValueError(f"expected one visible window, found {windows}")
        image = subprocess.run(
            ["import", "-window", windows[0], "-depth", "8", "rgb:-"],
            check=True, capture_output=True, timeout=3,
        )
        return image.stdout if len(image.stdout) == WIDTH * HEIGHT * 3 else None
    except subprocess.CalledProcessError:
        return None


def first_frame(log, event, url):
    for line in log.read_text(errors="replace").splitlines():
        try:
            frame = json.loads(line)
        except ValueError:
            continue
        if (isinstance(frame, dict) and frame.get("type") == event and frame.get("presented") is True
                and (url is None or frame.get("url") == url)):
            if (frame.get("width"), frame.get("height")) == (WIDTH, HEIGHT):
                return frame["frame"]
    return None


def capture(label, command, event, url, evidence):
    log = evidence / f"{label}.log"
    with tempfile.TemporaryDirectory(prefix=f"foafnaut-type-{label}-") as directory:
        env = {key: val for key, val in os.environ.items() if not key.startswith(("DENO_", "FOAFNAUT_"))}
        env.update(HOME=directory, XDG_CACHE_HOME=directory, SDL_VIDEODRIVER="x11",
                   FOAFNAUT_NATIVE_PERF="1")
        with log.open("wb") as output, subprocess.Popen(
            command, cwd=directory, env=env, stdout=output, stderr=subprocess.STDOUT,
        ) as host:
            try:
                first = wait_for(host, "first presented frame", lambda: first_frame(log, event, url))

                def fixture():
                    image = x11_pixels(host.pid)
                    top = page_top(image) if image else None
                    return (image, top) if top is not None else None

                data, top = wait_for(host, "typography fixture in the visible frame", fixture)
            except RuntimeError as error:
                raise RuntimeError(f"{label}: {error}. See {log}") from error
            finally:
                if host.poll() is None:
                    host.terminate()
                try:
                    host.wait(timeout=3)
                except subprocess.TimeoutExpired:
                    host.kill()
                    host.wait()
    write_ppm(evidence / f"{label}-window.ppm", data, 0, HEIGHT)
    write_ppm(evidence / f"{label}-chrome.ppm", data, 0, top)
    return {"firstPresented": first, "pageTop": top}, metrics(data, top)


def verify_package(package, expected, baseline=False):
    subprocess.run(["sha256sum", "-c", "SHA256SUMS"], cwd=package, check=True, capture_output=True)
    if baseline:
        result = subprocess.run([package / "foafnaut", "--version"], capture_output=True,
                                text=True, timeout=30, check=True).stdout
        if (not result.startswith("foafnaut 0.38.0") or f"commit {expected[:12]}," not in result
                or "does not match" in result):
            raise ValueError("baseline package must be the released 0.38.0 host and engine")
    else:
        for name in ("host", "engine"):
            if (package / f"{name}-source-commit.txt").read_text().strip() != expected:
                raise ValueError(f"candidate {name} commit differs from the supplied SHA")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path, help="verified and extracted exact Foafnaut 0.38.0")
    parser.add_argument("--candidate", type=Path, help="verified and extracted BubbleWrap package")
    parser.add_argument("--candidate-sha", help="full core SHA of both candidate host and engine")
    parser.add_argument("--url", help="optional HTTPS URL serving the exact typography fixture for chrome capture")
    parser.add_argument("--evidence", type=Path, required=True)
    args = parser.parse_args()
    if not os.environ.get("DISPLAY"):
        parser.error("run with xvfb-run -a on a separate Linux X11 display")
    if args.candidate and not re.fullmatch(r"[0-9a-f]{40}", args.candidate_sha or ""):
        parser.error("supply the full candidate source SHA")
    if args.url and (urlsplit(args.url).scheme != "https"
                     or Path(urlsplit(args.url).path).name != FIXTURE.name):
        parser.error("use a controlled HTTPS endpoint serving typography.html")
    if args.url:
        fixture_bytes = FIXTURE.read_bytes()
        with urlopen(args.url, timeout=10) as response:
            if response.geturl() != args.url or response.read(len(fixture_bytes) + 1) != fixture_bytes:
                parser.error("the HTTPS endpoint did not return the exact fixture bytes")
    baseline = args.baseline.resolve(strict=True)
    verify_package(baseline, BASELINE, baseline=True)
    evidence = args.evidence.resolve()
    evidence.mkdir(parents=True, exist_ok=True)
    old_flags = ["--window-size", "480x240", "--no-state", "--no-splash"]
    old_input = ["--url", args.url] if args.url else ["--html", FIXTURE]
    old_frame, old = capture("baseline", [baseline / "foafnaut", *old_flags, *old_input],
                             "native-html-frame", None, evidence)
    report = {"fixtureSha256": hashlib.sha256(FIXTURE.read_bytes()).hexdigest(),
              "baselineCommit": BASELINE, "baseline": old_frame}
    report["baseline"]["advancesPx"] = {name: row[0] for name, row in old.items()}
    failed = False
    if args.candidate:
        candidate = args.candidate.resolve(strict=True)
        verify_package(candidate, args.candidate_sha)
        new_input = ["--browser", args.url] if args.url else ["--file", FIXTURE]
        new_url = args.url or FIXTURE.as_uri()
        new_frame, new = capture("candidate", [candidate / "foafnaut", *new_input],
                                 "foafnaut-native-frame", new_url, evidence)
        report.update(candidateCommit=args.candidate_sha, candidate=new_frame,
                      difference=differences(old, new))
        report["candidate"]["advancesPx"] = {name: row[0] for name, row in new.items()}
        failed = any(abs(row["advanceDeltaPx"]) > 1 or any(abs(v) > 1 for v in row["originDeltaPx"])
                     or row["inkDifference"] > 0.02 for row in report["difference"].values())
        report["parityPassed"] = not failed
    (evidence / "typography.json").write_text(json.dumps(report, indent=2) + "\n")
    if failed:
        parser.exit(1, f"Typography differs. See {evidence / 'typography.json'}\n")


if __name__ == "__main__":
    main()
