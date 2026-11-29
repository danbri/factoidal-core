#!/usr/bin/env python3
"""Assert the stylesheet, image, link and Back in one native X11 session."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time
from urllib.parse import urljoin, urlsplit


FIRST = ((140, 30, (176, 48, 48)), (75, 85, (32, 80, 160)))
SECOND = ((140, 30, (40, 112, 64)),)


def command(*args):
    return subprocess.run(args, capture_output=True, timeout=3, check=True).stdout


def wait_for(host, label, probe):
    deadline = time.monotonic() + 30
    while time.monotonic() < deadline:
        if host.poll() is not None:
            raise RuntimeError(f"Foafnaut exited while waiting for {label}")
        answer = probe()
        if answer is not None:
            return answer
        time.sleep(0.1)
    raise RuntimeError(f"Timed out waiting for {label}")


def visible_window(host):
    try:
        windows = command("xdotool", "search", "--onlyvisible", "--pid", str(host.pid))
    except subprocess.CalledProcessError:
        return None
    ids = windows.decode().split()
    if len(ids) > 1:
        raise RuntimeError(f"Expected one Foafnaut window, found {ids}")
    return ids[0] if ids else None


def shown_frame(log, url, after):
    for line in reversed(log.read_text(errors="replace").splitlines()):
        try:
            value = json.loads(line)
        except ValueError:
            continue
        if (
            isinstance(value, dict)
            and value.get("type") == "foafnaut-native-frame"
            and value.get("presented") is True
            and value.get("url") == url
            and value["frame"] > after
        ):
            if (value["width"], value["height"]) != (480, 240):
                raise RuntimeError("The fixture expects a 480 × 240 X11 backing surface")
            return value["frame"]
    return None


def pixel_matches(window, point):
    x, y, expected = point
    try:
        pixel = command(
            "import", "-window", window, "-crop", f"1x1+{x}+{y}", "-depth", "8", "rgb:-"
        )
    except subprocess.CalledProcessError:
        return False
    return len(pixel) == 3 and sum((a - b) ** 2 for a, b in zip(pixel, expected)) <= 12


def check(host, log, first_url):
    second_url = urljoin(first_url, "second.html")
    first = wait_for(host, "first HTTPS frame", lambda: shown_frame(log, first_url, 0))
    window = wait_for(host, "Foafnaut window", lambda: visible_window(host))

    def check_pixels(label, targets):
        for point in targets:
            wait_for(host, f"{label} pixel {point}", lambda: pixel_matches(window, point) or None)

    check_pixels("initial stylesheet and image", FIRST)
    command("xdotool", "windowfocus", "--sync", window,
            "mousemove", "--window", window, "35", "12", "click", "1")
    second = wait_for(host, "second HTTPS frame", lambda: shown_frame(log, second_url, first))
    check_pixels("second stylesheet", SECOND)
    command("xdotool", "key", "alt+Left")
    back = wait_for(host, "Back HTTPS frame", lambda: shown_frame(log, first_url, second))
    check_pixels("restored stylesheet and image", FIRST)
    print(f"PASS: native HTTPS stylesheet, image, click and Back at frames {first}, {second}, {back}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", type=Path, help="directory of the unpacked Linux CI bundle")
    parser.add_argument("first_url", help="HTTPS URL of the controlled fixture's index.html")
    args = parser.parse_args()
    if urlsplit(args.first_url).scheme != "https":
        parser.error("the first page must use HTTPS")
    if not os.environ.get("DISPLAY"):
        parser.error("run inside a separate X11 display, for example with xvfb-run -a")
    bundle = args.bundle.resolve()
    with tempfile.TemporaryDirectory(prefix="foafnaut-https-log-") as directory:
        log = Path(directory) / "host.log"
        with log.open("wb") as output, subprocess.Popen(
            [bundle / "foafnaut-native-desktop", bundle / "libweb-render.so", "--window",
             bundle / "libnative-window.so", "--url", args.first_url],
            env={**os.environ, "FOAFNAUT_NATIVE_PERF": "1", "SDL_VIDEODRIVER": "x11"},
            stdout=output, stderr=subprocess.STDOUT,
        ) as host:
            try:
                check(host, log, args.first_url)
            except (RuntimeError, subprocess.SubprocessError) as error:
                parser.exit(1, f"{error}\n{log.read_text(errors='replace')}")
            finally:
                host.terminate()
                try:
                    host.wait(timeout=3)
                except subprocess.TimeoutExpired:
                    host.kill()


if __name__ == "__main__":
    main()
