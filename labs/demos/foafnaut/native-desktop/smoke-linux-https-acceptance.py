#!/usr/bin/env python3
"""Assert the stylesheet, image, link and Back in one native X11 session."""

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time
from urllib.parse import urljoin, urlsplit


WIDTH, HEIGHT = 480, 240
LINK_X, LINK_Y = 165, 45
FIRST = ((LINK_X, LINK_Y, (176, 48, 48)), (75, 85, (32, 80, 160)))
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
            if (value["width"], value["height"]) != (WIDTH, HEIGHT):
                raise RuntimeError("The fixture expects a 480 × 240 X11 backing surface")
            return value["frame"]
    return None


def pixels_of(window):
    try:
        data = command("import", "-window", window, "-depth", "8", "rgb:-")
    except subprocess.CalledProcessError:
        return None
    return data if len(data) == WIDTH * HEIGHT * 3 else None


def colour_matches(data, x, y, expected):
    start = (x + y * WIDTH) * 3
    return sum((a - b) ** 2 for a, b in zip(data[start : start + 3], expected)) <= 12


def window_palette(window):
    data = pixels_of(window)
    if data is None:
        return "X11 capture unavailable"
    colours = Counter(data[i:i + 3] for i in range(0, len(data), 3))
    areas = []
    for rgb, count in colours.most_common(6):
        points = [((i // 3) % WIDTH, (i // 3) // WIDTH)
                  for i in range(0, len(data), 3) if data[i:i + 3] == rgb]
        xs, ys = zip(*points)
        areas.append(f"{tuple(rgb)} × {count} at {min(xs)},{min(ys)}–{max(xs)},{max(ys)}")
    return "; ".join(areas)


def first_page_top(window):
    data = pixels_of(window)
    if data is None:
        return None
    # Find the blue image's upper edge. The stylesheet places it after the
    # 60-pixel red link. This also locates the page under optional chrome.
    for top in range(HEIGHT - 120 + 1):
        if (
            colour_matches(data, 100, top + 60, FIRST[1][2])
            and colour_matches(data, 100, top + 59, FIRST[0][2])
            and all(colour_matches(data, x, top + y, rgb) for x, y, rgb in FIRST)
        ):
            return top
    return None


def second_page_matches(window, top):
    data = pixels_of(window)
    return data is not None and all(
        colour_matches(data, x, top + y, rgb) for x, y, rgb in SECOND
    )


def check(host, log, first_url, browser):
    second_url = urljoin(first_url, "second.html")
    first = wait_for(host, "first HTTPS frame", lambda: shown_frame(log, first_url, 0))
    window = wait_for(host, "Foafnaut window", lambda: visible_window(host))
    try:
        top = wait_for(host, "red linked stylesheet and blue image pixels", lambda: first_page_top(window))
    except RuntimeError as error:
        raise RuntimeError(f"{error}\nVisible palette: {window_palette(window)}") from error
    # Lean supplies a link region for the whole styled block, including its empty corner.
    command("xdotool", "windowfocus", "--sync", window,
            "mousemove", "--window", window, str(LINK_X), str(top + LINK_Y), "click", "1")
    second = wait_for(host, "second HTTPS frame", lambda: shown_frame(log, second_url, first))
    wait_for(host, "green second-page stylesheet pixel", lambda: second_page_matches(window, top) or None)
    if browser:
        command("xdotool", "mousemove", "--window", window, "18", "18", "click", "1")
    else:
        command("xdotool", "key", "alt+Left")
    back = wait_for(host, "Back HTTPS frame", lambda: shown_frame(log, first_url, second))
    wait_for(host, "restored red and blue pixels", lambda: first_page_top(window))
    print(f"PASS: native HTTPS stylesheet, image, click and Back at frames {first}, {second}, {back}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", type=Path, help="directory of the unpacked Linux CI bundle")
    parser.add_argument("first_url", help="HTTPS URL of the controlled fixture's index.html")
    parser.add_argument("--browser", action="store_true", help="exercise the window with address chrome")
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
             bundle / "libnative-window.so", "--browser" if args.browser else "--url", args.first_url],
            env={**os.environ, "FOAFNAUT_NATIVE_PERF": "1", "SDL_VIDEODRIVER": "x11"},
            stdout=output, stderr=subprocess.STDOUT,
        ) as host:
            try:
                check(host, log, args.first_url, args.browser)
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
