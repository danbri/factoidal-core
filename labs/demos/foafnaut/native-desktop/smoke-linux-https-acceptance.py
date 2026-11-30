#!/usr/bin/env python3
"""Assert the stylesheet, image, link and Back in one native X11 session."""

import argparse
import json
import time
from collections import Counter
import os
from pathlib import Path
import subprocess
import tempfile
from urllib.parse import urljoin, urlsplit

from https_acceptance import (
    LINK_X, LINK_Y, find_page_top, second_page_matches, shown_frame, wait_for,
)


WIDTH, HEIGHT = 480, 240


def command(*args):
    return subprocess.run(args, capture_output=True, timeout=3, check=True).stdout


def visible_window(host):
    try:
        windows = command("xdotool", "search", "--onlyvisible", "--pid", str(host.pid))
    except subprocess.CalledProcessError:
        return None
    ids = windows.decode().split()
    if len(ids) > 1:
        raise RuntimeError(f"Expected one Foafnaut window, found {ids}")
    return ids[0] if ids else None


def shown_x11_frame(log, url, after):
    frame = shown_frame(log, url, after)
    if frame is None:
        return None
    if (frame["width"], frame["height"]) != (WIDTH, HEIGHT):
        raise RuntimeError("The fixture expects a 480 × 240 X11 backing surface")
    return frame["frame"]


def pixels_of(window, width=WIDTH, height=HEIGHT):
    try:
        data = command("import", "-window", window, "-depth", "8", "rgb:-")
    except subprocess.CalledProcessError:
        return None
    return data if len(data) == width * height * 3 else None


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
    if data is not None:
        return find_page_top(data, WIDTH, HEIGHT, 3)
    return None


def second_page_visible(window, top):
    data = pixels_of(window)
    return data is not None and second_page_matches(data, WIDTH, 3, top)


def check(host, log, first_url, browser, long_links=False):
    second_url = urljoin(first_url, "second.html")
    start_url = "about:blank" if long_links else first_url
    first = wait_for(host, "first HTTPS frame", lambda: shown_x11_frame(log, start_url, 0))
    window = wait_for(host, "Foafnaut window", lambda: visible_window(host))
    if long_links:
        wait_for(host, "visible blank frame", lambda: pixels_of(window))
        print(f"PASS: plain browser launch presented a blank frame {first}", flush=True)
        command("xdotool", "windowfocus", "--sync", window)
        command("xdotool", "key", "--clearmodifiers", "ctrl+l")
        command("xdotool", "type", "--clearmodifiers", "--delay", "10", first_url)
        command("xdotool", "key", "--clearmodifiers", "Return")
        first = wait_for(host, "long page on the visible swapchain",
                         lambda: shown_x11_frame(log, first_url, first))
        print(f"PASS: long page presented after ordinary address navigation at frame {first}", flush=True)
    try:
        top = wait_for(host, "red linked stylesheet and blue image pixels", lambda: first_page_top(window))
    except RuntimeError as error:
        raise RuntimeError(f"{error}\nVisible palette: {window_palette(window)}") from error
    command("xdotool", "windowfocus", "--sync", window)
    if long_links:
        # Click to the right of the 180-pixel link before any navigation can replace the frame.
        command("xdotool", "mousemove", "--window", window, "260", str(top + 30), "click", "1")
        wait_for(host, "the long link page after an empty content click", lambda: first_page_top(window))
    # Lean supplies a link region for the whole styled block, including its empty corner.
    command("xdotool", "mousemove", "--window", window, str(LINK_X), str(top + LINK_Y), "click", "1")
    second = wait_for(host, "second HTTPS frame", lambda: shown_x11_frame(log, second_url, first))
    wait_for(host, "green second-page stylesheet pixel", lambda: second_page_visible(window, top) or None)
    if browser:
        command("xdotool", "mousemove", "--window", window, "18", "18", "click", "1")
    else:
        command("xdotool", "key", "alt+Left")
    back = wait_for(host, "Back HTTPS frame", lambda: shown_x11_frame(log, first_url, second))
    wait_for(host, "restored red and blue pixels", lambda: first_page_top(window))
    print(f"PASS: native HTTPS stylesheet, image, click and Back at frames {first}, {second}, {back}")
    if long_links:
        print("PASS: the long link page survived a whitespace click, followed Next and returned via Back")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", type=Path, help="directory of the unpacked Linux CI bundle")
    parser.add_argument("first_url", help="HTTPS URL of the controlled fixture's index.html")
    parser.add_argument("--browser", action="store_true", help="exercise the window with address chrome")
    parser.add_argument("--long-links", action="store_true", help="click whitespace before following the visible link")
    args = parser.parse_args()
    if urlsplit(args.first_url).scheme != "https":
        parser.error("the first page must use HTTPS")
    if not os.environ.get("DISPLAY"):
        parser.error("run inside a separate X11 display, for example with xvfb-run -a")
    bundle = args.bundle.resolve()
    start_addresses = [] if args.long_links else [args.first_url]
    if args.long_links:
        started = time.monotonic()
        rendered = subprocess.run(
            [bundle / "foafnaut-native-desktop", bundle / "libweb-render.so", "--check-url", args.first_url],
            check=True, capture_output=True, text=True, timeout=30,
        )
        document = json.loads(rendered.stdout)
        if (document["url"] != args.first_url or document["sceneFloats"] <= 0
                or document["stylesheets"] != 1 or document["images"] != 1):
            parser.error("The long fixture did not produce the expected headless scene")
        print(f"PASS: long page headless scene ({document['sceneFloats']} floats) in "
              f"{time.monotonic() - started:.2f}s", flush=True)
    with tempfile.TemporaryDirectory(prefix="foafnaut-https-log-") as directory:
        log = Path(directory) / "host.log"
        with log.open("wb") as output, subprocess.Popen(
            [bundle / "foafnaut-native-desktop", bundle / "libweb-render.so", "--window",
             bundle / "libnative-window.so", "--browser" if args.browser else "--url", *start_addresses],
            env={**os.environ, "FOAFNAUT_NATIVE_PERF": "1", "SDL_VIDEODRIVER": "x11",
                 "FOAFNAUT_NO_STATE": "1"},
            stdout=output, stderr=subprocess.STDOUT,
        ) as host:
            try:
                check(host, log, args.first_url, args.browser, args.long_links)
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
