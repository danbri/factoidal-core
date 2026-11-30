#!/usr/bin/env python3
"""Assert the stylesheet, image, link and Back in one native X11 session."""

import argparse
from collections import Counter
import json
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


def check(host, log, first_url, browser, long_links=False, *, address=False):
    second_url = urljoin(first_url, "second.html")
    first = wait_for(host, "first HTTPS frame", lambda: shown_x11_frame(log, first_url, 0))
    if os.environ.get("FOAFNAUT_NATIVE_BOOTSTRAP_URL") == "1":
        rows = [json.loads(line) for line in log.read_text().splitlines() if line.startswith("{")]
        receipts = [row for row in rows if row.get("type") == "foafnaut-native-bootstrap-frame"]
        normal = [row for row in rows if row.get("type") == "foafnaut-native-frame"]
        if (len(receipts) != 1 or not receipts[0].get("presented") or not normal
                or rows.index(receipts[0]) >= rows.index(normal[0])
                or normal[0]["frame"] != 1 or normal[0]["url"] != first_url):
            raise RuntimeError("Expected one provisional frame before the first real launch receipt")
        print("PASS: provisional presentation preceded the first counted URL frame", flush=True)
    window = wait_for(host, "Foafnaut window", lambda: visible_window(host))
    try:
        top = wait_for(host, "red linked stylesheet and blue image pixels", lambda: first_page_top(window))
    except RuntimeError as error:
        raise RuntimeError(f"{error}\nVisible palette: {window_palette(window)}") from error
    command("xdotool", "windowfocus", "--sync", window)
    if long_links:
        # Click to the right of the 180-pixel link before any navigation can replace the frame.
        command("xdotool", "mousemove", "--window", window, "260", str(top + 30), "click", "1")
        wait_for(host, "the long link page after an empty content click", lambda: first_page_top(window))
    if address:
        command("xdotool", "key", "ctrl+l")
        command("xdotool", "type", "--clearmodifiers", second_url)
        command("xdotool", "key", "Return")
    else:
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
    action = "address entry" if address else "click"
    print(f"PASS: native HTTPS stylesheet, image, {action} and Back at frames {first}, {second}, {back}")
    if long_links:
        print("PASS: the long link page survived a whitespace click, followed Next and returned via Back")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", type=Path, help="directory of the unpacked Linux CI bundle")
    parser.add_argument("first_url", help="HTTPS URL of the controlled fixture's index.html")
    parser.add_argument("--browser", action="store_true", help="exercise the window with address chrome")
    parser.add_argument("--address", action="store_true", help="type the HTTPS destination in native chrome")
    parser.add_argument("--long-links", action="store_true", help="click whitespace before following the visible link")
    args = parser.parse_args()
    if args.address and args.long_links:
        parser.error("--long-links requires following the visible link")
    browser = args.browser or args.address
    if urlsplit(args.first_url).scheme != "https":
        parser.error("the first page must use HTTPS")
    if not os.environ.get("DISPLAY"):
        parser.error("run inside a separate X11 display, for example with xvfb-run -a")
    bundle = args.bundle.resolve()
    with tempfile.TemporaryDirectory(prefix="foafnaut-https-log-") as directory:
        log = Path(directory) / "host.log"
        with log.open("wb") as output, subprocess.Popen(
            [bundle / "foafnaut-native-desktop", bundle / "libweb-render.so", "--window",
             bundle / "libnative-window.so", "--browser" if browser else "--url", args.first_url],
            env={**os.environ, "FOAFNAUT_NATIVE_PERF": "1", "SDL_VIDEODRIVER": "x11",
                 "FOAFNAUT_NO_STATE": "1"},
            stdout=output, stderr=subprocess.STDOUT,
        ) as host:
            try:
                check(host, log, args.first_url, browser, args.long_links, address=args.address)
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
