#!/usr/bin/env python3
"""Assert visible native X11 navigation over the isolated HTTPS fixture."""

import argparse
from collections import Counter
import os
from pathlib import Path
import subprocess
import tempfile
from urllib.parse import urljoin, urlsplit

from https_acceptance import (
    LINK_X, LINK_Y, colour_matches, find_page_top, second_page_matches, shown_frame, wait_for,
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


def pixels_of(window):
    try:
        data = command("import", "-window", window, "-depth", "8", "rgb:-")
    except subprocess.CalledProcessError:
        return None
    return data if len(data) == WIDTH * HEIGHT * 3 else None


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


def first_page(host, log, first_url):
    first = wait_for(host, "first HTTPS frame", lambda: shown_x11_frame(log, first_url, 0))
    window = wait_for(host, "Foafnaut window", lambda: visible_window(host))
    try:
        top = wait_for(host, "red linked stylesheet and blue image pixels", lambda: first_page_top(window))
    except RuntimeError as error:
        raise RuntimeError(f"{error}\nVisible palette: {window_palette(window)}") from error
    return first, window, top


def check(host, log, first_url, browser):
    second_url = urljoin(first_url, "second.html")
    first, window, top = first_page(host, log, first_url)
    # Lean supplies a link region for the whole styled block, including its empty corner.
    command("xdotool", "windowfocus", "--sync", window,
            "mousemove", "--window", window, str(LINK_X), str(top + LINK_Y), "click", "1")
    second = wait_for(host, "second HTTPS frame", lambda: shown_x11_frame(log, second_url, first))
    wait_for(host, "green second-page stylesheet pixel", lambda: second_page_visible(window, top) or None)
    if browser:
        command("xdotool", "mousemove", "--window", window, "18", "18", "click", "1")
    else:
        command("xdotool", "key", "alt+Left")
    back = wait_for(host, "Back HTTPS frame", lambda: shown_x11_frame(log, first_url, second))
    wait_for(host, "restored red and blue pixels", lambda: first_page_top(window))
    print(f"PASS: native HTTPS stylesheet, image, click and Back at frames {first}, {second}, {back}")


def check_cancel_click(host, log, first_url):
    first, window, top = first_page(host, log, first_url)
    allowed_url = urljoin(first_url, "second.html")
    cancelled_url = urljoin(first_url, "second.html?cancelled-click")

    def visible_sample(y, expected):
        data = pixels_of(window)
        return data is not None and colour_matches(data, WIDTH, 3, LINK_X, y, expected)

    def primary_click(y):
        command("xdotool", "windowfocus", "--sync", window,
                "mousemove", "--window", window, str(LINK_X), str(y), "click", "1")

    ordinary_y = top + 120 + LINK_Y
    wait_for(host, "ordinary link's blue pixel",
             lambda: visible_sample(ordinary_y, (53, 93, 145)) or None)
    primary_click(top + LINK_Y)
    acknowledged = wait_for(host, "updated cancellation page frame",
                            lambda: shown_x11_frame(log, first_url, first))
    wait_for(host, "visible click cancellation acknowledgement",
             lambda: visible_sample(top + LINK_Y, (105, 40, 124)) or None)

    primary_click(ordinary_y)
    second = wait_for(host, "ordinary link destination frame",
                      lambda: shown_x11_frame(log, allowed_url, acknowledged))
    wait_for(host, "green destination stylesheet pixel",
             lambda: second_page_visible(window, top) or None)
    command("xdotool", "mousemove", "--window", window, "18", "18", "click", "1")
    back = wait_for(host, "Back after following the ordinary link",
                    lambda: shown_x11_frame(log, first_url, second))
    if shown_x11_frame(log, cancelled_url, first) is not None:
        raise RuntimeError("A frame presented the cancelled link destination")
    print(f"PASS: primary click cancellation, ordinary link and Back at frames "
          f"{first}, {acknowledged}, {second}, {back}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", type=Path, help="directory of the unpacked Linux CI bundle")
    parser.add_argument("first_url", help="HTTPS URL of the controlled fixture page")
    parser.add_argument("--browser", action="store_true", help="exercise the window with address chrome")
    parser.add_argument("--cancel-click", action="store_true", help="exercise primary click cancellation in browser chrome")
    args = parser.parse_args()
    if urlsplit(args.first_url).scheme != "https":
        parser.error("the first page must use HTTPS")
    if not os.environ.get("DISPLAY"):
        parser.error("run inside a separate X11 display, for example with xvfb-run -a")
    bundle = args.bundle.resolve()
    browser = args.browser or args.cancel_click
    with tempfile.TemporaryDirectory(prefix="foafnaut-https-log-") as directory:
        log = Path(directory) / "host.log"
        with log.open("wb") as output, subprocess.Popen(
            [bundle / "foafnaut-native-desktop", bundle / "libweb-render.so", "--window",
             bundle / "libnative-window.so", "--browser" if browser else "--url", args.first_url],
            env={**os.environ, "FOAFNAUT_NATIVE_PERF": "1", "SDL_VIDEODRIVER": "x11"},
            stdout=output, stderr=subprocess.STDOUT,
        ) as host:
            try:
                if args.cancel_click:
                    check_cancel_click(host, log, args.first_url)
                else:
                    check(host, log, args.first_url, browser)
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
