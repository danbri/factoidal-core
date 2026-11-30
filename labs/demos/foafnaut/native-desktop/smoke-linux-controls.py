#!/usr/bin/env python3
"""Replay BubbleWrap controls in the isolated fixture's visible X11 window."""

import argparse
from collections import Counter
from contextlib import contextmanager
import importlib.util
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tempfile
from urllib.parse import urljoin, urlsplit

from https_acceptance import CONTROL_ATTACHMENT, colour_matches, shown_frame, wait_for

# Use the same X11 window lookup and input as the HTTPS navigation replay.
spec = importlib.util.spec_from_file_location(
    "linux_https_probe", Path(__file__).with_name("smoke-linux-https-acceptance.py"))
x11 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(x11)

WIDTH, HEIGHT = 740, 500
CONTENT_TOP = 65
START = (18, 78, 148)
LOWER = (40, 112, 64)
CONSOLE = (20, 33, 61)
SETTINGS_BORDER = (137, 149, 165)
SAVED_LINK = (26, 79, 160)
SAVED_PAGE = (244, 244, 238)
WARN = (211, 158, 0)
ERROR = (198, 40, 40)
INFO = (47, 111, 208)


def key(chord):
    x11.command("xdotool", "key", "--clearmodifiers", chord)


def type_text(text):
    x11.command("xdotool", "type", "--clearmodifiers", "--delay", "12", text)


def navigate(url):
    key("ctrl+l")
    type_text(url)
    key("Return")


def records(log):
    for line in log.read_text(errors="replace").splitlines():
        try:
            entry = json.loads(line)
        except ValueError:
            continue
        if isinstance(entry, dict):
            yield entry


def has_colour(data, colour, minimum=16):
    pixels = data[CONTENT_TOP * WIDTH * 3:]
    target = bytes(colour)
    return sum(pixels[i:i+3] == target for i in range(0, len(pixels), 3)) >= minimum


def current_highlight_pixels(data):
    # The Lean renderer draws orange at 45% opacity over white. The range
    # admits both encoded and linear blending on the software Vulkan surface.
    pixels = data[CONTENT_TOP * WIDTH * 3:]
    return [
        (i % WIDTH, CONTENT_TOP + i // WIDTH)
        for i, (r, g, b) in enumerate(zip(pixels[::3], pixels[1::3], pixels[2::3]))
        if r >= 244 and 180 <= g <= 229 and 150 <= b <= 205 and r - g >= 15 and g - b >= 12
    ]


def has_current_highlight(data):
    return len(current_highlight_pixels(data)) >= 12


def highlight_point(data, text_width):
    pixels = current_highlight_pixels(data)
    if len(pixels) < 12:
        return None
    xs, ys = zip(*pixels)
    if max(xs) - min(xs) < text_width:
        return None
    return (min(xs) + max(xs)) // 2, (min(ys) + max(ys)) // 2


def saved_ink_near(data, point):
    x, y = point
    for row in range(max(CONTENT_TOP, y - 10), min(HEIGHT, y + 11)):
        for col in range(max(0, x - 16), min(WIDTH, x + 17)):
            if colour_matches(data, WIDTH, 3, col, row, SAVED_LINK):
                return col, row
    return None


def start_visible(data):
    return colour_matches(data, WIDTH, 3, 450, CONTENT_TOP + 14, START)


def console_visible(data):
    return colour_matches(data, WIDTH, 3, 450, CONTENT_TOP + 14, CONSOLE)


def profile_has_visit_and_bookmark(profile, url, *, deleted=False):
    try:
        with profile.open() as source:
            snapshot = json.load(source)
    except FileNotFoundError:
        return None
    assert snapshot["format"] == "foafnaut-profile-1", snapshot
    entries = [json.loads(item["body"]) for item in snapshot["resources"]]
    history = [visit for entry in entries for visit in entry.get("foafnaut:visit", [])]
    bookmarks = [entry for entry in entries if entry.get("@type") == "BookmarkAction"]
    def matches(item):
        return (item["object"]["url"] == url
                and item["object"]["name"] == "Native controls fixture")
    if any(map(matches, history)) and any(
        matches(entry) and entry.get("foafnaut:deleted", False) is deleted for entry in bookmarks
    ):
        return True
    return None


@contextmanager
def launch(bundle, url, scratch, phase):
    log = scratch / f"{phase}.log"
    environment = {
        **os.environ,
        "FOAFNAUT_NATIVE_PERF": "1",
        "SDL_VIDEODRIVER": "x11",
        "FOAFNAUT_STATE_DIR": str(scratch / "profile"),
        "FOAFNAUT_DOWNLOADS_DIR": str(scratch / "downloads"),
    }
    environment.pop("FOAFNAUT_NO_STATE", None)
    command = [bundle / "foafnaut-native-desktop", bundle / "libweb-render.so", "--window",
               bundle / "libnative-window.so", "--browser"]
    if url is not None:
        command.append(url)
    with log.open("wb") as output, subprocess.Popen(
        command, env=environment, stdout=output, stderr=subprocess.STDOUT,
    ) as host:
        try:
            yield host, log
        except (AssertionError, RuntimeError, subprocess.SubprocessError) as error:
            raise RuntimeError(f"{phase}: {error}\n{log.read_text(errors='replace')}") from error
        finally:
            if host.poll() is None:
                host.terminate()
                try:
                    host.wait(timeout=3)
                except subprocess.TimeoutExpired:
                    host.kill()
                    host.wait()


def check(host, log, url, scratch):
    initial = wait_for(host, "initial presented fixture", lambda: shown_frame(log, url, 0))
    window = wait_for(host, "one Foafnaut X11 window", lambda: x11.visible_window(host))
    # Keep the resized client wholly inside Xvfb's 800 × 600 screen.
    x11.command("xdotool", "windowmove", window, "0", "0")
    x11.command("xdotool", "windowsize", window, str(WIDTH), str(HEIGHT))
    x11.command("xdotool", "windowfocus", "--sync", window)
    frame = initial["frame"]

    def visible(label, address=url, matches=lambda data: True):
        nonlocal frame
        def probe():
            item = shown_frame(log, address, frame)
            if item is None or (item["width"], item["height"]) != (WIDTH, HEIGHT):
                return None
            data = x11.pixels_of(window, WIDTH, HEIGHT)
            return item["frame"] if data is not None and matches(data) else None
        frame = wait_for(host, label, probe)

    def click(x):
        x11.command("xdotool", "mousemove", "--window", window, str(x), "44", "click", "1")

    visible("wide fixture and its top landmark", matches=start_visible)
    key("ctrl+f")
    type_text("bubblewrapneedle")
    visible("current Find match at the top", matches=lambda data: start_visible(data) and has_current_highlight(data))
    key("Return")
    visible("next Find match scrolled into view",
            matches=lambda data: has_colour(data, LOWER) and has_current_highlight(data) and not start_visible(data))
    key("Escape")
    visible("Escape cleared Find highlight", matches=lambda data: has_colour(data, LOWER) and not has_current_highlight(data))
    print("PASS: Find highlights a match, moves the viewport to the next match and clears the highlight")

    click(WIDTH - 18)
    visible("Settings gear opened a painted Settings page", "foafnaut:settings",
            lambda data: has_colour(data, SETTINGS_BORDER))
    click(108)
    visible("Home returned to the fixture's top landmark", matches=start_visible)
    print("PASS: the Settings gear opened Settings and Home restored the fixture")

    wait_for(host, "structured nonfatal exception", lambda: next(
        (entry for entry in records(log) if entry.get("type") == "foafnaut-native-page-errors"
         and entry.get("url") == url and "controlled page exception" in json.dumps(entry["errors"])), None))
    key("ctrl+alt+j")
    visible("Console header, script warning and error", matches=lambda data:
            console_visible(data) and has_colour(data, WARN) and has_colour(data, ERROR))
    key("ctrl+alt+j")
    visible("closing Console restored the active document", matches=start_visible)
    print("PASS: the Console shortcut shows page warning/error colours and restores the page")

    navigate(":bookmark")
    visible("bookmark command opened the internal page", "foafnaut:bookmarks")
    wait_for(host, "persisted named bookmark and earlier visit", lambda: profile_has_visit_and_bookmark(
        scratch / "profile" / "bubblewrap" / "state.json", url))
    navigate(":history")
    visible("History opened its internal page", "foafnaut:history")
    click(108)
    visible("Home returned from History", matches=start_visible)

    download_url = urljoin(url, "/controls-download")
    target = scratch / "downloads" / "controlled.bin"
    navigate(download_url)
    result = wait_for(host, "download completion", lambda: next(
        (entry for entry in records(log) if entry.get("type") == "foafnaut-native-download"
         and entry.get("url") == download_url), None))
    assert Path(result["path"]) == target and result["bytes"] == len(CONTROL_ATTACHMENT), result
    assert target.read_bytes() == CONTROL_ATTACHMENT, "attachment bytes changed"
    assert stat.S_IMODE(target.stat().st_mode) == 0o600, "attachment is not private"
    visible("download left the page visible", matches=start_visible)
    key("ctrl+alt+j")
    visible("saved attachment shown as Console information",
            matches=lambda data: console_visible(data) and has_colour(data, INFO))
    key("ctrl+alt+j")
    visible("closing download Console restored the page", matches=start_visible)
    assert not any(entry.get("url") == download_url and entry.get("type") == "foafnaut-native-frame"
                   for entry in records(log)), "attachment entered visible navigation"
    print("PASS: binary attachment saved privately and appeared in the Console without navigating")

    target.parent.chmod(0o500)
    try:
        navigate(download_url)
        wait_for(host, "download save failure",
                 lambda: next((line for line in log.read_text(errors="replace").splitlines()
                               if line.startswith("Foafnaut download failed:")), None))
        visible("failed download left the initiating page visible", matches=start_visible)
        assert list(target.parent.iterdir()) == [target], "failed save created a new attachment"
        assert target.read_bytes() == CONTROL_ATTACHMENT, "failed save changed the existing attachment"
    finally:
        target.parent.chmod(0o700)
    print("PASS: unwritable download directory left the existing file and page intact")


def check_saved_lists(host, log, url, profile):
    window = wait_for(host, "restarted browser window", lambda: x11.visible_window(host))
    x11.command("xdotool", "windowmove", window, "0", "0")
    x11.command("xdotool", "windowsize", window, str(WIDTH), str(HEIGHT))
    x11.command("xdotool", "windowfocus", "--sync", window)
    frame = 0

    def visible(label, address, inspect):
        nonlocal frame

        def probe():
            shown = shown_frame(log, address, frame)
            if shown is None or (shown["width"], shown["height"]) != (WIDTH, HEIGHT):
                return None
            data = x11.pixels_of(window, WIDTH, HEIGHT)
            if data is None or (result := inspect(data)) is None:
                return None
            return shown["frame"], result

        frame, result = wait_for(host, label, probe)
        return result

    def click(point):
        x, y = point
        x11.command("xdotool", "mousemove", "--window", window, str(x), str(y), "click", "1")

    def fixture_visible(label):
        visible(label, url, lambda data: True if start_visible(data) else None)

    query = ""

    def locate_link(address, text, text_width):
        nonlocal query
        # Find reveals the text in whatever portion of the page contains it.
        # Closing Find leaves the page at that position and makes it clickable.
        key("ctrl+f")
        if query:
            x11.command("xdotool", "key", "--clearmodifiers", "--repeat", str(len(query)),
                        "--delay", "14", "BackSpace")
            # A retained query can match the new page before its queued edits
            # are drawn. Wait for the cleared field before entering another.
            visible(f"previous Find match cleared on {address}", address,
                    lambda data: True if not has_current_highlight(data) else None)
        type_text(text)
        query = text
        point = visible(f"Find revealed {text} on {address}", address,
                        lambda data: highlight_point(data, text_width))
        def find_closed(data):
            if has_current_highlight(data):
                return None
            if address == "foafnaut:settings":
                return point
            return saved_ink_near(data, point)

        key("Escape")
        return visible(f"Find closed over clickable link ink on {address}", address, find_closed)

    visible("restarted blank browser", "about:blank", lambda _: True)
    assert profile_has_visit_and_bookmark(profile, url), "restart lost the named visit or bookmark"
    # Open history before revisiting the HTTPS fixture so its row has to come
    # from the previous browser process.
    for name, text_width, destination in (
        ("Saved history", 72, "foafnaut:history"), ("Bookmarks", 56, "foafnaut:bookmarks")
    ):
        click((WIDTH - 18, 44))
        visible("Settings after restart", "foafnaut:settings",
                lambda data: True if has_colour(data, SETTINGS_BORDER) else None)
        click(locate_link("foafnaut:settings", name, text_width))
        visible(f"opened {destination} from Settings", destination,
                lambda data: True if has_colour(data, SAVED_LINK) else None)
        click(locate_link(destination, "Native controls", 80))
        fixture_visible(f"revisited the fixture from {destination}")
    print("PASS: Settings links opened both saved lists and each saved row revisited the fixture after restart")

    navigate(":unbookmark")

    def removed(data):
        if (colour_matches(data, WIDTH, 3, WIDTH - 30, CONTENT_TOP + 20, SAVED_PAGE)
                and not has_colour(data, SAVED_LINK)
                and profile_has_visit_and_bookmark(profile, url, deleted=True)):
            return True
        return None

    visible("bookmark removed and named visit retained", "foafnaut:bookmarks", removed)
    print("PASS: :unbookmark removed the visible row, persisted its tombstone and kept the saved visit")



def check_tabs(host, log, first_url):
    second_url = urljoin(first_url, "second.html")
    initial = wait_for(host, "initial presented fixture", lambda: shown_frame(log, first_url, 0))
    window = wait_for(host, "one Foafnaut X11 window", lambda: x11.visible_window(host))
    # Keep the resized client wholly inside Xvfb's 800 × 600 screen.
    x11.command("xdotool", "windowmove", window, "0", "0")
    x11.command("xdotool", "windowsize", window, str(WIDTH), str(HEIGHT))
    x11.command("xdotool", "windowfocus", "--sync", window)
    last = initial["frame"]

    def visible(label, address, content):
        nonlocal last
        def probe():
            frame = shown_frame(log, address, last)
            if frame is None or (frame["width"], frame["height"]) != (WIDTH, HEIGHT):
                return None
            pixels = x11.pixels_of(window, WIDTH, HEIGHT)
            return (frame["frame"], pixels) if pixels is not None and content(pixels) else None
        try:
            last, pixels = wait_for(host, label, probe)
        except RuntimeError as error:
            size = x11.command("xdotool", "getwindowgeometry", window).decode().strip()
            try:
                data = x11.command("import", "-window", window, "-depth", "8", "rgb:-")
            except subprocess.CalledProcessError as capture:
                detail = capture.stderr.decode(errors="replace").strip()
            else:
                start = WIDTH * CONTENT_TOP * 3
                palette = Counter(data[i:i + 3].hex() for i in range(start, len(data), 3))
                detail = f"{len(data)} captured bytes, content colours {palette.most_common(8)}"
            raise RuntimeError(f"{error}; {detail}\n{size}") from error
        return pixels

    def first_visible(data):
        return has_colour(data, (176, 48, 48))

    def second_visible(data):
        return has_colour(data, LOWER)

    def second_tab_label(data):
        return b"".join(data[(row * WIDTH + 198) * 3:(row * WIDTH + 348) * 3]
                        for row in range(6, 24))

    visible("first native tab with the fixture landmark", first_url, first_visible)
    key("ctrl+t")
    blank = visible("new tab displayed about:blank", "about:blank", lambda data: not first_visible(data))
    navigate(second_url)
    titled = visible("second tab rendered its green HTTPS landmark", second_url, second_visible)
    assert second_tab_label(titled) != second_tab_label(blank), "the second tab label did not change"
    key("ctrl+Tab")
    visible("Control-Tab returned to the first document", first_url, first_visible)
    x11.command("xdotool", "mousemove", "--window", window, "240", "16", "click", "1")
    visible("a click selected the second document", second_url, second_visible)
    key("ctrl+w")
    visible("closing the active tab restored the first page", first_url, first_visible)
    print("PASS: new tab, updated label pixels, Control-Tab, tab click and active-tab close")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", type=Path)
    parser.add_argument("url")
    parser.add_argument("--tabs", action="store_true", help="replay only tab controls")
    args = parser.parse_args()
    if sys.platform != "linux" or not os.environ.get("DISPLAY") or urlsplit(args.url).scheme != "https":
        parser.error("run in the isolated Xvfb display with the HTTPS fixture URL")
    if shutil.which("deno"):
        parser.error("Deno must be absent from PATH")
    if os.geteuid() == 0:
        parser.error("run as the unprivileged fixture user")
    with tempfile.TemporaryDirectory(prefix="foafnaut-controls-") as work:
        scratch = Path(work)
        bundle = args.bundle.resolve()
        with launch(bundle, args.url, scratch, "controls") as (host, log):
            if args.tabs:
                check_tabs(host, log, args.url)
                return
            check(host, log, args.url, scratch)
        with launch(bundle, None, scratch, "restart") as (host, log):
            check_saved_lists(host, log, args.url, scratch / "profile" / "bubblewrap" / "state.json")


if __name__ == "__main__":
    main()
