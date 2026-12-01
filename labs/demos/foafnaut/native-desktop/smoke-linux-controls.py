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

from https_acceptance import (
    CONTROL_ATTACHMENT, HISTORY_INITIAL, HISTORY_REFRESHED, colour_matches, shown_frame, wait_for,
)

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
WARN = (211, 158, 0)
ERROR = (198, 40, 40)
INFO = (47, 111, 208)
TAB_TOP = (96, 75, 169)
TAB_LINK = (36, 118, 90)
TAB_LINK_X = 135
TAB_LINK_PAGE_TOP = 540
TAB_LINK_INSET = 12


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


def has_current_highlight(data):
    # The Lean renderer draws orange at 45% opacity over white. The range
    # admits both encoded and linear blending on the software Vulkan surface.
    pixels = data[CONTENT_TOP * WIDTH * 3:]
    return sum(
        r >= 244 and 180 <= g <= 229 and 150 <= b <= 205 and r - g >= 15 and g - b >= 12
        for r, g, b in zip(pixels[::3], pixels[1::3], pixels[2::3])
    ) >= 12


def start_visible(data):
    return colour_matches(data, WIDTH, 3, 450, CONTENT_TOP + 14, START)


def console_visible(data):
    return colour_matches(data, WIDTH, 3, 450, CONTENT_TOP + 14, CONSOLE)


def tab_scroll_top(data):
    return colour_matches(data, WIDTH, 3, TAB_LINK_X, CONTENT_TOP + 20, TAB_TOP)


def tab_page_top_y(data):
    return next((y for y in range(CONTENT_TOP - 8, CONTENT_TOP + 20)
                 if colour_matches(data, WIDTH, 3, TAB_LINK_X, y, TAB_TOP)), None)


def tab_scroll_link_y(data):
    for y in range(CONTENT_TOP, HEIGHT - 24):
        if (colour_matches(data, WIDTH, 3, TAB_LINK_X, y, TAB_LINK)
                and colour_matches(data, WIDTH, 3, TAB_LINK_X, y + 24, TAB_LINK)):
            return y + TAB_LINK_INSET
    return None


def profile_has_visit_and_bookmark(profile, url):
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
    if any(map(matches, history)) and any(map(matches, bookmarks)):
        return True
    return None


@contextmanager
def launch(bundle, url, scratch, phase, *, profile=True):
    log = scratch / f"{phase}.log"
    environment = {
        **os.environ,
        "FOAFNAUT_NATIVE_PERF": "1",
        "SDL_VIDEODRIVER": "x11",
        "FOAFNAUT_STATE_DIR": str(scratch / "profile"),
        "FOAFNAUT_DOWNLOADS_DIR": str(scratch / "downloads"),
    }
    if profile:
        environment.pop("FOAFNAUT_NO_STATE", None)
    else:
        environment["FOAFNAUT_NO_STATE"] = "1"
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



def check_tabs(host, log, first_url):
    second_url = urljoin(first_url, "live-title.html")
    initial = wait_for(host, "initial presented HTTPS fixture",
                       lambda: shown_frame(log, first_url, 0))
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

    def window_title():
        return x11.command("xdotool", "getwindowname", window).decode().strip()

    def click_page():
        x11.command("xdotool", "mousemove", "--window", window, "70", str(CONTENT_TOP + 30),
                    "click", "1")

    # This same process and Vulkan surface already presented the accepted HTTPS
    # fixture. Require a second presentation and its actual X11 pixels at the
    # replay size before sending input to the warmed window.
    visible("warm first tab at the replay size", first_url, first_visible)
    warm = next(row for row in records(log)
                if row.get("type") == "foafnaut-native-frame" and row.get("frame") == last)
    print(f"PASS: HTTPS launch first frame {initial['frame']} ({initial['totalMs']:.1f} ms); "
          f"same-window warm resized frame {last} ({warm['totalMs']:.1f} ms)", flush=True)
    key("ctrl+t")
    blank = visible("new tab displayed about:blank", "about:blank", lambda data: not first_visible(data))
    navigate(second_url)
    titled = visible("second tab rendered its green HTTPS landmark and initial native title",
                     second_url, lambda data: second_visible(data) and window_title() == "Second HTTPS page")
    assert second_tab_label(titled) != second_tab_label(blank), "the second tab label did not change"
    click_page()
    renamed = visible("the script updated the visible tab label and native window title",
                      second_url, lambda data: second_visible(data)
                      and window_title() == "Updated native title"
                      and second_tab_label(data) != second_tab_label(titled))
    key("ctrl+Tab")
    visible("Control-Tab restored the first document and its own native title",
            first_url, lambda data: first_visible(data) and window_title() == "Foafnaut HTTPS acceptance")
    x11.command("xdotool", "mousemove", "--window", window, "240", "16", "click", "1")
    visible("a click restored the second document and its updated native title",
            second_url, lambda data: second_visible(data) and window_title() == "Updated native title")
    click_page()
    visible("an empty document title cleared the native title and changed the tab label",
            second_url, lambda data: second_visible(data) and window_title() == "Foafnaut"
            and second_tab_label(data) != second_tab_label(renamed))
    key("ctrl+w")
    visible("closing the active tab restored the first page and title",
            first_url, lambda data: first_visible(data) and window_title() == "Foafnaut HTTPS acceptance")
    print("PASS: new tab, live title and label updates, Control-Tab, tab click and active-tab close")

    def click(x, y):
        x11.command("xdotool", "mousemove", "--window", window, str(x), str(y), "click", "1")

    def scroll_to_link(address, steps, unscrolled):
        top = tab_page_top_y(unscrolled)
        assert top is not None, "the unscrolled tab marker is outside the expected viewport"
        offset = steps * 16
        expected_y = top + TAB_LINK_PAGE_TOP - offset + TAB_LINK_INSET
        before = last
        x11.command("xdotool", "mousemove", "--window", window, "640", "400",
                    "click", "--repeat", str(steps), "--delay", "20", "5")

        def target_scroll(data):
            # A host present receipt can arrive before X11 capture sees it.
            # Require the link ink at the corresponding translated position.
            return (
                not tab_scroll_top(data) and tab_scroll_link_y(data) == expected_y
                and any(entry.get("type") == "foafnaut-native-input-latency"
                        and entry.get("kind") == "wheel" and entry.get("frame", 0) > before
                        and entry.get("scrollPosition") == offset for entry in records(log))
            )

        pixels = visible(f"{address} showed the link at y={expected_y} after scrolling {offset} pixels",
                         address, target_scroll)
        return tab_scroll_link_y(pixels)

    first_scroll = urljoin(first_url, "tab-scroll.html?tab=first")
    second_scroll = urljoin(first_url, "tab-scroll.html?tab=second")
    first_child = urljoin(first_url, "second.html")

    def at_top(data):
        return tab_scroll_top(data) and tab_scroll_link_y(data) is None

    navigate(first_scroll)
    first_top = visible("first tab at the top with the link off screen", first_scroll, at_top)
    first_y = scroll_to_link(first_scroll, 24, first_top)

    key("ctrl+t")
    visible("new tab starts without the first tab's document", "about:blank", lambda _: True)
    navigate(second_scroll)
    second_top = visible("second tab at its own top with the link off screen", second_scroll, at_top)
    second_y = scroll_to_link(second_scroll, 16, second_top)
    assert second_y - first_y == 128, (first_y, second_y)

    key("ctrl+Tab")
    visible("first tab restored its scrolled link", first_scroll,
            lambda data: tab_scroll_link_y(data) == first_y)
    first_restored = last
    click(TAB_LINK_X, first_y)
    visible("scrolled link followed the first tab's visible hit region", first_child, second_visible)
    shifted_hit = last
    click(240, 16)
    visible("second tab restored its different scroll position", second_scroll,
            lambda data: tab_scroll_link_y(data) == second_y)
    print(f"PASS: independent tab scroll positions and shifted link hit at frames "
          f"{first_restored}, {shifted_hit}, {last}")

    navigate(second_url)
    visible("second tab committed a different child URL", second_url, second_visible)
    key("ctrl+Tab")
    visible("first tab kept its own child URL", first_child, second_visible)
    click(18, 44)
    visible("first tab's Back returned to its own document", first_scroll,
            lambda data: tab_scroll_top(data) or tab_scroll_link_y(data) is not None)
    click(48, 44)
    visible("first tab's Forward restored its own child", first_child, second_visible)
    first_forward = last
    click(240, 16)
    visible("second tab kept its child while first tab used history", second_url, second_visible)
    click(18, 44)
    visible("second tab's Back returned to its own document", second_scroll,
            lambda data: tab_scroll_top(data) or tab_scroll_link_y(data) is not None)
    click(48, 44)
    visible("second tab's Forward restored its own child", second_url, second_visible)
    print(f"PASS: independent tab Back and Forward at frames {first_forward} and {last}")

    key("ctrl+w")
    visible("closing the second tab left its neighbour open", first_child, second_visible)
    key("ctrl+w")
    try:
        assert host.wait(timeout=15) == 0, "last-tab close did not exit successfully"
    except subprocess.TimeoutExpired as error:
        raise RuntimeError("last-tab close left the browser process running") from error
    assert x11.visible_window(host) is None, "last-tab close left an X11 window"
    print("PASS: closing the last tab closed the native window and exited successfully")

def check_history(host, log, first_url, marker):
    second_url = urljoin(first_url, "history-second.html")
    initial = wait_for(host, "initial HTTPS page", lambda: shown_frame(log, first_url, 0))
    window = wait_for(host, "one Foafnaut X11 window", lambda: x11.visible_window(host))
    # Forward is visible when the toolbar is at least 560 logical pixels wide.
    x11.command("xdotool", "windowmove", window, "0", "0")
    x11.command("xdotool", "windowsize", window, str(WIDTH), str(HEIGHT))
    x11.command("xdotool", "windowfocus", "--sync", window)
    frame = initial["frame"]

    def visible(label, url, x, rgb):
        nonlocal frame

        def probe():
            item = shown_frame(log, url, frame)
            if item is None or (item["width"], item["height"]) != (WIDTH, HEIGHT):
                return None
            pixels = x11.pixels_of(window, WIDTH, HEIGHT)
            if pixels is not None and colour_matches(pixels, WIDTH, 3, x, CONTENT_TOP + 30, rgb):
                return item["frame"]
            return None

        frame = wait_for(host, label, probe)
        print(f"PASS: {label} at frame {frame}")

    def click(x):
        x11.command("xdotool", "mousemove", "--window", window, str(x), "44", "click", "1")

    original = (176, 48, 48)
    visible("initial HTTPS page at wide toolbar size", first_url, 140, original)
    key("ctrl+l")
    key("ctrl+c")
    rail_y = CONTENT_TOP - 2
    rail_pairs = [(x, x + 12) for x in range(4, WIDTH - 12, 24)]

    def rail_is_dashed(pixels):
        def ink(x):
            start = (rail_y * WIDTH + x) * 3
            return pixels[start:start + 3]
        return sum(ink(a) != ink(b) for a, b in rail_pairs) >= len(rail_pairs) - 2

    def old_page_with_rail(dashed):
        item = shown_frame(log, first_url, frame)
        pixels = x11.pixels_of(window, WIDTH, HEIGHT)
        if (item is not None and pixels is not None
                and colour_matches(pixels, WIDTH, 3, 140, CONTENT_TOP + 30, original)
                and rail_is_dashed(pixels) == dashed):
            return item["frame"]
        return None

    navigate(second_url + "?hold")
    frame = wait_for(host, "old page and dashed rail during the held load",
                     lambda: old_page_with_rail(True))
    click(78)
    frame = wait_for(host, "old page with the loading rail cleared by Stop",
                     lambda: old_page_with_rail(False))
    marker.with_name("history-response-release").touch(exist_ok=False)
    print("PASS: loading kept the old page visible and Stop cleared the rail")

    navigate(second_url)
    visible("typed address displayed the original green response", second_url, 450, HISTORY_INITIAL)
    click(18)
    visible("toolbar Back restored the red first page", first_url, 140, original)
    click(48)
    visible("toolbar Forward restored the green second page", second_url, 450, HISTORY_INITIAL)
    # Only an HTTPS response after this point can contain the purple marker.
    marker.touch(exist_ok=False)
    click(78)
    visible("toolbar Reload displayed the fresh purple response", second_url, 450, HISTORY_REFRESHED)
    key("ctrl+l")
    key("ctrl+v")
    key("Return")
    visible("the native clipboard restored the copied first address", first_url, 140, original)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", type=Path)
    parser.add_argument("url")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--tabs", action="store_true", help="replay only tab controls")
    mode.add_argument("--history-marker", type=Path, help="replay address entry and native history controls")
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
        with launch(bundle, args.url, scratch, "controls", profile=not args.tabs) as (host, log):
            if args.tabs:
                check_tabs(host, log, args.url)
                return
            if args.history_marker:
                check_history(host, log, args.url, args.history_marker)
                return
            check(host, log, args.url, scratch)
        with launch(bundle, args.url, scratch, "restart") as (host, log):
            wait_for(host, "restarted native page", lambda: shown_frame(log, args.url, 0))
            window = wait_for(host, "restarted browser window", lambda: x11.visible_window(host))
            x11.command("xdotool", "windowfocus", "--sync", window)
            navigate(":bookmarks")
            wait_for(host, "Bookmarks after restart", lambda: shown_frame(log, "foafnaut:bookmarks", 0))
            assert profile_has_visit_and_bookmark(
                scratch / "profile" / "bubblewrap" / "state.json", args.url
            ), "the restarted browser lost persisted history or bookmark data"
        print("PASS: named visit and bookmark persisted across a browser restart")


if __name__ == "__main__":
    main()
