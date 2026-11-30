#!/usr/bin/env python3
"""Verify and replay an Apple Silicon Foafnaut archive against the HTTPS fixture."""

import argparse
from ctypes import CDLL, POINTER, c_double, c_int, c_size_t, c_ubyte
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
from urllib.parse import urljoin, urlsplit

from https_acceptance import LINK_X, LINK_Y, find_page_top, second_page_matches, shown_frame, wait_for


RELEASE_SET = "foafnaut-native-darwin-arm64"
NATIVE_PATH = "/usr/bin:/bin"
MAX_FRAME_PIXELS = 16 * 1024 * 1024


def backing_scale(backing_width, point_width):
    scale = round(backing_width / point_width) if point_width > 0 else 0
    if scale < 1 or abs(backing_width - point_width * scale) > 1:
        raise RuntimeError("Quartz window width does not match the native backing scale")
    return scale


def sha256(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def verify_archive(archive, directory, digest, core_sha):
    if sha256(archive) != digest:
        raise RuntimeError("archive SHA-256 does not match the supplied digest")
    with tarfile.open(archive, "r:gz") as bundle:
        bundle.extractall(directory, filter="data")
    package = directory / RELEASE_SET
    if set(directory.iterdir()) != {package} or package.is_symlink() or not package.is_dir():
        raise RuntimeError(f"archive must contain just the {RELEASE_SET} directory")

    subprocess.run(["/usr/bin/shasum", "-a", "256", "-c", "SHA256SUMS"], cwd=package, check=True)
    for name in ("host-source-commit.txt", "engine-source-commit.txt"):
        if (package / name).read_text().strip() != core_sha:
            raise RuntimeError(f"{name} differs from the supplied core commit")
    subprocess.run(
        ["/usr/bin/codesign", "--verify", "--strict", package / "Foafnaut Native.app"], check=True,
    )
    return package


class Quartz:
    def __init__(self, path):
        self.library = CDLL(str(path))
        self.library.probe_permissions.argtypes = ()
        self.library.probe_permissions.restype = c_int
        if not self.library.probe_permissions():
            raise RuntimeError("the desktop terminal needs Screen Recording and Accessibility access")
        self.library.probe_window_width_points.argtypes = (c_int,)
        self.library.probe_window_width_points.restype = c_double
        self.library.probe_frame.argtypes = (
            c_int, POINTER(c_ubyte), c_size_t, POINTER(c_size_t), POINTER(c_size_t),
        )
        self.library.probe_frame.restype = c_int
        self.library.probe_click_pixel.argtypes = (c_int, c_size_t, c_size_t, c_size_t, c_size_t)
        self.library.probe_click_pixel.restype = c_int
        self.rgba = (c_ubyte * 0)()

    def scale(self, pid, frame):
        points = self.library.probe_window_width_points(pid)
        return backing_scale(frame["width"], points) if points else None

    def reserve_pixels(self, pixels):
        if pixels > MAX_FRAME_PIXELS:
            raise RuntimeError("Quartz window exceeds the replay's capture limit")
        if pixels * 4 > len(self.rgba):
            self.rgba = (c_ubyte * (pixels * 4))()

    def capture(self, pid, frame):
        # Leave room above the engine's viewport for the native title bar.
        self.reserve_pixels(frame["width"] * (frame["height"] + 64))
        width, height = c_size_t(), c_size_t()
        if not self.library.probe_frame(pid, self.rgba, len(self.rgba), width, height):
            if width.value == frame["width"]:
                self.reserve_pixels(width.value * height.value)
            return None
        width, height = width.value, height.value
        if width != frame["width"] or height < frame["height"]:
            raise RuntimeError("Quartz capture dimensions do not match the presented window")
        return width, height

    def click(self, pid, shot, x, y):
        if not self.library.probe_click_pixel(pid, *shot, x, y):
            raise RuntimeError("cannot click the Foafnaut window; keep it visible and in front")


def check(host, log, fixture, quartz):
    first_url = fixture
    second_url = urljoin(first_url, "second.html")

    def frame(label, url, after):
        record = wait_for(host, label, lambda: shown_frame(log, url, after))
        scale = wait_for(host, f"{label} backing scale", lambda: quartz.scale(host.pid, record))
        return record, scale

    def first_page(record, scale):
        shot = quartz.capture(host.pid, record)
        if shot:
            page_top = find_page_top(quartz.rgba, *shot, 4, scale)
            if page_top is not None:
                return shot, page_top
        return None

    first, scale = frame("first HTTPS frame", first_url, 0)
    first_shot, top = wait_for(host, "red link and blue image pixels", lambda: first_page(first, scale))
    quartz.click(host.pid, first_shot, LINK_X * scale, top + LINK_Y * scale)

    second, second_scale = frame("second HTTPS frame", second_url, first["frame"])
    if second_scale != scale:
        raise RuntimeError("window scale changed during the test")

    def green_page():
        shot = quartz.capture(host.pid, second)
        if shot == first_shot and second_page_matches(quartz.rgba, shot[0], 4, top, scale):
            return shot
        return None

    second_shot = wait_for(host, "green second-page stylesheet pixel", green_page)
    # The Back control is at (18, 18) in chrome points. Quartz also includes
    # the native title bar, which is above the engine's backing surface.
    title_bar = second_shot[1] - second["height"]
    quartz.click(host.pid, second_shot, 18 * scale, title_bar + 18 * scale)
    back, back_scale = frame("Back HTTPS frame", first_url, second["frame"])
    if back_scale != scale:
        raise RuntimeError("window scale changed during the test")
    wait_for(host, "restored red and blue pixels", lambda: first_page(back, back_scale))

    return [first["frame"], second["frame"], back["frame"]]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("first_url", help="HTTPS URL of the controlled fixture's index.html")
    parser.add_argument("--archive-sha256", required=True, help="digest from verified build-info.json")
    parser.add_argument("--core-sha", required=True, help="40-hex source SHA for both host and engine")
    args = parser.parse_args()
    if platform.system() != "Darwin" or platform.machine() != "arm64":
        parser.error("run in an Apple Silicon desktop session")
    if (
        not re.fullmatch(r"[0-9a-f]{64}", args.archive_sha256)
        or not re.fullmatch(r"[0-9a-f]{40}", args.core_sha)
    ):
        parser.error("use the full lowercase archive digest and core SHA")
    url = urlsplit(args.first_url)
    if url.scheme != "https" or not url.hostname or url.path.rsplit("/", 1)[-1] != "index.html":
        parser.error("the endpoint must serve the fixture's index.html over HTTPS")
    if shutil.which("deno", path=NATIVE_PATH):
        parser.error("the system executable path must be free of Deno")

    lab = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory(prefix="foafnaut-macos-https-") as scratch:
        root = Path(scratch)
        archive = args.archive.resolve(strict=True)
        package = verify_archive(archive, root, args.archive_sha256, args.core_sha)
        probe = root / "quartz-probe.dylib"
        subprocess.run(
            ["/usr/bin/cc", "-std=c11", "-Wall", "-Wextra", "-Werror", "-dynamiclib",
             "-framework", "CoreGraphics", "-framework", "CoreFoundation",
             lab / "bench-macos-probe.c", "-o", probe],
            check=True,
        )
        quartz = Quartz(probe)
        log = root / "host.log"
        home = root / "home"
        home.mkdir()
        env = {
            key: value for key, value in os.environ.items()
            if not key.startswith(("FOAFNAUT_", "DENO_", "DYLD_"))
        }
        env.update(PATH=NATIVE_PATH, HOME=str(home), FOAFNAUT_NATIVE_PERF="1")
        with log.open("wb") as output, subprocess.Popen(
            [package / "foafnaut", "--browser", args.first_url],
            cwd=package, env=env, stdout=output, stderr=subprocess.STDOUT,
        ) as host:
            try:
                frames = check(host, log, args.first_url, quartz)
            except (RuntimeError, subprocess.SubprocessError) as error:
                parser.exit(1, f"{error}\n{log.read_text(errors='replace')}")
            finally:
                if host.poll() is None:
                    host.terminate()
                try:
                    host.wait(timeout=3)
                except subprocess.TimeoutExpired:
                    host.kill()
                    host.wait()
        if sha256(archive) != args.archive_sha256:
            raise RuntimeError("archive SHA-256 changed during the replay")

    print(json.dumps({
        "check": "macOS HTTPS stylesheet, image, link and toolbar Back",
        "sourceCommit": args.core_sha,
        "archiveSha256": args.archive_sha256,
        "frames": frames,
    }))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError, tarfile.TarError) as error:
        sys.exit(f"Foafnaut macOS acceptance failed: {error}")
