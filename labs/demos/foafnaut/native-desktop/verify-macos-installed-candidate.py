#!/usr/bin/env python3
"""Check the signed Apple Silicon bundle and run its exact-source Rust probes."""

import argparse
import hashlib
import json
import mmap
import os
from pathlib import Path
import platform
import re
import subprocess
import tempfile


APP = "Foafnaut Native.app"
ENGINE = "libweb-render.dylib"
ARTIFACTS = {
    "foafnaut-native-desktop": f"{APP}/Contents/MacOS/foafnaut-native-desktop",
    ENGINE: f"{APP}/Contents/Frameworks/{ENGINE}",
    "libnative-window.dylib": f"{APP}/Contents/Frameworks/libnative-window.dylib",
}
NEEDED_TESTS = set("""
    native_stream_effects_keep_headers_and_binary_body_separate
    packaged_about_renders_the_same_build_as_the_version_line
    packaged_download_decision_distinguishes_page_attachment_and_error
    packaged_engine_console_draws_diagnostics_and_restores_page
    packaged_engine_dispatches_scriptless_get_forms
    packaged_engine_draws_and_routes_address_chrome
    packaged_engine_drives_a_plain_socket
    packaged_engine_drives_https_and_returns_the_redirect
    packaged_engine_find_wraps_and_reveals_a_match_in_the_frame
    packaged_engine_finishes_a_start_with_an_unavailable_module
    packaged_engine_keeps_css_pixels_at_native_backing_scales
    packaged_engine_keeps_pending_navigation_out_of_history
    packaged_engine_merges_interleaved_cookie_updates_across_tabs
    packaged_engine_opens_selects_and_closes_real_tabs
    packaged_engine_opens_settings_and_reloads_it_from_history
    packaged_engine_page_errors_preserve_render_timers_and_pointer
    packaged_engine_parses_a_binary_transcript
    packaged_engine_persists_trusted_chrome_theme
    packaged_engine_preserves_profile_visits_bookmarks_and_tombstones
    packaged_engine_wheel_moves_the_scene_and_its_hit_regions
    streamed_download_checks_redirect_then_publishes_only_complete_body
""".split())
LIVE_TITLE_TEST = "packaged_engine_reports_live_title_for_its_own_tab"


def run(command, *, env=None, cwd=None):
    result = subprocess.run(command, env=env, cwd=cwd, text=True, capture_output=True, timeout=60)
    if result.returncode:
        raise RuntimeError(f"{Path(command[0]).name} exited {result.returncode}\n"
                           f"{result.stdout}{result.stderr}")
    return result.stdout


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def check_package(bundle, source_sha):
    manifest = bundle / "SHA256SUMS"
    if manifest.is_symlink():
        raise RuntimeError("the checksum manifest must be in the bundle")
    contents = manifest.read_bytes()
    checked = set()
    for line in contents.decode().splitlines():
        row = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        if row is None:
            raise RuntimeError("invalid checksum manifest row")
        sha, name = row.groups()
        file = Path(name)
        if file.is_absolute() or ".." in file.parts or name in checked:
            raise RuntimeError(f"invalid checksum manifest path {name}")
        path = (bundle / file).resolve(strict=True)
        if not path.is_relative_to(bundle) or digest(path) != sha:
            raise RuntimeError(f"checksum or path does not match for {name}")
        checked.add(name)
    for marker in ("engine-source-commit.txt", "host-source-commit.txt"):
        if marker not in checked or (bundle / marker).read_text().strip() != source_sha:
            raise RuntimeError(f"missing or different signed-candidate source marker {marker}")
    launcher = f"{APP}/Contents/MacOS/launch-foafnaut"
    if launcher not in checked or "foafnaut" not in checked:
        raise RuntimeError("the candidate launchers must be checksummed")
    for name, target in ARTIFACTS.items():
        if name not in checked or target not in checked or (bundle / name).resolve() != bundle / target:
            raise RuntimeError(f"{name} does not resolve to its checksummed app file")
        if run(["/usr/bin/lipo", "-archs", bundle / name]).strip() != "arm64":
            raise RuntimeError(f"{name} is not an Apple Silicon build")
    run(["/usr/bin/codesign", "--verify", "--deep", "--strict", bundle / APP])
    return hashlib.sha256(contents).hexdigest(), len(checked)


def require_build_stamp(executable, source_sha):
    # About's host data uses the build-time FOAFNAUT_HOST_COMMIT in both executables.
    with executable.open("rb") as stream, mmap.mmap(stream.fileno(), 0, access=mmap.ACCESS_READ) as data:
        if data.find(source_sha.encode("ascii")) == -1:
            raise RuntimeError(f"{executable.name} lacks the exact compiled host source stamp")


def installed_tests(executable, env, scratch, *, require_live_title=False):
    inventory = run([executable, "--ignored", "--list"], env=env, cwd=scratch)
    names = {}
    for line in inventory.splitlines():
        if line.endswith(": test"):
            name = line.removesuffix(": test")
            suffix = name.rsplit("::", 1)[-1]
            if suffix in names:
                raise RuntimeError(f"ambiguous Rust probe {suffix}")
            names[suffix] = name
    required = NEEDED_TESTS | {LIVE_TITLE_TEST} if require_live_title else NEEDED_TESTS
    missing = required - names.keys()
    if missing:
        raise RuntimeError(f"missing Rust installed probes: {', '.join(sorted(missing))}")
    selected = sorted(names.values())
    output = run([executable, "--ignored", "--exact", "--test-threads=1", *selected],
                 env=env, cwd=scratch)
    print(output, end="")
    if f"{len(selected)} passed; 0 failed; 0 ignored;" not in output:
        raise RuntimeError("the complete installed-engine probe roster did not pass")
    return selected


def verify(bundle, source_sha, executable, *, require_live_title=False):
    before = check_package(bundle, source_sha)
    require_build_stamp(bundle / "foafnaut-native-desktop", source_sha)
    require_build_stamp(executable, source_sha)
    launcher = bundle / APP / "Contents/MacOS/launch-foafnaut"
    library = str((bundle / ENGINE).resolve())
    try:
        with tempfile.TemporaryDirectory(prefix="foafnaut-installed-") as directory:
            scratch = Path(directory)
            for name in ("home", "tmp", "cache", "data", "state", "downloads"):
                (scratch / name).mkdir(mode=0o700)
            env = {
                "PATH": "/usr/bin:/bin", "HOME": str(scratch / "home"),
                "TMPDIR": str(scratch / "tmp"),
                "XDG_DATA_HOME": str(scratch / "data"),
                "XDG_CACHE_HOME": str(scratch / "cache"),
                "FOAFNAUT_STATE_DIR": str(scratch / "state"),
                "FOAFNAUT_DOWNLOADS_DIR": str(scratch / "downloads"),
                "FOAFNAUT_NO_STATE": "1", "FOAFNAUT_AUDIO_SINK": "null",
                "FOAFNAUT_TEST_ENGINE": library, "FOAFNAUT_TEST_STREAM_ENGINE": library,
            }
            version = run([launcher, "--version"], env=env, cwd=scratch).splitlines()
            wrapper = run([bundle / "foafnaut", "--version"], env=env, cwd=scratch).splitlines()
            if (len(version) != 1 or not version[0].startswith("foafnaut ")
                    or f", commit {source_sha}," not in version[0] or wrapper != version):
                raise RuntimeError("the signed launcher and runtime build identities disagree")
            run([bundle / "foafnaut-native-desktop", library, "--check-render-plan"], env=env, cwd=scratch)
            run([bundle / "foafnaut-native-desktop", library, "--check-audio"], env=env, cwd=scratch)
            selected = installed_tests(executable, env, scratch, require_live_title=require_live_title)
    finally:
        if check_package(bundle, source_sha) != before:
            raise RuntimeError("candidate manifest changed during the acceptance run")
    print(json.dumps({
        "sourceCommit": source_sha, "manifestSha256": before[0], "manifestFiles": before[1],
        "version": version[0], "installedProbes": selected,
        "streamingEngine": ENGINE, "headlessRenderPlan": True, "nullAudio": True,
        "requiredLiveTitle": require_live_title,
    }))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", type=Path, help="already unpacked signed Apple Silicon package")
    parser.add_argument("source_sha", help="full core SHA of both candidate source stamps")
    parser.add_argument("test_executable", type=Path, help="Rust test binary compiled from the exact source")
    parser.add_argument("--require-live-title", action="store_true",
                        help="require the live title probe in the installed test roster")
    args = parser.parse_args()
    if platform.system() != "Darwin" or platform.machine() != "arm64":
        parser.error("run with a native Apple Silicon Python")
    if not re.fullmatch(r"[0-9a-f]{40}", args.source_sha):
        parser.error("use the full lowercase core SHA")
    try:
        verify(args.bundle.resolve(strict=True), args.source_sha,
               args.test_executable.resolve(strict=True), require_live_title=args.require_live_title)
    except (OSError, RuntimeError, subprocess.TimeoutExpired, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
