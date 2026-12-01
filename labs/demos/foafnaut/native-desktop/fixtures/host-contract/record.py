#!/usr/bin/env python3
"""Record a bounded local --check-file run of the signed Mac host."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import platform
import struct
import subprocess
import tarfile

HERE = Path(__file__).resolve().parent
PACKAGE = "foafnaut-native-darwin-arm64"
HEADER = struct.Struct("=9I")
MAX_TRACE = 16 * 1024 * 1024
RELAX_FIELDS = ("hostCors", "address", "network", "navigations", "liberal",
                "scripting", "dangerouslyPermitAudio")
MEASURE_FIELDS = ("ns",)


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def run(args, **options):
    return subprocess.run(args, check=True, capture_output=True, timeout=30, **options).stdout


def verify_package(package, archive, expected_hash, commit):
    require(sha(archive) == expected_hash, "unexpected release archive SHA-256")
    with tarfile.open(archive, "r:gz") as bundle:
        with bundle.extractfile(f"{PACKAGE}/SHA256SUMS") as manifest:
            require(manifest.read() == (package / "SHA256SUMS").read_bytes(),
                    "extracted manifest differs from the sealed archive")
    run(["/usr/bin/shasum", "--quiet", "-a", "256", "-c", "SHA256SUMS"], cwd=package)
    for marker in ("host-source-commit.txt", "engine-source-commit.txt"):
        require((package / marker).read_text().strip() == commit, f"unexpected {marker}")
    for path in ("Foafnaut Native.app", "foafnaut-native-desktop", "libweb-render.dylib"):
        run(["/usr/bin/codesign", "--verify", "--strict", package / path])


def answer_hash(payload):
    if payload.startswith(b"{"):
        obj = json.loads(payload)
        for key in MEASURE_FIELDS:
            obj.pop(key, None)
        payload = json.dumps(obj, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode()
    return hashlib.sha256(payload).hexdigest()


def byte_request_hash(mode, fields):
    value = hashlib.sha256(struct.pack("=I", mode))
    for field in fields:
        value.update(struct.pack("=I", len(field)))
        value.update(field)
    return value.hexdigest()


def calls_from_pipe(raw):
    calls = []
    lifetime = []
    offset = 0
    while offset < len(raw):
        require(len(raw) - offset >= HEADER.size, "truncated fixture header")
        kind, width, height, mode, *sizes = HEADER.unpack_from(raw, offset)
        offset += HEADER.size
        parts = []
        for size in sizes:
            require(offset + size <= len(raw), "truncated fixture record")
            parts.append(raw[offset:offset + size])
            offset += size
        data, first, second, third, answer = parts
        if kind in (0, 4):
            require(not any(sizes), "unexpected session lifetime payload")
            lifetime.append((kind, len(calls)))
            continue

        expected_lifetime = [] if kind == 3 else [(0, 1)]
        require(lifetime == expected_lifetime, "unexpected fixture session order")
        if kind == 1:
            request = json.loads(first)
            symbol = "web_session_call"
            op = request.get("op", "render")
            fields = [key for key in RELAX_FIELDS
                      if key in request and (request[key] is False if key == "scripting"
                                             else request[key] is not False and request[key] is not None)]
            html_hash = hashlib.sha256(data).hexdigest()
            request_hash = hashlib.sha256(first).hexdigest()
        else:
            require(kind in (2, 3), "unexpected fixture ABI event")
            symbol, op = (("web_session_font_call_bin", "fontBytes") if kind == 2
                          else ("web_document_decode2_call_bin", "decode"))
            fields = []
            html_hash = ""
            request_hash = byte_request_hash(mode, parts[:-1])
        calls.append({"x": symbol, "op": op, "h": html_hash, "q": request_hash,
                      "w": width, "ht": height, "a": answer_hash(answer), "f": fields})
    require(lifetime == [(0, 1), (4, len(calls))], "fixture did not close its sole session")
    operations = [call["op"] for call in calls]
    require(operations and operations[0] == "decode" and operations[-1] == "render",
            "fixture did not decode before rendering")
    require({"inspect", "scriptPlan", "bundledFonts", "fontBytes", "scriptSession"} <= set(operations),
            "fixture missed a required call")
    return calls


def record(command, env):
    reader, writer = os.pipe()
    with os.fdopen(reader, "rb") as pipe, ThreadPoolExecutor(max_workers=1) as threads:
        result = threads.submit(pipe.read, MAX_TRACE + 1)
        try:
            output = run(command, env={**env, "FOAFNAUT_TRACE_FD": str(writer)}, pass_fds=(writer,))
        finally:
            os.close(writer)
        raw = result.result()
    require(len(raw) <= MAX_TRACE, "fixture trace exceeded its capture limit")
    return json.loads(output), calls_from_pipe(raw)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", type=Path, required=True)
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--sha256", required=True, help="trusted archive digest")
    parser.add_argument("--core", required=True, help="exact host and engine commit")
    parser.add_argument("--work", type=Path, required=True, help="fresh output directory")
    args = parser.parse_args()
    require(platform.system() == "Darwin" and platform.machine() == "arm64",
            "fixture requires Apple Silicon macOS")
    package = args.package.resolve(strict=True)
    verify_package(package, args.archive, args.sha256, args.core)
    host = package / "foafnaut-native-desktop"
    engine = package / "libweb-render.dylib"
    fonts = engine.resolve().parent.parent / "Resources" / "fonts"
    require(fonts.is_dir(), "signed bundle has no font directory")

    work = args.work.resolve()
    work.mkdir(mode=0o700)
    (work / "fonts").symlink_to(fonts, target_is_directory=True)
    relay = work / "libtrace.dylib"
    fixture = HERE / "document.html"
    run(["/usr/bin/clang", "-Wall", "-Wextra", "-Werror", "-dynamiclib",
         HERE / "relay.c", "-o", relay])
    env = {"PATH": "/usr/bin:/bin", "HOME": str(work), "FOAFNAUT_LEAN_THREADS": "1"}
    version = run([host, engine, "--version"], env=env).decode().strip()
    require(len(version.splitlines()) == 1 and f"commit {args.core}," in version,
            "native version does not match the expected source commit")
    direct = json.loads(run([host, engine, "--check-file", fixture], env=env))
    actual, calls = record([host, relay, "--check-file", fixture],
                           {**env, "FOAFNAUT_TRACE_ENGINE": str(engine.resolve())})
    require(actual == direct and actual["scriptRan"] and actual["errors"] == []
            and actual["logs"] == ["packaged host contract"] and actual["sceneFloats"] > 0,
            "relayed and direct fixture results must match a successful script and scene")
    trace = {"op": "hostContract", "traces": [{"target": "bubblewrap-macos", "calls": calls}]}
    (work / "trace.json").write_text(json.dumps(trace, indent=2) + "\n")
    evidence = {"archiveSha256": args.sha256, "core": args.core,
                "hostSha256": sha(host), "engineSha256": sha(engine),
                "fixtureSha256": sha(fixture), "relaySourceSha256": sha(HERE / "relay.c"),
                "version": version,
                "sceneFloats": actual["sceneFloats"], "scriptRan": actual["scriptRan"],
                "operations": [call["op"] for call in calls]}
    (work / "package-receipt.json").write_text(json.dumps(evidence, indent=2) + "\n")
    print(json.dumps(evidence))


if __name__ == "__main__":
    main()
