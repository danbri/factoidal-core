#!/usr/bin/env python3
"""Stage the formal Lake outputs of a completed Foafnaut native build."""

import argparse
from contextlib import contextmanager
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shlex
import subprocess
import sys
import tarfile
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
PROJECT = ROOT / "formal/lean4"
BUILD = ROOT / "labs/demos/foafnaut/.build/web-render"
PIN = "leanprover/lean4:v4.33.1"
TARGET = re.compile(r"[A-Za-z0-9_][A-Za-z0-9_.-]*(?::[A-Za-z0-9_][A-Za-z0-9_.-]*)?")


def sha256(path):
    digest = hashlib.sha256()
    with path.open("rb") as source:
        for block in iter(lambda: source.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def command_output(*args, cwd=PROJECT):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def read_object(path):
    value = json.loads(path.read_text())
    if not isinstance(value, dict):
        raise ValueError(f"{path} must contain a JSON object")
    return value


def donor(args):
    receipt = read_object(args.targets_file)
    if receipt.get("format") != "foafnaut-lake-targets-v1" or receipt.get("mode") != "--native":
        raise ValueError("expected a completed --native FOAFNAUT_LAKE_TARGETS_FILE receipt")
    targets = receipt.get("targets")
    compilers = receipt.get("compilers")
    if not isinstance(targets, list) or not targets or any(
        not isinstance(target, str) or not TARGET.fullmatch(target) for target in targets
    ) or type(receipt.get("labTests")) is not bool:
        raise ValueError("malformed native Lake targets receipt")
    if not isinstance(compilers, dict) or any(
        not isinstance(compilers.get(name), str) or not compilers[name].strip()
        for name in ("leanc", "cc", "haclCc")
    ):
        raise ValueError("native Lake targets receipt is missing donor compiler identities")
    if not re.fullmatch(r"[a-f0-9]{40}", args.core_sha):
        raise ValueError("--core-sha must be a full lowercase Git SHA")
    if args.core_sha != receipt.get("coreSha") or args.core_sha != command_output(
        "git", "rev-parse", "HEAD", cwd=ROOT
    ):
        raise ValueError("receipt, --core-sha and checkout HEAD must identify the same core commit")

    engine_record = BUILD / "engine-build.txt"
    witness_path = BUILD / "source-witness.json"
    if sha256(engine_record) != receipt.get("buildRecordSha256") or sha256(witness_path) != receipt.get(
        "sourceWitnessSha256"
    ):
        raise ValueError("stale receipt: engine build record or source witness changed")
    witness = read_object(witness_path)
    system = platform.system()
    library = {"Linux": "libweb-render.so", "Darwin": "libweb-render.dylib"}.get(system)
    if library is None:
        raise ValueError(f"unsupported native build platform {system}")
    engine_key = (BUILD / "engines" / library).relative_to(ROOT).as_posix()
    engine_hash = sha256(args.engine)
    engines = witness.get("engines")
    if (
        witness.get("format") != "factoidal-web-render-source-witness-v1"
        or witness.get("commit") != args.core_sha
        or not isinstance(engines, dict)
        or engines.get(engine_key) != engine_hash
    ):
        raise ValueError("--engine must match the native shared library in the build's source witness")
    engine_build = dict(line.split("=", 1) for line in engine_record.read_text().splitlines())
    if engine_build.get("commit") != args.core_sha:
        raise ValueError("engine build record does not match --core-sha")

    lean = command_output("lean", "--version")
    lake = command_output("lake", "--version")
    if (
        (PROJECT / "lean-toolchain").read_text().strip() != PIN
        or receipt.get("leanToolchain") != PIN
        or receipt.get("leanVersion") != lean
        or not lean.startswith("Lean (version 4.33.1,")
        or not re.fullmatch(r"Lake version 5\.0\.0(?:-src\+[a-f0-9]+)? \(Lean version 4\.33\.1\)", lake)
        or compilers["leanc"] != command_output("leanc", "--version")
    ):
        raise ValueError(f"checkout, receipt and running tools must use {PIN} with Lake 5.0.0")

    builds_sha = os.environ.get("FACTOIDAL_BUILDS_SHA") or None
    if builds_sha is not None and not re.fullmatch(r"[a-f0-9]{40}", builds_sha):
        raise ValueError("FACTOIDAL_BUILDS_SHA must be a full lowercase Git SHA")
    return {
        "format": "foafnaut-lake-cache-v1",
        "scope": {
            "includes": ["formal browser Lake targets", "BubblePopJS realm generator"],
            "excludes": ["manually compiled lab modules", "native renderer C object cache"],
        },
        "coreSha": args.core_sha,
        "buildsSha": builds_sha,
        "github": {
            "runId": os.environ.get("GITHUB_RUN_ID"),
            "runAttempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
            "job": os.environ.get("GITHUB_JOB"),
        },
        "engine": {
            "name": args.engine.name,
            "sha256": engine_hash,
            "buildRecordSha256": receipt["buildRecordSha256"],
            "sourceWitnessSha256": receipt["sourceWitnessSha256"],
            "builtAt": engine_build.get("builtAt"),
            "dirty": engine_build.get("dirty") == "true",
            "labTests": receipt["labTests"],
        },
        "platform": {"system": system, "machine": platform.machine(), "release": platform.release()},
        "toolchain": {
            "pin": PIN,
            "lean": lean,
            "lake": lake,
            "leanc": compilers["leanc"],
            "cc": compilers["cc"],
            "haclCc": compilers["haclCc"],
        },
        "targetsReceiptSha256": sha256(args.targets_file),
        "targets": targets,
    }


@contextmanager
def locked(path):
    try:
        path.mkdir()
    except FileExistsError as error:
        raise ValueError(f"lock already held at {path}; wait for the active build or export") from error
    try:
        yield
    finally:
        path.rmdir()


def run_lake(command, log):
    start = time.monotonic()
    print(f"$ {shlex.join(command)}", file=log, flush=True)
    # Use Lake's shared-cache settings in the project, even when called from elsewhere.
    with_cache = [
        "bash", "-c", 'settings=$("$1") && eval "$settings" && shift && exec "$@"',
        "export-foafnaut-lake-cache", str(ROOT / "tools/lean-shared-cache.sh"), *command,
    ]
    result = subprocess.run(with_cache, cwd=PROJECT, stdout=log, stderr=subprocess.STDOUT, check=False)
    print(f"Exit {result.returncode} in {time.monotonic() - start:.3f}s", file=log, flush=True)
    if result.returncode:
        with open(log.name, "rb") as details:
            details.seek(max(0, details.seek(0, os.SEEK_END) - 8192))
            print(details.read().decode(errors="replace"), file=sys.stderr, end="")
        if result.returncode == 3 and "--no-build" in command:
            raise ValueError("Lake needs to compile; complete the native donor build before exporting")
        raise ValueError(f"Lake failed with exit {result.returncode}; see the command and diagnostics above")


def stage_export(manifest, work, output):
    mappings = work / "mappings.jsonl"
    stage = work / "stage"
    with (output / "export.log").open("w") as log:
        run_lake(["lake", "--no-build", "build", *manifest["targets"], "-o", str(mappings)], log)
        run_lake(["lake", "cache", "stage", str(mappings), str(stage)], log)
    outputs = stage / "outputs.jsonl"
    staged = sorted(stage.iterdir())
    if len(staged) < 2 or any(item.is_symlink() or not item.is_file() for item in staged):
        raise ValueError("Lake did not stage a non-empty set of regular artifact files")
    mappings_sha = sha256(mappings)
    if outputs.stat().st_size == 0 or sha256(outputs) != mappings_sha:
        raise ValueError("staged outputs.jsonl does not match Lake's exported mappings")

    archive = output / "lake-cache.tar.gz"
    with tarfile.open(archive, "w:gz", compresslevel=1) as tar:
        tar.add(stage, arcname="stage")
    manifest["stage"] = {
        "artifacts": len(staged) - 1,
        "bytes": sum(item.stat().st_size for item in staged),
        "mappingsSha256": mappings_sha,
    }
    manifest["archive"] = {"name": archive.name, "bytes": archive.stat().st_size, "sha256": sha256(archive)}
    manifest["exportedAt"] = datetime.now(timezone.utc).isoformat(timespec="seconds")
    (output / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    with (output / "SHA256SUMS").open("w") as sums:
        print(f'{manifest["archive"]["sha256"]}  {archive.name}', file=sums)
        for name in ("manifest.json", "export.log"):
            print(f"{sha256(output / name)}  {name}", file=sums)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--targets-file", type=Path, required=True, help="builder's FOAFNAUT_LAKE_TARGETS_FILE receipt")
    parser.add_argument("--engine", type=Path, required=True, help="shared library produced by the native build")
    parser.add_argument("--core-sha", required=True, help="full SHA of the native donor checkout")
    parser.add_argument("--output-dir", type=Path, required=True, help="new directory for the archive and its receipts")
    args = parser.parse_args()
    output = args.output_dir.absolute()
    try:
        if os.path.lexists(output):
            raise ValueError(f"output already exists: {output}")
        if not BUILD.is_dir():
            raise ValueError("complete a native build with FOAFNAUT_LAKE_TARGETS_FILE before exporting")
        with locked(BUILD / "lock"), locked(output.with_name(f".{output.name}.lock")):
            manifest = donor(args)
            with tempfile.TemporaryDirectory(prefix=f".{output.name}-", dir=output.parent) as temp:
                work = Path(temp)
                result = work / "result"
                result.mkdir()
                stage_export(manifest, work, result)
                if os.path.lexists(output):
                    raise ValueError(f"output already exists: {output}")
                result.rename(output)
    except (OSError, ValueError, subprocess.CalledProcessError, tarfile.TarError) as error:
        parser.exit(1, f"export-foafnaut-lake-cache: {error}\n")
    print(f"Exported {manifest['stage']['artifacts']} Lake artifacts ({manifest['archive']['bytes']} compressed bytes) to {output}")


if __name__ == "__main__":
    main()
