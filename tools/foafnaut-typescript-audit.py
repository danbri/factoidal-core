#!/usr/bin/env python3
"""Export every tracked TypeScript source and Foafnaut companion text at a Git commit."""

import argparse
import base64
import gzip
import hashlib
import json
import subprocess
from pathlib import Path, PurePosixPath


TS_EXTENSIONS = {".ts", ".tsx", ".mts", ".cts"}
BROWSER_ROOTS = (
    "labs/demos/foafnaut/",
    "docs/web/hub/foafnaut/",
    "docs/web/hub/html-webgpu/",
    "tools/wasmvm/quickjs/",
)


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def tree(repo, commit):
    entries = git(repo, "ls-tree", "-r", "-z", "--full-tree", commit)
    for entry in entries.split(b"\0"):
        if entry:
            description, path_bytes = entry.split(b"\t", 1)
            mode, kind, object_id = description.decode("ascii").split()
            path = path_bytes.decode("utf-8", errors="surrogateescape")
            yield {"path": path, "mode": mode, "kind": kind, "git_object": object_id}


def blob(process, object_id):
    process.stdin.write(object_id.encode("ascii") + b"\n")
    process.stdin.flush()
    header = process.stdout.readline().decode("ascii").strip().split()
    if len(header) != 3 or header[:2] != [object_id, "blob"]:
        raise ValueError(f"Git did not return blob {object_id}: {header}")
    size = int(header[2])
    data = process.stdout.read(size)
    if len(data) != size or process.stdout.read(1) != b"\n":
        raise ValueError(f"Git returned truncated blob {object_id}")
    return data


def utf8(data):
    if b"\0" in data:
        return None
    try:
        return data.decode("utf-8")
    except UnicodeDecodeError:
        return None


def export(repo, commit, output):
    entries = list(tree(repo, commit))
    gitlinks = [entry for entry in entries if entry["kind"] == "commit"]
    candidates = [
        entry for entry in entries if entry["kind"] == "blob" and (
            PurePosixPath(entry["path"]).suffix.lower() in TS_EXTENSIONS
            or entry["path"].startswith(BROWSER_ROOTS)
        )
    ]
    output.mkdir(parents=True, exist_ok=False)
    source_path = output / "source.jsonl.gz"
    manifest = []
    with (
        subprocess.Popen(
            ["git", "-C", str(repo), "cat-file", "--batch"],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
        ) as process,
        source_path.open("wb") as archive_file,
        gzip.GzipFile(fileobj=archive_file, filename="", mode="wb", mtime=0) as stream,
    ):
        try:
            for entry in candidates:
                path = entry["path"]
                typescript = PurePosixPath(path).suffix.lower() in TS_EXTENSIONS
                data = blob(process, entry["git_object"])
                text = utf8(data)
                archive = typescript or text is not None
                record = {
                    **entry,
                    "typescript": typescript,
                    "browser_companion": path.startswith(BROWSER_ROOTS),
                    "bytes": len(data),
                    "lines": data.count(b"\n") + int(bool(data) and not data.endswith(b"\n")) if archive else None,
                    "sha256": hashlib.sha256(data).hexdigest(),
                    "archived": archive,
                }
                manifest.append(record)
                if archive:
                    content = {"text": text} if text is not None else {
                        "content_base64": base64.b64encode(data).decode("ascii")
                    }
                    line = json.dumps({**record, **content}, separators=(",", ":"))
                    stream.write(line.encode("utf-8") + b"\n")
        finally:
            process.stdin.close()
        if process.wait():
            raise RuntimeError("git cat-file --batch failed")
    counts = {
        "tracked_entries": len(entries),
        "typescript": sum(entry["typescript"] for entry in manifest),
        "browser_companion_text": sum(
            entry["browser_companion"] and not entry["typescript"] and entry["archived"]
            for entry in manifest
        ),
        "archive_records": sum(entry["archived"] for entry in manifest),
    }
    with source_path.open("rb") as stream:
        digest = hashlib.file_digest(stream, "sha256").hexdigest()
    metadata = {
        "commit": commit,
        "counts": counts,
        "typescript_extensions": sorted(TS_EXTENSIONS),
        "browser_companion_roots": BROWSER_ROOTS,
        "gitlinks": gitlinks,
        "archive_sha256": digest,
        "files": manifest,
    }
    (output / "manifest.json").write_text(json.dumps(metadata, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"commit": commit, **counts, "archive_sha256": digest}))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("revision", help="Git commit, tag, or branch to audit")
    parser.add_argument("output", type=Path, help="new external directory for the manifest and archive")
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    args = parser.parse_args()
    commit = git(args.repo, "rev-parse", "--verify", "--end-of-options", args.revision + "^{commit}")
    export(args.repo, commit.decode("ascii").strip(), args.output)


if __name__ == "__main__":
    main()
