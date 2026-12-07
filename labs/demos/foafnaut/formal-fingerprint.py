#!/usr/bin/env python3
"""formal-fingerprint.py LIBDIR: one SHA-256 of the content hashes of the formal tree's .olean files.

build-web-render.sh (LAB_SKIP=1, https://github.com/danbri/factoidal-core/issues/1390) uses it to
tell whether the formal tree that the lab modules import changed since the last complete compile
pass of the lab modules. For each `*.olean*` output file under LIBDIR (`X.olean`, and
`X.olean.server` and `X.olean.private` where Lake writes them), Lake writes `<file>.hash`: the
hash of the file's bytes, the same value as in the module's `.trace` ("outputs"). The fingerprint
is the SHA-256 of the sorted lines `<relative path> <hash>`, so it changes when a file's bytes, or
the set of files, change, and does not change when Lake only writes a `.trace` or `.hash` again
(file time) or puts a hard link to an equal cache file in place.

Prints `none` when an output file has no `.hash` (a tree built by an older Lake): the caller then
uses the file-time rule. Exit 0 in both cases; exit 2 when LIBDIR has no .olean file.
"""
import hashlib
import os
import sys


def fingerprint(libdir: str) -> str:
    lines = []
    for root, _dirs, files in os.walk(libdir):
        for name in files:
            if ".olean" not in name or name.endswith(".hash"):
                continue
            path = os.path.join(root, name)
            try:
                # Read bytes: Lake's hash files are text on Linux, but a byte that is not ASCII
                # stopped the macOS release lane (core d89cb304, 2026-12-07: UnicodeDecodeError,
                # byte 0xa3). A file that is not plain ASCII is fingerprinted by its bytes.
                with open(path + ".hash", "rb") as f:
                    raw = f.read().strip()
                try:
                    digest = raw.decode("ascii")
                except UnicodeDecodeError:
                    digest = "bytes:" + raw.hex()
            except FileNotFoundError:
                return "none"
            if not digest:
                return "none"
            lines.append(f"{os.path.relpath(path, libdir)} {digest}")
    if not lines:
        print(f"formal-fingerprint.py: no .olean file under {libdir}", file=sys.stderr)
        sys.exit(2)
    lines.sort()
    return hashlib.sha256("\n".join(lines).encode()).hexdigest()


if __name__ == "__main__":
    if len(sys.argv) != 2:
        print("usage: formal-fingerprint.py LIBDIR", file=sys.stderr)
        sys.exit(64)
    print(fingerprint(sys.argv[1]))
