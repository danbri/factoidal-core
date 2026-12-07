#!/usr/bin/env python3
"""Names the functions at file offsets of libfoafnaut.so (from a simpleperf report or a
tombstone), with the unstripped library that `build-device.sh host` keeps in
$BUBBLEPOP_WORK/symbols/arm64-v8a/ (issue https://github.com/danbri/factoidal-core/issues/1495).

  python3 tools/android/symbolize.py UNSTRIPPED.so [--apk APK] OFFSET...

OFFSET is a file offset (hex, as simpleperf prints for a library with no symbols). The tool maps
it to a virtual address with the LOAD program headers (the text segment's offset and address
differ by the 16 KB alignment) and runs llvm-symbolizer. With --apk it first compares the GNU
build id of the unstripped library with that of lib/arm64-v8a/libfoafnaut.so in the APK and
stops when they differ: names from another build are wrong. Libraries linked before 2026-12-07
have no build id; then the tool says so and compares sizes of the text segment only.
"""
import argparse, os, re, subprocess, sys, tempfile, zipfile

NDK = os.environ.get("ANDROID_NDK_HOME", os.path.expanduser("~/android-sdk/android-ndk-r27c"))


def tool(name):
    for host in ("linux-x86_64", "darwin-x86_64"):
        path = os.path.join(NDK, "toolchains", "llvm", "prebuilt", host, "bin", name)
        if os.path.exists(path):
            return path
    return name


def readelf(lib, flag):
    return subprocess.run([tool("llvm-readelf"), flag, "-W", lib], capture_output=True, text=True).stdout


def build_id(lib):
    m = re.search(r"Build ID: ([0-9a-f]+)", readelf(lib, "-n"))
    return m.group(1) if m else None


def loads(lib):
    out = []
    for line in readelf(lib, "-l").splitlines():
        w = line.split()
        if w and w[0] == "LOAD":
            out.append((int(w[1], 16), int(w[2], 16), int(w[4], 16)))  # offset, vaddr, filesz
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("lib")
    ap.add_argument("--apk")
    ap.add_argument("offsets", nargs="+")
    a = ap.parse_args()
    if a.apk:
        with tempfile.TemporaryDirectory() as td, zipfile.ZipFile(a.apk) as z:
            shipped = z.extract("lib/arm64-v8a/libfoafnaut.so", td)
            mine, theirs = build_id(a.lib), build_id(shipped)
            if mine is None or theirs is None:
                print("no build id (a library linked before 2026-12-07): comparing the LOAD sizes")
                if [l[2] for l in loads(a.lib)][:2] != [l[2] for l in loads(shipped)][:2]:
                    sys.exit("the LOAD segments differ: the unstripped library is of another build")
            elif mine != theirs:
                sys.exit("build id %s of %s is not %s of the APK: another build" % (mine, a.lib, theirs))
            else:
                print("build id %s: same build" % mine)
    segments = loads(a.lib)
    for text in a.offsets:
        off = int(text, 16)
        seg = next((s for s in segments if s[0] <= off < s[0] + s[2]), None)
        if seg is None:
            print("%s: not in a LOAD segment" % text)
            continue
        addr = off - seg[0] + seg[1]
        r = subprocess.run([tool("llvm-symbolizer"), "--obj=" + a.lib, "--demangle", hex(addr)],
                           capture_output=True, text=True)
        name = r.stdout.strip().splitlines()
        print("%s (address %s): %s" % (text, hex(addr), " | ".join(name[:2])))


if __name__ == "__main__":
    main()
