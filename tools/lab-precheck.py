#!/usr/bin/python3
"""lab-precheck.py [--root DIR] [--hygiene] [--list]

Compile only the lab modules that changed since the last lab build, and the lab modules that
import them, against a copy of that build's .olean files. Run it before
`labs/demos/foafnaut/build-web-render.sh`: an error in a module that the full build reaches after
15 to 25 minutes is reported here in seconds or a few minutes.

Why: on 2026-12-03 three lab builds stopped on a syntax error in a module that is late in the
order (two times `WebDocument.lean`, one time `WebScripts.lean`). Each stop came after 17 to 25
minutes, and other builds waited for the slot. The same check by hand took 2.5 minutes for the 16
modules from `WebScripts` to `RenderPlan`
(https://github.com/danbri/factoidal-core/issues/1390).

What it does:
  - reads the module order from the `LAB_MODULES=(...)` line of build-web-render.sh;
  - a module is changed when its source is newer than its .olean of the last build, or it has no
    .olean; a module is also compiled when a lab module that it imports is compiled;
  - copies `.build/web-render/olean` to a temporary directory and writes there only, so a build
    that runs at the same time is not changed and its files are not read while they are written;
  - with --hygiene: checks that LabHygiene.lean imports each module, then compiles it (the count
    ratchet of the build);
  - with --list: prints the modules that it would compile, and compiles nothing.

What it does not do: it does not compile C, it does not link, and it does not build the modules
of formal/lean4 (it warns when one of them is newer than its .olean: run `lake build` first, in
formal/lean4). A pass here is not a build result.

Exit code: 0 all compiled, 1 a module failed (its errors are printed), 2 no earlier build to
check against, 64 usage.
"""
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time


def lab_modules(script):
    for line in open(script, encoding="utf-8"):
        m = re.match(r"^LAB_MODULES=\((.*)\)\s*$", line)
        if m:
            return m.group(1).split()
    return []


def lab_imports(path, names):
    out = []
    for line in open(path, encoding="utf-8"):
        m = re.match(r"^import\s+(\S+)", line)
        if m and m.group(1) in names:
            out.append(m.group(1))
    return out


def newer_formal_sources(project, limit=5):
    """Sources of formal/lean4/L4Factoidal that are newer than their .olean (first `limit`)."""
    lib = os.path.join(project, ".lake", "build", "lib", "lean")
    found = []
    for base, _dirs, files in os.walk(os.path.join(project, "L4Factoidal")):
        for name in files:
            if not name.endswith(".lean"):
                continue
            src = os.path.join(base, name)
            olean = os.path.join(lib, os.path.relpath(src, project)[:-5] + ".olean")
            if os.path.exists(olean) and os.path.getmtime(src) > os.path.getmtime(olean):
                found.append(os.path.relpath(src, project))
                if len(found) >= limit:
                    return found
    return found


def main(argv):
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    hygiene = listing = False
    args = argv[1:]
    while args:
        a = args.pop(0)
        if a == "--root" and args:
            root = os.path.abspath(args.pop(0))
        elif a == "--hygiene":
            hygiene = True
        elif a == "--list":
            listing = True
        else:
            print(__doc__.split("\n")[0], file=sys.stderr)
            return 64
    lab = os.path.join(root, "labs", "demos", "foafnaut")
    project = os.path.join(root, "formal", "lean4")
    oleans = os.path.join(lab, ".build", "web-render", "olean")
    modules = lab_modules(os.path.join(lab, "build-web-render.sh"))
    if not modules:
        print("lab-precheck: no LAB_MODULES line in build-web-render.sh", file=sys.stderr)
        return 64
    if not os.path.isdir(oleans) or not any(n.endswith(".olean") for n in os.listdir(oleans)):
        print("lab-precheck: no earlier lab build in %s; run the full build" % oleans, file=sys.stderr)
        return 2
    names = set(modules)
    dirty = []
    for m in modules:
        src = os.path.join(lab, m + ".lean")
        olean = os.path.join(oleans, m + ".olean")
        changed = not os.path.exists(olean) or os.path.getmtime(src) > os.path.getmtime(olean)
        if changed or any(i in dirty for i in lab_imports(src, names)):
            dirty.append(m)
    stale = newer_formal_sources(project)
    if stale:
        print("lab-precheck: WARNING: formal/lean4 sources are newer than their .olean (%s%s);"
              " run `lake build` in formal/lean4 first, or this check uses the old ones"
              % (", ".join(stale), ", ..." if len(stale) >= 5 else ""))
    print("lab-precheck: %d of %d lab modules to compile: %s" % (len(dirty), len(modules), " ".join(dirty) or "-"))
    if listing:
        return 0
    lean = shutil.which("lean") or os.path.expanduser("~/.elan/bin/lean")
    if not os.path.exists(lean):
        print("lab-precheck: no `lean` on PATH and none at ~/.elan/bin/lean", file=sys.stderr)
        return 64
    work = tempfile.mkdtemp(prefix="lab-precheck-")
    try:
        out = os.path.join(work, "olean")
        shutil.copytree(oleans, out)
        env = dict(os.environ)
        env["LEAN_PATH"] = out + os.pathsep + os.path.join(project, ".lake", "build", "lib", "lean")
        env.setdefault("LEAN_NUM_THREADS", "2")

        def compile_one(name, keep):
            cmd = [lean, "-R", lab]
            if keep:
                cmd += ["-o", os.path.join(out, name + ".olean")]
            cmd.append(os.path.join(lab, name + ".lean"))
            t0 = time.time()
            done = subprocess.run(cmd, cwd=project, env=env, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, text=True, errors="replace")
            print("  %-28s rc=%d %5.1fs" % (name, done.returncode, time.time() - t0), flush=True)
            if done.returncode != 0:
                lines = done.stdout.split("\n")
                shown = 0
                for i, line in enumerate(lines):
                    if ": error" in line and shown < 6:
                        print("\n".join(lines[i:i + 6]))
                        shown += 1
                if shown == 0:
                    print("\n".join(lines[-12:]))
            return done.returncode

        for m in dirty:
            if compile_one(m, True) != 0:
                print("lab-precheck: FAIL at %s" % m)
                return 1
        if hygiene:
            text = open(os.path.join(lab, "LabHygiene.lean"), encoding="utf-8").read().split("\n")
            missing = [m for m in modules if ("import " + m) not in text]
            if missing:
                print("lab-precheck: FAIL LabHygiene.lean does not import: %s" % " ".join(missing))
                return 1
            if compile_one("LabHygiene", True) != 0:
                print("lab-precheck: FAIL at LabHygiene (the count ratchet)")
                return 1
        print("lab-precheck: PASS (%d modules%s); C compile and link are not checked"
              % (len(dirty), ", hygiene" if hygiene else ""))
        return 0
    finally:
        shutil.rmtree(work, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main(sys.argv))
