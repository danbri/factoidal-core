#!/usr/bin/env python3
"""Linux test of tools/ios/build-device.sh. No Xcode, no Lean build, no network.

Runs `--print-commands` with a synthetic compile-commands.txt and synthetic source
directories, and runs the engine step with a fake compiler for the incremental rule.
Prints "N pass, M fail (out of T)" and exits 1 on a failure.
"""
import hashlib
import importlib.util
import os
import re
import shlex
import stat
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
SCRIPT = os.path.join(HERE, "build-device.sh")
RESULTS = []


def check(name, ok, detail=""):
    ok = bool(ok)
    RESULTS.append(ok)
    print(("PASS " if ok else "FAIL ") + name + ("" if ok else "  " + detail))


def run(args, env_extra=None, drop=()):
    env = dict(os.environ)
    for k in list(env):
        if k.startswith("BUBBLEPOP_"):
            del env[k]
    env.update(env_extra or {})
    r = subprocess.run([SCRIPT] + args, capture_output=True, text=True, env=env)
    return r.returncode, r.stdout, r.stderr


def compile_commands(out):
    """The compile commands of an output: lines whose compiler is clang or clang++."""
    cmds = []
    for line in out.splitlines():
        if line.startswith("#") or not line.strip():
            continue
        try:
            w = shlex.split(line)
        except ValueError:
            continue
        if any(os.path.basename(x) in ("clang", "clang++") for x in w[:4]) and "-c" in w:
            cmds.append(w)
    return cmds


def src_of(w):
    return w[w.index("-c") + 1]


def is_cxx(w):
    return any(os.path.basename(x) == "clang++" for x in w[:4])


def is_lean_c(w):
    """Lean-generated C: core-c, time-c, and engine files named Core_* in the synthetic list."""
    s = src_of(w)
    return (not is_cxx(w)) and ("/core-c/" in s or "/time-c/" in s or "/ir/" in s)


def levels(w):
    return [x for x in w if re.match(r"^-O", x)]


def target_of(w):
    return w[w.index("-target") + 1]


# The checks are functions of a list of commands, so that a mutation can be fed to them.
def bad_opt(cmds, level="-O3"):
    return [src_of(w) for w in cmds if (is_lean_c(w) or is_cxx(w))
            and not (levels(w) == [level] and "-DNDEBUG" in w and "-ffp-contract=off" in w)]


def bad_wrapv(cmds):
    return [src_of(w) for w in cmds if (not is_cxx(w)) and "-fwrapv" not in w]


def bad_heartbeat(cmds):
    return [src_of(w) for w in cmds if "/ir/" in src_of(w)
            and not ("-include" in w and "-Dlean_inc_heartbeat=foafnaut_no_heartbeat" in w)]


def mutate_drop(cmds, word):
    return [[x for x in w if x != word] for w in cmds]


def make_tree(root):
    """Synthetic sources and the three lists that build-web-render.sh writes. Returns the list directory."""
    d = lambda *p: os.path.join(root, *p)
    for sub in ("work/core-c", "work/time-c", "leansrc/runtime", "mi/src", "uv/include",
                "wr/ir", "proj/.lake/build/ir/L4Factoidal/A", "proj/.lake/build/ir/L4Factoidal/B",
                "proj/.lake/build/ir/L4Factoidal/HTTP", "hand"):
        os.makedirs(d(sub), exist_ok=True)
    files = ["work/core-c/Init_A.c", "work/core-c/Std_Data_B.c", "work/time-c/Std_Time_C.c",
             "proj/.lake/build/ir/L4Factoidal/A/Foo.c", "proj/.lake/build/ir/L4Factoidal/B/Foo.c",
             "proj/.lake/build/ir/L4Factoidal/HTTP/ClientH1.c",
             "wr/ir/LabOne.c", "wr/ir/LabTwo.c", "wr/ir/WebRenderCLI.c",
             "hand/Hacl_P256.c", "hand/audio_sink.c", "hand/web_render_shim.c"]
    for f in files:
        open(d(f), "w").write("int x;\n")
    with open(d("wr/core-c-files.txt"), "w") as f:
        f.write(d("proj/.lake/build/ir/L4Factoidal/A/Foo.c") + "\n" + d("proj/.lake/build/ir/L4Factoidal/B/Foo.c") + "\n")
    with open(d("wr/native-extra-c-files.txt"), "w") as f:
        f.write("lean\t%s\n" % d("proj/.lake/build/ir/L4Factoidal/HTTP/ClientH1.c"))
        f.write("hand\t%s\t-I\t/hacl/include\n" % d("hand/Hacl_P256.c"))
        f.write("hand\t%s\t-I\t/hacl/include\n" % d("hand/audio_sink.c"))
        f.write("hand\t%s\n" % d("hand/web_render_shim.c"))
    return d("wr")


def env_for(root, extra=None):
    d = lambda *p: os.path.join(root, *p)
    e = {"BUBBLEPOP_WORK": d("work"), "BUBBLEPOP_LEAN_SRC": d("leansrc"),
         "BUBBLEPOP_MIMALLOC_SRC": d("mi"), "BUBBLEPOP_LIBUV_SRC": d("uv"),
         "BUBBLEPOP_CSTR_FAST_FILE": d("absent.cpp")}
    e.update(extra or {})
    return e


def main():
    with tempfile.TemporaryDirectory() as root:
        wr = make_tree(root)
        cc = ["--web-render-dir", wr]
        steps = ["runtime", "libuv", "core", "engine"]
        outs = {}
        for sdk in ("iphoneos", "iphonesimulator"):
            rc, out, err = run(["--sdk", sdk, "--print-commands"] + cc + steps,
                               env_for(root))
            check("print-commands %s exits 0" % sdk, rc == 0, err)
            outs[sdk] = out
            cmds = compile_commands(out)
            check("%s: has compile commands of every group" % sdk,
                  any(is_cxx(w) for w in cmds) and any(is_lean_c(w) for w in cmds)
                  and any(os.path.basename(src_of(w)) == "Hacl_P256.c" for w in cmds), "%d commands" % len(cmds))
            check("(a) %s: -O3 -DNDEBUG -ffp-contract=off, one -O level" % sdk, not bad_opt(cmds), str(bad_opt(cmds)))
            check("(b) %s: -fwrapv on every C compile" % sdk, not bad_wrapv(cmds), str(bad_wrapv(cmds)))
            check("(c) %s: heartbeat flags on engine Lean C" % sdk, not bad_heartbeat(cmds), str(bad_heartbeat(cmds)))
            want = "arm64-apple-ios18.0" + ("-simulator" if sdk == "iphonesimulator" else "")
            wrong = [src_of(w) for w in cmds if target_of(w) != want]
            check("(d) %s: target triple %s in every compile" % (sdk, want), not wrong, str(wrong))
            # heartbeat flags only on Lean C of the engine, not on hand-written C or the runtime
            extra = [src_of(w) for w in cmds if "-Dlean_inc_heartbeat=foafnaut_no_heartbeat" in w
                     and "/ir/" not in src_of(w)]
            check("(c) %s: no heartbeat flags outside the engine's Lean C" % sdk, not extra, str(extra))

        # (e) audio
        for mode in ("device", "none"):
            rc, out, err = run(["--print-commands"] + cc + ["--audio", mode, "engine"], env_for(root))
            with_def = [os.path.basename(src_of(w)) for w in compile_commands(out) if "-DL4_AUDIO_NO_DEVICE" in w]
            ok = with_def == (["audio_sink.c"] if mode == "none" else [])
            check("(e) --audio %s: -DL4_AUDIO_NO_DEVICE on %s" % (mode, with_def or "no file"), ok)

        # (f) quick check
        rc, out, err = run(["--print-commands"] + cc + ["runtime", "core", "engine"],
                           env_for(root, {"BUBBLEPOP_OPT": "-O1"}))
        cmds = compile_commands(out)
        check("(f) BUBBLEPOP_OPT=-O1: level -O1 and no -O3", not bad_opt(cmds, "-O1") and cmds, str(bad_opt(cmds, "-O1")))
        check("(f) quick-check line printed",
              "quick-check build: no speed number comes from it" in out + err)
        rc, out, err = run(["--print-commands"] + cc + ["core"], env_for(root))
        check("(f) default build prints no quick-check line", "quick-check" not in out + err)
        rc, out, err = run(["--print-commands", "core"], env_for(root, {"BUBBLEPOP_OPT": "-O9"}))
        check("(f) a bad BUBBLEPOP_OPT is refused", rc != 0)

        # (g) install and console without a device
        for args in (["install"], ["--print-commands", "install"], ["--print-commands", "console", "30"]):
            rc, out, err = run(args, env_for(root))
            check("(g) %s without BUBBLEPOP_DEVICE fails with the message" % " ".join(args),
                  rc != 0 and "BUBBLEPOP_DEVICE is not set" in err, "rc=%d %s" % (rc, err))
        rc, out, err = run(["--print-commands", "install", "console", "30"], env_for(root, {"BUBBLEPOP_DEVICE": "testphone"}))
        check("(g) with a device: devicectl install and console are printed, console says it restarts the app",
              rc == 0 and "devicectl device install app --device testphone" in out
              and "restarts the app" in out and "--terminate-existing" in out, out)
        rc, out, err = run(["--print-commands", "install"],
                           env_for(root, {"BUBBLEPOP_DEVICE": "testphone", "BUBBLEPOP_APP": "/kept/A.app"}))
        check("(g) BUBBLEPOP_APP: install takes that .app (phone.sh installs a kept copy)",
              rc == 0 and "devicectl device install app --device testphone /kept/A.app" in out, out + err)

        # cstr fast path, both cases
        fast = os.path.join(root, "fast.cpp")
        open(fast, "w").write("// synthetic\n")
        rc, out, err = run(["--print-commands", "runtime"], env_for(root, {"BUBBLEPOP_CSTR_FAST_FILE": fast}))
        cx = compile_commands(out)
        define = "-Dlean_cstr_to_nat=lean_cstr_to_nat_big"
        with_define = [os.path.basename(src_of(w)) for w in cx if define in w]
        obj_cmd = [w for w in cx if os.path.basename(src_of(w)) == "object.cpp"]
        fast_cmd = [w for w in cx if os.path.basename(src_of(w)) == "fast.cpp"]
        check("cstr fast present: object.cpp only gets the define", with_define == ["object.cpp"], str(with_define))
        same = bool(obj_cmd and fast_cmd) and [x for x in obj_cmd[0] if x not in (define,) and not x.endswith(".cpp") and not x.endswith("object.o")] \
            == [x for x in fast_cmd[0] if not x.endswith(".cpp") and not x.endswith("fast.o")]
        check("cstr fast present: fast file has the flags and includes of the other units", same)
        check("cstr fast present: no 'not in this checkout' line", "not in this checkout" not in out)
        rc, out, err = run(["--print-commands", "runtime"], env_for(root))
        cx = compile_commands(out)
        check("cstr fast absent: no define, no fast compile, one line says so",
              not any(define in w for w in cx) and not any("fast" in os.path.basename(src_of(w)) for w in cx)
              and out.count("lean_cstr_to_nat fast path: not in this checkout") == 1)

        # The Build line of Settings: the app step passes the commit and the plist reads it.
        rc, out, err = run(["--print-commands", "app"], env_for(root, {"BUBBLEPOP_SOURCE_COMMIT": "0123456789abcdef0123456789abcdef01234567"}))
        check("(f) app: xcodebuild gets FOAFNAUT_SOURCE_COMMIT=<full commit>",
              rc == 0 and "FOAFNAUT_SOURCE_COMMIT=0123456789abcdef0123456789abcdef01234567" in out, out[-300:] + err)
        with open(os.path.join(HERE, "signing", "Info.plist")) as handle:
            plist = handle.read()
        with open(os.path.join(HERE, "signing", "BubblePopView.xcconfig")) as handle:
            xcconfig = handle.read()
        check("(f) Info.plist key FoafnautSourceCommit reads the build setting; xcconfig default unknown",
              "<key>FoafnautSourceCommit</key><string>$(FOAFNAUT_SOURCE_COMMIT)</string>" in plist
              and "FOAFNAUT_SOURCE_COMMIT = unknown" in xcconfig)
        spec0 = importlib.util.spec_from_file_location("bdl0", os.path.join(HERE, "build_device_lib.py"))
        lib0 = importlib.util.module_from_spec(spec0)
        spec0.loader.exec_module(lib0)
        check("(f) plist value: dirty tree gets -dirty, clean and unknown do not",
              lib0.plist_commit("abc", True) == "abc-dirty" and lib0.plist_commit("abc", False) == "abc"
              and lib0.plist_commit("abc", "unknown") == "abc")

        # build-info content, in process
        spec = importlib.util.spec_from_file_location("bdl", os.path.join(HERE, "build_device_lib.py"))
        lib = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(lib)

        def info(extra):
            saved = dict(os.environ)
            for k in list(os.environ):
                if k.startswith("BUBBLEPOP_"):
                    del os.environ[k]
            os.environ.update(env_for(root, {"BUBBLEPOP_CC_OVERRIDE": "true", "BUBBLEPOP_LEAN_PREFIX": "/leanprefix"}))
            os.environ.update(extra)
            try:
                ns = type("A", (), dict(sdk="iphoneos", print_commands=False, jobs=1, audio="none", compile_commands=None, web_render_dir=None))
                return lib.build_info(lib.Ctx(ns))
            finally:
                os.environ.clear()
                os.environ.update(saved)
        i1 = info({"BUBBLEPOP_CSTR_FAST_FILE": fast})
        i2 = info({"BUBBLEPOP_OPT": "-O1"})
        check("build-info: cstrToNatFast true and false", i1["cstrToNatFast"] is True and i2["cstrToNatFast"] is False)
        need = ("sourceCommit", "toolchain", "sdk", "sdkVersion", "triple", "flags", "date", "audio", "quickCheck")
        check("build-info: required fields", all(k in i1 for k in need), str([k for k in need if k not in i1]))
        check("build-info: quickCheck false at -O3, true at -O1, audio recorded",
              i1["quickCheck"] is False and i2["quickCheck"] is True and i1["audio"] == "none")
        check("build-info: flag lists per group", all(g in i1["flags"] for g in ("leanC", "handWrittenC", "runtimeCxx", "heartbeat")))

        # The first page: --page, else BUBBLEPOP_FIRST_PAGE, else the page in the repository.
        def page_of(page_arg, env_page):
            saved = dict(os.environ)
            os.environ.pop("BUBBLEPOP_FIRST_PAGE", None)
            if env_page:
                os.environ["BUBBLEPOP_FIRST_PAGE"] = env_page
            try:
                ns = type("A", (), dict(sdk="iphoneos", print_commands=True, jobs=1, audio="none",
                                        compile_commands=None, web_render_dir=None, page=page_arg))
                return lib.first_page(lib.Ctx(ns))
            finally:
                os.environ.clear()
                os.environ.update(saved)
        default_page = os.path.join(HERE, "pages", "foafnaut-ident-sound-noconv.html")
        other = os.path.join(HERE, "pages", "foafnaut-ident-cut-paper.html")
        check("first page: the repository page by default",
              page_of(None, None) == (default_page, "default") and os.path.isfile(default_page), str(page_of(None, None)))
        check("first page: BUBBLEPOP_FIRST_PAGE, then --page, take precedence",
              page_of(None, other) == (other, "BUBBLEPOP_FIRST_PAGE")
              and page_of(other, default_page) == (other, "--page"))
        record = lib.page_record(default_page, "default")
        with open(default_page, "rb") as handle:
            want = hashlib.sha256(handle.read()).hexdigest()
        check("first page: build-info record has the repository path, bytes and SHA-256",
              record["path"] == "tools/ios/pages/foafnaut-ident-sound-noconv.html" and record["sha256"] == want
              and record["bytes"] > 0, str(record))
        with open(default_page, encoding="utf-8") as handle:
            check("first page: the default page starts its sound at load (play(false))",
                  "play(false)" in handle.read())
        with open(os.path.join(HERE, "Probe.m"), encoding="utf-8") as handle:
            check("first page: the app prints a bubblepopPage line with the SHA-256",
                  '{\\"bubblepopPage\\":' in handle.read())

        # (h) no private values in the files added under tools/ios
        added = ["build-device.sh", "build_device_lib.py", "test_build_device.py"]
        bans = [("a user directory", "/" + "Users" + "/"), ("a fixed temporary path", "/private" + "/tmp/"),
                ("a device identifier", r"[0-9A-F]{8}-[0-9A-F]{16}"),
                ("a team identifier", r"DEVELOPMENT_TEAM\s*=\s*[A-Z0-9]{10}|\bteam\s+[A-Z0-9]{10}\b")]
        found = []
        for f in added + [os.path.join("signing", "README.md")]:
            text = open(os.path.join(HERE, f)).read()
            for what, pat in bans:
                if re.search(pat, text):
                    found.append("%s: %s" % (f, what))
        check("(h) no private path, device or team identifier", not found, str(found))

        # (i) incremental rule with a fake compiler
        fake = os.path.join(root, "fakecc")
        log = os.path.join(root, "cc.log")
        with open(fake, "w") as f:
            f.write('#!/bin/sh\nout=""; src=""\nwhile [ $# -gt 0 ]; do case "$1" in -o) out="$2"; shift;; -c) src="$2"; shift;; esac; shift; done\n'
                    'echo "$src" >> "%s"\necho object > "$out"\n' % log)
        os.chmod(fake, os.stat(fake).st_mode | stat.S_IXUSR)
        inc_env = env_for(root, {"BUBBLEPOP_CC_OVERRIDE": fake, "BUBBLEPOP_LEAN_PREFIX": os.path.join(root, "leanprefix"),
                                 "BUBBLEPOP_WORK": os.path.join(root, "work2")})
        srcdir = os.path.join(root, "hand")

        def compiled():
            try:
                return len(open(log).read().split())
            except OSError:
                return 0

        def engine(extra=None):
            before = compiled()
            e = dict(inc_env)
            e.update(extra or {})
            rc, out, err = run(cc + ["--jobs", "2", "engine"], e)
            return rc, compiled() - before, out + err
        rc, n1, o = engine()
        check("(i) first run compiles all 8 files", rc == 0 and n1 == 8, "rc=%d n=%d %s" % (rc, n1, o))
        rc, n2, o = engine()
        check("(i) second run compiles 0 files", rc == 0 and n2 == 0, "rc=%d n=%d %s" % (rc, n2, o))
        later = time.time() + 30
        os.utime(os.path.join(srcdir, "audio_sink.c"), (later, later))
        rc, n3, o = engine()
        check("(i) a touched source compiles 1 file", rc == 0 and n3 == 1, "rc=%d n=%d %s" % (rc, n3, o))
        rc, n4, o = engine({"BUBBLEPOP_OPT": "-O1"})
        check("(i) a changed flag set compiles all 8 files", rc == 0 and n4 == 8, "rc=%d n=%d %s" % (rc, n4, o))
        old = time.time() - 1000   # sources older than their objects again
        for n in os.listdir(srcdir):
            os.utime(os.path.join(srcdir, n), (old, old))
        for dirpath, _d, fs in os.walk(root):
            for n in fs:
                if n.endswith(".c"):
                    os.utime(os.path.join(dirpath, n), (old, old))
        rc, n5, o = engine({"BUBBLEPOP_OPT": "-O1"})
        check("(i) then 0 again", rc == 0 and n5 == 0, "rc=%d n=%d" % (rc, n5))

        # Engine source lists
        rc, out, err = run(["--print-commands"] + cc + ["engine"], env_for(root))
        cmds = compile_commands(out)
        srcs = [src_of(w) for w in cmds]
        objs = [w[w.index("-o") + 1] for w in cmds]
        check("engine: counts printed (3 library, 2 lab, 3 hand-written)",
              "engine sources: 3 Lean C of the library, 2 Lean C of the lab, 3 hand-written C" in out, out[:300])
        check("engine: WebRenderCLI.c is left out", not any(x.endswith("WebRenderCLI.c") for x in srcs))
        check("engine: modules with equal last names have different objects",
              len(set(objs)) == len(objs) == 8 and any("Core_L4Factoidal_A_Foo.o" in o for o in objs)
              and any("Core_L4Factoidal_B_Foo.o" in o for o in objs), str(objs))
        check("engine: the -I words of the list reach the hand-written commands",
              any(os.path.basename(src_of(w)) == "Hacl_P256.c" and "/hacl/include" in w for w in cmds))
        # a native log with fewer lines than sources must not shrink the list
        short = os.path.join(root, "short-log.txt")
        open(short, "w").write("leanc -O3 -c /elsewhere/Core_X.c -o /o/Core_X.o\n")
        rc, out2, err = run(["--print-commands"] + cc + ["--compile-commands", short, "engine"], env_for(root))
        check("engine: a one-line native log does not shrink the source list",
              rc == 0 and [src_of(w) for w in compile_commands(out2)] == srcs, err)
        # a listed source that does not exist
        os.rename(os.path.join(root, "wr", "ir", "LabTwo.c"), os.path.join(root, "wr", "ir", "LabTwo.c.off"))
        with open(os.path.join(root, "wr", "core-c-files.txt"), "a") as f:
            f.write(os.path.join(root, "proj", "gone.c") + "\n")
        rc, out3, err = run(["--print-commands"] + cc + ["engine"], env_for(root))
        check("engine: a listed source that does not exist fails with a message",
              rc != 0 and "do not exist" in err and "gone.c" in err, err)
        os.rename(os.path.join(root, "wr", "ir", "LabTwo.c.off"), os.path.join(root, "wr", "ir", "LabTwo.c"))
        lines = open(os.path.join(root, "wr", "core-c-files.txt")).read().splitlines()[:-1]
        open(os.path.join(root, "wr", "core-c-files.txt"), "w").write("\n".join(lines) + "\n")
        os.rename(os.path.join(root, "wr", "native-extra-c-files.txt"), os.path.join(root, "wr", "x.txt"))
        rc, out4, err = run(["--print-commands"] + cc + ["engine"], env_for(root))
        check("engine: a missing list file fails with a message", rc != 0 and "native-extra-c-files.txt" in err, err)
        os.rename(os.path.join(root, "wr", "x.txt"), os.path.join(root, "wr", "native-extra-c-files.txt"))

        # stamps: the inputs check, in process, on the engine objects built in (i) with -O1
        spec2 = importlib.util.spec_from_file_location("bdl2", os.path.join(HERE, "build_device_lib.py"))
        lib2 = importlib.util.module_from_spec(spec2)
        spec2.loader.exec_module(lib2)
        saved = dict(os.environ)
        try:
            for k in list(os.environ):
                if k.startswith("BUBBLEPOP_"):
                    del os.environ[k]
            os.environ.update(inc_env)
            os.environ["BUBBLEPOP_OPT"] = "-O1"
            ns = type("A", (), dict(sdk="iphoneos", print_commands=False, jobs=1, audio="device",
                                    compile_commands=None, web_render_dir=wr))
            ctx2 = lib2.Ctx(ns)
            lib2.all_object_sets = lambda c, g: [(c.dirs["engine_obj"], lib2.engine_units(c, g))]
            try:
                lib2.check_stamps(ctx2)
                same = True
            except lib2.Fail as e:
                same = str(e)
            check("inputs check: objects built with the current flags pass", same is True, str(same))
            os.environ["BUBBLEPOP_OPT"] = "-O3"
            try:
                lib2.check_stamps(lib2.Ctx(ns))
                msg = ""
            except lib2.Fail as e:
                msg = str(e)
            check("inputs check: objects built with other flags fail with the message",
                  "objects were built with other flags: run the steps again" in msg, msg)
            os.environ["BUBBLEPOP_OPT"] = "-O1"
            info = lib2.build_info(lib2.Ctx(ns))
            check("build-info: objectFlags read from the stamps (engine -O1)",
                  "-O1" in info["objectFlags"]["engine"].get("leanC", []) and "-O3" not in info["objectFlags"]["engine"]["leanC"],
                  str(info["objectFlags"]["engine"])[:200])
        finally:
            os.environ.clear()
            os.environ.update(saved)

        # Mutations: each check must see the failure it looks for.
        cmds = compile_commands(outs["iphoneos"])
        check("mutation: removing -fwrapv makes check (b) fail", bool(bad_wrapv(mutate_drop(cmds, "-fwrapv"))))
        check("mutation: removing -DNDEBUG makes check (a) fail", bool(bad_opt(mutate_drop(cmds, "-DNDEBUG"))))
        check("mutation: removing -ffp-contract=off makes check (a) fail",
              bool(bad_opt(mutate_drop(cmds, "-ffp-contract=off"))))
        check("mutation: removing the heartbeat define makes check (c) fail",
              bool(bad_heartbeat(mutate_drop(cmds, "-Dlean_inc_heartbeat=foafnaut_no_heartbeat"))))
        wrong_target = [[("arm64-apple-ios18.0-simulator" if x == "arm64-apple-ios18.0" else x) for x in w] for w in cmds]
        check("mutation: a wrong triple makes check (d) fail",
              any(target_of(w) != "arm64-apple-ios18.0" for w in wrong_target))
    n_fail = RESULTS.count(False)
    print("%d pass, %d fail (out of %d)" % (RESULTS.count(True), n_fail, len(RESULTS)))
    sys.exit(1 if n_fail else 0)


if __name__ == "__main__":
    main()
