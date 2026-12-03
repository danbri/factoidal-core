#!/usr/bin/env python3
"""Build the Foafnaut engine for an iPhone (device or Simulator) from one set of flags.

Run it through tools/ios/build-device.sh. Written on Linux; not yet run on a Mac.

Every compiler flag of every step is defined in the function `flag_groups` below, and
nowhere else. Every step is restartable and incremental: a C or C++ file is compiled again
only when its object is older than the source, or when the command line of that object
differs from the one recorded in `flags-stamp.json` beside the objects.

Flags taken from `leanc --print-cflags` (Lean v4.33.1, Linux toolchain) for all C that Lean
generates and for the hand-written C of the engine:
  taken: -I <toolchain>/include (headers; the file lean.h is the same on every target)
         -ffp-contract=off      (bit-exact floating point, as the reference build)
         -fdata-sections -ffunction-sections (the linker removes unused functions)
         -fPIC -fvisibility=hidden (as the reference build)
  left:  -fstack-clash-protection (stack probing for Linux; Apple clang ignores it on Darwin)
Flags that the reference build adds to leanc: -O3 -DNDEBUG (taken; level may be lowered with
BUBBLEPOP_OPT), the heartbeat removal (taken for the engine's Lean C), -fwrapv (taken; leanc
does not set it, Lake does not, but Lean's C relies on wrapping signed arithmetic, and the
2026-12-02 device build without it was a defect).
Flags left from the compile-commands of the native build: -pthread (part of libSystem on
Apple), -flto* (the link of the app does not use bitcode), -include and
-Dlean_inc_heartbeat (replaced by the canonical pair below), -O*, -target, -isysroot.
Flags of the runtime C++ are those of the 2026-12-02 reference script, with the level of
BUBBLEPOP_OPT in place of -O2.
"""
import argparse
import datetime
import hashlib
import json
import os
import shlex
import shutil
import subprocess
import sys
import threading
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
LAB = os.path.join(REPO, "labs", "demos", "foafnaut")
LEAN_PROJECT = os.path.join(REPO, "formal", "lean4")
DEPLOYMENT = "18.0"
DEFAULT_OPT = "-O3"
MIMALLOC_TAG = "v2.2.7"   # the version lean4 v4.33.x pins (formal/lean4/Wasm/build-wasm.sh)
LIBUV_TAG = "v1.48.0"     # the version lean4 pins (labs/demos/foafnaut/build-leanrt-no-gmp.sh)
BUNDLE_ID = "org.factoidal.foafnaut.ios-view-probe"
RUNTIME_UNITS = ("debug thread mpz utf8 object apply exception interrupt memory stackinfo "
                 "compact init_module io hash byteslice platform alloc allocprof sharecommon "
                 "stack_overflow process object_ref mpn mutex libuv uv/net_addr uv/event_loop "
                 "uv/timer uv/tcp uv/udp uv/dns uv/system uv/signal openssl").split()
# Per-unit defines of the runtime, as in the 2026-12-02 reference script.
RUNTIME_UNIT_DEFINES = {"debug": ["-DLEAN_WINDOWS"], "openssl": ["-DLEAN_EMSCRIPTEN"]}
MIMALLOC_DEFINES = ["-DMI_SHARED_LIB", "-DMI_SHARED_LIB_EXPORT", "-DMI_WIN_NOREDIRECT",
                    "-DMI_SECURE=0", "-Wno-unused-function"]
STEPS_BUILD = ["fetch", "core-c", "runtime", "libuv", "core", "engine", "inputs", "app"]
STEPS_ALL = STEPS_BUILD + ["install", "console"]
CSTR_DEFINE = "-Dlean_cstr_to_nat=lean_cstr_to_nat_big"


class Fail(Exception):
    pass


def shq(word):
    """Quote one word for display. A word with $( ... ) keeps its substitution."""
    if "$(" in word or word.startswith("$"):
        return '"' + word.replace('"', '\\"') + '"'
    return shlex.quote(word)


def fmt(cmd):
    return " ".join(shq(w) for w in cmd)


class Ctx:
    def __init__(self, args):
        self.sdk = args.sdk
        self.print_only = args.print_commands
        self.jobs = args.jobs
        self.audio = args.audio
        self.env = os.environ
        self.simulator = args.sdk == "iphonesimulator"
        self.triple = "arm64-apple-ios%s%s" % (DEPLOYMENT, "-simulator" if self.simulator else "")
        self.rust_target = "aarch64-apple-ios-sim" if self.simulator else "aarch64-apple-ios"
        self.opt = self.env.get("BUBBLEPOP_OPT") or DEFAULT_OPT
        if self.opt not in ("-O0", "-O1", "-O2", "-O3", "-Os", "-Oz", "-Ofast"):
            raise Fail("BUBBLEPOP_OPT must be one of -O0 -O1 -O2 -O3 -Os -Oz -Ofast, not %r" % self.opt)
        self.quick = self.opt != DEFAULT_OPT
        tmp = self.env.get("TMPDIR") or "/tmp"
        self.work = os.path.abspath(self.env.get("BUBBLEPOP_WORK") or
                                    os.path.join(tmp, "bubblepop-ios-build", self.sdk))
        self.compile_commands = args.compile_commands or os.path.join(
            LAB, ".build", "web-render", "compile-commands.txt")
        self.override = self.env.get("BUBBLEPOP_CC_OVERRIDE")   # test-only hook
        d = lambda *p: os.path.join(self.work, *p)
        self.dirs = dict(src=d("src"), core_c=d("core-c"), time_c=d("time-c"),
                         time_stage=d("time-stage"), core_obj=d("core-obj"),
                         time_obj=d("time-obj"), rt_obj=d("rt-obj"), gen=d("rt-gen"),
                         lib=d("lib"), engine_obj=d("engine-obj"), inputs=d("inputs"),
                         derived=d("derived"), uv_build=d("libuv-build"))
        # BUBBLEPOP_CSTR_FAST_FILE is a test-only hook: the path of the lean_cstr_to_nat fast file.
        self.fast_file = self.env.get("BUBBLEPOP_CSTR_FAST_FILE") or os.path.join(LAB, "leanrt_cstr_fast.cpp")
        self.cstr_fast = os.path.isfile(self.fast_file)
        self._sdkpath = None
        self._prefix = None

    # --- values that need Xcode or Lean; placeholders in --print-commands mode ---------
    def sdkpath(self):
        if self.print_only:
            return "$(xcrun --sdk %s --show-sdk-path)" % self.sdk
        if self._sdkpath is None:
            if self.override:
                self._sdkpath = self.env.get("BUBBLEPOP_SDKPATH_OVERRIDE", "/sdk")
            else:
                self._sdkpath = run_out(["xcrun", "--sdk", self.sdk, "--show-sdk-path"])
        return self._sdkpath

    def prefix(self):
        """Lean toolchain prefix (the directory that holds bin, include, lib, src)."""
        if self.env.get("BUBBLEPOP_LEAN_PREFIX"):
            return self.env["BUBBLEPOP_LEAN_PREFIX"]
        if self.print_only:
            return "$(lean --print-prefix)"
        if self._prefix is None:
            self._prefix = run_out(["lean", "--print-prefix"], cwd=LEAN_PROJECT)
        return self._prefix

    def lean_include(self):
        return self.prefix() + "/include"

    def cc(self, plus=False):
        if self.override:
            return shlex.split(self.override)
        return ["xcrun", "--sdk", self.sdk, "clang++" if plus else "clang"]

    def archiver(self):
        if self.override:
            return ["ar", "rcs"]
        return ["xcrun", "libtool", "-static", "-o"]

    def lean_src(self):
        return self.env.get("BUBBLEPOP_LEAN_SRC") or os.path.join(self.dirs["src"], "lean4", "src")

    def mimalloc_src(self):
        return self.env.get("BUBBLEPOP_MIMALLOC_SRC") or os.path.join(self.dirs["src"], "mimalloc")

    def libuv_src(self):
        return self.env.get("BUBBLEPOP_LIBUV_SRC") or os.path.join(self.dirs["src"], "libuv")

    def libuv_archive(self):
        return self.env.get("BUBBLEPOP_LIBUV") or os.path.join(self.dirs["lib"], "libuv.a")

    def lean_tag(self):
        text = open(os.path.join(LEAN_PROJECT, "lean-toolchain")).read().strip()
        return text.split(":")[-1]


def run_out(cmd, cwd=None):
    r = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    if r.returncode:
        raise Fail("command failed: %s\n%s%s" % (fmt(cmd), r.stdout, r.stderr))
    return r.stdout.strip()


# ---------------------------------------------------------------------------------------
# THE flag definitions. Nothing outside this function names an optimisation level, -fwrapv,
# -ffp-contract, a define of the runtime or the heartbeat flags.
# ---------------------------------------------------------------------------------------
def flag_groups(ctx):
    target = ["-target", ctx.triple, "-isysroot", ctx.sdkpath()]
    lean_c = target + [ctx.opt, "-DNDEBUG", "-fwrapv", "-ffp-contract=off",
                       "-I", ctx.lean_include(), "-fdata-sections", "-ffunction-sections",
                       "-fPIC", "-fvisibility=hidden", "-w"]
    heartbeat = ["-include", os.path.join(LAB, "lean_no_heartbeat.h"),
                 "-Dlean_inc_heartbeat=foafnaut_no_heartbeat"]
    src = ctx.lean_src()
    runtime = (["-std=c++20", ctx.opt, "-DNDEBUG", "-DLEAN_MULTI_THREAD", "-DLEAN_EXPORTING",
                '-DLEAN_BUILD_TYPE="Release"', "-ffp-contract=off", "-fvisibility=hidden",
                "-fvisibility-inlines-hidden", "-fPIC", "-ftls-model=local-exec"] + target +
               ["-I", ctx.lean_include(), "-I", src + "/include", "-I", src, "-I", src + "/runtime",
                "-I", ctx.mimalloc_src() + "/include", "-I", ctx.libuv_src() + "/include",
                "-I", ctx.dirs["gen"]])
    return {
        "leanC": lean_c,                       # Init, Std, Std.Time, engine Lean C
        "handWrittenC": list(lean_c),          # HACL*, shims, audio sink: the same flags
        "heartbeat": heartbeat,                # added to the engine's Lean C only
        "runtimeCxx": runtime,                 # Lean runtime C++ and mimalloc
        "audioNoDevice": ["-DL4_AUDIO_NO_DEVICE"],   # audio_sink.c with --audio none only
        "cstrToNat": [CSTR_DEFINE],            # object.cpp when the fast path is in the checkout
    }


# ---------------------------------------------------------------------------------------
class Unit:
    def __init__(self, src, obj, cmd, kind="c"):
        self.src, self.obj, self.cmd, self.kind = src, obj, cmd, kind

    def digest(self):
        return hashlib.sha256("\0".join(self.cmd).encode()).hexdigest()


def mtime(path):
    return os.stat(path).st_mtime


def load_stamp(objdir):
    try:
        return json.load(open(os.path.join(objdir, "flags-stamp.json")))
    except (OSError, ValueError):
        return {}


def save_stamp(objdir, stamp):
    os.makedirs(objdir, exist_ok=True)
    tmp = os.path.join(objdir, "flags-stamp.json.tmp")
    with open(tmp, "w") as f:
        json.dump(stamp, f, indent=0, sort_keys=True)
    os.replace(tmp, os.path.join(objdir, "flags-stamp.json"))


def compile_units(ctx, units, objdir, label):
    """Compile the units that are out of date, largest source first. Return the object list."""
    if ctx.print_only:
        for u in units:
            print(fmt(u.cmd))
        return [u.obj for u in units]
    os.makedirs(objdir, exist_ok=True)
    stamp = load_stamp(objdir)
    todo = []
    for u in units:
        key = os.path.basename(u.obj)
        fresh = (os.path.exists(u.obj) and mtime(u.obj) >= mtime(u.src)
                 and stamp.get(key) == u.digest())
        if not fresh:
            todo.append(u)
    todo.sort(key=lambda u: -os.path.getsize(u.src))
    print("%s: %d to compile, %d current (of %d)" % (label, len(todo), len(units) - len(todo), len(units)),
          flush=True)
    lock = threading.Lock()
    failed = []

    def one(u):
        r = subprocess.run(u.cmd, capture_output=True, text=True)
        with lock:
            if r.returncode:
                failed.append(u.src)
                print("FAIL %s\n%s%s" % (u.src, r.stdout, r.stderr[-4000:]), flush=True)
            else:
                stamp[os.path.basename(u.obj)] = u.digest()
                print("CC %s" % u.src, flush=True)

    with ThreadPoolExecutor(max(1, ctx.jobs)) as pool:
        list(pool.map(one, todo))
    # Drop stamps of objects that are no longer in the list, then record what succeeded.
    names = set(os.path.basename(u.obj) for u in units)
    for k in list(stamp):
        if k not in names:
            del stamp[k]
    save_stamp(objdir, stamp)
    if failed:
        raise Fail("%s: %d compile(s) failed: %s" % (label, len(failed), ", ".join(failed[:5])))
    return [u.obj for u in units]


def archive(ctx, objs, out):
    cmd = ctx.archiver() + [out] + objs
    if ctx.print_only:
        print(fmt(cmd))
        return
    os.makedirs(os.path.dirname(out), exist_ok=True)
    if os.path.exists(out):
        os.remove(out)
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode:
        raise Fail("archive failed: %s\n%s%s" % (out, r.stdout, r.stderr))
    print("archive %s (%d objects)" % (out, len(objs)))


def run_cmd(ctx, cmd, cwd=None, stdout_path=None):
    if ctx.print_only:
        print(fmt(cmd) + (" > %s" % shq(stdout_path) if stdout_path else ""))
        return
    print("+ " + fmt(cmd), flush=True)
    if stdout_path:
        with open(stdout_path, "w") as f:
            r = subprocess.run(cmd, cwd=cwd, stdout=f)
    else:
        r = subprocess.run(cmd, cwd=cwd)
    if r.returncode:
        raise Fail("command failed (exit %d): %s" % (r.returncode, fmt(cmd)))


def list_c(ctx, directory, suffix=".c"):
    files = []
    if os.path.isdir(directory):
        files = sorted(os.path.join(directory, f) for f in os.listdir(directory) if f.endswith(suffix))
    if not files and ctx.print_only:
        files = [os.path.join(directory, "NAME" + suffix)]
    return files


def c_units(ctx, files, objdir, groups, lean=True):
    units = []
    for f in files:
        obj = os.path.join(objdir, os.path.basename(f)[:-2] + ".o")
        cmd = ctx.cc() + groups["leanC"] + ["-c", f, "-o", obj]
        units.append(Unit(f, obj, cmd))
    return units


# --- steps -------------------------------------------------------------------------------
def step_fetch(ctx):
    d = ctx.dirs["src"]
    print("# fetch: sources that the environment variables do not name")
    if not ctx.env.get("BUBBLEPOP_LEAN_SRC"):
        target = os.path.join(d, "lean4")
        if ctx.print_only or not os.path.isdir(os.path.join(ctx.lean_src(), "runtime")):
            run_cmd(ctx, ["git", "clone", "--filter=blob:none", "--sparse", "--depth", "1",
                          "--branch", ctx.lean_tag(),
                          "https://github.com/leanprover/lean4", target])
            run_cmd(ctx, ["git", "-C", target, "sparse-checkout", "set",
                          "src/runtime", "src/include", "src/util"])
    if not ctx.env.get("BUBBLEPOP_MIMALLOC_SRC"):
        if ctx.print_only or not os.path.isdir(ctx.mimalloc_src()):
            run_cmd(ctx, ["git", "clone", "--depth", "1", "--branch", MIMALLOC_TAG,
                          "https://github.com/microsoft/mimalloc", ctx.mimalloc_src()])
    if not ctx.env.get("BUBBLEPOP_LIBUV_SRC"):
        if ctx.print_only or not os.path.isdir(ctx.libuv_src()):
            run_cmd(ctx, ["git", "clone", "--depth", "1", "--branch", LIBUV_TAG,
                          "https://github.com/libuv/libuv", ctx.libuv_src()])


def lean_gen_cmd(ctx, src_root, out, lean_file):
    return [ctx.prefix() + "/bin/lean", "-R", src_root, "-c", out, lean_file]


def step_core_c(ctx):
    """Init, Std and Std.Time C from the toolchain's own sources (method of build-wasm.sh)."""
    tc_src = ctx.prefix() + "/src/lean"
    core_c, time_c, stage = ctx.dirs["core_c"], ctx.dirs["time_c"], ctx.dirs["time_stage"]
    closure = os.path.join(REPO, "tools", "lean-wasm-runtime-closure.py")
    if ctx.print_only:
        print("# core-c: LEAN_PATH=%s/lib/lean; one command per module of Init and of Std.Data, "
              "Std.Classes, Std.Do" % ctx.prefix())
        print(fmt(lean_gen_cmd(ctx, tc_src, core_c + "/NAME.c", tc_src + "/Init/NAME.lean")))
        print(fmt(["python3", closure, "--toolchain", ctx.prefix(), "--c-dir", core_c, "Lean.Data.Json"]))
        print("# time-c: the same tool from the root Std.Time, in a copy of core-c; new files go to time-c")
        print(fmt(["python3", closure, "--toolchain", ctx.prefix(), "--c-dir", stage, "Std.Time"]))
        return
    tag = ctx.lean_tag()
    prefix = ctx.prefix()
    tc_src = prefix + "/src/lean"
    if not os.path.isdir(tc_src + "/Init"):
        raise Fail("the toolchain does not ship its core sources at %s" % tc_src)
    marker = os.path.join(core_c, ".toolchain")
    old = open(marker).read().strip() if os.path.exists(marker) else tag
    if old != tag:   # C made by another toolchain version must not be reused
        shutil.rmtree(core_c)
        shutil.rmtree(time_c, ignore_errors=True)
        shutil.rmtree(stage, ignore_errors=True)
    os.makedirs(core_c, exist_ok=True)
    with open(marker, "w") as f:
        f.write(tag + "\n")
    env = dict(os.environ, LEAN_PATH=prefix + "/lib/lean")
    files = [tc_src + "/Init.lean"]
    for top in ("Init", "Std/Data", "Std/Classes", "Std/Do"):
        for root, _dirs, names in os.walk(os.path.join(tc_src, top)):
            files += [os.path.join(root, n) for n in names if n.endswith(".lean")]
    failed = []

    def gen(f):
        out = os.path.join(core_c, os.path.relpath(f, tc_src).replace(os.sep, "_")[:-5] + ".c")
        if os.path.exists(out) and os.path.getsize(out) > 0:
            return
        # The toolchain's own lean binary, not the elan shim (build-wasm.sh, step 3).
        r = subprocess.run(lean_gen_cmd(ctx, tc_src, out, f), env=env, capture_output=True, text=True)
        if r.returncode:
            failed.append(f)
            if os.path.exists(out):
                os.remove(out)
    with ThreadPoolExecutor(max(1, ctx.jobs)) as pool:
        list(pool.map(gen, files))
    if failed:
        raise Fail("C generation failed for %d module(s), first: %s" % (len(failed), failed[0]))
    run_cmd(ctx, ["python3", closure, "--toolchain", prefix, "--c-dir", core_c, "Lean.Data.Json"])
    # Std.Time: closure in a copy of core-c; the files that core-c does not hold are the time set.
    os.makedirs(stage, exist_ok=True)
    for n in os.listdir(core_c):
        if n.endswith(".c") and not os.path.exists(os.path.join(stage, n)):
            shutil.copy2(os.path.join(core_c, n), os.path.join(stage, n))
    run_cmd(ctx, ["python3", closure, "--toolchain", prefix, "--c-dir", stage, "Std.Time"])
    os.makedirs(time_c, exist_ok=True)
    core_names = set(n for n in os.listdir(core_c) if n.endswith(".c"))
    count = 0
    for n in sorted(os.listdir(stage)):
        if n.endswith(".c") and n not in core_names:
            shutil.copy2(os.path.join(stage, n), os.path.join(time_c, n))
            count += 1
    print("core C files: %d; Std.Time C files: %d" % (len(core_names), count))


def runtime_units(ctx, groups):
    src = ctx.lean_src()
    units = []
    od = ctx.dirs["rt_obj"]
    for u in RUNTIME_UNITS:
        s = "%s/runtime/%s.cpp" % (src, u)
        extra = list(RUNTIME_UNIT_DEFINES.get(u, []))
        if u == "object" and ctx.cstr_fast:
            extra += groups["cstrToNat"]
        obj = os.path.join(od, u.replace("/", "_") + ".o")
        units.append(Unit(s, obj, ctx.cc(True) + groups["runtimeCxx"] + extra + ["-c", s, "-o", obj], "cxx"))
    if ctx.cstr_fast:
        obj = os.path.join(od, "leanrt_cstr_fast.o")
        units.append(Unit(ctx.fast_file, obj,
                          ctx.cc(True) + groups["runtimeCxx"] + ["-c", ctx.fast_file, "-o", obj], "cxx"))
    mi = ctx.mimalloc_src() + "/src/static.c"
    obj = os.path.join(od, "mimalloc.o")
    units.append(Unit(mi, obj, ctx.cc(True) + groups["runtimeCxx"] + MIMALLOC_DEFINES +
                      ["-x", "c++", "-c", mi, "-o", obj], "cxx"))
    return units


def step_runtime(ctx):
    groups = flag_groups(ctx)
    if not ctx.cstr_fast:
        print("lean_cstr_to_nat fast path: not in this checkout")
    gen = ctx.dirs["gen"]
    if ctx.print_only:
        print("# write %s/githash.h" % gen)
    else:
        src = ctx.lean_src()
        if not os.path.isdir(src + "/runtime"):
            raise Fail("Lean runtime sources not found at %s: set BUBBLEPOP_LEAN_SRC or run the fetch step" % src)
        for what, p in (("mimalloc", ctx.mimalloc_src() + "/src/static.c"),
                        ("libuv headers", ctx.libuv_src() + "/include/uv.h")):
            if not os.path.exists(p):
                raise Fail("%s not found (%s): set the BUBBLEPOP_*_SRC variable or run the fetch step" % (what, p))
        os.makedirs(gen, exist_ok=True)
        githash = run_out([ctx.prefix() + "/bin/lean", "--githash"]) if not ctx.override else "test"
        with open(os.path.join(gen, "githash.h"), "w") as f:
            f.write('#pragma once\n#define LEAN_GITHASH "%s"\n' % githash)
    objs = compile_units(ctx, runtime_units(ctx, groups), ctx.dirs["rt_obj"], "runtime")
    archive(ctx, objs, os.path.join(ctx.dirs["lib"], "libleanrt.a"))


def step_libuv(ctx):
    if ctx.env.get("BUBBLEPOP_LIBUV"):
        print("libuv: BUBBLEPOP_LIBUV is set (%s); step skipped" % ctx.env["BUBBLEPOP_LIBUV"])
        return
    print("# libuv: NOT YET RUN ON A MAC (standard CMake cross build for iOS, written on Linux)")
    b = ctx.dirs["uv_build"]
    cfl = "%s -DNDEBUG -ffp-contract=off" % ctx.opt
    run_cmd(ctx, ["cmake", "-S", ctx.libuv_src(), "-B", b, "-DCMAKE_SYSTEM_NAME=iOS",
                  "-DCMAKE_OSX_SYSROOT=" + ctx.sdk, "-DCMAKE_OSX_ARCHITECTURES=arm64",
                  "-DCMAKE_OSX_DEPLOYMENT_TARGET=" + DEPLOYMENT, "-DCMAKE_BUILD_TYPE=Release",
                  "-DCMAKE_C_FLAGS_RELEASE=" + cfl, "-DLIBUV_BUILD_SHARED=OFF",
                  "-DLIBUV_BUILD_TESTS=OFF", "-DLIBUV_BUILD_BENCH=OFF"])
    run_cmd(ctx, ["cmake", "--build", b, "--config", "Release", "--parallel", str(ctx.jobs)])
    if ctx.print_only:
        print(fmt(["cp", b + "/libuv.a", ctx.libuv_archive()]))
    else:
        os.makedirs(ctx.dirs["lib"], exist_ok=True)
        for cand in (b + "/libuv.a", b + "/Release/libuv.a"):
            if os.path.exists(cand):
                shutil.copy2(cand, ctx.libuv_archive())
                print("libuv archive: " + ctx.libuv_archive())
                return
        raise Fail("libuv.a not found under %s after the CMake build" % b)


def step_core(ctx):
    groups = flag_groups(ctx)
    for name, cdir, odir, lib in (("core", "core_c", "core_obj", "liblean_core.a"),
                                  ("time", "time_c", "time_obj", "liblean_time.a")):
        files = list_c(ctx, ctx.dirs[cdir])
        if not files:
            raise Fail("no C files in %s: run the core-c step" % ctx.dirs[cdir])
        objs = compile_units(ctx, c_units(ctx, files, ctx.dirs[odir], groups), ctx.dirs[odir], name)
        archive(ctx, objs, os.path.join(ctx.dirs["lib"], lib))


def engine_units(ctx, groups):
    if not os.path.exists(ctx.compile_commands):
        raise Fail("%s not found: run labs/demos/foafnaut/build-web-render.sh --native in this checkout "
                   "(or pass --compile-commands FILE)" % ctx.compile_commands)
    units = []
    seen = set()
    drop_pairs = ("-c", "-o", "-include", "-target", "-isysroot")
    drop_single = ("-pthread", "-fstack-clash-protection")
    for line in open(ctx.compile_commands):
        words = shlex.split(line)
        if not words:
            continue
        src = words[words.index("-c") + 1]
        obj = os.path.join(ctx.dirs["engine_obj"], os.path.basename(words[words.index("-o") + 1]))
        lean_c = (os.path.basename(words[0]) == "leanc"
                  or any(w.startswith("-Dlean_inc_heartbeat=") for w in words))
        keep, skip = [], False
        for w in words[1:]:
            if skip:
                skip = False
            elif w in drop_pairs:
                skip = True
            elif (w.startswith("-O") or w.startswith("-flto") or w in drop_single
                  or w.startswith("-Dlean_inc_heartbeat=")):
                continue
            else:
                keep.append(w)
        cmd = ctx.cc() + groups["leanC" if lean_c else "handWrittenC"]
        if lean_c:
            cmd += groups["heartbeat"]
        if os.path.basename(src) == "audio_sink.c" and ctx.audio == "none":
            cmd += groups["audioNoDevice"]
        cmd += keep + ["-c", src, "-o", obj]
        seen.add(os.path.basename(src))
        units.append(Unit(src, obj, cmd))
    # The C entry points of the engine (web_session_new and others) are in this shim; the
    # compile log of the native build does not list it.
    shim = os.path.join(LAB, "web_render_shim.c")
    if "web_render_shim.c" not in seen:
        obj = os.path.join(ctx.dirs["engine_obj"], "web_render_shim.o")
        units.append(Unit(shim, obj, ctx.cc() + groups["handWrittenC"] + ["-c", shim, "-o", obj]))
    return units


def step_engine(ctx):
    groups = flag_groups(ctx)
    print("# engine: audio mode %s" % ctx.audio)
    units = engine_units(ctx, groups)
    objs = compile_units(ctx, units, ctx.dirs["engine_obj"], "engine")
    archive(ctx, objs, os.path.join(ctx.dirs["lib"], "libweb_render.a"))


def build_info(ctx):
    groups = flag_groups(ctx)

    def git(*a):
        r = subprocess.run(["git", "-C", REPO] + list(a), capture_output=True, text=True)
        return r.stdout.strip() if r.returncode == 0 else "unknown"
    sdk_version = "unknown"
    lean_version = "unknown"
    if not ctx.override:
        r = subprocess.run(["xcrun", "--sdk", ctx.sdk, "--show-sdk-version"], capture_output=True, text=True)
        sdk_version = r.stdout.strip() or "unknown"
        r = subprocess.run([ctx.prefix() + "/bin/lean", "--version"], capture_output=True, text=True)
        lean_version = r.stdout.strip() or "unknown"
    return {
        "sourceCommit": git("rev-parse", "HEAD"),
        "sourceDirty": bool(git("status", "--porcelain", "--untracked-files=no")),
        "toolchain": ctx.lean_tag(),
        "leanVersion": lean_version,
        "sdk": ctx.sdk,
        "sdkVersion": sdk_version,
        "triple": ctx.triple,
        "opt": ctx.opt,
        "quickCheck": ctx.quick,
        "audio": ctx.audio,
        "cstrToNatFast": ctx.cstr_fast,
        "date": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "flags": {k: v for k, v in groups.items()},
        "note": "Flags of the engine C are the listed groups plus the include and define words "
                "of each command of the native build's compile-commands.txt.",
    }


def step_inputs(ctx):
    out = ctx.dirs["inputs"]
    lib = ctx.dirs["lib"]
    env = dict(os.environ)
    first = ctx.env.get("BUBBLEPOP_FIRST_PAGE")
    if not first and not ctx.print_only:
        raise Fail("BUBBLEPOP_FIRST_PAGE is not set: give the path of the first page (HTML file)")
    env.update({
        "BUBBLEPOP_FIRST_PAGE": first or "$BUBBLEPOP_FIRST_PAGE",
        "BUBBLEPOP_RENDERER": lib + "/libweb_render.a",
        "BUBBLEPOP_STD_TIME": lib + "/liblean_time.a",
        "BUBBLEPOP_LEAN_CORE": lib + "/liblean_core.a",
        "BUBBLEPOP_LEAN_RT": lib + "/libleanrt.a",
        "BUBBLEPOP_LIBUV": ctx.libuv_archive(),
        "BUBBLEPOP_RUST_TARGET": ctx.rust_target,
    })
    cmd = [os.path.join(HERE, "signing", "prepare-inputs.sh"), out]
    if ctx.print_only:
        print("# env: " + " ".join("%s=%s" % (k, shq(env[k])) for k in sorted(env) if k.startswith("BUBBLEPOP_")
                                   and k in ("BUBBLEPOP_RENDERER", "BUBBLEPOP_STD_TIME", "BUBBLEPOP_LEAN_CORE",
                                             "BUBBLEPOP_LEAN_RT", "BUBBLEPOP_LIBUV", "BUBBLEPOP_RUST_TARGET")))
        print(fmt(cmd))
        print("# write %s/build-info.json" % out)
        return
    print("+ " + fmt(cmd), flush=True)
    r = subprocess.run(cmd, env=env)
    if r.returncode:
        raise Fail("prepare-inputs.sh failed (exit %d)" % r.returncode)
    with open(os.path.join(out, "build-info.json"), "w") as f:
        json.dump(build_info(ctx), f, indent=2, sort_keys=True)
        f.write("\n")
    print("wrote %s/build-info.json" % out)


def app_path(ctx):
    plat = "Release-iphonesimulator" if ctx.simulator else "Release-iphoneos"
    return os.path.join(ctx.dirs["derived"], "Build", "Products", plat, "BubblePopView.app")


def step_app(ctx):
    cmd = ["xcodebuild", "-project", os.path.join(HERE, "signing", "BubblePopView.xcodeproj"),
           "-scheme", "BubblePopView", "-configuration", "Release", "-destination",
           "generic/platform=iOS Simulator" if ctx.simulator else "generic/platform=iOS",
           "-derivedDataPath", ctx.dirs["derived"]]
    if ctx.simulator:
        cmd += ["CODE_SIGNING_ALLOWED=NO"]
    else:
        # The signing team is chosen in the developer's own Xcode settings; none is set here.
        cmd += ["-allowProvisioningUpdates"]
    cmd += ["BUBBLEPOP_INPUTS=" + ctx.dirs["inputs"], "build"]
    run_cmd(ctx, cmd)
    print("app: " + app_path(ctx))


def need_device(ctx):
    dev = ctx.env.get("BUBBLEPOP_DEVICE")
    if not dev:
        raise Fail("BUBBLEPOP_DEVICE is not set. Set it to the name or identifier of the device "
                   "(see: xcrun devicectl list devices).")
    return dev


def step_install(ctx):
    dev = need_device(ctx)
    run_cmd(ctx, ["xcrun", "devicectl", "device", "install", "app", "--device", dev, app_path(ctx)])


def step_console(ctx, seconds):
    dev = need_device(ctx)
    print("console: this step restarts the app on the device (--terminate-existing).")
    cmd = ["xcrun", "devicectl", "device", "process", "launch", "--console", "--terminate-existing",
           "--device", dev, BUNDLE_ID]
    path = os.path.join(ctx.work, "console.txt")
    if ctx.print_only:
        print(fmt(cmd) + " > %s   # stopped after %d seconds" % (shq(path), seconds))
        return
    os.makedirs(ctx.work, exist_ok=True)
    print("+ " + fmt(cmd), flush=True)
    with open(path, "w") as f:
        try:
            subprocess.run(cmd, stdout=f, timeout=seconds)
        except subprocess.TimeoutExpired:
            pass
    print("console output: " + path)


def main(argv):
    p = argparse.ArgumentParser(prog="build-device.sh", add_help=True)
    p.add_argument("--sdk", default="iphoneos", choices=["iphoneos", "iphonesimulator"])
    p.add_argument("--print-commands", action="store_true")
    p.add_argument("--jobs", type=int, default=None)
    p.add_argument("--audio", default="device", choices=["device", "none"])
    p.add_argument("--compile-commands", default=None)
    p.add_argument("steps", nargs="+")
    args = p.parse_args(argv)
    if args.jobs is None:
        args.jobs = int(os.environ.get("BUBBLEPOP_JOBS") or 6)
    steps = []
    i = 0
    seconds = 90
    st = args.steps
    while i < len(st):
        s = st[i]
        if s == "all":
            steps += STEPS_BUILD
        elif s == "console":
            if i + 1 < len(st) and st[i + 1].isdigit():
                seconds = int(st[i + 1])
                i += 1
            steps.append("console")
        elif s in STEPS_ALL:
            steps.append(s)
        else:
            raise Fail("unknown step %r (steps: %s, all)" % (s, " ".join(STEPS_ALL)))
        i += 1
    ctx = Ctx(args)
    if ctx.quick:
        print("quick-check build: no speed number comes from it", flush=True)
    # Check the device early, so that a missing value stops before any work.
    if "install" in steps or "console" in steps:
        need_device(ctx)
    table = {"fetch": step_fetch, "core-c": step_core_c, "runtime": step_runtime,
             "libuv": step_libuv, "core": step_core, "engine": step_engine,
             "inputs": step_inputs, "app": step_app, "install": step_install}
    for s in steps:
        print("# step %s (sdk %s, %s)" % (s, ctx.sdk, ctx.triple), flush=True)
        if s == "console":
            step_console(ctx, seconds)
        else:
            table[s](ctx)


if __name__ == "__main__":
    try:
        main(sys.argv[1:])
    except Fail as e:
        print("build-device: " + str(e), file=sys.stderr)
        sys.exit(2)
