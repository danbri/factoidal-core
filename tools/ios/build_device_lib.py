#!/usr/bin/env python3
"""Build the Foafnaut engine for an iPhone (device or Simulator) from one set of flags.

Run it through tools/ios/build-device.sh. The runtime, libuv, core-c, core and engine steps ran on a Mac on 2026-12-03;
fetch, inputs, app, install and console are not yet run on a Mac.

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
Flags left (for the words of an optional compile-commands.txt): -pthread (part of libSystem on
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
# mimalloc v2.2.7 src/prim/unix/prim.c includes <mach/vm_statistics.h> only when TARGET_OS_OSX
# (its issue 879), so on iOS VM_MAKE_TAG is not defined, unix_mmap_fd returns -1 and every region
# that mimalloc maps has no user tag: mi_option_os_tag (BubblePopTagMimallocMemory) has no effect
# and the Lean heap is counted in "other". The forced include gives prim.c Apple's VM_MAKE_TAG.
# A change here rebuilds mimalloc.o and libleanrt.a (step runtime), not liblean_core.a.
MIMALLOC_DEFINES = ["-DMI_SHARED_LIB", "-DMI_SHARED_LIB_EXPORT", "-DMI_WIN_NOREDIRECT",
                    "-DMI_SECURE=0", "-Wno-unused-function", "-include", "mach/vm_statistics.h"]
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
        self.page_arg = getattr(args, "page", None)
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
        self.web_render_dir = os.path.abspath(args.web_render_dir or os.path.join(LAB, ".build", "web-render"))
        self.compile_commands = args.compile_commands   # optional: extra -I/-D words only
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

    # --- the three target-specific word lists of flag_groups; tools/android overrides them ---
    def target_flags(self):
        """Target and system root words of every compile."""
        return ["-target", self.triple, "-isysroot", self.sdkpath()]

    def tls_flags(self):
        """TLS model of the runtime C++: local-exec, because the runtime links into the app binary."""
        return ["-ftls-model=local-exec"]

    def mimalloc_defines(self):
        return list(MIMALLOC_DEFINES)

    def hand_c_defines(self, source):
        """Extra words for one hand-written C file of the engine (none on iOS)."""
        return []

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
    target = ctx.target_flags()
    lean_c = target + [ctx.opt, "-DNDEBUG", "-fwrapv", "-ffp-contract=off",
                       "-I", ctx.lean_include(), "-fdata-sections", "-ffunction-sections",
                       "-fPIC", "-fvisibility=hidden", "-w"]
    heartbeat = ["-include", os.path.join(LAB, "lean_no_heartbeat.h"),
                 "-Dlean_inc_heartbeat=foafnaut_no_heartbeat"]
    src = ctx.lean_src()
    runtime = (["-std=c++20", ctx.opt, "-DNDEBUG", "-DLEAN_MULTI_THREAD", "-DLEAN_EXPORTING",
                '-DLEAN_BUILD_TYPE="Release"', "-ffp-contract=off", "-fvisibility=hidden",
                "-fvisibility-inlines-hidden", "-fPIC"] + ctx.tls_flags() + target +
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


def read_stamp_file(objdir):
    """The whole stamp: {"flags": flag groups of the last run, "objects": {object: digest}}."""
    try:
        data = json.load(open(os.path.join(objdir, "flags-stamp.json")))
        if isinstance(data, dict) and isinstance(data.get("objects"), dict):
            return data
    except (OSError, ValueError):
        pass
    return {"flags": {}, "objects": {}}


def load_stamp(objdir):
    return read_stamp_file(objdir)["objects"]


def save_stamp(objdir, stamp, flags):
    os.makedirs(objdir, exist_ok=True)
    tmp = os.path.join(objdir, "flags-stamp.json.tmp")
    with open(tmp, "w") as f:
        json.dump({"flags": flags, "objects": stamp}, f, indent=0, sort_keys=True)
    os.replace(tmp, os.path.join(objdir, "flags-stamp.json"))


def compile_units(ctx, units, objdir, label, flags=None):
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
    save_stamp(objdir, stamp, flags if flags is not None else flag_groups(ctx))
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
        print(fmt(["python3", closure, "--toolchain", ctx.prefix(), "--c-dir", stage, "Std.Time",
                   "Std.Http.Protocol.H1"]))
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
    # Std.Http.Protocol.H1: the HTTP/1 codec that L4Factoidal.HTTP.ClientH1 imports (native
    # network, issue 1473). Its C goes into the same archive as Std.Time.
    run_cmd(ctx, ["python3", closure, "--toolchain", prefix, "--c-dir", stage, "Std.Time",
                  "Std.Http.Protocol.H1"])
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
    units.append(Unit(mi, obj, ctx.cc(True) + groups["runtimeCxx"] + ctx.mimalloc_defines() +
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
    print("# libuv: standard CMake cross build for iOS")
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


def read_list(path, what):
    if not os.path.isfile(path):
        raise Fail("%s not found (%s): run labs/demos/foafnaut/build-web-render.sh --native "
                   "in this checkout (it writes the list on every run), or give --web-render-dir" % (what, path))
    return [l.rstrip("\n") for l in open(path) if l.strip()]


def ir_object_name(path):
    """Core_<path under .lake/build/ir with / as _>.o, so that equal last names do not clash."""
    rel = path.split("/ir/", 1)[1] if "/ir/" in path else os.path.basename(path)
    return "Core_" + rel.replace("/", "_")[:-2] + ".o"


def extra_words(compile_commands):
    """Optional: -I/-D words per source file from a native compile-commands.txt."""
    out = {}
    if not compile_commands or not os.path.exists(compile_commands):
        return out
    for line in open(compile_commands):
        words = shlex.split(line)
        if not words or "-c" not in words:
            continue
        keep, skip = [], False
        for w in words[1:]:
            if skip:
                skip = False
            elif w in ("-c", "-o", "-include", "-target", "-isysroot"):
                skip = True
            elif (w.startswith("-O") or w.startswith("-flto") or w in ("-pthread", "-fstack-clash-protection")
                  or w.startswith("-Dlean_inc_heartbeat=")):
                continue
            else:
                keep.append(w)
        out[os.path.basename(words[words.index("-c") + 1])] = keep
    return out


def engine_sources(ctx):
    """The three source lists of the engine, from files that build-web-render.sh writes on every run.

    Returns (lean_library, lean_lab, hand_written); each item is (source, object name, words).
    """
    wr = ctx.web_render_dir
    lib = []
    for path in read_list(os.path.join(wr, "core-c-files.txt"), "list of the library's C files"):
        lib.append((path, ir_object_name(path), []))
    lab = []
    irdir = os.path.join(wr, "ir")
    if not os.path.isdir(irdir):
        raise Fail("%s not found: run labs/demos/foafnaut/build-web-render.sh --native" % irdir)
    for n in sorted(os.listdir(irdir)):
        if n.endswith(".c") and n != "WebRenderCLI.c":   # WebRenderCLI.c holds main
            lab.append((os.path.join(irdir, n), n[:-2] + ".o", []))
    hand = []
    for line in read_list(os.path.join(wr, "native-extra-c-files.txt"), "list of the hand-written C files"):
        f = line.split("\t")
        if f[0] == "lean":
            lib.append((f[1], ir_object_name(f[1]), []))
        elif f[0] == "hand":
            hand.append((f[1], "hacl_" + os.path.basename(f[1])[:-2] + ".o", f[2:]))
        else:
            raise Fail("native-extra-c-files.txt: unknown kind %r" % f[0])
    missing = [x[0] for x in lib + lab + hand if not os.path.isfile(x[0])]
    if missing:
        raise Fail("%d listed source file(s) do not exist, first: %s (build the sources again with "
                   "build-web-render.sh --native)" % (len(missing), missing[0]))
    names = [x[1] for x in lib + lab + hand]
    dup = sorted(set(n for n in names if names.count(n) > 1))
    if dup:
        raise Fail("object name used twice: %s" % dup[0])
    return lib, lab, hand


def engine_units(ctx, groups):
    lib, lab, hand = engine_sources(ctx)
    print("engine sources: %d Lean C of the library, %d Lean C of the lab, %d hand-written C"
          % (len(lib), len(lab), len(hand)))
    extra = extra_words(ctx.compile_commands)
    od = ctx.dirs["engine_obj"]
    units = []
    for src, name, _ in lib + lab:
        obj = os.path.join(od, name)
        units.append(Unit(src, obj, ctx.cc() + groups["leanC"] + groups["heartbeat"] + ["-c", src, "-o", obj]))
    for src, name, words in hand:
        obj = os.path.join(od, name)
        cmd = ctx.cc() + groups["handWrittenC"]
        if os.path.basename(src) == "audio_sink.c" and ctx.audio == "none":
            cmd += groups["audioNoDevice"]
        cmd += ctx.hand_c_defines(src)
        cmd += words + extra.get(os.path.basename(src), []) + ["-c", src, "-o", obj]
        units.append(Unit(src, obj, cmd))
    return units


def step_engine(ctx):
    groups = flag_groups(ctx)
    print("# engine: audio mode %s" % ctx.audio)
    units = engine_units(ctx, groups)
    objs = compile_units(ctx, units, ctx.dirs["engine_obj"], "engine")
    archive(ctx, objs, os.path.join(ctx.dirs["lib"], "libweb_render.a"))


def git_out(*a):
    r = subprocess.run(["git", "-C", REPO] + list(a), capture_output=True, text=True)
    return r.stdout.strip() if r.returncode == 0 else "unknown"


def source_commit(ctx):
    """(commit, dirty) of the source tree of this build: BUBBLEPOP_SOURCE_COMMIT when a plain
    tree names its commit (dirty then "unknown"), else git HEAD and the tracked-file status."""
    given = ctx.env.get("BUBBLEPOP_SOURCE_COMMIT")
    if given:
        return given, "unknown"
    return git_out("rev-parse", "HEAD"), bool(git_out("status", "--porcelain", "--untracked-files=no"))


def plist_commit(commit, dirty):
    """The value of the Info.plist key FoafnautSourceCommit: the full commit id, with "-dirty"
    appended when the tracked files differ from it (issue 1473, the Build line of Settings)."""
    return commit + ("-dirty" if dirty is True else "")


def build_info(ctx):
    groups = flag_groups(ctx)
    sdk_version = "unknown"
    lean_version = "unknown"
    if not ctx.override:
        r = subprocess.run(["xcrun", "--sdk", ctx.sdk, "--show-sdk-version"], capture_output=True, text=True)
        sdk_version = r.stdout.strip() or "unknown"
        r = subprocess.run([ctx.prefix() + "/bin/lean", "--version"], capture_output=True, text=True)
        lean_version = r.stdout.strip() or "unknown"
    # A build tree that is not a git checkout (tools/ios/phone.sh writes the files of one commit
    # into a plain directory) names its commit in BUBBLEPOP_SOURCE_COMMIT.
    commit, dirty = source_commit(ctx)
    return {
        "sourceCommit": commit,
        "sourceDirty": dirty,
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
        # What the objects were built with, read from the stamps beside the objects.
        "objectFlags": {name: read_stamp_file(ctx.dirs[key])["flags"]
                        for name, key in (("runtime", "rt_obj"), ("core", "core_obj"),
                                          ("time", "time_obj"), ("engine", "engine_obj"))},
        "note": "Engine hand-written C also has the -I words of native-extra-c-files.txt.",
    }


def all_object_sets(ctx, groups):
    """(object directory, units) of every compile step, as the steps would run them now."""
    sets = [(ctx.dirs["rt_obj"], runtime_units(ctx, groups))]
    for cdir, odir in (("core_c", "core_obj"), ("time_c", "time_obj")):
        sets.append((ctx.dirs[odir], c_units(ctx, list_c(ctx, ctx.dirs[cdir]), ctx.dirs[odir], groups)))
    sets.append((ctx.dirs["engine_obj"], engine_units(ctx, groups)))
    return sets


def check_stamps(ctx):
    """Fail when an object directory holds an object built with other flags than the current ones."""
    for objdir, units in all_object_sets(ctx, flag_groups(ctx)):
        stamp = load_stamp(objdir)
        bad = [u.src for u in units if stamp.get(os.path.basename(u.obj)) != u.digest()]
        if bad:
            raise Fail("objects were built with other flags: run the steps again "
                       "(%s: %d of %d objects, first source: %s)" % (objdir, len(bad), len(units), bad[0]))


# The page that the app shows (bundled as FirstPage.html) when no other is given. Until
# 2026-12-03 the page came from a file in a temporary folder of one Mac; an old copy there had no
# play(false) call, so sound did not start at load on the phone.
DEFAULT_PAGE = os.path.join(HERE, "pages", "foafnaut-ident-sound-noconv.html")
# The offline page folder that the app bundles as `particle-rex` (issue 1473).
OFFLINE_PAGE = os.path.join(HERE, "pages", "particle-rex")


def first_page(ctx):
    """(path, how it was chosen) of the first page: --page, else BUBBLEPOP_FIRST_PAGE, else
    DEFAULT_PAGE (from the repository)."""
    if ctx.page_arg:
        return os.path.abspath(ctx.page_arg), "--page"
    if ctx.env.get("BUBBLEPOP_FIRST_PAGE"):
        return os.path.abspath(ctx.env["BUBBLEPOP_FIRST_PAGE"]), "BUBBLEPOP_FIRST_PAGE"
    return DEFAULT_PAGE, "default"


def page_record(path, chosen):
    """The first page as build-info.json records it: path (relative to the repository when it is
    in it), how it was chosen, byte count and SHA-256 of the file (the app prints the same SHA-256
    in its bubblepopPage line)."""
    with open(path, "rb") as f:
        data = f.read()
    rel = os.path.relpath(path, REPO)
    return {"path": rel if not rel.startswith("..") else os.path.basename(path), "chosen": chosen,
            "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}


def step_inputs(ctx):
    if not ctx.print_only:
        check_stamps(ctx)
    out = ctx.dirs["inputs"]
    lib = ctx.dirs["lib"]
    env = dict(os.environ)
    first, chosen = first_page(ctx)
    page = None
    if not ctx.print_only:
        if not os.path.isfile(first):
            raise Fail("first page %s (%s) is not a file" % (first, chosen))
        page = page_record(first, chosen)
        print("first page: %s (%s), %d bytes, sha256 %s" % (page["path"], chosen, page["bytes"],
                                                            page["sha256"]), flush=True)
    env.update({
        "BUBBLEPOP_FIRST_PAGE": first,
        "BUBBLEPOP_RENDERER": lib + "/libweb_render.a",
        "BUBBLEPOP_STD_TIME": lib + "/liblean_time.a",
        "BUBBLEPOP_LEAN_CORE": lib + "/liblean_core.a",
        "BUBBLEPOP_LEAN_RT": lib + "/libleanrt.a",
        "BUBBLEPOP_LIBUV": ctx.libuv_archive(),
        "BUBBLEPOP_RUST_TARGET": ctx.rust_target,
    })
    view_host = ctx.env.get("BUBBLEPOP_VIEW_HOST_MANIFEST")
    cmd = [os.path.join(HERE, "signing", "prepare-inputs.sh"), out]
    if ctx.print_only:
        print("# env: " + " ".join("%s=%s" % (k, shq(env[k])) for k in sorted(env) if k.startswith("BUBBLEPOP_")
                                   and k in ("BUBBLEPOP_FIRST_PAGE", "BUBBLEPOP_RENDERER", "BUBBLEPOP_STD_TIME", "BUBBLEPOP_LEAN_CORE",
                                             "BUBBLEPOP_LEAN_RT", "BUBBLEPOP_LIBUV", "BUBBLEPOP_RUST_TARGET")))
        print("# view host: %s; cargo target directory: %s" % (
            view_host or os.path.join(HERE, "view-host", "Cargo.toml"),
            ctx.env.get("CARGO_TARGET_DIR") or out + "/cargo-target"))
        print(fmt(cmd))
        print("# write %s/build-info.json" % out)
        return
    print("+ " + fmt(cmd), flush=True)
    r = subprocess.run(cmd, env=env)
    if r.returncode:
        raise Fail("prepare-inputs.sh failed (exit %d)" % r.returncode)
    # The app bundles this folder as `fonts` (Xcode phase "Bundle fonts"); without it the engine
    # draws all text with its built-in font (issue 1473).
    if not os.path.isfile(os.path.join(out, "fonts", "README.md")):
        raise Fail("prepare-inputs.sh made no fonts folder in %s" % out)
    # The offline page (issue 1473): Particle Rex with its fonts. The app bundles this folder as
    # `particle-rex` (Xcode phase "Bundle offline page"); BubblePopView gives it to the view host
    # (bpk_view_set_offline_page), which shows it at foafnaut://offline and when a server cannot
    # be reached.
    offline = os.path.join(out, "particle-rex")
    shutil.rmtree(offline, ignore_errors=True)
    shutil.copytree(OFFLINE_PAGE, offline)
    if not os.path.isfile(os.path.join(offline, "index.html")):
        raise Fail("the offline page folder %s has no index.html" % offline)
    info = build_info(ctx)
    info["firstPage"] = page
    with open(os.path.join(out, "build-info.json"), "w") as f:
        json.dump(info, f, indent=2, sort_keys=True)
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
    # Info.plist key FoafnautSourceCommit = $(FOAFNAUT_SOURCE_COMMIT): the Build line of Settings.
    commit, dirty = source_commit(ctx)
    cmd += ["BUBBLEPOP_INPUTS=" + ctx.dirs["inputs"],
            "FOAFNAUT_SOURCE_COMMIT=" + plist_commit(commit, dirty), "build"]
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
    # BUBBLEPOP_APP: another .app to install (tools/ios/phone.sh installs a kept copy).
    app = ctx.env.get("BUBBLEPOP_APP") or app_path(ctx)
    run_cmd(ctx, ["xcrun", "devicectl", "device", "install", "app", "--device", dev, app])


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
    p.add_argument("--web-render-dir", default=None)
    p.add_argument("--page", default=None,
                   help="the first page for the inputs step (default: tools/ios/pages/"
                        "foafnaut-ident-sound-noconv.html, or BUBBLEPOP_FIRST_PAGE when set)")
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
