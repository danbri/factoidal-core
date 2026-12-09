#!/usr/bin/env python3
"""Build the Foafnaut engine and the Android host from the flags of the iOS build.

Run it through tools/android/build-device.sh. Tracking: https://github.com/danbri/factoidal-core/issues/1495
(Foafnaut for Android). Record: docs/designissues/2026-12-07-foafnaut-android.md.

This file does not define compiler flags. It takes `flag_groups` and every compile step from
tools/ios/build_device_lib.py and changes only the target words (AndroidCtx below):
  - compiler and archiver: the NDK clang, clang++ and llvm-ar;
  - target words: -target aarch64-linux-android<API> --sysroot <NDK sysroot>;
  - runtime TLS model: the compiler default (general-dynamic). iOS uses local-exec, because its
    runtime links into the app binary; on Android the runtime links into a shared library that
    System.loadLibrary opens, where local-exec is not valid;
  - mimalloc defines: those of iOS without `-include mach/vm_statistics.h` (an Apple header).
So the level (-O3), -DNDEBUG, -fwrapv, -ffp-contract=off and the heartbeat removal are the same
as on the phone and in the reference build.

Steps:
  fetch core-c runtime libuv core engine   the same steps as iOS (tools/ios/build_device_lib.py)
  check     cargo check of the view host and the JNI crate for the Android target
  host      cargo build of the JNI crate: libfoafnaut.so, linked with the Lean archives
  apk       javac, d8, aapt2, zipalign and apksigner: an APK with the bundled first page
  install   adb install of the APK (needs a device or an emulator)
  logcat    adb logcat of the app for SECONDS (default 60)
  all       fetch core-c runtime libuv core engine host apk
Stages run on 2026-12-07 in a Linux container: see skills/foafnaut-android/SKILL.md, "What has run".
"""
import argparse
import os
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(REPO, "tools", "ios"))
import build_device_lib as ios  # noqa: E402  (the shared flag function and compile steps)

# Android 10. Reasons (decision D1 of the record, for the owner): ELF TLS in bionic (no emulated
# TLS), Vulkan 1.1 required on 64-bit devices of this level (the wgpu Vulkan backend needs it),
# AAudio with low latency.
MIN_API = 29
ABI = "arm64-v8a"
RUST_TARGET = "aarch64-linux-android"
PACKAGE = "org.factoidal.foafnaut.android"
HOST_CRATE = os.path.join(HERE, "jni-host")
APP_DIR = os.path.join(HERE, "app")
LIB_NAME = "libfoafnaut.so"
STEPS_BUILD = ["fetch", "core-c", "runtime", "libuv", "core", "engine", "host", "apk"]
STEPS_ALL = STEPS_BUILD + ["check", "install", "logcat"]
# Android developer guide: 16 KB pages are required for native libraries on Android 15 and later.
# --no-undefined: the Android linker resolves every symbol when System.loadLibrary opens the
# library, so a symbol that no archive defines must stop the build, not the app. The first link
# (2026-12-07) had 4 such symbols, because the engine C lists came from an older build than the
# hand-written shim (skills/foafnaut-android, trap 5).
LINK_ARGS = ["-Wl,-z,max-page-size=16384", "-Wl,--no-undefined"]


def ndk_host_tag(env, system=None):
    """The NDK's prebuilt directory for this machine. The NDK has two for desktop hosts that
    build for arm64: `linux-x86_64` and `darwin-x86_64`. The macOS one holds universal binaries
    (x86_64 and arm64) since NDK r23b, so it runs on Apple Silicon with no Rosetta; its name
    keeps `x86_64`. `BUBBLEPOP_NDK_HOST` overrides the choice."""
    if env.get("BUBBLEPOP_NDK_HOST"):
        return env["BUBBLEPOP_NDK_HOST"]
    system = system or os.uname().sysname
    return "darwin-x86_64" if system == "Darwin" else "linux-x86_64"


class AndroidCtx(ios.Ctx):
    def __init__(self, args):
        args.sdk = "iphoneos"   # the base class reads it; every value it sets from it is replaced
        super().__init__(args)
        self.sdk = "android"
        self.simulator = False
        self.api = int(self.env.get("BUBBLEPOP_ANDROID_API") or MIN_API)
        self.triple = "aarch64-linux-android%d" % self.api
        self.rust_target = RUST_TARGET
        tmp = self.env.get("TMPDIR") or "/tmp"
        self.work = os.path.abspath(self.env.get("BUBBLEPOP_WORK") or
                                    os.path.join(tmp, "bubblepop-android-build", ABI))
        d = lambda *p: os.path.join(self.work, *p)
        self.dirs = dict(src=d("src"), core_c=d("core-c"), time_c=d("time-c"),
                         time_stage=d("time-stage"), core_obj=d("core-obj"),
                         time_obj=d("time-obj"), rt_obj=d("rt-obj"), gen=d("rt-gen"),
                         lib=d("lib"), engine_obj=d("engine-obj"), inputs=d("inputs"),
                         derived=d("derived"), uv_build=d("libuv-build"), apk=d("apk"))

    # --- the NDK ------------------------------------------------------------------------
    def ndk(self):
        v = self.env.get("ANDROID_NDK_HOME") or self.env.get("ANDROID_NDK_ROOT")
        if v:
            return v
        if self.print_only or self.override:
            return "$ANDROID_NDK_HOME"
        raise ios.Fail("ANDROID_NDK_HOME is not set (the NDK directory, for example android-ndk-r27c)")

    def ndk_host(self):
        return ndk_host_tag(self.env)

    def ndk_bin(self, name):
        return "%s/toolchains/llvm/prebuilt/%s/bin/%s" % (self.ndk(), self.ndk_host(), name)

    def sdkpath(self):
        return "%s/toolchains/llvm/prebuilt/%s/sysroot" % (self.ndk(), self.ndk_host())

    def cc(self, plus=False):
        if self.override:
            return ios.shlex.split(self.override)
        return [self.ndk_bin("clang++" if plus else "clang")]

    def archiver(self):
        if self.override:
            return ["ar", "rcs"]
        return [self.ndk_bin("llvm-ar"), "rcs"]

    # --- the three word lists that differ from iOS --------------------------------------
    def target_flags(self):
        return ["-target", self.triple, "--sysroot", self.sdkpath()]

    def tls_flags(self):
        return []

    def mimalloc_defines(self):
        out, skip = [], False
        for w in ios.MIMALLOC_DEFINES:
            if skip:
                skip = False
                continue
            if w == "-include":
                skip = True
                continue
            out.append(w)
        return out

    def hand_c_defines(self, source):
        """Bionic has no explicit_bzero (only memset_explicit, from API 34). HACL*'s own switch
        LINUX_NO_EXPLICIT_BZERO selects its volatile-pointer loop in Lib_Memzero0.c. Found by the
        first stage 0 compile, 2026-12-07 (issue 1495)."""
        if os.path.basename(source) == "Lib_Memzero0.c":
            return ["-DLINUX_NO_EXPLICIT_BZERO"]
        return []

    # --- the SDK (APK steps only) -------------------------------------------------------
    def sdk_root(self):
        v = self.env.get("ANDROID_HOME") or self.env.get("ANDROID_SDK_ROOT")
        if v:
            return v
        if self.print_only:
            return "$ANDROID_HOME"
        raise ios.Fail("ANDROID_HOME is not set (the SDK with platforms;android-35 and build-tools;35.0.0)")

    def build_tool(self, name):
        return "%s/build-tools/%s/%s" % (self.sdk_root(), self.env.get("BUBBLEPOP_BUILD_TOOLS") or "35.0.0", name)

    def android_jar(self):
        return "%s/platforms/android-%s/android.jar" % (self.sdk_root(), self.env.get("BUBBLEPOP_COMPILE_SDK") or "35")


def step_libuv(ctx):
    if ctx.env.get("BUBBLEPOP_LIBUV"):
        print("libuv: BUBBLEPOP_LIBUV is set (%s); step skipped" % ctx.env["BUBBLEPOP_LIBUV"])
        return
    print("# libuv: CMake cross build with the NDK's toolchain file")
    b = ctx.dirs["uv_build"]
    cfl = "%s -DNDEBUG -ffp-contract=off" % ctx.opt
    run = ios.run_cmd
    run(ctx, ["cmake", "-S", ctx.libuv_src(), "-B", b,
              "-DCMAKE_TOOLCHAIN_FILE=%s/build/cmake/android.toolchain.cmake" % ctx.ndk(),
              "-DANDROID_ABI=" + ABI, "-DANDROID_PLATFORM=android-%d" % ctx.api,
              "-DCMAKE_BUILD_TYPE=Release", "-DCMAKE_C_FLAGS_RELEASE=" + cfl,
              "-DLIBUV_BUILD_SHARED=OFF", "-DLIBUV_BUILD_TESTS=OFF", "-DLIBUV_BUILD_BENCH=OFF"])
    run(ctx, ["cmake", "--build", b, "--parallel", str(ctx.jobs)])
    if ctx.print_only:
        print(ios.fmt(["cp", b + "/libuv.a", ctx.libuv_archive()]))
        return
    os.makedirs(ctx.dirs["lib"], exist_ok=True)
    if not os.path.exists(b + "/libuv.a"):
        raise ios.Fail("libuv.a not found under %s after the CMake build" % b)
    shutil.copy2(b + "/libuv.a", ctx.libuv_archive())
    print("libuv archive: " + ctx.libuv_archive())


def cargo_env(ctx):
    """Environment of cargo for the Android target: the NDK clang as linker and as C compiler
    (ring compiles C and assembly in its build script)."""
    linker = ctx.ndk_bin("%s%d-clang" % (RUST_TARGET, ctx.api))
    return {
        "CARGO_TARGET_AARCH64_LINUX_ANDROID_LINKER": linker,
        "CC_aarch64_linux_android": linker,
        "CXX_aarch64_linux_android": linker + "++",
        "AR_aarch64_linux_android": ctx.ndk_bin("llvm-ar"),
    }


def run_cargo(ctx, words, extra_env):
    env = dict(os.environ)
    env.update(cargo_env(ctx))
    env.update(extra_env)
    shown = " ".join("%s=%s" % (k, ios.shq(v)) for k, v in sorted(cargo_env(ctx).items()))
    shown += "".join(" %s=%s" % (k, ios.shq(v)) for k, v in sorted(extra_env.items()))
    cmd = ["cargo"] + words
    if ctx.print_only:
        print(shown + " " + ios.fmt(cmd))
        return
    print("+ " + shown + " " + ios.fmt(cmd), flush=True)
    r = subprocess.run(cmd, env=env)
    if r.returncode:
        raise ios.Fail("cargo failed (exit %d): %s" % (r.returncode, ios.fmt(cmd)))


def target_dir(ctx):
    return ctx.env.get("CARGO_TARGET_DIR") or os.path.join(ctx.work, "cargo-target")


def step_check(ctx):
    """cargo check of the shared view host and of the JNI crate. Needs no Lean archive."""
    for manifest in (os.path.join(REPO, "tools", "ios", "view-host", "Cargo.toml"),
                     os.path.join(HOST_CRATE, "Cargo.toml")):
        run_cargo(ctx, ["check", "--locked", "--release", "--manifest-path", manifest,
                        "--target", RUST_TARGET, "--target-dir", target_dir(ctx)], {})


def step_host(ctx):
    """libfoafnaut.so: the JNI crate, the shared view host and the Lean archives in one library."""
    lib = ctx.dirs["lib"]
    if not ctx.print_only:
        ios.check_stamps(ctx)
        for a in ("libweb_render.a", "liblean_time.a", "liblean_core.a", "libleanrt.a"):
            if not os.path.isfile(os.path.join(lib, a)):
                raise ios.Fail("%s not found in %s: run the runtime, core and engine steps" % (a, lib))
        if not os.path.isfile(ctx.libuv_archive()):
            raise ios.Fail("libuv archive not found (%s): run the libuv step" % ctx.libuv_archive())
    run_cargo(ctx, ["build", "--locked", "--release", "--manifest-path",
                    os.path.join(HOST_CRATE, "Cargo.toml"), "--target", RUST_TARGET,
                    "--target-dir", target_dir(ctx)],
              {"BUBBLEPOP_ANDROID_LIBS": lib, "BUBBLEPOP_LIBUV": ctx.libuv_archive(),
               "BUBBLEPOP_ANDROID_LINK_ARGS": " ".join(LINK_ARGS)})
    built = os.path.join(target_dir(ctx), RUST_TARGET, "release", LIB_NAME)
    out = os.path.join(ctx.dirs["apk"], "lib", ABI, LIB_NAME)
    # The APK gets a stripped library (the dynamic symbols stay: System.loadLibrary and JNI need
    # them); the unstripped one stays beside the build for symbols of a crash report
    # (ndk-stack, llvm-symbolizer). The low-end rule of the record: a smaller APK and mapping.
    keep = os.path.join(ctx.work, "symbols", ABI, LIB_NAME)
    strip_cmd = [ctx.ndk_bin("llvm-strip"), "--strip-all", "-o", out, keep]
    if ctx.print_only:
        print(ios.fmt(["cp", built, keep]))
        print(ios.fmt(strip_cmd))
        print(ios.fmt([ctx.ndk_bin("llvm-nm"), "-D", "--undefined-only", out]) +
              "   # every name must be in the NDK system libraries")
        return
    os.makedirs(os.path.dirname(out), exist_ok=True)
    os.makedirs(os.path.dirname(keep), exist_ok=True)
    shutil.copy2(built, keep)
    ios.run_cmd(ctx, strip_cmd)
    check_undefined(ctx, out)
    print("host library: %s (%d bytes; unstripped copy for symbols off the device: %s, %d bytes)"
          % (out, os.path.getsize(out), keep, os.path.getsize(keep)))


# The system libraries that the library may take symbols from at load time (the NEEDED list of
# the link): an undefined symbol must be defined in one of them.
SYSTEM_LIBS = ("libandroid.so", "liblog.so", "libdl.so", "libm.so", "libc.so")


def check_undefined(ctx, lib):
    """The link has --no-undefined; this is a second check on the file itself: each undefined
    dynamic symbol must be defined by a system library of the NDK sysroot for the API level."""
    nm = ctx.ndk_bin("llvm-nm")
    out = subprocess.run([nm, "-D", "--undefined-only", lib], capture_output=True, text=True)
    if out.returncode:
        raise ios.Fail("llvm-nm failed on %s: %s" % (lib, out.stderr.strip()))
    # Strong undefined symbols only (type U); a weak one (w, v) may stay undefined.
    wanted = set(line.split()[-1].split("@")[0] for line in out.stdout.splitlines()
                 if len(line.split()) >= 2 and line.split()[-2] == "U")
    sysroot_lib = "%s/usr/lib/aarch64-linux-android/%d" % (ctx.sdkpath(), ctx.api)
    have = set()
    for name in SYSTEM_LIBS:
        path = os.path.join(sysroot_lib, name)
        if not os.path.isfile(path):
            continue
        d = subprocess.run([nm, "-D", "--defined-only", path], capture_output=True, text=True)
        have.update(line.split()[-1].split("@")[0] for line in d.stdout.splitlines() if line.strip())
    missing = sorted(wanted - have)
    if missing:
        raise ios.Fail("%d undefined symbol(s) not in the system libraries, first: %s"
                       % (len(missing), ", ".join(missing[:5])))
    print("undefined symbols: %d, all in %s" % (len(wanted), ", ".join(SYSTEM_LIBS)))


def build_commit():
    r = subprocess.run(["git", "-C", REPO, "rev-parse", "HEAD"], capture_output=True, text=True)
    return r.stdout.strip() if r.returncode == 0 else ""


def write_index(assets, folder):
    """`<folder>-index.txt` in `assets`: the files of `assets/<folder>` (relative path and size),
    so that the app copies them with no walk of the assets (assets.list took most of 482 ms on the
    moto g06; issue 1495), and skips the copy when its marker names this list."""
    root_dir = os.path.join(assets, folder)
    index = []
    for root, _d, names in os.walk(root_dir):
        for n in sorted(names):
            path = os.path.join(root, n)
            index.append("%s %d" % (os.path.relpath(path, root_dir), os.path.getsize(path)))
    with open(os.path.join(assets, folder + "-index.txt"), "w") as f:
        f.write("\n".join(sorted(index)) + "\n")


def stage_assets(assets, first):
    """The APK assets: the first page as FirstPage.html, build-commit.txt, the pinned fonts
    (`third_party/fonts`) as `fonts`, and the offline page (Particle Rex, the same folder that
    the iOS app bundles as `particle-rex`; issue 1473) as `particle-rex`, each folder with its
    index file. The app copies both folders to its files directory (FoafnautActivity.copyIndexed)."""
    shutil.rmtree(assets, ignore_errors=True)
    os.makedirs(assets)
    shutil.copy2(first, os.path.join(assets, "FirstPage.html"))
    with open(os.path.join(assets, "build-commit.txt"), "w") as f:
        f.write(build_commit() + "\n")
    shutil.copytree(os.path.join(REPO, "third_party", "fonts"), os.path.join(assets, "fonts"))
    write_index(assets, "fonts")
    offline = os.path.join(assets, "particle-rex")
    shutil.copytree(ios.OFFLINE_PAGE, offline)
    if not os.path.isfile(os.path.join(offline, "index.html")):
        raise ios.Fail("the offline page folder %s has no index.html" % ios.OFFLINE_PAGE)
    write_index(assets, "particle-rex")


def step_apk(ctx):
    """An APK with no Gradle: javac, d8, aapt2 link, zip of the library (stored, not compressed:
    the manifest sets extractNativeLibs false, so Android maps it from the APK), zipalign,
    apksigner with a debug key outside the repository (BUBBLEPOP_ANDROID_KEYSTORE)."""
    a = ctx.dirs["apk"]
    first, chosen = ios.first_page(ctx)
    classes = os.path.join(a, "classes")
    java = []
    for root, _d, names in os.walk(os.path.join(APP_DIR, "java")):
        java += sorted(os.path.join(root, n) for n in names if n.endswith(".java"))
    unsigned, aligned = os.path.join(a, "unsigned.apk"), os.path.join(a, "aligned.apk")
    final = os.path.join(a, "Foafnaut.apk")
    keystore = ctx.env.get("BUBBLEPOP_ANDROID_KEYSTORE") or os.path.join(
        os.path.expanduser("~"), ".android", "debug.keystore")
    cmds = [
        ["javac", "--release", "11", "-classpath", ctx.android_jar(), "-d", classes] + java,
        [ctx.build_tool("d8"), "--release", "--min-api", str(ctx.api), "--lib", ctx.android_jar(),
         "--output", a] + ["$(find %s -name '*.class')" % classes],
        [ctx.build_tool("aapt2"), "link", "-o", unsigned, "-I", ctx.android_jar(),
         "--manifest", os.path.join(APP_DIR, "AndroidManifest.xml"), "-A", os.path.join(a, "assets"),
         "--min-sdk-version", str(ctx.api), "--target-sdk-version", "35"],
        ["sh", "-c", "cd %s && zip -q -r -n .so %s classes.dex lib" % (ios.shq(a), ios.shq(unsigned))],
        [ctx.build_tool("zipalign"), "-f", "-P", "16", "4", unsigned, aligned],
        [ctx.build_tool("apksigner"), "sign", "--ks", keystore, "--ks-pass", "pass:android",
         "--out", final, aligned],
    ]
    if ctx.print_only:
        print("# assets: %s as FirstPage.html (%s); third_party/fonts as fonts; %s as particle-rex; "
              "build-commit.txt" % (first, chosen, ios.OFFLINE_PAGE))
        for c in cmds:
            print(ios.fmt(c))
        return
    if not os.path.isfile(os.path.join(a, "lib", ABI, LIB_NAME)):
        raise ios.Fail("%s not found: run the host step" % LIB_NAME)
    if not os.path.isfile(keystore):
        raise ios.Fail("no signing key at %s: make a debug key outside the repository with keytool "
                       "(skills/foafnaut-android/SKILL.md, 'Signing')" % keystore)
    stage_assets(os.path.join(a, "assets"), first)
    shutil.rmtree(classes, ignore_errors=True)
    os.makedirs(classes)
    for c in cmds:
        c = [w if not w.startswith("$(find") else None for w in c]
        if None in c:
            found = []
            for root, _d, names in os.walk(classes):
                found += [os.path.join(root, n) for n in names if n.endswith(".class")]
            c = [w for w in c if w is not None] + sorted(found)
        ios.run_cmd(ctx, c)
    print("apk: " + final)


def need_adb(ctx):
    return [os.path.join(ctx.sdk_root(), "platform-tools", "adb")]


def step_install(ctx):
    ios.run_cmd(ctx, need_adb(ctx) + ["install", "-r", os.path.join(ctx.dirs["apk"], "Foafnaut.apk")])


def step_logcat(ctx, seconds):
    adb = need_adb(ctx)
    ios.run_cmd(ctx, adb + ["shell", "am", "start", "-n", PACKAGE + "/.FoafnautActivity"])
    cmd = adb + ["logcat", "-s", "Foafnaut:*", "BubblePopView:*", "AndroidRuntime:E"]
    path = os.path.join(ctx.work, "logcat.txt")
    if ctx.print_only:
        print(ios.fmt(cmd) + " > %s   # stopped after %d seconds" % (ios.shq(path), seconds))
        return
    with open(path, "w") as f:
        try:
            subprocess.run(cmd, stdout=f, timeout=seconds)
        except subprocess.TimeoutExpired:
            pass
    print("logcat output: " + path)


def main(argv):
    p = argparse.ArgumentParser(prog="build-device.sh (android)")
    p.add_argument("--print-commands", action="store_true")
    p.add_argument("--jobs", type=int, default=None)
    p.add_argument("--audio", default="device", choices=["device", "none"],
                   help="device (default): the AAudio sink of formal/lean4/ffi/audio_sink.c (issue 1528); "
                        "none: audio_sink.c with L4_AUDIO_NO_DEVICE (no output)")
    p.add_argument("--compile-commands", default=None)
    p.add_argument("--web-render-dir", default=None)
    p.add_argument("--page", default=None)
    p.add_argument("steps", nargs="+")
    args = p.parse_args(argv)
    if args.jobs is None:
        args.jobs = int(os.environ.get("BUBBLEPOP_JOBS") or 6)
    steps, i, seconds = [], 0, 60
    while i < len(args.steps):
        s = args.steps[i]
        if s == "all":
            steps += STEPS_BUILD
        elif s == "logcat":
            if i + 1 < len(args.steps) and args.steps[i + 1].isdigit():
                seconds = int(args.steps[i + 1])
                i += 1
            steps.append(s)
        elif s in STEPS_ALL:
            steps.append(s)
        else:
            raise ios.Fail("unknown step %r (steps: %s, all)" % (s, " ".join(STEPS_ALL)))
        i += 1
    ctx = AndroidCtx(args)
    if ctx.quick:
        print("quick-check build: no speed number comes from it", flush=True)
    table = {"fetch": ios.step_fetch, "core-c": ios.step_core_c, "runtime": ios.step_runtime,
             "libuv": step_libuv, "core": ios.step_core, "engine": ios.step_engine,
             "check": step_check, "host": step_host, "apk": step_apk, "install": step_install}
    for s in steps:
        print("# step %s (android %s, %s)" % (s, ABI, ctx.triple), flush=True)
        if s == "logcat":
            step_logcat(ctx, seconds)
        else:
            table[s](ctx)


if __name__ == "__main__":
    try:
        main(sys.argv[1:])
    except ios.Fail as e:
        print("build-device (android): " + str(e), file=sys.stderr)
        sys.exit(2)
