#!/usr/bin/env python3
"""Linux test of tools/android/build-device.sh. No NDK, no SDK, no Lean build, no network.

Runs `--print-commands` on the synthetic tree of tools/ios/test_build_device.py and checks:
the flags of the Android build are the flags of the iOS build except the target words (one flag
function for both), the reference flags (-O3 -DNDEBUG -fwrapv -ffp-contract=off, heartbeat
removal), the NDK target and sysroot, the TLS model, the cargo and APK commands, and the JNI
names between Java, the JNI crate and the shared view host. Each check has a mutation that must
make it fail. Prints "N pass, M fail (out of T)" and exits 1 on a failure.
Issue: https://github.com/danbri/factoidal-core/issues/1495 (Foafnaut for Android).
"""
import importlib.util
import os
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
SCRIPT = os.path.join(HERE, "build-device.sh")
IOS_SCRIPT = os.path.join(REPO, "tools", "ios", "build-device.sh")


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


T = load("ios_test", os.path.join(REPO, "tools", "ios", "test_build_device.py"))
check, compile_commands, src_of, is_cxx = T.check, T.compile_commands, T.src_of, T.is_cxx
NDK = "/ndk"


def run(script, args, extra):
    env = dict(os.environ)
    for k in list(env):
        if k.startswith("BUBBLEPOP_") or k.startswith("ANDROID_"):
            del env[k]
    env.update(extra)
    r = subprocess.run([script] + args, capture_output=True, text=True, env=env)
    return r.returncode, r.stdout, r.stderr


def ndk_cmds(out):
    """Compile commands whose compiler is the NDK clang or clang++."""
    cmds = []
    for line in out.splitlines():
        w = line.split()
        if w and re.search(r"/toolchains/llvm/prebuilt/linux-x86_64/bin/clang(\+\+)?$", w[0]) and "-c" in w:
            cmds.append(w)
    return cmds


def bad_target(cmds, api):
    want = "aarch64-linux-android%d" % api
    return [src_of(w) for w in cmds if not ("-target" in w and w[w.index("-target") + 1] == want
            and "--sysroot" in w and "-isysroot" not in w)]


def bad_tls(cmds):
    return [src_of(w) for w in cmds if any(x.startswith("-ftls-model=local-exec") for x in w)]


def bad_apple(cmds):
    return [src_of(w) for w in cmds if "mach/vm_statistics.h" in w]


def strip_target(words):
    """The words of a flag group without the target words of either platform."""
    out, skip = [], False
    for w in words:
        if skip:
            skip = False
        elif w in ("-target", "-isysroot", "--sysroot"):
            skip = True
        elif w != "-ftls-model=local-exec":
            out.append(w)
    return out


def flag_parity():
    """flag_groups of iOS and Android, compared group by group without the target words."""
    sys.path.insert(0, HERE)
    A = load("android_lib", os.path.join(HERE, "build_android_lib.py"))
    I = A.ios

    class Args:
        print_commands = True
        jobs = 1
        audio = "none"
        page = None
        web_render_dir = "/wr"
        compile_commands = None
        sdk = "iphoneos"
    env = {"BUBBLEPOP_LEAN_PREFIX": "/lean", "BUBBLEPOP_WORK": "/work"}   # same paths for both
    old = dict(os.environ)
    os.environ.update(env)
    try:
        gi = I.flag_groups(I.Ctx(Args()))
        ga = I.flag_groups(A.AndroidCtx(Args()))
    finally:
        os.environ.clear()
        os.environ.update(old)
    return gi, ga


def extern_arity(text, pattern):
    """Function name to parameter count, for each match of `pattern` (which ends at the '(')."""
    out = {}
    for m in re.finditer(pattern, text):
        depth, i, params = 1, m.end(), ""
        while depth and i < len(text):
            c = text[i]
            depth += c == "("
            depth -= c == ")"
            if depth:
                params += c
            i += 1
        parts, d, cur = [], 0, ""
        for c in params:
            d += c in "(<["
            d -= c in ")>]"
            if c == "," and d == 0:
                parts.append(cur)
                cur = ""
            else:
                cur += c
        parts.append(cur)
        out[m.group(1)] = len([p for p in parts if p.strip()])
    return out


def main():
    with tempfile.TemporaryDirectory() as root:
        wr = T.make_tree(root)
        env = T.env_for(root, {"ANDROID_NDK_HOME": NDK, "ANDROID_HOME": "/sdk",
                               "BUBBLEPOP_LEAN_PREFIX": "/lean"})
        steps = ["runtime", "libuv", "core", "engine"]
        rc, out, err = run(SCRIPT, ["--print-commands", "--web-render-dir", wr] + steps, env)
        check("android print-commands exits 0", rc == 0, err)
        cmds = ndk_cmds(out)
        n_rt = sum(1 for w in cmds if is_cxx(w))
        n_c = len(cmds) - n_rt
        check("compile commands use the NDK clang (%d C++, %d C)" % (n_rt, n_c), n_rt > 10 and n_c >= 8,
              "%d C++, %d C" % (n_rt, n_c))
        check("every compile has -O3 -DNDEBUG -ffp-contract=off", not T.bad_opt(cmds), str(T.bad_opt(cmds)[:3]))
        check("mutation: dropping -DNDEBUG makes the level check fail",
              T.bad_opt(T.mutate_drop(cmds, "-DNDEBUG")))
        check("every C compile has -fwrapv", not T.bad_wrapv(cmds), str(T.bad_wrapv(cmds)[:3]))
        check("mutation: dropping -fwrapv makes the check fail", T.bad_wrapv(T.mutate_drop(cmds, "-fwrapv")))
        check("engine Lean C has the heartbeat removal", not T.bad_heartbeat(cmds), str(T.bad_heartbeat(cmds)[:3]))
        check("mutation: dropping the heartbeat define makes the check fail",
              T.bad_heartbeat(T.mutate_drop(cmds, "-Dlean_inc_heartbeat=foafnaut_no_heartbeat")))
        check("target aarch64-linux-android29 with --sysroot, no -isysroot", not bad_target(cmds, 29),
              str(bad_target(cmds, 29)[:3]))
        check("mutation: a wrong API level makes the target check fail", bad_target(cmds, 30))
        check("no local-exec TLS model (the runtime goes into a shared library)", not bad_tls(cmds))
        check("mutation: a local-exec word makes the TLS check fail",
              bad_tls([w + ["-ftls-model=local-exec"] for w in cmds]))
        check("no Apple header in the mimalloc unit", not bad_apple(cmds))
        check("mimalloc unit is compiled", any(src_of(w).endswith("mi/src/static.c") for w in cmds))
        check("libuv uses the NDK CMake toolchain file and ABI arm64-v8a",
              "/ndk/build/cmake/android.toolchain.cmake" in out and "-DANDROID_ABI=arm64-v8a" in out
              and "-DANDROID_PLATFORM=android-29" in out)

        rc, out_api, err = run(SCRIPT, ["--print-commands", "--web-render-dir", wr, "core"],
                               dict(env, BUBBLEPOP_ANDROID_API="31"))
        check("BUBBLEPOP_ANDROID_API=31 gives target android31",
              rc == 0 and not bad_target(ndk_cmds(out_api), 31), err)

        rc, out_q, err = run(SCRIPT, ["--print-commands", "--web-render-dir", wr, "core"],
                             dict(env, BUBBLEPOP_OPT="-O1"))
        check("BUBBLEPOP_OPT=-O1 says quick check", rc == 0 and "quick-check build" in out_q, err)

        # The iOS build is unchanged by the shared hooks.
        rc, out_i, err = run(IOS_SCRIPT, ["--print-commands", "--web-render-dir", wr, "runtime"],
                             T.env_for(root, {"BUBBLEPOP_LEAN_PREFIX": "/lean"}))
        ic = compile_commands(out_i)
        check("iOS runtime keeps -ftls-model=local-exec and the Apple mimalloc header",
              rc == 0 and ic and all("-ftls-model=local-exec" in w for w in ic)
              and any("mach/vm_statistics.h" in w for w in ic), err)

        gi, ga = flag_parity()
        diff = [k for k in gi if strip_target(gi[k]) != strip_target(ga.get(k, []))]
        check("flag_groups of iOS and Android are equal without the target words", not diff and
              set(gi) == set(ga), str(diff))
        mutated = dict(ga, leanC=[w for w in ga["leanC"] if w != "-fwrapv"])
        check("mutation: an Android group without -fwrapv breaks parity",
              strip_target(gi["leanC"]) != strip_target(mutated["leanC"]))

        sys.path.insert(0, HERE)
        A = load("android_lib2", os.path.join(HERE, "build_android_lib.py"))
        check("Lib_Memzero0.c gets HACL's LINUX_NO_EXPLICIT_BZERO on Android only (bionic has no explicit_bzero)",
              A.AndroidCtx.hand_c_defines(None, "/h/Lib_Memzero0.c") == ["-DLINUX_NO_EXPLICIT_BZERO"]
              and A.AndroidCtx.hand_c_defines(None, "/h/Hacl_P256.c") == []
              and A.ios.Ctx.hand_c_defines(None, "/h/Lib_Memzero0.c") == [])

        rc, out_h, err = run(SCRIPT, ["--print-commands", "check", "host", "apk"], env)
        check("check, host and apk print exit 0", rc == 0, err)
        check("cargo uses --target aarch64-linux-android and the NDK linker of API 29",
              out_h.count("--target aarch64-linux-android") >= 3
              and "CARGO_TARGET_AARCH64_LINUX_ANDROID_LINKER=/ndk/toolchains/llvm/prebuilt/linux-x86_64/bin/aarch64-linux-android29-clang" in out_h)
        check("check covers the shared view host and the JNI crate",
              "tools/ios/view-host/Cargo.toml" in out_h and "tools/android/jni-host/Cargo.toml" in out_h)
        check("host links with 16 KB page alignment and --no-undefined",
              "max-page-size=16384" in out_h and "--no-undefined" in out_h)
        check("apk aligns with zipalign -P 16 and signs with apksigner",
              "zipalign -f -P 16 4" in out_h and "apksigner sign" in out_h and "-n .so" in out_h)

        check("host strips the APK copy and keeps the unstripped library for symbols",
              "llvm-strip --strip-all -o" in out_h and "/symbols/arm64-v8a/libfoafnaut.so" in out_h
              and "llvm-nm -D --undefined-only" in out_h)
        check("apk writes the build commit as an asset", "build-commit.txt" in out_h)

        # The macOS NDK directory (darwin-x86_64, universal binaries).
        A3 = load("android_lib3", os.path.join(HERE, "build_android_lib.py"))
        check("NDK host directory: darwin-x86_64 on macOS, linux-x86_64 on Linux, override",
              A3.ndk_host_tag({}, "Darwin") == "darwin-x86_64" and A3.ndk_host_tag({}, "Linux") == "linux-x86_64"
              and A3.ndk_host_tag({"BUBBLEPOP_NDK_HOST": "x"}, "Darwin") == "x")
        rc, out_d, err = run(SCRIPT, ["--print-commands", "--web-render-dir", wr, "core", "host"],
                             dict(env, BUBBLEPOP_NDK_HOST="darwin-x86_64"))
        check("BUBBLEPOP_NDK_HOST=darwin-x86_64: compiler, sysroot and linker from the macOS NDK directory",
              rc == 0 and "/ndk/toolchains/llvm/prebuilt/darwin-x86_64/bin/clang " in out_d
              and "--sysroot /ndk/toolchains/llvm/prebuilt/darwin-x86_64/sysroot" in out_d
              and "prebuilt/darwin-x86_64/bin/aarch64-linux-android29-clang" in out_d
              and "prebuilt/linux-x86_64" not in out_d, err)

        # The Mac scripts in print mode (no download, no tool needed).
        rc, out_s, err = run(os.path.join(HERE, "mac-setup.sh"), ["--print-commands"], {"HOME": "/home/x"})
        check("mac-setup.sh prints the five installs: command-line tools, platform-tools, one "
              "build-tools, one platform, NDK r27c", rc == 0 and "commandlinetools-mac-" in out_s
              and "platform-tools build-tools;35.0.0 platforms;android-35 ndk;27.2.12479018" in out_s
              and "/home/x/Library/Android/sdk" in out_s, err)
        check("mac-setup.sh has no sudo, no emulator, no system image, no Android Studio",
              not re.search(r"\bsudo\b|emulator|system-images|android-studio", out_s))
        rc, out_s2, err = run(os.path.join(HERE, "mac-setup.sh"), ["--print-commands"],
                              {"HOME": "/home/x", "ANDROID_HOME": "/opt/sdk"})
        check("mac-setup.sh installs under ANDROID_HOME when it is set", rc == 0 and "--sdk_root=/opt/sdk" in out_s2)
        rc, out_b, err = run(os.path.join(HERE, "mac-build.sh"), ["--print-commands", "--web-render-dir", wr],
                             {"HOME": "/home/x", "BUBBLEPOP_LEAN_PREFIX": "/lean"})
        check("mac-build.sh prints the build with the macOS NDK, the APK, and adb install -r",
              rc == 0 and "/home/x/Library/Android/sdk/ndk/27.2.12479018/toolchains/llvm/prebuilt/darwin-x86_64/bin/clang" in out_b
              and "apksigner sign" in out_b and "adb install -r" in out_b and "adb devices -l" in out_b, err)

        rc, _o, err = run(SCRIPT, ["check"], {k: v for k, v in env.items() if k != "ANDROID_NDK_HOME"})
        check("without ANDROID_NDK_HOME the check step stops with a message (exit 2)",
              rc == 2 and "ANDROID_NDK_HOME" in err, "rc=%d %s" % (rc, err))

    # JNI names: Java natives, the JNI crate's exports, the view host's C functions.
    java = open(os.path.join(HERE, "app", "java", "org", "factoidal", "foafnaut", "android",
                             "BubblePopNative.java")).read()
    jni = open(os.path.join(HERE, "jni-host", "src", "lib.rs")).read()
    host = open(os.path.join(REPO, "tools", "ios", "view-host", "src", "lib.rs")).read()
    natives = re.findall(r"static native \S+ (\w+)\(", java)
    exported = set(re.findall(r"Java_org_factoidal_foafnaut_android_BubblePopNative_(\w+)", jni))
    missing = [n for n in natives if n not in exported]
    check("every Java native has a JNI export (%d)" % len(natives), natives and not missing, str(missing))
    check("every JNI export has a Java native", not (exported - set(natives)), str(exported - set(natives)))
    called = set(re.findall(r"fn (bpk_view_\w+)\(", jni))
    defined = set(re.findall(r"extern \"C\" fn (bpk_view_\w+)\(", host))
    check("every bpk_view_* that the JNI crate calls is a C function of the view host (%d)" % len(called),
          called and called <= defined, str(called - defined))
    check("mutation: a renamed view host function is found",
          not ({"bpk_view_render_x"} | called) <= defined)

    # Every extern declaration of the JNI crate has the parameter count of the view host's
    # definition. A wrong declaration links and fails only at run time: on 2026-12-07 the first
    # draft declared bpk_view_set_build_commit(view, commit), and the view host takes (commit).
    host_all = host + open(os.path.join(REPO, "tools", "ios", "view-host", "src", "frame_loop.rs")).read()
    declared = extern_arity(jni, r"fn ((?:bpk_view|bpk_loop)_\w+)\(")
    defined_arity = extern_arity(host_all, r"extern \"C\" fn ((?:bpk_view|bpk_loop)_\w+)\(")
    wrong = sorted(n for n, k in declared.items() if defined_arity.get(n) != k)
    check("every bpk_view_* and bpk_loop_* declaration of the JNI crate has the view host's "
          "parameter count (%d)" % len(declared), declared and not wrong,
          str([(n, declared[n], defined_arity.get(n)) for n in wrong]))
    bad = jni.replace("fn bpk_view_set_build_commit(commit: *const c_char)",
                      "fn bpk_view_set_build_commit(view: *mut c_void, commit: *const c_char)")
    check("mutation: the draft's two-parameter bpk_view_set_build_commit is found",
          extern_arity(bad, r"fn ((?:bpk_view|bpk_loop)_\w+)\(")["bpk_view_set_build_commit"]
          != defined_arity["bpk_view_set_build_commit"])
    check("the JNI crate drives frames through the shared loop (bpk_loop_tick), not bpk_view_render",
          "bpk_loop_tick(" in jni and "bpk_view_render(" not in jni)

    # The frame loop's request has the fixed fields of the iOS request (BubblePopView.m drawFrame).
    loop_rs = open(os.path.join(REPO, "tools", "ios", "view-host", "src", "frame_loop.rs")).read()
    fixed = '"cpu":false,"nativeAnimation":true,"layoutSections":true,'
    check("the shared loop's render request starts with the iOS fixed fields", fixed in loop_rs.replace("\n", "")
          .replace(" ", "").replace('json!({', ''))
    view_m = open(os.path.join(REPO, "tools", "ios", "BubblePopView.m")).read()
    check("the iOS request has the same fixed fields",
          '@"cpu": @NO, @"nativeAnimation": @YES, @"layoutSections": @YES' in view_m)

    # Trap 28 (2026-12-08, moto g06): the tick's answer set the keyboard bit from the address
    # field only, so each tick hid the keyboard that a tap on a page field had shown. Every place
    # that sets LOOP_KEYBOARD uses the one rule, and each key or text event writes bubblepopText.
    keyboard_sets = re.findall(r"if ([^\n]*)\{\s*\n\s*(?:out|bits) \|= LOOP_KEYBOARD;", loop_rs)
    check("every keyboard bit of the loop comes from policy::keyboard_wanted (%d places)" % len(keyboard_sets),
          len(keyboard_sets) >= 2 and all("keyboard_wanted()" in c for c in keyboard_sets), repr(keyboard_sets))
    check("mutation: a keyboard bit from the address field alone is found",
          not all("keyboard_wanted()" in c for c in ["self.browser && crate::bpk_view_address_focused(self.view()) != 0 "]))
    key_fn = loop_rs.split("fn bpk_loop_key(", 1)[1].split("\n}\n", 1)[0]
    check("bpk_loop_key routes by policy::key_route and writes a bubblepopText record for each route",
          "policy::key_route(" in key_fn and key_fn.count("text_event(") >= 2)
    activity = open(os.path.join(REPO, "tools", "android", "app", "java", "org", "factoidal", "foafnaut",
                                 "android", "FoafnautActivity.java")).read()
    check("the activity logs each keyboard show and hide (bubblepopKeyboard)", "bubblepopKeyboard" in activity)

    # The pure policy module compiles alone and its tests pass (no engine, no GPU).
    policy = os.path.join(REPO, "tools", "ios", "view-host", "src", "frame_policy.rs")
    with tempfile.TemporaryDirectory() as td:
        exe = os.path.join(td, "frame_policy_test")
        r = subprocess.run(["rustc", "--edition", "2024", "--test", "-O", policy, "-o", exe],
                           capture_output=True, text=True)
        ok = r.returncode == 0
        if ok:
            r = subprocess.run([exe], capture_output=True, text=True)
            ok = r.returncode == 0 and " 0 failed" in r.stdout
        tests = re.search(r"(\d+) passed", r.stdout or "")
        check("frame_policy.rs unit tests pass (%s)" % (tests.group(0) if tests else "?"), ok,
              (r.stdout or "") + (r.stderr or ""))

    # Expected failure, https://github.com/danbri/factoidal-core/issues/1495 (stage 3): the
    # Android host still reports the platform fact "ios" to the engine (browser_host.rs
    # PLATFORM), so Lean applies the iOS conventions. When an Android value decided in Lean
    # lands, this check fails: turn it into a plain check and close the stage.
    browser_rs = open(os.path.join(REPO, "tools", "ios", "view-host", "src", "browser_host.rs")).read()
    android_platform = re.search(r'const PLATFORM: &\'static str = if cfg!\(target_os = "android"\)', browser_rs)
    check("expected failure (issue 1495): the platform fact on Android is still \"ios\"",
          android_platform is None)

    # Expected failure, https://github.com/danbri/factoidal-core/issues/1504: the pod's access
    # token is kept in a file of the app's private storage (Risk.podTokenInPlainFile), not with the
    # Android Keystore. When the Keystore lands, this check fails: turn it into a plain check.
    activity = open(os.path.join(REPO, "tools", "android", "app", "java", "org", "factoidal", "foafnaut",
                                 "android", "FoafnautActivity.java")).read()
    check("expected failure (issue 1504): the pod token is not kept with the Android Keystore",
          "AndroidKeyStore" not in activity and "pod-token" in activity)
    # The pod token reaches the view host through JNI, and the Java side never logs it.
    jni = open(os.path.join(REPO, "tools", "android", "jni-host", "src", "lib.rs")).read()
    check("setPodToken links Java, the JNI crate and bpk_view_set_pod_token (issue 1500)",
          "static native int setPodToken(String token);" in open(os.path.join(REPO, "tools", "android", "app",
              "java", "org", "factoidal", "foafnaut", "android", "BubblePopNative.java")).read()
          and "Java_org_factoidal_foafnaut_android_BubblePopNative_setPodToken" in jni
          and "bpk_view_set_pod_token(t.as_ptr())" in jni
          and not re.search(r'Log\.\w\(TAG,[^;]*podToken\s*\+', activity))

    # Issue 1500 (moto g06, build cb4f59ee6a): the Choreographer loop stops at rest, so a pod sync
    # that Lean made due after the failure wait needs a timer. The render thread posts one tick at
    # bpk_loop_next_wake, as the iOS async host does (async_view.rs, use_timer_wake).
    do_frame_wake = activity[activity.index("private void doFrame("):]
    do_frame_wake = do_frame_wake[:do_frame_wake.index("\n    }\n")]
    fl_rs = open(os.path.join(REPO, "tools", "ios", "view-host", "src", "frame_loop.rs")).read()
    check("the stopped Android loop ticks again at the loop's wake time (issue 1500)",
          "static native double nextWake(long host, double now);" in open(os.path.join(REPO, "tools",
              "android", "app", "java", "org", "factoidal", "foafnaut", "android", "BubblePopNative.java")).read()
          and "Java_org_factoidal_foafnaut_android_BubblePopNative_nextWake" in jni
          and "bpk_loop_next_wake(h.frame_loop, now)" in jni
          and "fn bpk_loop_next_wake(" in fl_rs
          and "BubblePopNative.nextWake(host, now)" in do_frame_wake
          and "render.postDelayed(wakeTick" in do_frame_wake
          and "render.removeCallbacks(wakeTick)" in do_frame_wake
          and "Runnable wakeTick = this::schedule" in activity)

    # Expected failure, https://github.com/danbri/factoidal-core/issues/1495: Android gives no
    # system font inventory (no fontconfig; /system/etc/fonts.xml is not read yet), so text uses
    # the bundled fonts only. When a reader of fonts.xml lands, this check fails: make it plain.
    fonts_rs = open(os.path.join(REPO, "labs", "demos", "foafnaut", "native-core", "src",
                                 "system_fonts.rs")).read()
    android_fonts = fonts_rs[fonts_rs.index('#[cfg(target_os = "android")]\nfn list_installed'):]
    android_fonts = android_fonts[:android_fonts.index("\n}\n")]
    check("expected failure (issue 1495): Android lists no system fonts (no error line, no fc-list)",
          "Ok(None)" in android_fonts and "fc-list" not in android_fonts
          and 'not(target_os = "android")' in fonts_rs)

    # The host's threads (moto g06, 2026-12-07: "not responding" at start and after a return to
    # the app): no library call on the main thread; the render thread has its own Choreographer.
    app = os.path.join(REPO, "tools", "android", "app", "java", "org", "factoidal", "foafnaut", "android")
    act = open(os.path.join(app, "FoafnautActivity.java")).read()
    pv = open(os.path.join(app, "PageView.java")).read()
    check("PageView makes no direct library call (each goes through activity.send)",
          re.search(r"BubblePopNative\.\w+\(host", pv) is None and "activity.take(" not in pv)
    check("surface callbacks only post to the render thread",
          all(("render.post(" in body and "BubblePopNative." not in body.split("render.post(")[0])
              for body in [act[act.index(m):act.index("\n    }\n", act.index(m))]
                           for m in ("public void surfaceChanged(", "public void surfaceDestroyed(")]))
    check("the render thread has a large stack and its own Looper",
          "RENDER_STACK_BYTES = 64L << 20" in act and "Looper.prepare()" in act
          and "Choreographer.getInstance().postFrameCallback(frame)" in act)
    jni = open(os.path.join(REPO, "tools", "android", "jni-host", "src", "lib.rs")).read()
    check("a new or lost surface makes the view host replace its wgpu surface on the kept device",
          "bpk_view_surface_gone(h.view)" in jni and "fn replace_surface" in open(os.path.join(
              REPO, "labs", "demos", "foafnaut", "native-renderer", "src", "gpu.rs")).read())
    # moto g06, 2026-12-08 (b9d9fe4efe): the soft keyboard gave surfaceChanged with a new size on
    # the same Surface; a second wgpu surface for that ANativeWindow failed in every frame
    # (ERROR_NATIVE_WINDOW_IN_USE_KHR). Decision tests: surface_step.rs (test_start_request.py --runtime).
    host_lib = open(os.path.join(REPO, "tools", "ios", "view-host", "src", "lib.rs")).read()
    check("the same window with a new size keeps its wgpu surface; a failed create waits for a surface event",
          "SurfaceStep::Reconfigure" in host_lib and "SurfaceStep::Wait" in host_lib
          and "\"createFailed\"" in host_lib and "surface::create(" not in host_lib.replace(
              "catch_unwind(AssertUnwindSafe(|| unsafe { surface::create(", ""))

    # Issue 1495, moto g06 runs of 2026-12-08 (bc3ae1276): frames every 425 to 1,137 ms; a first
    # start that compiled the layer raster pipeline for 23.8 s after the document start.
    do_frame = act[act.index("private void doFrame("):act.index("\n    }\n", act.index("private void doFrame("))]
    check("an animating loop asks for the next vsync before the tick's work and takes it back on stop",
          do_frame.index("postFrameCallback(frame)") < do_frame.index("BubblePopNative.tick(")
          and "removeFrameCallback(frame)" in do_frame)
    check("the render thread runs at display priority with a performance hint session",
          "THREAD_PRIORITY_URGENT_DISPLAY" in act and "createHintSession" in act
          and "reportActualWorkDuration" in act)
    loop_tick = loop_rs[loop_rs.index("    fn tick("):loop_rs.index("    fn split_line(")]
    check("the first tick makes the GPU and starts the pipeline compile before the document start",
          loop_tick.index("bpk_view_prepare_gpu(") < loop_tick.index("self.start_document(")
          and "warm_pipelines" in open(os.path.join(REPO, "tools", "ios", "view-host", "src", "lib.rs")).read())
    check("startup and tick records: bubblepopStartup, lag, gap, turns",
          '"bubblepopStartup"' in loop_rs and '"lag"' in loop_rs and '"gap"' in loop_rs
          and '"presentation"' in loop_rs and "bubblepopStartup" in act)
    # Issue 1495, moto g06 runs of 2026-12-08 (f354c2d4f5): the second start's first presentation
    # turn took 4.4 s against 0.5 s; the engine thread ran at normal priority outside the hint
    # session. Fonts: 482 ms copy on the first start, 118 ms walk of the assets on the second.
    engine_rs = open(os.path.join(REPO, "tools", "ios", "view-host", "src", "engine_thread.rs")).read()
    jni_rs = open(os.path.join(REPO, "tools", "android", "jni-host", "src", "lib.rs")).read()
    check("the engine thread takes the caller's priority and is in the hint session",
          "set_own_nice" in engine_rs and "engineTid" in jni_rs and "BubblePopNative.engineTid()" in act
          and act.index("BubblePopNative.engineTid()") < act.index("createHintSession"))
    lib_py = open(os.path.join(HERE, "build_android_lib.py")).read()
    check("the fonts are copied from an index with no walk of the assets, once for each index",
          'write_index(assets, "fonts")' in lib_py and 'folder + "-index.txt"' in act and 'copyIndexed("fonts", fonts' in act and '".copied"' in act)

    # The offline page (issue 1473): the APK carries Particle Rex as assets/particle-rex with the
    # same files as the iOS app's `particle-rex` folder, the app copies it and gives its path to
    # bpk_view_set_offline_page through setOfflinePage.
    import hashlib
    A = load("android_lib", os.path.join(HERE, "build_android_lib.py"))
    src = os.path.join(REPO, "tools", "ios", "pages", "particle-rex")
    with tempfile.TemporaryDirectory() as tmp:
        assets = os.path.join(tmp, "assets")
        A.stage_assets(assets, os.path.join(REPO, "tools", "ios", "pages", "foafnaut-ident-sound-noconv.html"))
        def sha(path):
            with open(path, "rb") as f:
                return hashlib.sha256(f.read()).hexdigest()
        def tree(root):
            return sorted(os.path.relpath(os.path.join(r, n), root) for r, _d, ns in os.walk(root) for n in ns)
        staged = os.path.join(assets, "particle-rex", "index.html")
        check("apk assets: particle-rex/index.html has the SHA-256 of the source file",
              os.path.isfile(staged) and sha(staged) == sha(os.path.join(src, "index.html")))
        check("apk assets: particle-rex has the file list of the iOS folder (%d files)" % len(tree(src)),
              tree(os.path.join(assets, "particle-rex")) == tree(src))
        idx = open(os.path.join(assets, "particle-rex-index.txt")).read().split()
        check("apk assets: particle-rex-index.txt names each file", all(n in idx for n in tree(src)))
        with open(staged, "ab") as f:
            f.write(b" ")
        check("mutation: a changed staged index.html is found", sha(staged) != sha(os.path.join(src, "index.html")))
    check("the APK uses the iOS offline page folder", A.ios.OFFLINE_PAGE == src)
    nat = open(os.path.join(app, "BubblePopNative.java")).read()
    check("setOfflinePage links Java, the JNI crate and bpk_view_set_offline_page; the app logs bubblepopOffline",
          "static native int setOfflinePage(long host, String path);" in nat
          and "Java_org_factoidal_foafnaut_android_BubblePopNative_setOfflinePage" in jni_rs
          and "bpk_view_set_offline_page(h.view, p.as_ptr())" in jni_rs
          and "BubblePopNative.setOfflinePage(host, offline.getAbsolutePath())" in act
          and '"particle-rex.copied"' in act and "bubblepopOffline" in act)
    gpu_rs = open(os.path.join(REPO, "labs", "demos", "foafnaut", "native-renderer", "src", "gpu.rs")).read()
    check("the warm thread compiles the base kinds first and a frame does not wait for it",
          "rasterWgslBase" in gpu_rs and "fn wait_warm" not in gpu_rs and "take_warmed" in gpu_rs)

    passed = sum(T.RESULTS)
    print("%d pass, %d fail (out of %d)" % (passed, len(T.RESULTS) - passed, len(T.RESULTS)))
    sys.exit(0 if passed == len(T.RESULTS) else 1)


if __name__ == "__main__":
    main()
