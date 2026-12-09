---
name: foafnaut-android
description: Build the Foafnaut engine and host for Android. Covers the NDK and SDK install, tools/android/build-device.sh (the iOS flag function with the NDK target words), the JNI crate over the shared view host (tools/ios/view-host), the APK with no Gradle, the Linux test, what has run in a container and what has not, and the traps. Read before Android work on Foafnaut or BubblePopKit.
---

# Foafnaut for Android

Tracking: https://github.com/danbri/factoidal-core/issues/1495 (Foafnaut for Android). Record and
stages: [`docs/designissues/2026-12-07-foafnaut-android.md`](../../docs/designissues/2026-12-07-foafnaut-android.md).
Read [the foafnaut skill](../foafnaut/SKILL.md) and [the iOS skill](../foafnaut-ios/SKILL.md)
first: the Android build is the iOS build with other target words.

## Goal (owner, 2026-12-07)

Owner, verbatim: "Also launch a subagent to create an Android version of Foafnaut, with skills,
docs , tools etc". The Android host passes facts (touch, size, density, network bytes, fonts
directory) and moves bytes (frames, sound). All browser decisions are in Lean.

Owner, 2026-12-07, verbatim: "ALSO I want to try an Android build. I have a brand new 89 GBP
Motorolo Moto g 06 phone with wifi but no 5G connection. It is low end but should be capable of
running a web browser, and should be a good test of whether our browser respects the low end. Can
you prepare a suitable Android build on this macbook and we transfer it via USB-C? We'll need some
Android SDK or similar on here, hopefully not too bulky."

The phone (moto g06, 2025; sources in section 9 of the record): MediaTek Helio G81 (2 Cortex-A75
at 2.0 GHz, 6 Cortex-A55 at 1.7 GHz), Mali-G52 MC2, 4 GB RAM, 6.88 inch 720 x 1640 IPS LCD at
120 Hz (not 90 Hz), Android 15, Wi-Fi 5. ABI arm64-v8a.

## Rules

1. **One flag function.** Every compiler flag is in `flag_groups` of
   `tools/ios/build_device_lib.py`. `tools/android/build_android_lib.py` changes only the three
   hooks of `Ctx`: `target_flags` (`-target aarch64-linux-android29 --sysroot <NDK sysroot>`),
   `tls_flags` (none: the runtime goes into a shared library, so not local-exec) and
   `mimalloc_defines` (no `-include mach/vm_statistics.h`). Do not add a flag in the Android
   file. Check: `python3 tools/android/test_build_android.py` compares the two flag sets.
2. **One view host.** The Android host links `tools/ios/view-host` (crate type `rlib`) into
   `libfoafnaut.so`. A platform difference goes behind `cfg(target_os = "android")` in that
   crate (first one: `src/surface.rs`), never into a copy.
3. **The same request contract, one frame loop.** The render request has the fields of
   `tools/ios/BubblePopView.m`. The frame-loop policy is in the shared view host:
   `src/frame_policy.rs` (pure rules: skip rule, scale rule, when the loop stops, page clock, the
   record each second) and `src/frame_loop.rs` (`bpk_loop_*`: tick, touch, pan, key, long press,
   device facts). Java asks for the next Choreographer frame only while `tick` answers bit 1, and
   passes facts. Do not write a rule of the loop in Java. The iOS host still has its Objective-C
   copy; moving it onto `bpk_loop_*` is the next step (record section 3).
4. **Reference optimisation for a device build.** `-O3` with the iOS flags. `BUBBLEPOP_OPT=-O1`
   makes a quick-check build; the script says so and no speed number comes from it.
5. **No library call on the main thread.** Every `BubblePopNative` call runs on the render thread
   (`foafnaut-render` in `FoafnautActivity`); the main thread posts with `send` and never waits.
   Surface callbacks post and return. Answers that change views go back with `main.post`.
6. **No key in the repository.** The APK step signs with `BUBBLEPOP_ANDROID_KEYSTORE` (default
   `~/.android/debug.keystore`).

## Setup (Linux x86-64)

```sh
mkdir -p ~/android-sdk && cd ~/android-sdk
curl -fL -o ndk.zip https://dl.google.com/android/repository/android-ndk-r27c-linux.zip && unzip -q ndk.zip
curl -fL -o clt.zip https://dl.google.com/android/repository/commandlinetools-linux-11076708_latest.zip
mkdir -p cmdline-tools && unzip -q clt.zip -d cmdline-tools && mv cmdline-tools/cmdline-tools cmdline-tools/latest
yes | cmdline-tools/latest/bin/sdkmanager --sdk_root=$HOME/android-sdk \
  "platforms;android-35" "build-tools;35.0.0" "platform-tools"
rustup target add aarch64-linux-android
export ANDROID_NDK_HOME=$HOME/android-sdk/android-ndk-r27c ANDROID_HOME=$HOME/android-sdk
export PATH=$HOME/.elan/bin:$PATH     # lean, for the core-c and runtime steps
```

About 3.5 GB on disk (NDK 2.6 GB). Debug key, outside the repository:
`keytool -genkeypair -keystore ~/.android/debug.keystore -storepass android -alias androiddebugkey -keypass android -keyalg RSA -validity 10000 -dname CN=debug`.

## Build on the Mac (owner's MacBook, USB-C to the phone)

```sh
tools/android/mac-setup.sh            # once: SDK tools, adb, NDK r27c, Rust target, debug key
tools/android/mac-build.sh --web-render-dir /private/tmp/factoidal-<commit>/labs/demos/foafnaut/.build/web-render
```

`mac-setup.sh` installs under `$ANDROID_HOME` (default `~/Library/Android/sdk`), smallest first:
command-line tools, `platform-tools` (adb), `build-tools;35.0.0`, `platforms;android-35`,
`ndk;27.2.12479018` (r27c). No Android Studio, no emulator, no system image, no sudo. It needs
Java 17 or later, curl, unzip and rustup, and prints the disk used. Expected size: about 2.5 to
3 GB, nearly all the NDK (the Linux NDK r27c is 2.6 GB; the macOS one is not measured here).
The NDK's macOS directory is named `darwin-x86_64` but holds universal binaries (x86_64 and
arm64) since r23b; `mac-setup.sh` prints `lipo -archs` of its clang and asks for Rosetta only
when arm64 is missing. `BUBBLEPOP_NDK_HOST` overrides the directory name.

`mac-build.sh` runs the build steps below with the macOS NDK, at `-O3`, 8 jobs, output in
`~/Library/Caches/foafnaut-android/arm64-v8a` (3 to 4 GB; `--clean` removes the objects at the
end), then `adb install -r` and 60 s of `adb logcat` when exactly one phone is ready. Without
`--web-render-dir` it runs `build-web-render.sh --source-only` in the checkout (a Lean build on
the laptop: avoid it when a built tree of the same commit exists). `--print-commands` prints every
command and needs no tool.

### On the phone (moto g06, Android 15)

1. Settings > About phone: tap **Build number** 7 times, then give the screen lock PIN.
   "You are now a developer" shows.
2. Settings > System > Developer options: turn on **USB debugging**.
3. Connect the phone to the Mac with a USB-C cable that carries data (a charge-only cable shows
   no device).
4. On the phone, "Allow USB debugging?" shows the Mac's RSA key fingerprint: tick "Always allow
   from this computer" and tap Allow. `adb devices -l` then shows the phone as `device` (as
   `unauthorized` until you allow).
5. `mac-build.sh` installs the app. Google Play Protect can ask to scan an app from an unknown
   source: let it scan, or tap "Install anyway". The app is "Foafnaut" in the app list.
6. Records: `adb logcat -s Foafnaut` (one `bubblepopFrames` line each second while frames run,
   `bubblepopIdle` when the loop stops). Options: `adb shell am start -n
   org.factoidal.foafnaut.android/.FoafnautActivity --ei layers 0` (plain path), `--ei browser 0`
   (the bundled page only, no chrome), `--ei browser 2` (the chrome, started on the bundled ident
   page; the default `1` starts on the new tab page, owner 2026-12-08: "Also we need a start
   page"), `--es tlsRoots webpki` (the Mozilla roots), `--es sound off` (the launch option of the
   sound setting: the engine gives silence to the AAudio sink; it wins over Settings, issue
   https://github.com/danbri/factoidal-core/issues/1528). Sound goes to AAudio (record section 16);
   between 21:00 and 06:00 UK time set the media volume to 0 before a start on the moto g06.
7. After the tests, turn USB debugging off again.

## Build (Linux)

```sh
tools/android/build-device.sh --print-commands all      # every command, no tool needed
tools/android/build-device.sh check                      # cargo check, no Lean archive needed
BUBBLEPOP_WORK=$HOME/android-build tools/android/build-device.sh --jobs 4 \
  --web-render-dir labs/demos/foafnaut/.build/web-render \
  fetch core-c runtime libuv core engine host apk
tools/android/build-device.sh install logcat 60         # needs adb and a device or emulator
```

`--web-render-dir` is the directory that `labs/demos/foafnaut/build-web-render.sh --native`
writes (the lists of engine C files). It may be that of another checkout of the same commit.
Environment: `BUBBLEPOP_ANDROID_API` (default 29), `BUBBLEPOP_OPT`, `BUBBLEPOP_WORK`
(default `$TMPDIR/bubblepop-android-build/arm64-v8a`), `CARGO_TARGET_DIR`.

## What has run

2026-12-07, first pass (Linux container, no device, no `/dev/kvm`): stage 0 compiled; the first
link had 4 undefined HTTP/2 symbols (trap 5).

2026-12-07, second pass (same container, merge commit `c46bbf716` of `wip/1495-android-device`;
after that merge of `main` 64 engine files compiled again):

- `build-web-render.sh --source-only` in the same checkout (17 minutes after a first run that the
  30-minute background limit stopped); then `build-device.sh runtime libuv core engine host apk`
  at `-O3`: engine 720 of 720 compiled (5.6 minutes on 4 CPUs).
- `libfoafnaut.so` linked with `--no-undefined`: 318 undefined dynamic symbols, all in
  `libandroid`, `liblog`, `libdl`, `libm`, `libc` (the `host` step checks this with `llvm-nm`
  against the NDK sysroot of API 29). 12 JNI exports. LOAD segments aligned to 16 KB.
- Sizes: library 75,266,952 bytes stripped (text 73.9 MB, data 1.3 MB), 104,498,112 bytes
  unstripped (kept in `$BUBBLEPOP_WORK/symbols/arm64-v8a/`). APK 88,115,494 bytes: the library
  stored (Android maps it from the APK) and 18 MB of fonts compressed to about 12.8 MB.
  `--icf=all --gc-sections` at the link saved 1.6 MB (2%); not adopted.
- `zipalign -c -P 16` and `apksigner verify`: pass.
- Not run: an install, any frame, any memory or frame number (no device; section 12 of the
  record lists what the first phone run must report).

2026-12-07, first run on the moto g06 (APK of `df51fd2354`): four defects, causes and changes
in section 13 of the record. About 25 s of CPU for each render call that starts a new document;
"not responding" at start and after a return to the app; the loop stopped before the page's first
script wake; `systemFonts listFailed`. Third pass (branch `wip/1495-android-first-run`): render
thread, loop through script wakes, pipelines kept across documents, surface replaced on the kept
device, no `fc-list` on Android, `gpuPipeline` and `bubblepopFrameSplit` lines. Not yet run on the
phone.

2026-12-08, runs of `bc3ae12766` on the moto g06 (record section 14): first start 25.2 s to the
first frame (raster pipeline 23.8 s in the Mali driver); second start 5.35 s (pipeline cache read,
raster 35.6 ms); frames every 425 to 1,137 ms with render calls of 25 to 50 ms; the address field got
no typed text; a black screen remains. Fourth pass (branch `wip/1495-android-speed`): one
`samplePixel` call site in the scene shader, pipelines compiled during the document start
(`gpuShaders`, `bpk_view_prepare_gpu`), `ImeText` for the keyboard, render thread at display priority
with a performance hint session, the next vsync asked for before an animating tick, `bubblepopStartup`,
tick split and surface lines, a `Foafnaut: starting` label.

### Records to read after a phone run

- `bubblepopStartup` (`side` host, then engine): where the time to the first frame went.
- `gpuWarm` (`started`, then `finishedBefore` and `waitMs`) and `gpuPipeline` (`warmRaster`, `raster`):
  whether the pipeline compile ran during the document start and was a cache hit after it.
- `bubblepopFrameSplit.tick` (`lag`, `gap`, `documentStart`, `presentation`, `network`) and the record's
  `turnMsMean`, `lagMsMean`, `tickGapMsMax`: the part of a frame outside the render call.
- `bubblepopSurface` (`created`, `changed` with orientation, `destroyed`, `firstPresented`) and
  `bubblepopLifecycle`: which black screen it was and when it ended.
- `bubblepopHint`: whether the performance hint session exists.
- `bubblepopEngineThread` (`nice`, `set`) and `bubblepopHint.engineTid`: whether the engine thread runs
  at display priority and in the hint session (trap 24).

2026-12-08, fifth pass (branch `wip/1495-first-use`, record section 15): shader kinds, the engine
thread at its caller's priority and in the hint session, fonts from an index, the theme colour until
the first picture, the resampler table made at first use; layers gate 14 of 14 pages at scale 3 and
with the library of `49ad4f00e3` four pages at scale 2 (Particle Rex, both ident pages, paint-write-reads) pass; APK of
`49ad4f00e3` built, 316 undefined symbols, all in NDK system libraries. Not run on the phone yet.

## Profile on the phone

The manifest has `<profileable android:shell="true"/>` (the app stays non-debuggable). With the
phone on USB and the app running the slow case (NDK r27c's simpleperf; `$W` the build work
directory, whose `symbols/arm64-v8a/libfoafnaut.so` is the unstripped library of the same build):

```sh
NDK=$ANDROID_NDK_HOME; W=$BUBBLEPOP_WORK
adb shell am force-stop org.factoidal.foafnaut.android
python3 $NDK/simpleperf/app_profiler.py -p org.factoidal.foafnaut.android \
  --ndk_path $NDK -lib $W/symbols/arm64-v8a \
  -r "-e cpu-clock -f 1000 -g --duration 40" -a .FoafnautActivity -o perf.data
python3 $NDK/simpleperf/report.py -i perf.data --symfs binary_cache \
  --sort comm,dso,symbol --children > perf-report.txt      # by thread, library, function
python3 $NDK/simpleperf/report_html.py -i perf.data --binary_cache binary_cache -o perf.html
```

`-a` starts the activity and records from its start. To name file offsets of `libfoafnaut.so` by
hand: `python3 tools/android/symbolize.py $W/symbols/arm64-v8a/libfoafnaut.so --apk Foafnaut.apk
0x4347028 ...` (it refuses an unstripped library of another build; use the copy from the machine
that built the APK: on the Mac, `~/Library/Caches/foafnaut-android/arm64-v8a/symbols/arm64-v8a/`).
Memory split: `adb shell dumpsys meminfo org.factoidal.foafnaut.android`. Read first: the share of `libGLES_mali.so`
or `libvulkan` (driver shader compiler), of `libfoafnaut.so` (engine and host), and the thread
names (`foafnaut-render`, driver threads). The records to read with it: `gpuPipeline` (ms of each
pipeline made) and `bubblepopFrameSplit` (stages of a slow frame).

## Code map

- `tools/android/build-device.sh`, `build_android_lib.py`: steps fetch, core-c, runtime, libuv,
  core, engine (from the iOS script), check, host, apk, install, logcat.
- `tools/android/test_build_android.py`: Linux test; uses the synthetic tree of
  `tools/ios/test_build_device.py`.
- Text controls of a page (2026-12-08, issue 1473): the keyboard bit of `bpk_loop_tick` is also set
  while a script turn has `textEntry`, and `bpk_loop_key` then sends the keys to the page; the Java
  needs no change. `EditorInfo` stays a URI field with no suggestions, also for a password control
  (a gap: Android has no secure-entry flag for it yet). Test of the shared path:
  `tools/ios/test_page_text_input.py --lib LIB`.
- Sound (issue https://github.com/danbri/factoidal-core/issues/1528, record section 16): the
  `aaudio` consumer of `formal/lean4/ffi/audio_sink.c` (dlopen of `libaaudio.so`; no new link),
  built by default (`--audio device`; `--audio none` builds no output). `FoafnautActivity.prepareAudio`
  sets `FOAFNAUT_AUDIO_SINK=aaudio`, `FOAFNAUT_AUDIO_RATE` and `FOAFNAUT_SOUND`. "Sound: on/off" is
  a Lean setting (`L4Factoidal.WebAudio.Sound`); the view host gives the saved value to the engine
  (op `sound`). Log lines `bubblepopAudio` (`session`, `setting`). Test of the engine side:
  `python3 tools/ios/test_sound_setting.py --lib LIB` (the `wav:` sink, silence with "Sound: off").
- `tools/android/test_ime_text.py`: compiles `ImeText.java` with `tests/ImeTextTest.java` (javac, no
  Android SDK) and runs the keyboard edit sequences.
- `tools/android/jni-host/`: `libfoafnaut.so`. `build.rs` links the Lean archives (one
  `--start-group`) and `c++_static` when `BUBBLEPOP_ANDROID_LIBS` is set; `src/lib.rs` has one
  JNI function for each native method of `BubblePopNative.java`.
- `tools/android/app/`: `AndroidManifest.xml` (API 29, Vulkan 1.1 required, INTERNET),
  `BubblePopNative.java` (the natives and the answer bits), `FoafnautActivity.java` (insets,
  Choreographer loop that runs only while `tick` answers bit 1, device facts each second, host
  actions), `PageView.java` (touch, pan after the touch slop with fling speed, long press,
  keyboard for the address field).
- Offline page (https://github.com/danbri/factoidal-core/issues/1473): the apk step puts
  `tools/ios/pages/particle-rex` into the APK as `assets/particle-rex` (`stage_assets`); the app
  copies it to `files/particle-rex` (`copyIndexed`) and calls `BubblePopNative.setOfflinePage`, which
  calls `bpk_view_set_offline_page` as iOS does. Log line `bubblepopOffline`. Record section 15.9.
- `tools/android/mac-setup.sh`, `mac-build.sh`: the Mac toolchain and the build with install.
- Where bookmarks and history are stored (no local LWS server, no loopback listener):
  `docs/designissues/2026-12-08-foafnaut-profile-storage.md`.
- Bookmarks pod (https://github.com/danbri/factoidal-core/issues/1500): the sync is the view
  host's (`pod.rs`, `bpk_view_poll_pod` from `frame_loop.rs`), the same as on iOS. The access
  token is kept in `files/Foafnaut/pod-token` of the app's private storage, written by
  `FoafnautActivity.writePodToken` when the host action `{"podToken","store":"file"}` comes (Lean
  chooses the store: `WebPod.tokenStore`, risk `Risk.podTokenInPlainFile`), and given back at start
  with `BubblePopNative.setPodToken`. Not the Android Keystore yet:
  https://github.com/danbri/factoidal-core/issues/1504 (expected failure in
  `test_build_android.py`). The Java side is not compiled in the Linux container (no SDK): build
  it on the Mac before a phone run.
- Shared: `tools/ios/view-host/src/surface.rs` (the surface for each platform),
  `frame_policy.rs` and `frame_loop.rs` (the frame loop), `tls_roots.rs` (Android system store).

## Traps

1. `cargo check` of the view host for Android failed until the cfg lines of
   `labs/demos/foafnaut/native-desktop/src/tls.rs` covered Android: that file is compiled into the
   view host by `#[path]`, and its non-iOS branch uses `rustls-native-certs`, which the view host
   does not depend on (2026-12-07).
2. `ring` compiles C in its build script, so `cargo check` also needs `CC_aarch64_linux_android`;
   `build-device.sh` sets it (`cargo_env`). A plain `cargo check --target aarch64-linux-android`
   fails without it.
3. The `rlib` crate type was added to the view host so that the JNI crate can depend on it. The
   iOS app still links the `staticlib` output.
4. The engine's `platform` fact is `"ios"` (`browser_host.rs`, `fonts.rs`); on Android it must
   become a Lean-decided value (stage 3), not a string changed in Rust. Until then Lean applies
   the iOS conventions on Android (viewport `meta`, the tab list, the touch menu). Expected
   failure in `test_build_android.py`, https://github.com/danbri/factoidal-core/issues/1495.
5. The engine C lists (`--web-render-dir`) and the hand-written C must be of one commit. On
   2026-12-07 the lists came from another checkout's build of an older commit, while the shim C
   was newer; the library linked with 4 undefined HTTP/2 symbols and would not have loaded (the
   Android linker resolves every symbol at load). The link now has `-Wl,--no-undefined`. Run
   `labs/demos/foafnaut/build-web-render.sh --native` in the same checkout first.
6. Bionic has no `explicit_bzero`. HACL\* `Lib_Memzero0.c` gets `-DLINUX_NO_EXPLICIT_BZERO`
   (hook `hand_c_defines` in `build_android_lib.py`), which selects HACL\*'s volatile loop.
7. The APK stores `libfoafnaut.so` uncompressed (`zip -n .so`) because the manifest sets
   `extractNativeLibs="false"`; a compressed library would not install.
8. A JNI `extern` declaration links whatever its parameters are; a wrong one fails only at run
   time. On 2026-12-07 the first draft declared `bpk_view_set_build_commit(view, commit)`; the
   view host takes `(commit)`. `test_build_android.py` now compares the parameter count of every
   `bpk_view_*` and `bpk_loop_*` declaration with the view host's definition.
9. Android 15 draws an app that targets API 35 under the status and navigation bars. The
   activity puts the page view inside the system bar insets (as the iOS view uses the safe area).
10. A background command of a Claude session stops after 30 minutes unless it asks for a longer
   limit; `build-web-render.sh --source-only` from a cold lab build took longer and was stopped
   (2026-12-07). Give such builds `timeout` 7,200,000 ms; the build resumes from its cache.
11. `adb devices` shows `unauthorized` until the person allows the Mac's key on the phone; a
   charge-only USB-C cable shows no device at all.
12. A tick that the skip rule answers must not stop the loop while the page has a script wake.
   iOS returns before its display link rule; the first Rust port computed the rule again with
   `rendered: false` and the ident page did not animate on the moto g06 (2026-12-07). Rule:
   `frame_policy::skipped_activity`, with its test.
13. Choreographer on the main thread with the library call in `doFrame` blocks input for the
   whole render call: Android shows "not responding" after 10 s (2026-12-07, 25 s frames). The
   loop runs on its own Looper thread (rule 5). A Java thread has about 1 MiB of stack by
   default; the render thread asks for 64 MiB, as deep Lean recursion needs more than 1 MiB.
14. Android gives a new `Surface` (a new `ANativeWindow`) after the app returns from the
   background. A wgpu surface made once from the first window then draws to nothing: black
   screen (2026-12-07). The view host replaces the wgpu surface and keeps the device
   (`bpk_view_surface_gone`, `Gpu::replace_surface`). Only for a NEW window: see trap 27.
15. A compiled pipeline belongs to the device, not to a document. Dropping the compositor at a
   new frame owner compiled the layer pipelines again for each new document; on a Mali-G52 this
   is the leading hypothesis for 25 s frames (record 13.1). Keep pipelines across owners
   (`Compositor::forget_owner`).
16. `fc-list` does not exist on Android; `cfg(unix)` covers Android. Give Android its own branch.
17. Archives in `$BUBBLEPOP_WORK` carry a stamp with the source paths; a build from another
   worktree recompiles them all ("objects were built with other flags"). And the engine C lists
   (`--web-render-dir`) must be of the same commit as the checkout (trap 5): a copied
   `.build/web-render` of an older commit links but carries an older engine.
18. A library with no GNU build id cannot be matched with its unstripped copy; simpleperf and
   llvm-symbolizer then name the wrong functions or none (first phone profile, 2026-12-07: offsets
   named a WebAudioRun loop as the caller of the Mali driver, from a copy of another build). The
   link has `--build-id=sha1`; `symbolize.py --apk` checks it.
19. Android drivers keep no pipeline cache of their own. The view host keeps one in the code cache
   directory (`gpuPipelineCache` lines); the first start after an install or update still compiles.
20. The engine's stack (2026-12-07). Layout recurses over the element tree, about 26 KiB of stack
   for each nesting level; the iPhone main thread (1 MiB) overflowed on the Guardian home page.
   The view host runs every engine call on its own thread with 64 MiB of stack
   (`tools/ios/view-host/src/engine_thread.rs`), so the stack of the Java render thread does not
   limit the engine. Do not call `web_session_*` from a JNI function directly: go through the view
   host. Skill `foafnaut-ios`, "Trap, engine stack".
21. A GPU driver inlines every shader function: the scene shader's 16 `samplePixel` call sites were
   compiled 16 times, 23.8 s for one pipeline on the Mali-G52 (2026-12-08). One call site in a loop;
   measure compile time on Mesa lavapipe, which inlines the same way (skill rendering-performance,
   checklist 1 item 7a), not on a desktop GPU or by SPIR-V size.
22. Gboard sends composing text. `BaseInputConnection` in fallback mode keeps it and sends it as one
   `ACTION_MULTIPLE` key event; a `sendKeyEvent` that takes only `ACTION_DOWN` drops it, and the
   address field stays empty (2026-12-08, owner: "i couldn't type in and visit an url"). Every edit
   goes through `ImeText`; test `tools/android/test_ime_text.py`.
23. A thread that Java starts has normal priority; the scheduler may keep it on a Cortex-A55 at a low
   clock. The render thread sets `THREAD_PRIORITY_URGENT_DISPLAY` and reports each tick to a
   `PerformanceHintManager` session (API 31+).
24. The thread that waits is not the thread that works. The Java render thread had display priority
   and the hint session, but every engine call runs on the view host's engine thread
   (`engine_thread.rs`), which had normal priority and was in no session. On the second start of the
   moto g06 the first presentation turn took 4.4 s against 0.5 s on the first start, when a pipeline
   compile on another thread kept the clocks up (2026-12-08). The engine thread takes its caller's
   nice value (`bubblepopEngineThread` line) and its id is in the hint session
   (`BubblePopNative.engineTid`, `bubblepopHint.engineTid`). Read `bubblepopEngineThread.set`: false
   means the kernel refused the nice value.
25. A shader holds only the draw kinds of its scene (`shaderKinds`: ellipse, line, polygon, path, dash,
   paint; rectangles and circles always). The warm thread compiles the base kinds (rect, circle,
   path), then all kinds; a frame takes a held pipeline whose kinds hold its scene's and compiles its
   own small text only when none does (`gpuPipeline` lines `frameHeld`, `kinds`). Record section 15.
26. `AssetManager.list` is slow: the walk of 18 MB of fonts cost 118 ms on a second start with nothing
   to copy. The APK has `fonts-index.txt` (and `particle-rex-index.txt`); the app copies from it on 4
   threads once and skips the copy when `fonts/.copied` (`particle-rex.copied`) names the same index.
27. Vulkan allows one `VkSurfaceKHR` for one `ANativeWindow`. `surfaceChanged` also comes with the
   SAME `Surface` and a new size: the soft keyboard opens or closes (720x1517 to 720x905) and the
   phone turns (1570x597). Until 2026-12-08 the view host made a second wgpu surface for the same
   window at each `surfaceChanged`; wgpu-hal 29.0.4 panicked with
   `ERROR_NATIVE_WINDOW_IN_USE_KHR` in every frame, about 60 times a second (moto g06, build
   b9d9fe4efe). Cost: the picture froze when the keyboard opened on Settings, so the pod token
   could not be typed; a rotation froze it too, with stretched letters after rotation (the last
   portrait picture, 720x1517, scaled by Android to the landscape window), and only a trip to the
   background and back (a new window) made it draw again. Rule (`tools/ios/view-host/src/surface_step.rs`): the same
   window pointer keeps its wgpu surface; the frame size from `surfaceChanged` (the activity
   passes it to each tick) goes to the engine as the render request's viewport, so the page is
   laid out again at the new width, and `Gpu::configure` gives the surface the size of that plan
   (`{"bubblepopSurface":"reconfigured","width","height","before"}`); only a new pointer makes a new wgpu surface. The wgpu
   surface holds a reference to its window, so a new window never has the old pointer. A create
   that fails writes one `{"bubblepopSurface":"createFailed"}` record and is not tried again until
   the next surface event. Tests: `python3 tools/ios/test_start_request.py --runtime`
   (`surface_step` tests), `tools/android/test_build_android.py`.
28. The keyboard bit must come from one rule on every answer of the loop. `frame_loop.rs` set
   `LOOP_KEYBOARD` in an input's answer (`wake_bits`) from the address field or a page text control
   (`textEntry`), but in a tick's answer (`after_tick`) from the address field only. The iOS
   asynchronous host reads the field state (`page_text_type`), not the bit, so only Android was hit:
   a tap on the Settings pod field showed the keyboard, the next tick hid it (`showKeyboard(false)`:
   `keyboard` false, `restartInput`), and the IME had no input connection, because
   `onCheckIsTextEditor` was false. Gboard letters and `adb shell input text` key events then reached
   no field. Cost (moto g06, build 918a0db85f, 2026-12-08): the owner could not type the pod address
   or the token ("keyboard pops up now but it does not appear to have focus in any of the text
   areas"). The engine was correct: on Linux the focus, `textEntry` and each typed `setValue` stay
   across the resize from 1517 to 905 pixels (`tools/ios/test_page_text_input.py`). Rule:
   `frame_policy::keyboard_wanted` for every keyboard bit, `frame_policy::key_route` for every key
   (checked by `test_build_android.py`). Records for the next phone run: `bubblepopText`
   (`route` page or address, `kind` text or key, `len` in code points, `engineMs`; never the text),
   `bubblepopTextShown` (events and ms from the first event to the next presented frame), and
   `bubblepopKeyboard` (each show and hide in the activity). A run of `bubblepopKeyboard` lines that
   alternate means that the bit is not stable again. The page scroll to the Tor section in the same
   run was not reproduced on Linux; the probable cause is taps that reached the page while the
   keyboard was hidden. Check it with these records on the phone.
29. A tap on a scrolled page must carry the scroll. The phone hosts scroll the page themselves
   (`nativeScroll`: the shell's `scroll`, device pixels), but the engine's script session does not
   scroll its page: `PageEvents.hitAt` took the viewport point of a touch as a page point. A tap on
   a page that the person had scrolled therefore hit the element at that point of the page's top.
   Cost (moto g06, build 4111872c53, 2026-12-08): a tap on the Settings pod field (about 1,200 CSS
   px down the page) gave no focus, the keys went to the address field (`bubblepopText` `route`
   `address`), and the pod address could not be typed or saved; two agent runs read it first as a
   keyboard defect and as wrong tap coordinates. The Linux test had passed because it used a
   window 3,000 CSS px high, so the field was in view with no scroll. Rule: `bpk_view_touch` gives
   the shown scroll (`BrowserView::shown_scroll`, divided by the zoom) as `scroll` `{x, y}` of
   the `actions` request (`TouchInput::with_scroll`), and `hitAt` adds it
   (`PointerState.shownScroll`). A page-input test for a phone host runs at the phone's viewport
   with the page scrolled (`tools/ios/test_page_text_input.py`, case 9). Also: a touch down during
   a fling only stops the fling (UIScrollView and Android `ScrollView` do the same), so a scripted
   tap less than about 3 s after a swipe is not a tap; wait until the `bubblepopFrames` records
   stop, and take the tap position from a screenshot made after that wait.
30. The host action `{"paste":MODE}` needs a handler in `FoafnautActivity.hostAction`. Until
   2026-12-08 the Android host had none, so a paste that the engine asked for (a row of its edit
   menu) did nothing. Now the activity reads `ClipboardManager` on the main thread and gives the
   text to the render thread (`BubblePopNative.paste`, the JNI wrapper of `bpk_loop_paste`); mode
   `page` types it into the page's focused control. A long press while a page control has the
   focus opens the engine's edit menu for it (Select All, Paste): trap 21 of
   `skills/foafnaut-ios/SKILL.md`, issue https://github.com/danbri/factoidal-core/issues/1518. Not
   run on the moto g06 when written.

## Sound on the moto g06 (owner, 2026-12-09)

Owner, verbatim: "Volume 0 on moto between 9pm and 6am when building". Between 21:00 and 06:00 UK time
(Europe/London), set the media volume to 0 before an install or a start:
`adb shell cmd media_session volume --stream 3 --set 0`. Outside those hours, do not change the volume.

## Text size and the pinch (issue 1568, 2026-12-09)

Record: `docs/designissues/2026-12-09-mobile-text-size.md`. `FoafnautActivity.start` gives
`Configuration.fontScale` to the view host (`BubblePopNative.setFontScale`); the engine multiplies the
text size of Settings or of the site by it. A pinch on `PageView` (`ScaleGestureDetector`) scales the
`SurfaceView` about the focus while the fingers move (no engine call), then `BubblePopNative.pinch`
saves the site's size; the scale stays until the next `PRESENTED` frame (`pinchDone`). Records in
logcat (tag `Foafnaut`): `bubblepopPinchUpdate`, `bubblepopPinchEnd`, `bubblepopPinchSettle`. Android
does not autosize pages with no viewport `meta`: its host lays pages out at the window width. Java
check on Linux: `javac` against the public `android.jar` (API 16) with a stub activity; the APK build
compiles the rest.

## adb over Wi-Fi from the Mac (2026-12-09)

With the phone on the cable: `adb -s SERIAL tcpip 5555`, then `adb connect PHONE_IP:5555` (the address from `adb shell ip -f inet addr show wlan0`). The phone keeps TCP mode until it restarts; after a restart, do it again on the cable, or use Developer options, Wireless debugging (`adb pair`). Trap: `adb connect` said "No route to host" while `ping` and `nc -z PHONE_IP 5555` from the same Mac succeeded. The `adb` server had been started earlier from another context; `adb kill-server` and a new `adb connect` fixed it.
