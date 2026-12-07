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
3. **The same request contract.** The render request has the fields of
   `tools/ios/BubblePopView.m`. Host policy that is only in that file (skip rule, scale rule,
   script turns, touch, sound, frame records) moves into the shared Rust view host before Android
   gets it; it is not written again in Java.
4. **Reference optimisation for a device build.** `-O3` with the iOS flags. `BUBBLEPOP_OPT=-O1`
   makes a quick-check build; the script says so and no speed number comes from it.
5. **No key in the repository.** The APK step signs with `BUBBLEPOP_ANDROID_KEYSTORE` (default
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

## Build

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

## What has run (2026-12-07, Linux container, no device, no `/dev/kvm`)

- `python3 tools/android/test_build_android.py`: 31 pass, 0 fail (out of 31).
- `build-device.sh check`: exit 0 for the view host and the JNI crate.
- Stage 0 at `-O3`: runtime 36 of 36, libuv, Lean core 862 of 862, Std.Time 124 of 124, engine 713
  of 713 compiled with NDK r27c (24 minutes on 4 CPUs, fetch included).
- `host`: `libfoafnaut.so` linked (104 MB), but with 4 undefined symbols from mixed sources
  (trap 5); with `--no-undefined` that link now stops.
- `apk`: an APK built, aligned and signed (with the library of the first link).
- Not run: an install, any frame, any emulator (stages 1 to 4 of
  https://github.com/danbri/factoidal-core/issues/1495). Section 6 of the record has the numbers.

## Code map

- `tools/android/build-device.sh`, `build_android_lib.py`: steps fetch, core-c, runtime, libuv,
  core, engine (from the iOS script), check, host, apk, install, logcat.
- `tools/android/test_build_android.py`: Linux test; uses the synthetic tree of
  `tools/ios/test_build_device.py`.
- `tools/android/jni-host/`: `libfoafnaut.so`. `build.rs` links the Lean archives (one
  `--start-group`) and `c++_static` when `BUBBLEPOP_ANDROID_LIBS` is set; `src/lib.rs` has one
  JNI function for each native method of `BubblePopNative.java`.
- `tools/android/app/`: `AndroidManifest.xml` (API 29, Vulkan 1.1 required),
  `BubblePopNative.java`, `FoafnautActivity.java` (SurfaceView, Choreographer).
- Shared: `tools/ios/view-host/src/surface.rs` (the surface for each platform).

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
   become a Lean-decided value (stage 3), not a string changed in Rust.
5. The engine C lists (`--web-render-dir`) and the hand-written C must be of one commit. On
   2026-12-07 the lists came from another checkout's build of an older commit, while the shim C
   was newer; the library linked with 4 undefined HTTP/2 symbols and would not have loaded (the
   Android linker resolves every symbol at load). The link now has `-Wl,--no-undefined`. Run
   `labs/demos/foafnaut/build-web-render.sh --native` in the same checkout first.
6. Bionic has no `explicit_bzero`. HACL\* `Lib_Memzero0.c` gets `-DLINUX_NO_EXPLICIT_BZERO`
   (hook `hand_c_defines` in `build_android_lib.py`), which selects HACL\*'s volatile loop.
7. The APK stores `libfoafnaut.so` uncompressed (`zip -n .so`) because the manifest sets
   `extractNativeLibs="false"`; a compressed library would not install.
