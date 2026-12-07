# Foafnaut for Android (2026-12-07)

Tracking: https://github.com/danbri/factoidal-core/issues/1495 (Foafnaut for Android). Skill:
[`skills/foafnaut-android/SKILL.md`](../../skills/foafnaut-android/SKILL.md). Status: a record of
the first landing and a proposal of stages. The owner approves the stages and the decisions of
section 7.

Owner, 2026-12-07, verbatim: "Also launch a subagent to create an Android version of Foafnaut,
with skills, docs , tools etc"

## 1. Result

- The Android build uses the iOS build. One flag function (`flag_groups` in
  `tools/ios/build_device_lib.py`) gives the flags of both; the Android script changes only the
  target words, the TLS model of the runtime and one Apple header of mimalloc. A Linux test checks
  that the two flag sets are equal without the target words.
- The Android host uses the iOS view host crate (`tools/ios/view-host`), not a copy. The only
  platform branch in its frame path is the surface: `CAMetalLayer` on iOS, `ANativeWindow` with
  Vulkan on Android (`src/surface.rs`).
- A JNI crate (`tools/android/jni-host`) and a small Java app (`tools/android/app`) call the view
  host's C functions with the arguments of the iOS host.
- What ran on 2026-12-07 in a Linux container with no device and no KVM: section 6.

## 2. Rules that apply

From `CLAUDE.md`: browser decisions are in Lean ("Foafnaut is native first"); a new host asks the
engine for frames with the request contract of the other hosts ("Rendering speed", 2026-12-03);
the phone work must hold for all web content; a device build uses the reference optimisation
(`-O3 -DNDEBUG -fwrapv -ffp-contract=off`, heartbeat removed); page JavaScript runs on
BubblePopJS only (no Android WebView, no V8); boring mode follows the platform's conventions
(on Android, Chrome for Android is the common convention: a Claude reading, not the owner's
words, to confirm).

## 3. What is shared and what is new

| Part | Shared with | New for Android |
| --- | --- | --- |
| Lean engine C, Lean core, runtime | iOS and desktop: same sources, `flag_groups` | NDK clang, `-target aarch64-linux-android29 --sysroot`, no `-ftls-model=local-exec` |
| libuv | iOS: same tag v1.48.0 | CMake with the NDK toolchain file |
| View host (`tools/ios/view-host`) | iOS: the same crate (frame request, document runtime, browser host, network, TLS, fonts, tabs) | `surface.rs` Android branch; Cargo target dependencies (wgpu `vulkan`) |
| Renderer (`native-renderer`) | iOS and desktop | feature `vulkan` |
| TLS transport (`native-desktop/src/tls.rs`) | desktop and iOS | cfg lines: Android takes the iOS trust path (`tls_roots.rs`) |
| JNI crate (`tools/android/jni-host`) | none | cdylib `libfoafnaut.so`; links the Lean archives |
| App (`tools/android/app`) | none | Activity, SurfaceView, Choreographer loop |

Two consequences:

1. The runtime TLS model. The iOS runtime C++ uses `-ftls-model=local-exec`, because it links into
   the app binary. On Android it links into a shared library that `System.loadLibrary` opens, where
   local-exec is not valid. The Android build uses the compiler default (general-dynamic). This
   may cost time in the Lean runtime's thread-local reads; stage 4 measures it.
2. The frame loop. `tools/ios/BubblePopView.m` (more than 2,000 lines) holds host policy: the rule
   that makes no engine call when nothing changes, the scale rule, script turns, touch, sound, the
   frame records. The Android activity has only the first part (document start, render request,
   the animate flag). Proposal: move that policy into the shared Rust view host, so that iOS and
   Android call one copy, as the shared host core of section 4 of
   [the iOS browser foundation record](2026-12-03-foafnaut-ios-browser-foundation.md) says for the
   desktop and iOS hosts. Until then the Android app is a stage 2 skeleton.

## 4. Stages

Each stage has its check. The stage list is also in the issue.

0. **Toolchain; engine C compiles.** `tools/android/build-device.sh fetch core-c runtime libuv
   core engine` with NDK r27c exits 0; `build-device.sh check` (cargo check of the view host and
   the JNI crate for `aarch64-linux-android`) exits 0.
1. **The library links; one frame.** `build-device.sh host` links `libfoafnaut.so` with no
   unresolved symbol; on an emulator or device, one frame of the bundled page is drawn and written
   as a PNG, and compared with the Linux render of the same page (the picture compare of
   `skills/rendering-performance`).
2. **App with the bundled ident page.** The APK installs and shows the page; touch reaches Lean;
   frame records as JSON lines in `adb logcat`. 2b: sound through AAudio (`audio_sink.c` has
   CoreAudio and ALSA consumers; Android needs a third one, built today with
   `L4_AUDIO_NO_DEVICE`).
3. **The browser.** Address bar, navigation, network, TLS trust from the Android system store
   (`rustls-platform-verifier` on Android, which needs a JNI context and its Android component,
   with the WebPKI choice in Settings as on iOS). The view host's `platform` fact is `"ios"` in
   `browser_host.rs` today; Android needs its own value, decided in Lean.
4. **Speed gates on a device.** The checks of `skills/rendering-performance/SKILL.md` (frame budget
   gate, Checklist 3: CPU time of the process, thermal state, no work when nothing changes) on a
   named Android device, at `-O3`.

## 5. Trust boundary

Host code that is not Lean, and its Lean contract:

| Code | What it does | Contract |
| --- | --- | --- |
| `tools/android/jni-host/src/lib.rs` | converts Java strings to C strings, gets the `ANativeWindow`, calls `bpk_view_*` | the C ABI of the view host, unchanged; no decision |
| `FoafnautActivity.java` | size, density, frame time, asset copy | facts only; the request fields of the iOS host |
| `tools/ios/view-host` (shared) | as on iOS | as recorded for iOS (issue 1473 glue approval of 2026-12-06) |
| wgpu Vulkan backend, the device's Vulkan driver | GPU work | the same contract as Metal on iOS |
| `jni` 0.21.1 crate (and its dependencies) | JNI string and object calls | external code: no decision; listed for the "external code" record of https://github.com/danbri/factoidal-core/issues/1176 |
| rustls 0.23.46 with ring | TLS | as on iOS and desktop (ring pin of the AES policy) |
| HACL\* `Lib_Memzero0.c` with `-DLINUX_NO_EXPLICIT_BZERO` | zeroes secret buffers | HACL\*'s own fallback loop through a volatile pointer, because bionic has no `explicit_bzero`; whether the compiled loop stays (no dead-store removal) is to check on the Android object, as `skills/crypto-policy` asks for compiled code |

## 6. What ran on 2026-12-07

Container: Linux x86-64, 4 CPUs, no `/dev/kvm`, no device. Installed in `/home/user/android-sdk`
(outside the repository): NDK r27c, command-line tools 11076708, platform `android-35`,
build-tools 35.0.0, platform-tools. `dl.google.com` was reachable.

- `tools/android/test_build_android.py`: 31 pass, 0 fail (out of 31).
- `tools/ios/test_build_device.py` after the shared hooks: 62 pass, 0 fail (out of 62).
- `cargo check --release --target aarch64-linux-android` of `tools/ios/view-host` and of
  `tools/android/jni-host`: exit 0 (step `check`).
- `javac --release 11` of the app sources against `android-35/android.jar`: exit 0.
- Stage 0 compile at `-O3` with NDK r27c (clang 18.0.3), API 29, 4 jobs, 24 minutes from fetch to the engine archive (16:09 to 16:33 UTC):
  runtime 36 of 36 C++ units; libuv (CMake) built; Lean core 862 of 862 C files; Std.Time and the
  HTTP/1 codec 124 of 124; engine 713 of 713 (628 Lean C of the library, 64 Lean C of the lab, 21
  hand-written C). One file failed at first: HACL\* `Lib_Memzero0.c` calls `explicit_bzero`, which
  bionic does not have (it has `memset_explicit` from API 34). The Android build now gives that
  file HACL\*'s own switch `-DLINUX_NO_EXPLICIT_BZERO`, which selects HACL\*'s volatile-pointer
  loop; the file then compiled. The engine C lists came from the native build of
  `labs/demos/foafnaut/.build/web-render` in another checkout (commit `5a7fc4faa`), not from this
  commit: see the next item.
- Link (`host` step): `libfoafnaut.so` linked, 103,599,448 bytes, 10 JNI exports, needs only
  `libandroid`, `libdl`, `libm`, `libc`, LOAD segments aligned to 16 KB. It had 4 undefined
  symbols (`initialize_l4factoidal_L4Factoidal_HTTP_ClientH2Wire`, `web_http2_lean_start`,
  `web_http2_lean_receive`, `web_http_lean_codec`): the hand-written shim `web_http1_shim.c` is
  newer than the Lean C lists of commit `5a7fc4faa`, which have no `ClientH2Wire`. The Android
  linker resolves all symbols at load, so this library would not load. The link now has
  `-Wl,--no-undefined` and stops on such a symbol (checked: the second link stopped with the same
  4 names). A library for stage 1 needs `build-web-render.sh --native` at the same commit as the
  host sources.
- APK (`apk` step, with the first library): `Foafnaut.apk`, 44,533,985 bytes, 70 files; the
  library stored (not compressed) and aligned to 16 KB (`zipalign -c -P 16` passes); signed with
  APK Signature Scheme v3 by a debug key outside the repository (`apksigner verify` passes). Not
  installed: no device and no emulator.
- Not run: stage 1 (no `/dev/kvm`, so no emulator; no device), any frame.

## 7. Decisions for the owner

1. Minimum Android version. Proposal: Android 10 (API 29): ELF thread-local storage in bionic
   (no emulated TLS), Vulkan 1.1 required on 64-bit devices of that level (wgpu's Vulkan backend
   needs it), AAudio.
2. Signing key and channel: APK side-load (a debug key outside the repository is enough for the
   owner's own devices), Play Store internal testing (needs a Play Console account and an upload
   key), or both. No key goes into the repository.
3. Test device: a named phone, or the emulator in `danbri/factoidal-builds` CI only for now
   (GitHub's Linux runners have KVM).
4. 32-bit ARM and x86-64 Android: not built. The x86-64 slice is needed for the emulator in CI.

## 8. Related work

- https://github.com/danbri/factoidal/issues/1198 (native Factoidal library for iOS and Android
  from Lean's C output) and its record
  [2026-10-29-mobile-native-library.md](2026-10-29-mobile-native-library.md): targets, 16 KB page
  alignment, the JNI library form.
- https://github.com/danbri/factoidal-core/issues/1337 (Build Foafnaut for iOS and define
  BubblePopView), https://github.com/danbri/factoidal-core/issues/1473 (iOS address bar,
  navigation and network), https://github.com/danbri/factoidal-core/issues/1381 (frame path: 60
  to 90 Hz, frame budget gate), https://github.com/danbri/factoidal-core/issues/1383 (compositor
  layers on the GPU), https://github.com/danbri/factoidal-core/issues/1389 (steady frame),
  https://github.com/danbri/factoidal-core/issues/458 (host contract in Lean),
  https://github.com/danbri/factoidal-core/issues/1233 (native desktop host without Deno).
- [BubblePopKit view](2026-12-01-bubblepopkit-view.md) and
  [native UI reconciliation](2026-12-05-native-ui-reconciliation.md).
- Android developer documentation: 16 KB page sizes
  (https://developer.android.com/guide/practices/page-sizes), the NDK with other build systems
  (https://developer.android.com/ndk/guides/other_build_systems).
