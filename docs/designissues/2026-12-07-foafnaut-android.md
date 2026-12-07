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
   State on 2026-12-07: the app has the engine-drawn browser (address bar, tabs, Settings),
   the bundled first page, touch, pan and fling, the keyboard for the address field, network
   with TLS (section 11), the frame records in logcat (section 10). Not on a device yet.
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

## 9. The test device: Motorola moto g06 (owner, 2026-12-07)

Owner, 2026-12-07, verbatim: "ALSO I want to try an Android build. I have a brand new 89 GBP
Motorolo Moto g 06 phone with wifi but no 5G connection. It is low end but should be capable of
running a web browser, and should be a good test of whether our browser respects the low end. Can
you prepare a suitable Android build on this macbook and we transfer it via USB-C? We'll need some
Android SDK or similar on here, hopefully not too bulky."

This answers decision 3 of section 7 (test device) and, for now, decision 2 (APK side-load with a
debug key outside the repository).

Specification, read on 2026-12-07 from public sources:

| Part | Value | Source |
| --- | --- | --- |
| SoC | MediaTek Helio G81 ("Ultra"/"Extreme" in some lists): 2 Cortex-A75 at 2.0 GHz, 6 Cortex-A55 at 1.7 GHz | Notebookcheck review (https://www.notebookcheck.net/Motorola-Moto-G06-smartphone-test-Large-discount-phone-with-a-premium-look.1164713.0.html), GSMArena (https://m.gsmarena.com/motorola_moto_g06-14115.php) |
| GPU | Arm Mali-G52 MC2 (Vulkan 1.1 and later on this GPU family) | same |
| RAM | 4 GB (an 8 GB variant exists) | same |
| Display | 6.88 inch IPS LCD, 720 x 1640, about 260 ppi, 120 Hz | same |
| OS | Android 15 | same |
| Network | Wi-Fi 5 (802.11 a/b/g/n/ac); the owner's phone has no mobile data | Notebookcheck; the owner |
| GPU speed | 3DMark Wild Life Unlimited 633; GFXBench Aztec Ruins Normal onscreen 13 fps | Notebookcheck |

Consequences: ABI arm64-v8a only (the slice that is built); API 29 minimum is below Android 15;
the display is 120 Hz, not the 90 Hz of the brief, so the frame budget at the display rate is
8.3 ms and the loop must stop when nothing changes; the screen has 720 device pixels across at a
density near 1.6 to 1.75, so a full-resolution frame has about a quarter of the pixels of an
iPhone frame at scale 3. Wild Life Unlimited 633 is about one twentieth of a recent iPhone: GPU
work per frame must be small. 16 KB page alignment is kept (Android 15 devices can use 16 KB
pages).

## 10. The frame loop moves into the shared view host

Section 3 item 2 proposed this. On 2026-12-07 the rules of `drawFrame` and its helpers moved into
two Rust files of `tools/ios/view-host`:

- `frame_policy.rs`: pure functions and plain state, no engine: the skip rule (no engine call when
  the last frame was presented, nothing animates natively, and no turn, touch, size, `animated`
  or `commands` change came), the scale rule (`render_scale`), the rule that stops the loop
  (`keep_ticking`: needs render, loading, fling, network, pulled edge, or a rendered frame that
  animates, has a script wake or a new scale), the page clock (`page_time_ms`), the view clock
  (callback rule), and the record each second (`Period`: frames, median and longest frame, CPU
  time of the process, resident memory and its peak, threads, thermal state, power save, display
  rate) with the field names of the iOS record. 8 unit tests run with `rustc --test` and no engine.
- `frame_loop.rs`: `bpk_loop_*` C functions over the `bpk_view_*` functions: document start and
  resize, presentation and network turns, navigation polling, touch (chrome first, then page),
  pan and fling, keys for the address field, long press, device facts.

The Android host calls only `bpk_loop_*` for frames. The iOS host keeps its Objective-C loop on
2026-12-07: the iOS agent works in `BubblePopView.m` the same day, and the iOS loop has parts that
`frame_loop.rs` does not have yet (layer statistics, the GPU loop test, snapshots, the trace
records, the WebDriver timer, the target-time frame clock). Moving iOS onto `bpk_loop_*` is the
next step of https://github.com/danbri/factoidal-core/issues/1495; until then a change to a rule
of the loop is made in both places, and `tools/android/test_build_android.py` checks that the
fixed request fields agree.

## 11. TLS trust anchors on Android

`tls_roots.rs` `platform` on Android reads the system trust store directory:
`/apex/com.android.conscrypt/cacerts` (Android 14 and later; the Conscrypt module) or else
`/system/etc/security/cacerts`, one PEM certificate per file. It logs
`{"bubblepopTls":{"roots":"platform","dir":..,"count":N}}` and refuses with a message when it
finds none. Limits: roots that the person added or turned off in the system settings are not
read (`/data/misc/user/0` is not readable by an app), and there is no revocation or Certificate
Transparency check (the same as the Mozilla-roots choice). The system verifier
(`rustls-platform-verifier` on Android) needs a JNI context and its Kotlin component, which an APK
with no Gradle does not carry yet. The Mozilla roots stay selectable (`--es tlsRoots webpki`).

## 12. What ran on 2026-12-07, second pass; what the first phone run reports

Container as in section 6. Branch `wip/1495-android-device`; the APK of merge commit
`c46bbf716f7d4904f53266cb1a06cb0e699b3ef0` (written into the APK as `assets/build-commit.txt`).

- Engine C lists made in the same checkout (`build-web-render.sh --source-only`); engine 720 of
  720 compiled at `-O3` (5.6 minutes on 4 CPUs; runtime, Lean core and Std.Time objects reused).
- `libfoafnaut.so` linked with `--no-undefined`; the `host` step also checks the 318 undefined
  dynamic symbols against the NDK's `libandroid`, `liblog`, `libdl`, `libm` and `libc` of API 29:
  all found. 12 JNI exports. 16 KB LOAD alignment.
- Sizes (the low-end rule asks for them): library 75,266,952 bytes stripped (text 73.9 MB),
  104,498,112 bytes unstripped (kept off the APK for symbols); APK 88,115,494 bytes (library
  stored, fonts 18 MB compressed to about 12.8 MB). Identical code folding and section garbage
  collection at the link saved 1.6 MB (2%) and are not used. The text of the engine at `-O3` is
  the size to reduce; options for the owner, not decided: a smaller font set on Android (the CJK
  files are 5.6 MB), `-Os` for cold Lean modules (against the reference-optimisation rule of
  2026-12-03, so only with the owner's approval).
- Tests after the last edit: `tools/android/test_build_android.py` 46 pass, 0 fail (out of 46;
  one of them an expected failure); `tools/ios/test_start_request.py --runtime` 50 pass, 0 fail
  (out of 50); `tools/ios/test_build_device.py` 62 pass, 0 fail (out of 62); `cargo test` of
  `native-core` 79 passed, 0 failed (after the merge of `main`); `cargo check` of the view host for `aarch64-apple-ios`
  (stub SDK) and for `aarch64-linux-android` (the `check` step): exit 0.
- Not measured: memory, frame times, CPU time, start time. There is no device and no emulator in
  the container.

The first run on the moto g06 reports, from `adb logcat -s Foafnaut`: the `bubblepopTls` line
(roots found), the `bubblepopFrames` records of the first 30 s of the ident page (frames each
second, `frameMsMedian`, `frameMsMax`, `cpuMs`, `cpuShare`, `rssMb`, `rssPeakMb`, `thermal`,
`displayHz`), the `bubblepopIdle` line when the page is at rest, and the same for one page
loaded over Wi-Fi. Layers on and off (`--ei layers 0`). Sound: off on Android (stage 2b); the
records do not include sound work.
