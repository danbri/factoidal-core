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
   frame records as JSON lines in `adb logcat`. 2b: sound through AAudio (`audio_sink.c`
   consumer `aaudio`, section 16; not yet run on a phone).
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

## 13. First run on the moto g06 (2026-12-07): four defects

APK of commit `df51fd2354`, installed by the coordinator; the owner used the phone. Records from
`adb logcat -s Foafnaut`:

```
{"bubblepopFrames":1,"seconds":27.360,"frameMsMax":27343.6,"renderMsMean":26309.1,"width":720,
 "height":1517,"scale":1.91,"ticks":2,"renders":1,"turns":1,"skipped":1,"cpuMs":29631.1,
 "cpuShare":1.08,"rssMb":341.8,"rssPeakMb":554.7,"threads":50,"displayHz":60}
{"bubblepopIdle":{"seconds":0.000,"cpuMs":0.2}}
```

Settings (a new document, after taps on the chrome): one frame, `renderMsMean` 24,949.6,
`cpuMs` 37,670 in 14.7 s (`cpuShare` 2.56). Idle wakes after that: 410 and 486 ms of CPU each,
no frame. After a switch to another app and back: a black screen and "not responding" again.

### 13.1 Defect 1: about 25 s for each render call that starts a new document

Measured on Linux x86-64 (4-vCPU VM, `libweb-render.so` of `5a7fc4faafb`, the ident page,
720 x 1517 at zoom unit 191, the request of the view host): session start 120 ms, first
presentation turn 83 ms, first render call 30 ms (with `compositeLayers` 1: 32 ms). So the engine
work of that frame is about 0.25 s on this VM; it does not explain 25 s on the phone, even with a
Cortex-A55 several times slower.

What the render call does on the phone after the engine call (`gpu.rs`, `layers.rs`): the plain
path makes a render pipeline when the WGSL text from Lean changes; the layer path makes three
(`raster`, `rasterGrouped`, `composite`). Facts:

- The plain WGSL is the same text for both ident pages (21,546 bytes, same SHA-1), so the plain
  pipeline is made once for each `Gpu`.
- `Gpu::bind_frame_owner` dropped the whole `layers::Compositor` when the frame owner changed (a
  new document, tab or session), and the pipelines with it: each new document made the layer
  pipelines again. A navigation (Settings is `foafnaut://settings`) replaces the view host's
  engine session (`lib.rs`, `std::mem::replace(&mut view.session, session)`), and the owner is
  `FrameOwner::new(view.session.id(), 0)`. This matches "each new document costs about 25 s".
- With Vulkan, `create_render_pipeline` runs the driver's shader compiler on the calling thread;
  the Mali driver compiles in the process, so its time is process CPU (`cpuShare` 1.08 and 2.56).

Not measured: the time of one pipeline on the Mali-G52. So the cause is a hypothesis with
evidence, not a measurement. Changes in this landing:

1. `Compositor::forget_owner` (layers.rs): a new owner drops the rasters, their ids and the
   refusal; the shader texts, pipelines, layouts and sampler stay.
2. `{"gpuPipeline":{"kind","wgslBytes","ms"}}` on standard error for each pipeline made (gpu.rs
   `pipeline_made`; one line for each pipeline, so the desktop host prints it too).
3. `{"bubblepopFrameSplit":{"result","frameMs","renderMs","ms":{engine,decode,plan,upload,
   acquire,encode,submit,present}}}` for the first frame and each frame of 100 ms or more
   (frame_loop.rs `split_line`, from `bpk_view_timing`). Pipelines of the plain path are in
   `plan`; those of the layer path are in the composite part.
4. The app is profileable from the shell (manifest, coordinator's commit `0d1c53a7c4`), for
   simpleperf (skill, "Profile on the phone").

Build flags were checked for the objects in `$BUBBLEPOP_WORK` on this VM (`flags-stamp.json` of
`rt-obj`, `core-obj`, `time-obj`, `engine-obj`): Lean C and hand-written C `-O3 -DNDEBUG
-fwrapv -ffp-contract=off` with the heartbeat removal, runtime C++ `-O3 -DNDEBUG`. The Rust host
is `cargo build --release` (opt-level 3, no debug assertions), so wgpu has no validation layer
(`InstanceFlags::from_build_config`). No `-O0` or debug part was found.

Next, from the phone: the `gpuPipeline` lines say whether pipeline creation is the 25 s. If it
is, the next steps are a Vulkan pipeline cache kept in the app's files directory (wgpu
`PipelineCache`, Vulkan only; helps from the second start) and pipelines made on a worker thread
before the first composite frame. If it is not, the simpleperf report names the function.

### 13.2 Defect 2: the main thread waited for the engine

Cause: `doFrame` (Choreographer, main thread) called `tick`, so the main thread was in the
render call for 25 s; input waited, and Android showed "not responding" after 10 s. After a
switch to another app, `surfaceChanged` and the next `doFrame` were on the main thread again.

Change: every call into `libfoafnaut.so` runs on one thread, `foafnaut-render`: a Looper thread
with its own Choreographer and a 64 MiB stack (the engine's Lean code recurses deeper than the
1 MiB default stack of a Java thread allows). The main thread posts and never waits for work
(it waits only for the thread's Handler to exist, at start). `surfaceDestroyed` posts the release
and returns at once; a frame that is being made then fails to present on the old window, which
is safe because the library holds its own reference to the `ANativeWindow`. The keyboard and the
copy and share actions are posted back to the main thread. Touches made during a long frame wait
in the render thread's queue and are sent in order after it.

### 13.3 Defect 2b: a return to the app drew to the old window

Cause: `render_frame` made the wgpu surface once, from the first `ANativeWindow`, and kept it.
After a return to the app, Android gives a new `Surface`; the JNI layer released the old window,
but the frames still went to the wgpu surface of the old one: a black screen.

Change: the view host keeps the wgpu instance and the window pointer of its surface. When the
pointer changes, or after `bpk_view_surface_gone` (called by the JNI `setSurface`, so a reused
pointer value also counts), it makes a new surface on the same instance and
`Gpu::replace_surface` keeps the device, its pipelines and the layer textures. The engine
session is kept, so the next frame does not start the document again. Line on standard error:
`{"bubblepopSurface":"replaced",...}`.

### 13.4 Defect 3: the loop stopped before the page's script wake

Cause: on iOS a tick that the skip rule answers returns before the display link rule, so the
link keeps running. The Rust port computed the rule again for a skipped tick with `rendered:
false`, so `keep_ticking` dropped the script wake. The ident page's first render says nothing
animates natively; its script asks for the next turn (`nextWake` 26 ms of page time on Linux).
The tick before that turn was skipped and the loop stopped: `ticks:2, renders:1, skipped:1`.

Change: `frame_policy::skipped_activity` (the last render answered, the script wake as it is) and
the test `a_page_with_a_script_wake_keeps_ticking_through_skipped_ticks` with the ident page's
facts.

### 13.5 Defect 4: `systemFonts listFailed`

Cause: `native-core/src/system_fonts.rs` ran `fc-list` on every Unix that is not Apple; Android
has no fontconfig. Change: on Android, no inventory and no line; text uses the bundled fonts.
Reading `/system/etc/fonts.xml` and `/system/fonts` is not done: expected failure in
`tools/android/test_build_android.py`, https://github.com/danbri/factoidal-core/issues/1495.

### 13.6 Device profile, the pipeline cache, steady frames and memory

Coordinator's simpleperf run on the phone (APK of `0d1c53a7c4`, `--app`, 20 s from the start,
23,070 samples), by shared object: `/vendor/lib64/egl/libGLES_mali.so` 85.46%, libc 4.95%,
kernel 4.39%, `libfoafnaut.so` 3.27%, libunwindstack 0.94%. So the 25 s is in the Mali driver,
which agrees with 13.1 (pipelines compiled by the driver). The callers in `libfoafnaut.so` could
not be named: the library had no GNU build id, and the unstripped copy on this VM is of another
build (`c46bbf716`; its offsets name a WebAudioRun loop, which cannot call the GPU driver, so the
names are wrong). Changes:

- `libfoafnaut.so` is linked with `-Wl,--build-id=sha1` (jni-host `build.rs`).
- `tools/android/symbolize.py UNSTRIPPED.so --apk APK OFFSET...`: checks the build id against the
  APK, maps file offsets to addresses with the LOAD headers (text: address = offset + 0x4000 in
  this layout) and runs llvm-symbolizer.
- Pipeline cache: the device asks for `Features::PIPELINE_CACHE` where the adapter has it
  (Vulkan). `Gpu::use_pipeline_cache_dir` reads `<code cache>/gpu-pipelines/<pipeline_cache_key>`
  (`getCodeCacheDir()`, which Android clears when the app is updated), gives the cache to every
  plain and layer pipeline, and writes it (new file, then rename) after a frame in which a
  pipeline was made. Lines: `{"gpuPipelineCache":{"file","readBytes"}}` at start and
  `{"gpuPipelineCache":{"savedBytes"}}` after a save. Expected: the first start still compiles;
  later starts read the driver's binaries. Not measured on the phone yet.
- Compile on another thread: all GPU work is on the render thread now (13.2), so the main thread
  never waits for a compile. Compiling before the first frame is not possible without the WGSL
  texts, which come in the first render answer; a request for the shader texts at session start
  is the next step if the first start must be shorter.

Steady state after the first frame (owner: "a slighty glitchy janky version of our familiar
animation"): 17 to 20 frames each second, render call mean 17 to 21 ms, frame 33 ms. At 60 Hz the
period is 16.7 ms. The render call alone is longer than the period, and the same tick also runs the
script presentation turn (on Linux 3 to 80 ms each), so each tick misses one vsync and the frames
come every second vsync (33 ms). The view host already uses a swap chain latency of 2
(`IOS_FRAME_LATENCY`). Which stage of the 17 to 21 ms dominates is not measured: the split line
prints only frames of 100 ms or more. Command for the split of steady frames: none yet; the next
step is a `bubblepopFrameSplit` mean in the record of each second.

Memory: RSS 624 MB at steady state. Not split. Command for the split on the phone:
`adb shell dumpsys meminfo org.factoidal.foafnaut.android` (Native Heap = Lean heap and Rust;
Graphics/GL mtrack = textures and driver buffers; Code = the 75 MB library; Other mmap). The
driver's compiler memory during a compile counts too; the pipeline cache should lower the peak at
later starts.

### 13.7 What ran for this landing (Linux VM, 2026-12-08)

- APK of branch commit `9951133d8457542362e798e61f013b0eb3480e05` (before the last merge of
  `main`): engine C lists made in the same worktree (`build-web-render.sh --source-only`), then
  `build-device.sh core engine host apk` at `-O3`. `libfoafnaut.so` linked with `--no-undefined`;
  313 undefined dynamic symbols, all in the NDK system libraries; build id
  `5914c87be3f91a86f07d832f8b4a226c58048239`; `symbolize.py --apk` matches it. A first try with
  the copied `.build/web-render` of an older commit failed to link with 4 undefined HTTP/2
  symbols (trap 5 of the skill, again).
- With this unstripped library the coordinator's offset `0x4347028` names a lambda of the
  `WebAudioRun.serve` loop again. Library layouts of nearby commits are close, so this does not
  confirm or refute the caller: the phone APK's own unstripped library is needed (`symbolize.py
  --apk` refuses another build).
- Tests after the last edit: `tools/android/test_build_android.py` 51 pass, 0 fail (out of 51; two
  of them expected failures); `tools/ios/test_start_request.py --runtime` 53 pass, 0 fail (out of
  53); `tools/ios/test_build_device.py` 62 pass, 0 fail (out of 62); `cargo test` of `native-core`
  79 passed, 0 failed; of `native-renderer` 34 passed, 0 failed, 10 ignored (GPU); `frame_policy.rs`
  9 passed; `cargo check` of the view host for `aarch64-apple-ios` (stub SDK) and the Android
  `check` step: exit 0.

## 14. Second and third phone runs (2026-12-08): compile time, frame interval, start, keyboard

APK of `bc3ae12766`, moto g06, records from `adb logcat -s Foafnaut` (coordinator). Owner, 03:00 UTC,
verbatim: "Android still has black screen issue and i couldn't type in and visit an url. The animation
is slow and janky but not terrible for a first cut."

| Run | Measured |
| --- | --- |
| Start 1 (empty pipeline cache) | `gpuPipeline` raster 23,797.5 ms (21,509 bytes of WGSL), composite 27.9 ms; first frame 25,216.7 ms, of which `encode` 23,846.9 |
| Start 2 (cache read, 404,394 bytes) | raster 35.6 ms, composite 1.9 ms; first frame 5,349.9 ms, of which the render call 354.1 |
| Steady (start 2) | frames every 425 to 1,137 ms with render calls of 25 to 50 ms; 5 of 8 ticks skipped; `cpuShare` 0.97 to 1.70; RSS 333 to 341 MB |

No ANR in either start: the render thread of section 13.2 works.

### 14.1 The raster pipeline: 16 inlined copies of `samplePixel`

The scene shader (`sceneShader` in `labs/demos/foafnaut/SVG.lean`; the plain form, the grouped form and
the two layer raster forms) called `samplePixel` at 16 sites in the fragment: 4 samples, then 12 more
at an edge. `samplePixel` holds the tile walk, the item loop, the switch over the shape kinds, the
dash loop, and calls to `windingContains`, `pathWinding` and `paintSample` (2 sites, each with
`imageSample` and its 5 `texel` calls). GPU compilers inline every function, so the driver compiled 16
copies. naga's SPIR-V keeps the functions (it does not show the cost); Mesa's lavapipe inlines them
as the phone drivers do, so it does.

Change: the fragment is a loop over an array of the 16 offsets with one `samplePixel` call. The sums
are those of the unrolled form (`total` starts at 0 and adds the samples in the same order; the
spread of the first four is the same maximum minus the same minimum), so the picture does not change.

Measured on Linux (4-vCPU VM, Mesa lavapipe, llvmpipe LLVM 20.1.2), `create_shader_module` plus
`create_render_pipeline`, two runs each (`pipeline_compile_time` in `native-renderer/src/gpu.rs`):

| Text | Bytes | Call sites | ms |
| --- | --- | --- | --- |
| plain, before | 21,546 | 16 | 1,546 to 1,623 |
| grouped, before | 22,388 | 16 | 1,380 to 1,680 |
| plain, loop | 20,983 | 1 | 411 to 472 |
| grouped, loop | 21,825 | 1 | 385 to 453 |

With the engine of this branch (`make-shader-fixtures.py`, then `pipeline_compile_time`): plain
20,983 bytes 403 ms, grouped 431 ms; `gpuShaders` gives a raster text of 20,946 bytes (21,509 before).
The grouped fixture is the depth-64 form with the loop: the fixture script now gets a depth-2 form,
because the engine sizes the group stack by the page's nesting (issue 1398).

Picture: `layers_run` (native-desktop, lavapipe, scale 2, page set `tools/ios/layers-gate-pages.json`):
ident-sound, ident-cut-paper, many-svg, click-svg, finite-animation and paint-write-reads pass;
six pages make no layer; particle-rex fails with "sample with no composite frame" (no
`compositeFallback` field in its frames). The same run with the engine of `main` `3b0e2c3d92` (the
shader before the change) gives, for ident-sound, the same compare numbers at all 7 samples (pixels
that differ by more than 16 levels from the CPU picture: 1,597, 1,048, 123, 561, 828, 3,316, 3,417;
the same largest differences), so the GPU picture did not change. That engine made no layers for
particle-rex; the failure comes from engine changes between `3b0e2c3d92` and `bc3ae12766` (the
canvas work), not from this shader change, which changes only the shader text and adds an op.

A factor of 3.5 to 4 on lavapipe. Expected on the Mali-G52, if the same factor holds: about 6 s in
place of 23.8 s on a first start. Not measured on the phone. A further change (one `paintSample` call
site for fill and stroke) gave 353 to 394 ms, inside the spread: not made.

### 14.2 The pipeline is compiled while the document starts

The plain and layer pipelines were made in the first render call, after the document start (about 4
to 5 s on the phone): the two waits were in series. New engine op `gpuShaders` (`WebDocument.lean`)
answers the shader texts, which do not depend on the page. At the first tick the view host calls
`bpk_view_prepare_gpu` before the document start: it makes the device, asks for `gpuShaders`, and a
thread (`gpu-warm`) compiles the frame path's pipeline (layer raster with layers on, else the plain
scene shader) into the Vulkan pipeline cache and drops it. The frame's own pipeline is then a cache
hit (start 2: 35.6 ms). The first frame joins the thread before it makes a pipeline. Only where the
device has a pipeline cache (Vulkan); elsewhere it would compile twice. Lines: `gpuWarm` (`started`,
`deviceMs`; then `finishedBefore`, `waitMs`), `gpuPipeline` kinds `warmRaster` and `warmScene`.

Expected first start: document start and compile together, so the first frame at about the larger
of the two (4 to 6 s) in place of their sum. Not measured on the phone.

### 14.3 The frame interval

Facts from the split lines: `frameMs` 425 with `renderMs` 40, so about 385 ms of a tick was outside
the render call. Outside the render call a tick runs the document start or resize, the script
presentation turn and the network turn (`frame_loop.rs`). The split line did not show which; now it
does: `bubblepopFrameSplit.tick` has `lag` (vsync to the start of work), `gap` (since the start of the
last tick), `documentStart`, `presentation` and `network`, and the record of each second has
`turnMsMean`, `lagMsMean`, `lagMsMax` and `tickGapMsMax`.

Changes that do not need that split:

- The render thread runs at `THREAD_PRIORITY_URGENT_DISPLAY`, with an ADPF performance hint session
  (`PerformanceHintManager`, API 31 and later) that gets the work time of each tick against the
  display period. Without them the scheduler can keep the thread on a Cortex-A55 at a low clock.
  Line: `bubblepopHint`.
- While the page animates, `doFrame` asks for the next vsync before the tick's work, and takes the
  request back when the tick says the loop stops. A tick longer than one period then starts the next
  one at the first vsync after it, not one period later (section 13.6: render 17 to 21 ms gave a
  frame every 33 ms).

Open: if `presentation` is the 385 ms, the script turn of the ident page is the next work (BubblePopJS
on a Cortex-A55); a simpleperf run on the phone names the functions (skill, "Profile on the phone").

### 14.4 The first frame of a second start: 5.0 s outside the render call

The same parts as 14.3, at start. `bubblepopStartup` lines, once at the first presented frame:
`side: host` (`threadStartMs`, `pageReadMs`, `fontsCopyMs`, `createMs`, `sinceOnCreateMs`) and
`side: engine` (`firstTickAfterCreateMs`, `documentStartMs`, `presentationMs`, `networkMs`,
`renderMs`, `ticks`, `renders`, `skipped`, `totalMs`). The engine line is written again for the
first frame after each navigation.

### 14.5 Width 1570, height 597

These are surface pixels of the phone in landscape: a width of 1,570 is more than the 720 pixels of
the display's short side, so the long side was horizontal (the system bars take the other 70 and 123
pixels). Portrait gave 720 by 1,517. The activity follows
the sensor (no `screenOrientation`; `configChanges` has `orientation`), so the phone was turned. Not
a defect; a `bubblepopSurface: changed` line now gives the orientation and the display size.

### 14.6 The black screen

Which case it is is not known: the first start shows only the black surface for the 25 s compile;
a return to the app replaces the surface (13.3). Changes: a state label `Foafnaut: starting` shows
until the first presented frame; lines `bubblepopSurface` (`created`, `changed`, `destroyed`,
`firstPresented` with `msAfterSurface` and the surface number) and `bubblepopLifecycle` (`pause`,
`resume`). The next run says which case it is: a `changed` line with no `firstPresented` after it is
a surface that never got a frame.

### 14.7 Typing into the address field

Cause: the address field got no text. Gboard sends a word as composing text (`setComposingText`).
`PageView` used `BaseInputConnection` in its fallback mode and overrode `commitText` only, so the
composing text stayed in the connection's own buffer and went out at `finishComposingText` as one
`ACTION_MULTIPLE` key event, which `sendKeyEvent` dropped (it took `ACTION_DOWN` only). Go then sent
Return for an empty field. Change: `ImeText` (pure Java) turns `setComposingText`, `commitText`,
`finishComposingText`, `deleteSurroundingText`, `performEditorAction` and `ACTION_MULTIPLE` into the
engine's keys (text, Backspace, Return), and sends composing text while it is typed (Backspace for the
code points that changed). `showKeyboard` calls `restartInput`, because the view had the focus before
the field did. Test: `tools/android/test_ime_text.py` (javac and java on Linux; the edit sequences of
a composing keyboard and of a per-letter keyboard). The JNI and engine path of the keys is the one
the iOS host uses (`bpk_view_input` kinds 9 and 16); it is not run on Linux by this test.

### 14.8 First use (owner, 2026-12-08)

APK of this section: commit `4978ba3ecc3f5faae658c39db7674a333a20a318` (branch `wip/1495-android-speed`,
before its last merge of `main`), `libfoafnaut.so` build id `af5e143237145df80e512638fd31069d2476b789`,
313 undefined dynamic symbols, all in the NDK system libraries; APK 88,963,366 bytes, SHA-256
`a5358ce1aaecd8486c78a41498120ef931b8d359e11bfaeb88d1c147aaf04963`. The commit that lands on `main` also
has `main`'s WebShell progress bar change; its engine was not built here.

Owner, verbatim: "How about stability perf responsiveness AT FIRST USE TOO on Android?" Coordinator's
targets for the first start after an install (empty pipeline cache), not the owner's words: (a) a
frame of the page within about 1 s of the window, (b) touches and keys answered at once (no "not
responding", no black screen), (c) the full GPU path when the background compile ends, with no jump
other than sharpness.

What this branch gives and what it does not:

- (b): the render thread (13.2) keeps the main thread free; the `Foafnaut: starting` label replaces
  the black surface until the first frame; keys and touches are queued on the render thread and run
  after the work in progress, so they wait for a long render call (not met while one runs).
- (a) is not met: the first frame waits for the document start (second start on the moto g06: about
  5.0 s outside the render call, split now in `bubblepopStartup`) and, on a first start, for the
  pipeline compile, which now runs during the document start (14.2). `bubblepopStartup` gives
  `firstFrameMs` and `pipelineCache` (`empty`, `warm`, `none`) for each start.
- A CPU-composed first frame is not a route: the engine's CPU drawing (`cpu: true`, the reference
  path) of the ident page at 720 x 1,600 pixels (377 x 838 points at scale 1.91) took a median of
  13,150 ms per frame on the Linux VM (`replay-frame-loop.py --record`, then `--replay --out`, 20
  frames, 3 skipped), against a render call of 7.1 ms with the GPU path on the same machine.
- A smaller first pipeline: the scene shader holds every draw kind. Measured on lavapipe with the
  loop shader (`pipeline_compile_time`, `FOAFNAUT_WGSL_FILES`):

  | Text | Bytes | ms |
  | --- | --- | --- |
  | plain, all kinds | 20,983 | 397 |
  | no dash pieces | 13,925 | 157 |
  | no dash pieces; kinds 1 (rect), 2 (circle), 6 (path) only | 9,061 | 54 |
  | the same, no image sampling | 8,998 | 46 |

  So a shader made for the kinds that a scene uses compiles about 7 times faster than the loop shader
  and about 30 times faster than the shader of `bc3ae12766` (1,546 to 1,680 ms). If the Mali-G52 scales
  the same way (23.8 s for the old raster shader), such a first pipeline takes about 0.8 s. Not built:
  the engine would make the shader text from the scene's kinds (`Scene.wgsl` ignores its scene today),
  and the layer raster path would need a shader text for each raster (the host keeps one). Then the
  first frame uses the small pipeline and the full one compiles in the background (target c).

## 15. First use (2026-12-08): shader kinds, the engine thread's priority, fonts, cover colour

Branch `wip/1495-first-use`. Coordinator's phone runs of `f354c2d4f5` (moto g06, landscape
1,570 x 597, muted), before this branch:

| Start | Host | Pipeline | Engine | First frame |
| --- | --- | --- | --- | --- |
| first (`pm clear`) | fonts copy 482 ms, create 390 ms | `warmRaster` 20,946 bytes 1,047.7 ms, done before the first frame | document start 767 ms, presentation 509 ms, render 251 ms | 1,560.8 ms |
| second | fonts walk 118 ms, create 347 ms | `warmRaster` 31.3 ms (cache) | document start 645 ms, presentation 4,390 ms, render 207 ms | 5,254.5 ms |

Steady state (both starts): 17 to 29 frames per second, frame interval median 32 to 35 ms (every
second vsync), render 11 to 21 ms, script turn 10 to 13 ms, `cpuShare` 1.2, RSS 472 to 477 MB.

### 15.1 The 4.4 s presentation turn of the second start: the engine thread's priority

One tick before the first frame (`ticks` 1), so the 4,390 ms is one call: the first full
presentation turn of the bundled page, with an advance of 0 ms (the view clock starts at the first
presented frame). The same call took 509 ms on the first start. What differs: on the first start
the `gpu-warm` thread compiled for 1.0 s at the same time; on the second start it ended after 31 ms.
Every engine call runs on the view host's engine thread (`engine_thread.rs`, 64 MiB stack). The
Java render thread had `THREAD_PRIORITY_URGENT_DISPLAY` and the performance hint session, but it
only waits for the engine thread, which had normal priority and was in no session. A ratio of 8.6
is the ratio of a Cortex-A55 at a low clock to a Cortex-A75 at a high clock. This is a reading of
the evidence; the run after this branch decides it.

Change: the engine thread takes the nice value of the thread that made it (the render thread), and
its thread id goes into the hint session (`BubblePopNative.engineTid`). Lines:
`bubblepopEngineThread` (`tid`, `nice`, `set`), `bubblepopHint.engineTid`.

### 15.2 A shader for each set of draw kinds

The scene shader and the layer raster shaders now hold code only for the draw kinds that the scene
uses (`NativeSVG.Primitive.shaderKinds`: bits ellipse 1, line 2, polygon 4, path 8, dash pieces 16,
paint records 32; rectangles and circles always). The text of all kinds (63) is the text before
this change, character for character (`#guard`s in `SVG.lean`), so the fixtures and the shader test
options keep working. The texts are made at first use and kept (`Thunk` tables of 64 for each form).

- Scene frames carry `shaderKinds` and `shaderForm` (0 plain, else the group stack depth).
- Composite frames: a host that sends `rasterShaderKinds` (the keys `2 * kinds + grouped` that it
  holds) gets `shaderKinds` on each new raster and `rasterShaders` (`key`, `kinds`, `grouped`,
  `wgsl`) for each key it does not hold. A host that does not send it gets the texts of all kinds,
  as before (the iOS host until it updates `LayerRequest`, which it shares).
- `gpuShaders` adds `kindsAll`, `kindsBase` (8: rectangles, circles, paths), `rasterWgslBase` and
  `sceneWgslBase`.
- Host (`native-renderer`): a frame uses a held pipeline of the same form whose kinds hold the
  scene's (`kinds_cover`: bit inclusion); else it compiles the scene's own text. The warm thread
  compiles the base text, then the text of all kinds, and keeps the pipelines (`Warmed`); a frame
  takes the finished ones and never waits for the thread (`wait_warm` is gone). A pipeline of all
  kinds draws every later scene, so a page that needs a new kind after the warm thread ends
  compiles nothing. Lines: `gpuPipeline` with `kinds` (`frame`, `warmRaster`, `warmScene`,
  `raster`), `frameHeld`.

Measured on Linux (Mesa lavapipe, llvmpipe LLVM 20.1.2, `pipeline_compile_time`, two runs, load
about 4): base scene text 7,360 bytes 49.5 to 51.5 ms; base raster text 7,323 bytes 48.7 to 50.6 ms;
raster text of all kinds 20,946 bytes 382.9 to 391.3 ms; plain scene text of all kinds 20,983 bytes
347.1 to 352.8 ms. The bundled ident page has kinds 8 (paths only), so its first pipeline is the base
text. If the Mali-G52 scales as lavapipe (1,047.7 ms for the raster text of all kinds on the first
start), the base raster text takes about 130 ms there. Not measured on the phone. In the layers gate
the rasters of the ident pages used kinds 0, 8 and 24 (5,832, 7,323 and 14,381 bytes; 39, 49 and
189 to 206 ms).

Why a larger text draws the same pixels: the code that a smaller text leaves out is the switch case
or the dash loop of records that the scene does not have, and the paint table lookups of rows that
have no table entry (`w >= 0`, returned as they are in both texts).

### 15.3 Fonts

The 18 MB font copy of the first start was 482 ms, and the second start still spent 118 ms in
`AssetManager.list`. The APK now has `fonts-index.txt` (path and size of each file); the app copies
the listed files on 4 threads and writes `fonts/.copied` with a key of the index. A start whose
marker has the same key copies and lists nothing. The engine already reads only the faces that it
asks for (`bubblepopFonts prepared loaded 3`).

### 15.4 Cover colour

Until the first engine picture of a surface, the page view shows the canvas colour of the theme
(CSS Color 4 system colour `Canvas`: white, or #121212 in night mode), with the `Foafnaut: starting`
label, in place of the black of an empty surface. A new surface (a return to the app) gets the
cover again. Open: the page's own background colour from the engine's first answer.

### 15.5 Particle Rex in the layers gate

Cause: since the canvas work (issue 1502) the engine composites a page with canvases only for a
host that takes pixel rasters (`compositeCanvas`). The gate (`layers_run`) did not send it, so the
engine gave a plain frame with no `compositeFallback` field, and the gate stopped ("sample with no
composite frame"). Two changes: the gate sends the request fields of the desktop host
(`compositeCanvas`, `rasterShaderKinds`), and the engine gives a reason whenever a host asked for
composite frames and got a plain one (`canvas-not-taken`, `canvas-marks`, `canvas-paint`, `form`,
`shell-over-page`).

Gate results (library of commit `5aa98dedc7` before its kernel table change, lavapipe, page set
`tools/ios/layers-gate-pages.json`): scale 3: 14 of 14 pages give no failure (7 pass, 7 make no layer;
Particle Rex passes with 241 composite frames). Scale 2: 13 of 14 with the gate binary before the
pixel-raster fix of the harness (Particle Rex: "floatCount must be positive": the harness asked a
scene plan for the canvas pixel rasters, which the host does not do); the rerun of Particle Rex at
scale 2 with the fixed harness passes (241 composite frames, share of pixels over 16 levels
0.067%, longest row 17 px). A second test of the same filter, `browser_compositor_picture_gate`,
needs `FOAFNAUT_TEST_ENGINE` and fails with `NotPresent` without it, as before this branch.

### 15.6 Render plus turn does not fit 16.7 ms

Not changed in this branch. The turn (10 to 13 ms) and the engine part of the render run on the same
engine thread, which ran at normal priority (15.1); the next phone run gives the steady numbers with
the thread at display priority first. Running turn N+1 while frame N renders needs the frame loop to
not wait for the engine: that is the async frame loop of https://github.com/danbri/factoidal-core/issues/1505
(the main thread waits for engine layout), in work for iOS on the shared `frame_loop.rs`. A lower
render scale does not shorten the script turn.

### 15.7 Document start on a slow core (Linux, one core)

`replay-frame-loop.py` on the bundled page at 377 x 838 points, scale 1.91, `taskset -c 0`, with the
audio permit: script session start 146 to 263 ms, first presentation turn 114 to 177 ms, first render
54 to 60 ms (load 3 to 5 from other builds). Callgrind of the same run (3,878 M instructions in all):

| Part | Instructions | Share |
| --- | --- | --- |
| library initialisation (`initialize_WebDocument` and its imports) | 679 M | 17.5% |
| of which the resampler kernel table (`WebAudio.Decode.kernelTable`) | 402 M | 10.4% |
| JS realm snapshot decode (`JS.Snapshot.decode`, script start) | 814 M | 21.0% |
| presentation turn: `Host.measureNow`, CSS value grammar (`CssValues.matchG`) | 877 M | 22.6% |
| Web Audio render task (`WebAudioRun.serve`, other thread) | 340 M | 8.8% |

Change: the kernel table is made at its first use (`kernelTableLazy`, `forceKernelTable` with
`never_extract`; `kernelTable_eq` still holds through `kernelTable_unfold`). A page that does not
resample audio never makes it. Measured after the change (library of the merge commit of this
branch, same run): 3,255 M instructions in all against 3,878 M (16% fewer); library initialisation
277 M against 679 M. Open, with these numbers: the snapshot decode and the CSS value
matching of the first measure.

### 15.8 APK of this section and what ran (Linux VM, 2026-12-08)

APK: commit `49ad4f00e3509ea44a4380e7d70b8081d7a4f73d` (branch `wip/1495-first-use` after its merge of
`main` with the GPU canvas work), `libfoafnaut.so` build id `762bbadbb5ac67f3de0c94f5b99a92b12e87b83e`,
316 undefined dynamic symbols, all in the NDK system libraries; APK 89,278,826 bytes, SHA-256
`7cc1142d64c3e8ba4097c2e817fba947ce1bca404f29a53d1d360acde43bd300` (`/home/user/android-build/Foafnaut-49ad4f00e3.apk`
in the build container; unstripped library beside it).

Tests after the last code edit: `tools/android/test_build_android.py` 60 pass, 0 fail (out of 60);
`tools/android/test_ime_text.py` 9 pass, 0 fail (out of 9); `tools/ios/test_start_request.py --runtime`
56 pass, 0 fail (out of 56); `tools/ios/test_build_device.py` 62 pass, 0 fail (out of 62); `cargo test`
of `native-core` 83 passed, 0 failed; of `native-renderer` 36 passed, 0 failed, 13 ignored; its GPU tests
on lavapipe (`--features vulkan -- --ignored`) 12 passed, 0 failed; `cargo check` of the view host for
`aarch64-apple-ios` (stub SDK) and of the JNI crate for `aarch64-linux-android`: exit 0. `cargo test`
of `native-desktop`: 50 passed, 2 failed (`tls::tests::handshake_has_a_deadline`,
`tls::tests::system_trust_refuses_an_unknown_issuer`); the same two fail at this branch's commit
before any change of `tls.rs` (this branch does not change it); not investigated here.

Phone steps (coordinator): install the APK; `adb shell pm clear org.factoidal.foafnaut.android`, start,
then start again; read `bubblepopStartup` (both sides), `bubblepopEngineThread`, `bubblepopHint`
(`engineTid`), `gpuWarm`, `gpuPipeline` (`kind`, `kinds`, `ms`; `frameHeld`), `bubblepopSurface`
(`firstPresented`), and the fonts line of the host (`fontsCopyMs`: the first start copies, the second
copies nothing). Expected, not measured: a first pipeline of about 0.1 s for the ident page (kinds 8),
a second start whose presentation turn is near the first start's 0.5 s, and the theme colour, not
black, until the first picture.

### 15.9 The offline page on Android (2026-12-08)

The APK had no `particle-rex` folder, so `foafnaut://offline` had no game on Android. Now the apk step
(`stage_assets` in `tools/android/build_android_lib.py`) puts the iOS folder `tools/ios/pages/particle-rex`
into the APK as `assets/particle-rex` with an index `particle-rex-index.txt`. The app copies it to
`files/particle-rex` with the same rule as the fonts (`copyIndexed`; marker `files/particle-rex.copied`,
beside the folder, because the view host serves every file of the folder), then calls
`BubblePopNative.setOfflinePage`, which calls `bpk_view_set_offline_page` (the function that the iOS app
calls). Record: `bubblepopOffline` (`path`, `files`, `copyMs`, `set`; 1 is set), and `offlineCopyMs` in
`bubblepopStartup`. Checked on Linux: the staged `index.html` has the SHA-256 of the source, the same 6
files as the iOS folder, and the Java, JNI and view host names agree. Not run on the phone yet.

## 16. Stage 2b: sound through AAudio, and the sound setting (2026-12-09)

Issue https://github.com/danbri/factoidal-core/issues/1528 (a "Sound: on/off" setting on every
platform; Android sound output). Owner, 2026-12-08, verbatim: "also how can we turn audio back on?
It feels maybe compiled out, whereas a simple SETTING for muted would have worked better and been
easier to reverse on all platforms". Owner, 2026-12-09: "Subagent to enable audio otherwise".

- **Sink.** `formal/lean4/ffi/audio_sink.c` has a fourth consumer, `aaudio`, built on Android
  (`__ANDROID__`) unless `L4_AUDIO_NO_DEVICE`. It loads `libaaudio.so` with `dlopen`, as the ALSA
  consumer loads `libasound`, so `libfoafnaut.so` links no new library and the `host` step's
  undefined-symbol check is unchanged. Stream: binary32 interleaved at the sink's rate, low-latency
  performance mode, shared mode, buffer of two bursts; the data callback copies frames from the
  ring (`l4_ring_read`) and decides nothing. Start at the first write, pause with the sink, close
  with the sink; after the error callback (the device went away) the next write opens a new
  stream on the same ring. An open fails with the reason when AAudio gives a rate or a channel
  count other than the sink's. ALSA is no longer built on Android.
- **Build.** `tools/android/build-device.sh --audio device` is the default; `--audio none` keeps the
  old build (no output).
- **Host.** `FoafnautActivity.prepareAudio` sets `FOAFNAUT_AUDIO_SINK=aaudio` (not over a value
  already set), `FOAFNAUT_AUDIO_RATE` from `AudioManager.PROPERTY_OUTPUT_SAMPLE_RATE`, and
  `FOAFNAUT_SOUND` from the launch option `--es sound off|on`. The volume keys change the media
  volume (`setVolumeControlStream`). The bundled page keeps `permitAudio 1`
  (`Risk.audioWithoutActivation`, as on iOS); a page from the network keeps the autoplay rule.
- **Setting.** `L4Factoidal.WebAudio.Sound`: one value, "Sound: on" or "Sound: off", in Settings on
  every platform (`foafnaut://sound/off`, `:sound toggle`), kept in the profile
  (`WebState.Settings.sound`, `foafnaut:sound`), given to the engine by the host (op `sound`). The
  rendering task writes `Sound.gate setting frames`: with "Sound: off" the sink gets silence of the
  same size (`Sound.gate_off_silent`, `Sound.gate_size`). The launch option `FOAFNAUT_SOUND` wins
  over the saved value (`Sound.effective`).
- **Records.** Op `audioRuns` has `sound` (`{"sound","label","from"}`, `from` is `launch`, `saved` or
  `default`); `firstSoundNs` counts the first sample that is not 0.0 after the setting. The view
  host writes `{"bubblepopAudio":"setting","saved","applies","label","from"}` when it gives the
  saved value to the engine; the Android host writes `{"bubblepopAudio":"session","sink","rate",
  "launchSound"}` at start.
- **Moto g06.** The rule of 2026-12-09 stays: between 21:00 and 06:00 UK time the media volume is
  set to 0 before a start. With the setting, a session can also start with `--es sound off`.
- **Not run yet.** No phone run: no install, no sound heard, no AAudio stream opened on a device.
  The first phone run reports the `bubblepopAudio` lines, op `audioRuns` (`sinkError` empty,
  `written`, `read`, `underruns`, `deviceLatencyFrames`), and whether the sound is heard with
  "Sound: on" and not heard with "Sound: off".
