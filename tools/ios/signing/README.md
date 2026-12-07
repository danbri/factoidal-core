# BubblePopView on a physical iPhone

The `BubblePopView` application target compiles the same Objective-C view
and links the Rust bridge and the Lean renderer. The Simulator probe stays
available through `../build-probe.sh`.

## Build with one script

`tools/ios/build-device.sh` builds every archive of the app from one set of
compiler flags. Status on 2026-12-03: the steps `runtime`, `libuv`, `core-c`, `core`
and `engine` ran on a Mac for `--sdk iphoneos`. The steps `fetch`, `inputs`, `app`,
`install` and `console` are not yet run on a Mac. The Linux test
`python3 tools/ios/test_build_device.py` checks the flags and the incremental
rule only. Tracking: https://github.com/danbri/factoidal-core/issues/1381
(item 6) and https://github.com/danbri/factoidal-core/issues/1337.

Rule of the owner: a device build uses the full optimisation of the reference
build for all C that Lean generates (Lean core, runtime, engine) and the same
flags. The flags are defined in one place: the function `flag_groups` in
`tools/ios/build_device_lib.py`. The script prints them with `--print-commands`.

```sh
tools/ios/build-device.sh [--sdk iphoneos|iphonesimulator] [--print-commands] \
  [--jobs N] [--audio device|none] [--compile-commands FILE] STEP...
```

Steps (each step can be run again; a compile is skipped when its object is
newer than its source and the command line is the same as before):

- `fetch`: clone the Lean runtime sources, mimalloc and libuv at the pinned
  versions, for each variable below that is not set.
- `core-c`: make the C of Init, Std and Std.Time from the toolchain sources.
- `runtime`: compile the Lean runtime and mimalloc into `libleanrt.a`.
- `libuv`: CMake cross build of `libuv.a`.
- `core`: compile `liblean_core.a` and `liblean_time.a`.
- `engine`: compile the engine C into `libweb_render.a`. The source lists come from
  files that `labs/demos/foafnaut/build-web-render.sh --native` writes in
  `labs/demos/foafnaut/.build/web-render/` on every run: `core-c-files.txt` (Lean C of
  the library), `ir/*.c` (Lean C of the lab; `WebRenderCLI.c` is left out because it
  holds `main`) and `native-extra-c-files.txt` (hand-written C with its `-I` words, and
  the HTTP Lean C). Use `--web-render-dir DIR` for another directory. The step prints
  the three counts and fails when a listed file does not exist. `--compile-commands FILE`
  is optional: it only adds `-I` and `-D` words to the hand-written C. Do not use
  `compile-commands.txt` as the list: it holds only the files that the last native
  build compiled.
- `inputs`: fail when an object directory has a stamp that differs from the current
  flags ("objects were built with other flags: run the steps again"). Then run
  `prepare-inputs.sh` and write `build-info.json` (source commit, toolchain, SDK,
  target, the flag list of each group, the flags in the stamps of the objects, date,
  audio mode).
- `app`: run `xcodebuild`. The signing team stays in your local Xcode settings.
- `install`: `xcrun devicectl device install app` to the device in `BUBBLEPOP_DEVICE`.
- `console SECONDS`: restart the app on the device and record its output. The
  script prints one line that says it restarts the app.
- `all`: `fetch core-c runtime libuv core engine inputs app`.

Environment variables:

- `BUBBLEPOP_WORK`: work directory. Default `$TMPDIR/bubblepop-ios-build/<sdk>`.
- `BUBBLEPOP_JOBS`: parallel jobs. Default 6. `--jobs` overrides it.
- `BUBBLEPOP_LEAN_SRC`, `BUBBLEPOP_MIMALLOC_SRC`, `BUBBLEPOP_LIBUV_SRC`: source
  directories (`BUBBLEPOP_LEAN_SRC` is the `src` directory of lean4).
- `BUBBLEPOP_LIBUV`: an existing `libuv.a`. The `libuv` step is then skipped.
- `BUBBLEPOP_FIRST_PAGE`: the first page, for the `inputs` step. Optional: `--page FILE` comes
  first, and with neither the step takes `tools/ios/pages/foafnaut-ident-sound-noconv.html` from the
  repository. The step prints the page's SHA-256 and writes it to `build-info.json` (`firstPage`);
  the app prints the SHA-256 of its bundled `FirstPage.html` at start
  (`{"bubblepopPage":{"file":"FirstPage.html","bytes":N,"sha256":"..."}}`). Reason: on
  2026-12-03 the phone app held an old page from a temporary folder of one Mac, with no
  `play(false)` call, so sound did not start at load.
- `BUBBLEPOP_DEVICE`: the device, for `install` and `console`.
- `BUBBLEPOP_OPT`: a lower optimisation level, for a quick-check build only.
  The script prints "quick-check build: no speed number comes from it" and
  `build-info.json` has `"quickCheck": true`.
- `BUBBLEPOP_LEAN_PREFIX`: the Lean toolchain directory. Default: `lean --print-prefix`.
- `BUBBLEPOP_VIEW_HOST_MANIFEST`: the `Cargo.toml` of the view host crate that the `inputs`
  step builds (`prepare-inputs.sh`). Default: `tools/ios/view-host/Cargo.toml` of this checkout.
- `CARGO_TARGET_DIR`: cargo target directory of the `inputs` step. Default: `cargo-target` in
  the inputs directory. The build uses `cargo build --locked`.
- `BUBBLEPOP_SOURCE_COMMIT`: the commit id that `build-info.json` records, for a build tree
  that is not a git checkout. Default: `git rev-parse HEAD`.
- `BUBBLEPOP_APP`: the `.app` that the `install` step installs. Default: the app in the
  derived data directory.

Test-only hooks: `BUBBLEPOP_CC_OVERRIDE` (a compiler command in place of the
`xcrun ... clang` prefix, with `ar` for archives), `BUBBLEPOP_SDKPATH_OVERRIDE`,
`BUBBLEPOP_CSTR_FAST_FILE`. Do not set them for a real build.

When `labs/demos/foafnaut/leanrt_cstr_fast.cpp` exists in the checkout, the
`runtime` step compiles `object.cpp` with `-Dlean_cstr_to_nat=lean_cstr_to_nat_big`
and adds the fast file to `libleanrt.a` (`"cstrToNatFast": true` in
`build-info.json`). When it does not exist, the step prints
"lean_cstr_to_nat fast path: not in this checkout".

Example, device build:

```sh
export BUBBLEPOP_FIRST_PAGE=path/to/first-page.html
labs/demos/foafnaut/build-web-render.sh --native
tools/ios/build-device.sh all
BUBBLEPOP_DEVICE=name-of-your-iphone tools/ios/build-device.sh install console 90
```

The Mac stops a background command after 30 minutes. Each step can be run
again and continues where it stopped.

The app writes one `bubblepopFrames` line each second on standard error: frame
times, the time split of a render call (engine, decode, plan, upload, acquire,
encode, submit, present), CPU time of the process, thermal state and Low Power
Mode. When the display link stops it writes `bubblepopIdle`, and
`bubblepopIdleEnded` when work starts again. Save the console output to a file
and read it with `python3 tools/ios/frame-record.py FILE` (add `--compare OTHER`
for a run before and after a change). The fields and their units are in the
comment above `flushRecordAt:` in `tools/ios/BubblePopView.m`. The reader
prints a limit line: GPU or display, CPU, or not clear. Status: the host
compiled on a Mac against the iPhoneOS 27.3 SDK with no warning and ran on the
phone on 2026-12-03.

Test option, for an A/B test of the GPU limit only: the launch argument
`-BubblePopRenderScale 1`, `2` or `3` sets the scale of the drawable in place of
the screen scale:

```sh
xcrun devicectl device process launch --device "$BUBBLEPOP_DEVICE" BUNDLE_ID -- -BubblePopRenderScale 2
```

The page keeps its CSS size; the GPU draws fewer pixels. Each record has
`scale`. A speed number from a scaled run is not a number of the release build
unless the report says so.

Test option, to split the GPU time of a frame only: the launch argument
`-BubblePopShaderTest NAME` changes the scene shader. NAME is `flat`,
`tile-only`, `arrays-only`, `depth8` or `one-sample` (meanings:
`skills/foafnaut-ios/SKILL.md`, Speed work):

```sh
xcrun devicectl device process launch --device "$BUBBLEPOP_DEVICE" BUNDLE_ID -- -BubblePopShaderTest flat
```

The app prints one `bubblepopShaderTest` line with `applied` and `reason`, and
each record has `shaderTest`. The picture is not correct. A number from such a
run is never a frame rate of the product.

Test option, to measure the GPU pass by itself only: the launch argument
`-BubblePopGpuLoop SECONDS`. After SECONDS of normal running, the view stops
script turns and engine calls and draws the last scene again on every display
tick, from the GPU buffers it already holds:

```sh
xcrun devicectl device process launch --device "$BUBBLEPOP_DEVICE" BUNDLE_ID -- -BubblePopGpuLoop 10 -BubblePopShaderTest flat
```

The app prints `{"bubblepopGpuLoop":"start","afterSeconds":N}`, and the records
after it have `gpuLoop` true. The redraw rate is set by the larger of the GPU
pass time and the display interval. A number from the loop is never a frame
rate of the product. With a test option set, the view shows a small `TEST:`
label at the top left (meanings: `skills/foafnaut-ios/SKILL.md`, Speed work).

## Phone build routine

`tools/ios/phone.sh` runs the whole routine on the Mac, from a fetched branch to runs on the
phone: `review`, `apply`, `source`, `host`, `engine`, `app` (`build` is host, engine and app),
`install`, `lockstate`, `run`, `runs`, `wait-for`. The steps, and what to read and say
between them: `skills/foafnaut-ios/SKILL.md`, section "Phone build routine". Every
subcommand takes `--print-commands`, writes a log under `OUT/logs/` and ends with the line
`PHONE_<STEP>_DONE rc=N`. Test on Linux: `python3 tools/ios/test_phone.py`. Status
2026-12-03: tested on Linux only; not yet run on a Mac.

Environment variables (defaults under `BUBBLEPOP_PHONE_WORK`):

- `BUBBLEPOP_PHONE_WORK`: work directory. Default: the directory `bubblepop-phone` in the
  Mac's temporary directory (the value is `DEFAULT_WORK` in `tools/ios/phone_lib.py`). A restart
  of the Mac deletes that directory. Set this variable to a directory that stays when the build
  outputs must be kept (the device build of the Lean runtime and core takes a long time).
- `BUBBLEPOP_PHONE_ENV`: optional file of `KEY=VALUE` lines (`BUBBLEPOP_*` and
  `CARGO_TARGET_DIR` only) outside the repository. A variable of the environment wins over
  the file. Put the device id here or in the environment, never in the repository.
- `BUBBLEPOP_PHONE_REPO` (default `WORK/repo`): a clone used only for `git fetch`,
  `git diff` and `git cat-file`. The script never checks out, merges, pulls or rebases.
- `BUBBLEPOP_PHONE_TREE` (default `WORK/tree`): the build tree, a plain directory that
  `apply` writes. `source`, `engine`, `app` and `install` run its `build-web-render.sh` and
  `build-device.sh`.
- `BUBBLEPOP_PHONE_OUT` (default `WORK/out`): logs, review diffs, console files, kept apps.
- `BUBBLEPOP_PHONE_HOST_TREE` (default `WORK/host-tree`): the host files of one commit.
- `BUBBLEPOP_WORK` (default `WORK/iphoneos`): the device build output of `build-device.sh`
  (`lib/*.a`; the app's input directory is `inputs/` and the Xcode derived data is `derived/`
  under it).
- `CARGO_TARGET_DIR` (default `WORK/cargo-target`).
- `BUBBLEPOP_LEAN_LOCK`: a program that takes `DIR COMMAND...` and runs the command in DIR
  under the machine's Lean build lock. Not set: `source` runs without it.
- `BUBBLEPOP_SIGNING_XCCONFIG`: a file outside the repository with one line
  `DEVELOPMENT_TEAM = <team>`. The script gives it to `xcodebuild` as `XCODE_XCCONFIG_FILE`
  (a value of `XCODE_XCCONFIG_FILE` in the environment wins). Without it the `app` step fails
  with "Signing for BubblePopView requires a development team".
- Owner's Mac, 2026-12-07: the env file is `~/.config/foafnaut/phone.env`, the signing file
  `~/.config/foafnaut/local-signing.xcconfig`, and the work, tree and device build folders are
  under `~/Library/Caches/foafnaut-phone/` (macOS deletes files in `/private/tmp` that are not used
  for 3 days, and at a restart).
- `BUBBLEPOP_JOBS` (default 6), `BUBBLEPOP_BUNDLE_ID` (default the view probe),
  `BUBBLEPOP_DEVICE`, and the `BUBBLEPOP_*` source variables of `build-device.sh` above.

## Open the project in Xcode

After the `inputs` step, open the project:

```sh
open tools/ios/signing/BubblePopView.xcodeproj
```

`prepare-inputs.sh` is the script that stages the assets and archives. It takes
the five archives through the variables `BUBBLEPOP_RENDERER`,
`BUBBLEPOP_STD_TIME`, `BUBBLEPOP_LEAN_CORE`, `BUBBLEPOP_LEAN_RT` and
`BUBBLEPOP_LIBUV`, and `BUBBLEPOP_FIRST_PAGE`. The optional variable
`BUBBLEPOP_RUST_TARGET` (default `aarch64-apple-ios`) selects the Rust target;
the build script sets it for the Simulator. To use another inputs directory,
pass it to the script and override `BUBBLEPOP_INPUTS` in Xcode.

In Xcode Settings → Accounts, add the Apple account for local development.
Select the BubblePopView target and open Signing & Capabilities. Keep
automatic signing enabled and choose your Personal Team. Select the
connected iPhone as the run destination and run the app. If Xcode reports
that the bundle identifier is already registered to another team, use a
unique local bundle identifier in the target settings. The iPhone must
trust the Mac and have Developer Mode enabled. Keep local team and bundle
identifier selections out of source commits.

For a build check without an account or an attached iPhone:

```sh
xcodebuild -project tools/ios/signing/BubblePopView.xcodeproj \
  -scheme BubblePopView -destination 'generic/platform=iOS' \
  -derivedDataPath "$TMPDIR/bubblepopview-device-build" \
  CODE_SIGNING_ALLOWED=NO build
```
