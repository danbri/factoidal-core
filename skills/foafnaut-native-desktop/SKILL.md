---
name: foafnaut-native-desktop
description: Find and run prebuilt Foafnaut Linux x86-64 browser releases and Deno-free desktop CI packages on Apple Silicon. Use for Mac-side launchers, Rosetta or Podman emulation, and Podman VM startup, Ignition, or window diagnostics.
---

# Foafnaut native desktop packages

Cloud CI builds the target binaries. On a Mac, use the existing x86-64
archive unchanged in a Linux VM or container. Install runtime dependencies in
the guest as needed. The guest does no Rust, C or Lean compilation for this
check. The native host uses the engine for page decisions and uses platform
libraries for windows, input and presentation. [Desktop host issue](https://github.com/danbri/factoidal-core/issues/1233)

## Find the matching build

- Look in the latest applicable GitHub Actions run of
  [Foafnaut host tests](https://github.com/danbri/factoidal-builds/actions/workflows/foafnaut-host-tests.yml)
  for the `foafnaut-native-linux-x86_64` artefact. Select a run for the requested
  host and engine commits. Check the artefact list and the displayed-window
  step before reporting its status.
- The archive contains the Rust executable, `libweb-render.so`,
  `libnative-window.so`, the `foafnaut` launcher, the Xvfb window test,
  `SHA256SUMS` and the two source commit records. The
  `foafnaut-linux-native-worker` artefact contains the engine library alone.
  The standard Linux browser release contains the Deno host.
- When the complete package is absent, check whether a verified native worker
  already exists for the requested engine commit. The focused cloud workflow
  takes `core_ref` (host SHA), `engines_run_id` and `native_worker_sha`
  (engine SHA). It verifies the worker's checksum and source, packages the host
  around that engine, and uploads the archive after the render-plan, session,
  timer and null-sink audio checks. The displayed-window check then runs on the
  same package. An older successful job can have built and tested everything
  without uploading the assembled package. [Example of that earlier job](https://github.com/danbri/factoidal-builds/actions/runs/46167900166)

```sh
gh run download RUN_ID --repo danbri/factoidal-builds \
  --name foafnaut-native-linux-x86_64 --dir DOWNLOAD_DIRECTORY
```

## Run the archive on Apple Silicon

Use the [Mac-side launcher](../../tools/foafnaut-linux-rig/run-prebuilt-on-mac.sh)
with an existing Podman machine. `FOAFNAUT_PODMAN_CONNECTION` selects the VM.
The launcher streams the archive into Ubuntu 24.04, checks the guest
architecture and package files, and executes the prebuilt binary there.

```sh
FOAFNAUT_PODMAN_CONNECTION=foafnaut-linux-fresh \
  tools/foafnaut-linux-rig/run-prebuilt-on-mac.sh --check \
  ~/Desktop/foafnaut-native-linux-x86_64.zip
```

Success ends with
`{"nativeRenderPlan":"svg-window","storageLimitRefused":true}`.
For the interactive browser, download the published
[`foafnaut-browser-linux-x86_64` release](https://github.com/danbri/factoidal-builds/blob/main/latest/foafnaut-browser-linux-x86_64.json).
Run the same launcher with `--browser PATH_TO_RELEASE_TARBALL [URL]`. In
this mode the guest installs SDL2, Mesa Vulkan, Xvfb and x11vnc. Open
`vnc://127.0.0.1:5909` in Screen Sharing when prompted and enter the
temporary VNC password printed by the launcher. The port is bound to the
Mac's loopback address. The experimental Deno-free package is a click
fixture. The standard Linux release supports navigation.

The forwarded port can exist before VNC starts. Wait for the password
prompt. If startup appears stuck or Screen Sharing shows black, run the
launcher with `--diagnose` against the same Podman connection. It reports
the matching container, its processes and the last 60 log lines, with the
VNC password line removed.

- If only Xvfb and `xvfb-run` are present and the wrapper is PID 1, the wrapper
  can wait indefinitely. The X server skips the readiness signal to PID 1.
  The Mac launcher starts Xvfb directly and waits for its X socket.
  [X server readiness code](https://github.com/XQuartz/xorg-server/blob/master/os/connection.c)
- If `qemu-x86_64-static` appears in the process list, that run uses QEMU.
  A guest `uname -m` result of `x86_64` identifies the binary architecture.
  If Foafnaut and x11vnc are both running while the screen is black, record
  the browser CPU time and whether it has reported a first frame. A VNC
  connection only verifies the display transport. See the worknote for
  the observed black-screen run.

The [Foafnaut Linux rig](../../tools/foafnaut-linux-rig/run.sh) runs the Deno
host from a checkout inside Linux. The [Linux release check](../../labs/demos/foafnaut/check-linux-browser.py)
tests the published executable inside Xvfb. The Deno-free CI ZIP includes
`smoke-linux-window.sh` for the red-to-blue displayed-pixel check. The focused
workflow can also take `native_wayland_package_run` to run an existing package
through nested Weston, with native Wayland on the client. Record both the
client backend and the enclosing display when reporting that result.

## Recover a Podman VM that never becomes reachable

Podman on macOS runs containers in a Linux VM. A refused Podman SSH
connection comes before any browser code. Check `podman machine list`.
For a machine stuck on **Currently starting**, read its guest log in
another Terminal tab. Replace `NAME` with the exact VM name.

```sh
tail -n 40 "$(getconf DARWIN_USER_TEMP_DIR)/podman/NAME.log"
```

If the log shows Ignition entering emergency mode after
`dial vsock host(2):1024: connect: connection reset by peer`, restarting
the same VM may repeat the failure. Stop that test VM. If a start or stop
command hangs, inspect its PID, parent and arguments before acting.
Only terminate processes that belong to the failed test VM and that you
are authorised to stop. After the processes exit, a successful
`podman --log-level=debug machine stop NAME` can clear the stale state.

A fresh disposable VM booted when the old VM repeated that Ignition
failure. Initialise and start the replacement from the user's Terminal.
Keep the existing VM until you know what it holds.

```sh
podman machine init --now --cpus 2 --memory 4096 --disk-size 12 foafnaut-linux-fresh
podman --connection foafnaut-linux-fresh run --rm --platform linux/amd64 \
  docker.io/library/ubuntu:24.04 uname -m
```

Proceed with the existing ZIP when that prints `x86_64`. If the fresh VM
fails the same way, use another Linux runtime. The managed Mac can also
stop a VM when the command that started it exits. Use the user's Terminal
for startup and the run if that happens.
[Podman machine audit](../../docs/20260831-podman-machine-audit.md)

Report the CI result and the local emulation result separately. The null-sink
audio check measures delivery of frames to the sink. Physical audio and an
AppKit window need checks on their respective native devices.
[Desktop worknote](../../docs/20261128-foafnaut-native-desktop.md)


## Apple Silicon package

Find the `foafnaut-native-darwin-arm64` artefact from the focused
[Foafnaut host tests workflow](https://github.com/danbri/factoidal-builds/actions/workflows/foafnaut-host-tests.yml).
It contains the Rust launcher, the AppKit bridge, the matching engine and a
checksum manifest. Extract it on macOS, check `shasum -a 256 -c SHA256SUMS`
inside the package and run `./foafnaut` to open the browser with the address
field focused. Use `./foafnaut --browser https://example.com/` to open a
page directly. The cloud job checks the render-plan ABI, scripts, session
isolation, timers and null-sink audio. Record any visible window and
audible device checks separately.

When only the matching
[standalone macOS engine artefact](https://github.com/danbri/factoidal-builds/actions/workflows/foafnaut-macos.yml)
exists, the package job takes `core_ref` (host SHA), `engines_run_id` (the
standalone engine workflow run) and `native_macos_engine_sha` (engine SHA).
Check for an existing engine artefact before starting an engine build.

When checking a font fix, use a host and Lean engine built from the same
source commit. The engine's `bundledFonts` operation returns the font
files and their SHA-256 digests. Native hosts read the named files from the
package and return the bytes. The package manifest includes the files and
their licences. Lean resolves CSS families and decides the fallback order.

## Build the desktop browser on a Mac from source

First measured on 2026-12-08 (MacBook Air, Apple Silicon, 8 cores; engine and host of
`41d1c92b3f`, pod test change `d67ffb2fe8`; issue
https://github.com/danbri/factoidal-core/issues/1500). Use a tree that already has a Lean build
(for example the phone build tree, after `tools/ios/phone.sh source`). Do not make a new worktree
or `.lake` on the owner's laptop. Take the machine's Lean lock (foafnaut skill, "Shared machine").

```sh
cd labs/demos/foafnaut
/Users/danbri/working/foafnaut-tools/leanlock.sh "$PWD" \
  env LAB_SKIP=1 LAB_TESTS=0 bash build-web-render.sh --native   # .build/web-render/engines/libweb-render.dylib
cp .build/web-render/engines/libweb-render.dylib /tmp/foafnaut-desktop-engine/
bash native-desktop/package.sh /tmp/foafnaut-desktop-engine/libweb-render.dylib /tmp/foafnaut-desktop-pkg
FOAFNAUT_STATE_DIR=/tmp/foafnaut-test-profile /tmp/foafnaut-desktop-pkg/foafnaut   # window, test profile
```

- Times: engine 849 s in a tree whose lab modules were current (LAB_SKIP compiled no Lean
  module; all the time is the C compile and link, `obj-native` was empty). `package.sh` (cargo
  release build of the host, the AppKit bridge) 60 s cold. Disk: `obj-native` and the dylib
  (73 MB) in the build tree; `native-desktop/target` 394 MB after build and tests.
- Copy the dylib out of the tree before another session uses the tree (Android or phone builds
  rewrite `.build`).
- Pod tests (needs node; `lws-serve` from the published npm package works when the tree has no
  wasm in `npm/factoidal/l4-assets`, which `tools/fetch-builds.sh --set web` would fill):

  ```sh
  cd labs/demos/foafnaut/native-desktop
  FOAFNAUT_TEST_ENGINE=/tmp/foafnaut-desktop-engine/libweb-render.dylib \
  FOAFNAUT_TEST_FACTOIDAL=/tmp/foafnaut-pod-npm/node_modules/@factoidal/core/bin/factoidal.mjs \
    cargo test --release pod_tests -- --ignored --test-threads=1
  ```

  Result: 3 pass, 0 fail, 1 expected failure (out of 4), issue 1515 for the expected failure.
  The macOS case checks the Settings text "It is kept in the macOS Keychain." and writes no
  Keychain item. Unit tests (no engine): 53 pass, 0 fail, 96 ignored.
- Traps. `--browser foafnaut://settings` stops with "the browser launch needs a web address": a
  built-in page is not a launch address; start with no address and type it. A session started
  by an agent over SSH-like remote control cannot take a screenshot (`screencapture`: "could not
  create image from display") or type into the window (`osascript`: "not allowed to send
  keystrokes"); a person checks the window. `FOAFNAUT_STATE_DIR` gives a separate profile, so
  the owner's profile in `~/Library/Application Support/foafnaut` is not touched.
- Other engine tests (`cargo test --release -- --ignored` with only `FOAFNAUT_TEST_ENGINE` set,
  measurement and GPU layers cases skipped): 77 pass, 14 fail (out of 91) on 2026-12-08. Most
  failures need inputs that the run did not give (`FOAFNAUT_TEST_STREAM_ENGINE`, the codec
  engine, `FOAFNAUT_AUDIO_SINK=null`, files outside `labs/demos/foafnaut`); the layout-section
  and composite cases were not diagnosed.

## How the published macOS package follows main (2026-12-09)

`foafnaut --update` installs the newest release of set `foafnaut-native-darwin-arm64`. That set is
made by a chain in danbri/factoidal-builds: a successful "Foafnaut macOS engine" run of a main
commit, then `foafnaut-host-tests.yml` with `native_macos_engine_sha`, then
`publish-foafnaut-native.yml` with `platforms=macos`. Since 2026-12-09 the workflow
`foafnaut-native-macos-follow.yml` runs the chain after each macOS engine run and every 6 hours,
when the engine release is newer than the package and files under `formal/lean4/`,
`labs/demos/foafnaut/` or `tools/wasmvm/` changed (at most 4 times a day; `force=true` skips the
limit). `latest/darwin-status.json` field `native_package` gives the tag and `age_h`; the Mac
release poll warns above 36 hours.

Error and cost: until 2026-12-09 the chain was run only by hand. The publish of 2026-12-01 failed
(https://github.com/danbri/factoidal-builds/actions/runs/46763121751): the engine run was started
with the SHA of tag v0.41.0 as `core_ref`, so the release marker step did not fetch the tag, the
optional renderer check failed, and it ran before the publish. Nobody ran the chain after that,
and the owner's laptop ran an 8-day-old build. Fix: the renderer check runs after the publish; the
follow workflow starts the chain. First package of the new chain:
https://github.com/danbri/factoidal-builds/releases/tag/build-82b74d3a5f0d-foafnaut-native-darwin-arm64.

## When the desktop app closes or misbehaves, get the terminal log first (2026-12-09)

Ask the owner to start the browser from a terminal with `foafnaut` (or start it on the Mac
with its output sent to a file under `~/Library/Caches/foafnaut-phone/logs/`) and to paste the
last lines. The host writes one JSON line for each pod, feed and GPU step, and a fatal error
as `Error: ...` on standard error. The macOS system log (`/usr/bin/log show --predicate
'process == "foafnaut-native-desktop"'`) shows only a normal exit and no reason.
Cost of not doing it: on 2026-12-09 the app closed after "Save token"; the system log showed
the Keychain write and a normal exit, and two reads of the Rust source found nothing. The
owner's terminal log named the cause in one line ("Lean refused GPU frame: script command:
target must be an input or a textarea", https://github.com/danbri/factoidal-core/issues/1578)
and also showed that the pod address had been typed as `fly.io`, not `fly.dev`.

## Typing into the desktop browser from a script (2026-12-09)

Until https://github.com/danbri/factoidal-core/issues/1578 is on the Mac, paste could go to the
address bar and the caret could not move, so values were typed with System Events:
`osascript -e 'tell application "System Events" to set frontmost of process "foafnaut-native-desktop" to true' -e 'delay 0.6' -e 'tell application "System Events" to keystroke "TEXT"'`.
Forward delete is `key code 117` (it cleared a field where the caret stayed at offset 0). macOS
refuses the keystrokes ("osascript is not allowed to send keystrokes", 1002) until the program
that runs the command has Accessibility access; for Claude Code that can be the `claude`
command-line program, which is listed apart from the Claude app. Read a secret into the script
with `do shell script "cat FILE"`, so it is not in the command line or the chat. The person
clicks the field first: the keystrokes go to whatever has focus.

