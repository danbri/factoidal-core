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
