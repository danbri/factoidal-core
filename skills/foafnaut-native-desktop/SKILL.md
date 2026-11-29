---
name: foafnaut-native-desktop
description: Find and run the prebuilt Deno-free Foafnaut desktop client from GitHub Actions. Use for Linux x86-64 builds on Apple Silicon macOS, Intel emulation, Rosetta, Docker or Podman launchers, and native desktop package or displayed-window checks.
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

1. Use the Mac-side launcher when you can verify its path and arguments. Search
   the repository's `tools/` and the shared tools checkout. The
   [Foafnaut Linux rig](../../tools/foafnaut-linux-rig/run.sh) starts the Deno
   host inside Linux. The
   [Factoidal Podman check](../../tools/podman-fly-smoke.sh) uses
   `linux/amd64` for the query server. The path to the Mac-side native desktop
  launcher remains to be verified.
2. For a direct container run, use an existing Docker or Podman Linux VM with
   `--platform linux/amd64`. Check that the guest reports `x86_64`. Use a
   runtime compatible with the CI runner's Linux distribution. The focused
   native-window job uses Ubuntu 24.04. Check `docker context ls` or
   `podman machine list` before choosing a backend. The managed Mac can stop
   a Podman VM when the command that started it exits. If that happens, keep
   startup and the container run in the same shell.
   [Podman machine audit](../../docs/20260831-podman-machine-audit.md)
3. Extract the archive in Linux and run `sha256sum -c SHA256SUMS` from the
   package directory. Run `./foafnaut-native-desktop ./libweb-render.so
   --check-render-plan` for the headless ABI check. For an interactive Linux
   display, run `./foafnaut` with SDL2 and Vulkan available. For a headless
   window test, use Xvfb, xauth, xdotool, ImageMagick and Mesa software Vulkan.
   Run the bundled test as shown below. Confirm that the displayed swatch
   starts red and changes to blue after the X11 pointer click.

```sh
./smoke-linux-window.sh "$PWD/foafnaut-native-desktop" \
  "$PWD/libweb-render.so" "$PWD/libnative-window.so"
```

For a headless preflight, stream the archive into the guest if the VM
cannot see the Mac's download directory. Run Podman against the selected VM.

```sh
podman run --rm -i --platform linux/amd64 docker.io/library/ubuntu:24.04 \
  sh -ec '
    test "$(uname -m)" = x86_64
    tar -xzf -
    cd foafnaut-native-linux-x86_64
    sha256sum -c SHA256SUMS
    ./foafnaut-native-desktop ./libweb-render.so --check-render-plan
  ' < foafnaut-native-linux-x86_64.tar.gz
```

Report the CI result and the local emulation result separately. The null-sink
audio check measures delivery of frames to the sink. Physical audio and an
AppKit window need checks on their respective native devices.
[Desktop worknote](../../docs/20261128-foafnaut-native-desktop.md)
