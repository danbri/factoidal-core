# Foafnaut native desktop prototype

[Issue #1233](https://github.com/danbri/factoidal-core/issues/1233) tracks a desktop host that runs without Deno or V8. The first checkpoint is a Rust executable that calls the native BubblePopKit C API directly.

## Engine checkpoint

Run the executable from the repository root with the native engine library from the Foafnaut 0.38.1 release bundle:

```sh
cargo run --locked --release --manifest-path labs/demos/foafnaut/native-desktop/Cargo.toml -- /path/to/libweb-render.dylib
```

On Linux x86-64 use `libweb-render.so` from the corresponding release. The [macOS bundle](https://github.com/danbri/factoidal-builds/releases/tag/build-bd0d78dd12ff-foafnaut-darwin-arm64) and [Linux bundle](https://github.com/danbri/factoidal-builds/releases/tag/build-bd0d78dd12ff-foafnaut-linux-x86_64) both come from core commit `bd0d78dd12ff`. The smoke workflow checks the archive digests.

The fixture starts in two separate engine sessions. The host asks for the fresh script setting and checks that the engine chooses BubblePopJS. It forwards a click at a known point through the engine's hit test and applies the returned DOM commands to the next scene request. It checks the new scene's data, closes the first session, then checks that the second session still draws the original scene and handles its own first click. These are runtime checks. This checkpoint changes no engine code or proofs.

The prototype reports milliseconds from before loading the library to the first scene answer. This includes JSON decoding and provides no display latency measurement. A comparable measurement needs a common rendering and presentation endpoint in both hosts.

## Window and GPU milestone

Reuse the AppKit window bridge on macOS and use a Linux window surface for the same fixture. The engine already supplies WGSL and scene data. Its existing RenderPlan contract also supplies pipeline descriptors and the command sequence. The native host needs access to that plan before it can drive `wgpu` with the same inputs as the existing host. The window must forward actual pointer events and present the two resulting frames. The cross-platform comparison then uses the same engine build, fixture and viewport for startup, first frame, frame time, input latency and peak memory.

The engine checkpoint uses local data. The transport milestone in issue #1233 covers engine-owned redirect, address, TLS and proxy policy.

## Native render plan

`web_render_plan` is a native entry point to the existing Lean render-plan generator. It accepts the viewport, scene float count, surface format and actual device limits. It returns the same JSON contract used by the existing host and uses `web_render_free` for returned storage. The plan module initialises on first use.

Lean's new `svg-window` mode uses the storage-backed scene format and a presentable surface. The `svg_window_commands` and `svg_window_resources` theorems establish the command sequence and resource types. The existing `Plan` fields still carry the device, buffer and scene-size bounds. These proofs concern Lean's plan. The ABI smoke check uses a native build from this branch and verifies a real scene's accepted plan and a refusal when the supplied storage capacity is zero:

```sh
cargo run --locked --release --manifest-path labs/demos/foafnaut/native-desktop/Cargo.toml -- /path/to/libweb-render.dylib --check-render-plan
```

The Rust probe only forwards facts, parses the answer and asserts the expected contract for its fixed fixture. The presentation adapter will dispatch the plan's operations to the GPU and surface.

## Presenting the fixture

The Rust window adapter opens the existing AppKit or SDL bridge and creates a `wgpu` surface from its native handles. It passes the acquired device's capabilities to `web_render_plan`, uploads the engine's two scene byte streams and dispatches the resulting GPU commands. It checks that the answer corresponds to the scene and stops on an unsupported descriptor. The tile binding follows the existing `lean-svg-v1` shader ABI.

For a matching engine build with `web_render_plan` and its native window library:

```sh
cargo run --locked --release --manifest-path labs/demos/foafnaut/native-desktop/Cargo.toml -- \
  /path/to/libweb-render.dylib --window /path/to/libnative-window.dylib
```

Use the corresponding `.so` libraries on Linux. The fixture opens with a red swatch. Press and release the button to change it to blue. Native pointer coordinates go through Lean's `nodeAt` and `scriptSession` operations before the host requests a new scene. Window resize sends a viewport update to the same engine session. The window mode uses one local fixture. Real network transport, touch, audio, general page scheduling and paired timing measurements remain in issue #1233.

The Linux window check uses an isolated Xvfb display and sends a real X11 pointer click. It samples the displayed swatch before and after the click through the X server. It needs `xvfb-run`, `xdotool`, ImageMagick's `import` and a Vulkan driver, such as Mesa's software Vulkan driver on CI:

```sh
labs/demos/foafnaut/native-desktop/smoke-linux-window.sh \
  /path/to/foafnaut-native-desktop /path/to/libweb-render.so /path/to/libnative-window.so
```

## Timers and the audio wake path

The native event loop uses the engine's `clock` and `nextWake` from every script
turn. It waits for a window event or the requested wake, then supplies elapsed
monotonic time through `scriptSession advance`. Lean chooses which callbacks run,
including the turns that bring audio output events back to the page. The headless
smoke covers a real BubblePopJS timer using the same wake implementation.

To exercise real-time audio without opening an audible device, use
`FOAFNAUT_AUDIO_SINK=null` and pass `--check-audio` to the host. The test sends a
trusted click to the fixture, lets the engine render a tone and checks that the
sink consumed frames and the page observed the context close. The sink and
autoplay policy are the existing engine implementation. The smoke does not
measure waveform fidelity or exercise a physical audio device.

## Optional desktop package

Build the fixture from a verified engine library that exports
`web_render_plan`. The package builder runs on the target operating system.
Use the repository root for the command below.

```sh
labs/demos/foafnaut/native-desktop/package.sh /path/to/libweb-render.so /path/to/new-package
/path/to/new-package/foafnaut
```

On macOS, use `libweb-render.dylib` and the Apple command-line tools.
On Linux, the build needs a C compiler, pkg-config and SDL2 development headers
(2.0.18 or newer). Linux presentation needs SDL2, Vulkan and an X11 or Wayland
display. In a Linux VM on a Mac, the automated window check uses Xvfb and Mesa
software Vulkan. Run the same `smoke-linux-window.sh` command above with the
three paths inside the package.

The builder compiles the Rust executable and the platform window bridge, copies
the verified engine into a new directory and checks the render-plan ABI before
publishing the directory. The launcher starts the click fixture from any
working directory. The output includes checksums for the launcher, executable,
libraries and notices. Rust and the platform development tools are required
at build time. The fixture launcher needs the packaged files and the platform
graphics libraries at run time.

The cloud workflow builds the Linux x86-64 package with the existing verified
native worker. The Mac's Linux VM runs the resulting archive. The first
package run passed the render-plan, session, timer and null-sink audio checks.
Xvfb showed a black pixel where the fixture should be red. The host now
requests a redraw when either platform bridge reports that its window can
present after an exposure or visibility change. The displayed-pixel test
still checks the initial red swatch and the blue swatch after a click.

The first complete archive uses host commit `b5f3ad2ae` and engine commit
`5364aadfd4ef`. Use the [CI artefact](https://github.com/danbri/factoidal-builds/actions/runs/46205384538/artifacts/15286804107)
on a Linux x86-64 runtime. The
[native desktop skill](../skills/foafnaut-native-desktop/SKILL.md) records
the download and emulation procedure.
CI passed its render-plan, headless click, session, timer and null-sink audio
checks. The packaged window still showed black at the expected red swatch
under Xvfb after the redraw change. The first local Podman guest did
not complete its SSH handshake. The recovery and subsequent result are below.

The Linux window check captures presentation stages from the Rust host and
prints them if the pixel check fails. The test bounds shutdown of its own
fixture process so a stuck driver cannot delay the result.

The next [Linux CI package](https://github.com/danbri/factoidal-builds/actions/runs/46210097903/artifacts/15289531178)
passed the initial red pixel and the blue pixel after the X11 click.
This is one passing displayed-window run after the earlier failures.

The [standalone Apple Silicon engine run](https://github.com/danbri/factoidal-builds/actions/runs/46210493444)
builds the same engine commit for macOS. The focused host workflow can
consume its engine archive and produce the Apple Silicon desktop package.
The verifier accepted a real Apple Silicon engine archive and refused an
incorrect source commit in a local check.


## Mac run of a prebuilt Linux package

The first Podman VM printed `Currently starting` and refused the SSH
connection. The guest log showed Ignition entering emergency mode after the
host reset the vsock connection on port 1024. The stuck startup processes
exited, and a debug stop cleared the stale state. A fresh disposable VM
started from the user's Terminal. The Ubuntu 24.04 container reported
`x86_64`. The prebuilt Deno-free CI ZIP passed all nine checksums and
returned `{"nativeRenderPlan":"svg-window","storageLimitRefused":true}`.
No browser or engine was compiled in the VM.

The separate published Linux browser from source commit `92fc7ebec4e5`
was tried with Mesa software Vulkan, Xvfb and VNC. Package installation
finished. The original launcher had `xvfb-run` as PID 1, and only the
Xvfb child started. Xvfb skips sending its readiness signal to PID 1.
Starting VNC and the browser separately reused the running X display.
Mac Screen Sharing required a VNC password. Authentication then worked.

Screen Sharing showed black while the Foafnaut process was still running
under `qemu-x86_64-static`. The process snapshot showed about 95% CPU and
3 minutes 39 seconds of CPU time after 3 minutes 50 seconds elapsed.
There was no first-frame evidence. The native macOS Foafnaut window was
also running Particle Rex at the same time. Its CPU use was not measured,
so this run cannot isolate the effect of host load on the black display.
The last line in the container log was
the `libc-bin` trigger because the browser started in a separate exec session.
The display transport worked. The released browser's first frame remains
unverified on this emulated setup. This run used the packaged Deno host.
The separate Deno-free window fixture has a passing Linux CI pixel test
recorded above.

The [Mac-side launcher](../tools/foafnaut-linux-rig/run-prebuilt-on-mac.sh)
now checks Xvfb's socket directly, prints a temporary VNC password and
provides `--diagnose` for process and log output. The revised launcher
started Xvfb, VNC and the browser on the Mac, but the screen was black
again. This run also used QEMU. The native document engine worker started,
BubblePopJS ran, and the page loaded at 5.497 s in the host trace. The
browser selected Mesa llvmpipe and received its 800 × 500 resize. The
last trace, at 9.421 s, reported `frames: 0` and `rendering: true`.
About 103 seconds after browser launch, the process had used about
102 seconds of CPU time. These observations place the unresolved failure
after page load and before a reported first frame. They do not identify
which graphics operation is holding up presentation.

## Audio device check and Linux emulation

The same cloud Linux archive ran on this Apple Silicon Mac through the
`foafnaut-linux-fresh` Podman VM. Ubuntu reported `x86_64`. All package
checksums matched. The render plan, scripted click, session isolation,
timer and null-sink audio passed with the downloaded binaries.

The emulated displayed-window check selected Vulkan through Mesa llvmpipe.
It completed scene planning, surface acquisition and queue submission. The
log stopped at the present call, and Xvfb still showed a black swatch when
the test timed out. The same archive passed the displayed-window check on
the x86-64 CI runner.

The optional package also accepts `./foafnaut --audio`. This shows the
same Web Audio fixture that the null-sink check exercises. Click **Play**
once to send the trusted pointer event through the AppKit or SDL bridge.
The engine generates a short 440 Hz tone and closes the audio context.
Use the platform's audio device for this check. The package's default
launcher still opens the red-to-blue fixture.

## Open a local HTML file

Run `./foafnaut --file /path/to/page.html` with the native package.
The host opens the explicit path and sends the file bytes to the engine.
The engine sniffs the encoding, inspects the document, decides whether its
scripts run, and produces the scene. The host translates the selected
absolute path into a file URL for the engine.

This stage loads one local HTML document, with inline script and style.
Fetching subresources and following links are later milestones in the
[desktop host issue](https://github.com/danbri/factoidal-core/issues/1233).
The headless `--check-file` command uses the same file reader, decoder,
script start and scene path. On Apple Silicon, it passed with a plain
document, an inline Windows-1252 script, and an event-handler attribute.
A file name with spaces and a hash produced an escaped file URL. The
reader refused a FIFO and a regular file one byte above 16 MiB.

## Screen Sharing and the hosted macOS retry

The owner later saw a live Foafnaut window in the emulated Linux guest
through Mac Screen Sharing. The window showed `example.com`. The owner
reported slow performance and font issues. This is a user-observed result
for the published Linux browser. The Deno-free fixture's emulated
presentation timeout is a separate result.

The standalone Mac engine retry uses GitHub-hosted Apple Silicon.
The workflow now checks whether the compiler can start before restoring
the caches or building Lean. A Linux CI job waits on the exact engine
run, with a deadline, before the package job takes a macOS runner slot.
[Engine retry](https://github.com/danbri/factoidal-builds/actions/runs/46253274178)
· [Dependent package](https://github.com/danbri/factoidal-builds/actions/runs/46253391379)

## Committed text from the native window

AppKit and SDL already emit committed Unicode text as window event 9.
The Rust host sends that text to the engine's existing script-session key
operation. The engine chooses focus, editing and event dispatch. The
terminal API check confirmed that an engine hit test and click focused
the input, the text `foaf` reached it, and its trusted input listener
changed the swatch from red to blue. The Linux window test also types
the text through X11 and checks the actual displayed image.

## Native Apple Silicon window and Finder package

The [Apple Silicon CI package](https://github.com/danbri/factoidal-builds/actions/runs/46253391379/artifacts/15307813188)
passed its eight checksum checks on this Mac. The render-plan check,
scripted click, independent sessions, timer and null-sink audio passed.
A local AppKit test wrapper used the same archived executable and
libraries. The Metal window displayed the initial red swatch, then a real
click on **Change colour** turned it blue.

The package builder now creates `Foafnaut Native.app`. The bundle carries
its launcher, Rust executable, engine, AppKit bridge and notices. The
package keeps its command-line entry point for `--file` and `--audio`.
A local build passed its checksum and ad hoc signature checks. A copy of
the app moved outside the package also validated its signature and
passed the render-plan ABI check with its bundled engine. The audible
tone check is still pending.

## CoreAudio device check

The audio check accepts `FOAFNAUT_AUDIO_SINK=coreaudio` on macOS.
It checks that the engine selected CoreAudio, saw an output device,
consumed frames and closed the context. The null-sink check remains
available for CI. The [matching Apple Silicon engine](https://github.com/danbri/factoidal-builds/actions/runs/46253274178)
delivered 4,096 frames through CoreAudio on this Mac at 48 kHz with two
channels. The check needed access to the host audio device outside the
command sandbox. This measures the callback's frame consumption.
The audible result still needs a listening check.

## First presented frame on Apple Silicon

The AC-powered M1 Mac ran five measured launches per host, interleaved
under the shared timing lock after one warm-up per host. Both used the
same `click.html` file, the exact hosted engine at `5364aadfd4ef`
and a 480 × 240 point window (960 × 480 backing pixels). The Deno
host was the installed 0.38.1 executable from `92fc7ebec4e5`. Its
first-frame trace attested the same native engine SHA-256. Deno used its
normal layered window with the splash, saved state and spare worker off.
Rust used the fixture window. The hosts draw different browser chrome.
The 1-minute load average was 1.69 before the run and 3.22 after it.

| Measure | Deno p50 | Rust p50 | Deno p95 / max | Rust p95 / max | Deno CV | Rust CV |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Spawn to first present report, ms | 549.3 | 304.7 | 583.6 | 306.6 | 2.67% | 1.41% |
| Host frame start to first present report, ms | 110.1 | 10.4 | 112.7 | 10.4 | 1.72% | 1.37% |
| Process peak resident memory through reap, MiB | 380.1 | 166.3 | 380.2 | 166.6 | 0.014% | 0.123% |

The parent measures from before spawning the child to receiving its
first successful present trace. The host frame timers start inside
each host before scene work and end after the present call. No display
scan-out timestamp was measured. Five launches are too few for p99.
Sustained frame time, input latency under GPU load and the paired Linux
run remain in the [desktop milestone](https://github.com/danbri/factoidal-core/issues/1233).

Run the harness with the packaged Deno executable, Rust executable,
matching engine and native window bridge:

```sh
python3 labs/demos/foafnaut/native-desktop/bench-first-frame.py \
  --deno /path/to/native-webgpu-html-darwin-arm64 \
  --rust /path/to/foafnaut-native-desktop \
  --engine /path/to/libweb-render.dylib \
  --window-library /path/to/libnative-window.dylib \
  --fixture labs/demos/foafnaut/native-desktop/click.html
```

## First presented frame on Linux x86-64

The [Linux CI comparison](https://github.com/danbri/factoidal-builds/actions/runs/46259454647/artifacts/15309900272)
used five interleaved observations per host after warm-up, the same native
engine at `5364aadfd4ef` and the same click fixture at 480 × 240 backing
pixels. Xvfb and Mesa llvmpipe supplied the display and Vulkan driver.
The 1-minute load average was 2.93 before the run and 2.46 after it.

| Measure | Deno p50 | Rust p50 | Deno p95 / max | Rust p95 / max | Deno CV | Rust CV |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Spawn to first present report, ms | 1,571.8 | 1,156.6 | 1,598.7 | 1,160.4 | 0.81% | 0.56% |
| Host frame start to first present report, ms | 1,079.8 | 945.3 | 1,107.8 | 955.7 | 1.19% | 0.79% |
| Process peak resident memory through reap, MiB | 407.0 | 286.9 | 407.1 | 287.0 | 0.033% | 0.024% |

There are too few launches for p99. These are software-Vulkan results
from a GitHub runner. The Mac run uses Metal and has a different backing
size.

## Sustained Metal rendering on Apple Silicon

The same 108-tile animated HTML fixture ran at 960 × 480 backing pixels
on both hosts. Each set has five interleaved launches and 25 presented
frames per launch after first present. These are host frame durations
from the instrumentation in each implementation.

| Host and checkpoint | Samples | p50 | p95 | p99 | Maximum |
| --- | ---: | ---: | ---: | ---: | ---: |
| Deno before | 125 | 5.9 ms | 10.8 ms | 19.6 ms | 20.0 ms |
| Rust before | 125 | 10.2 ms | 14.0 ms | 15.2 ms | 16.1 ms |
| Deno alongside the second Rust build | 125 | 6.2 ms | 13.7 ms | 18.3 ms | 18.4 ms |
| Rust with pipeline reuse | 125 | 5.6 ms | 9.1 ms | 9.4 ms | 12.6 ms |

Rust reused the previous wgpu pipeline only when the complete WGSL and
pipeline descriptor matched. Each frame still uses the current engine
scene data and validates its plan. The 1-minute load average before and
after was 3.45 and 2.92 for the first set and 1.80 and 2.94 for the second.
Run the first-frame harness with the animated fixture and `--frames 25`
to reproduce this measurement.

## Visible input during continuous rendering

The harness opens the same 108-tile animated fixture in both hosts, waits
for three additional presented frames, then issues one native click at a
time. It observes the red-to-blue and blue-to-red swatch changes. This
elapsed time includes synthetic input delivery and compositor capture.
There are 20 clicks per launch and five interleaved measured launches per
host, plus a warm-up. Host queue-to-present traces remain diagnostic.

The [Linux startup data](https://github.com/danbri/factoidal-builds/actions/runs/46299513127/artifacts/15325701244)
and [Linux input and render data](https://github.com/danbri/factoidal-builds/actions/runs/46299513127/artifacts/15325476630)
use Xvfb, llvmpipe and 480 × 240 backing pixels. Both hosts used the
verified engine at `5364aadfd4ef` and Mesa immediate presentation, an
opt-in CI diagnostic after repeated stalls in the default mode.
In the separate startup run, medians were 1,243.4 ms and 865.0 ms to
first present report, and 406.6 MiB and 289.1 MiB peak RSS, for Deno
and Rust respectively. The Linux window smoke in the same CI run
used its normal presentation settings and passed.

| Host and measure | Samples | p50 | p95 | p99 | Maximum |
| --- | ---: | ---: | ---: | ---: | ---: |
| Linux Deno frame | 310 | 46.0 ms | 95.5 ms | 111.6 ms | 129.8 ms |
| Linux Rust frame | 214 | 34.4 ms | 38.1 ms | 38.9 ms | 39.2 ms |
| Linux Deno click to pixel | 100 | 169.8 ms | 210.9 ms | 221.8 ms | 293.7 ms |
| Linux Rust click to pixel | 100 | 266.3 ms | 346.6 ms | 433.4 ms | 449.1 ms |
| Mac Deno frame | 246 | 10.4 ms | 25.0 ms | 27.5 ms | 29.2 ms |
| Mac Rust frame | 329 | 8.6 ms | 9.4 ms | 11.5 ms | 15.7 ms |
| Mac Deno click to pixel | 100 | 99.6 ms | 139.8 ms | 145.9 ms | 155.8 ms |
| Mac Rust click to pixel | 100 | 79.9 ms | 143.0 ms | 150.2 ms | 150.6 ms |

The Mac used Metal with a 960 × 480 backing window and the same engine. The
Rust executable and its libraries came from the verified Finder package.
Median peak RSS during that run was 451.5 MiB for Deno and 235.9 MiB
for Rust.
Core Graphics delivered clicks and captured a single composited point.
The front window must belong to the benchmark process before every click.
Build the local probe and use the same harness arguments as for the first
present run, with the animated fixture, `--clicks 20` and `--mac-probe`:

```sh
clang -dynamiclib -framework CoreGraphics -framework CoreFoundation \
  labs/demos/foafnaut/native-desktop/bench-macos-probe.c -o /tmp/foafnaut-mac-probe.dylib
```

Use `--mac-probe /tmp/foafnaut-mac-probe.dylib` from a Retina desktop
session whose benchmark process has Screen Recording and input permissions.

## Updated Apple Silicon Finder package

CI published the app built at `159ba1fb7`, with the verified `5364aadfd4ef`
engine and pipeline reuse. The extracted package passed its SHA-256
manifest, strict app signature verification, render-plan ABI and scripted
click, timer and session-isolation checks on the shared Mac.
[Apple Silicon CI archive](https://github.com/danbri/factoidal-builds/actions/runs/46305973185/artifacts/15327887263)

## Linux window systems

The Linux bridge gets native handles through SDL. It supplies Xlib handles
on X11 and a Wayland display and surface on Wayland. Rust gives either
pair to the same wgpu renderer. The engine, event queue and script input
path are shared.

The Wayland check launches a private Weston compositor in Xvfb. Weston
uses its kiosk shell, so its output shows the fixture without a desktop
panel. The prebuilt Foafnaut client is forced to use SDL Wayland and gets
no X11 display variable. The harness samples the compositor's visible
output and sends it a pointer click through the enclosing test display.
Weston passes the input to the Wayland client.
[Weston options on Ubuntu 24.04](https://manpages.ubuntu.com/manpages/noble/man1/weston.1.html)

The [prior Linux benchmark run](https://github.com/danbri/factoidal-builds/actions/runs/46259932299)
archived the verified package but timed out inside the software Vulkan
present call during the X11 display check. The Wayland workflow takes
that prebuilt archive and performs its own display check independently.

On 2026-11-29 the [Wayland re-run](https://github.com/danbri/factoidal-builds/actions/runs/46262090467/job/141344296871)
passed with that archive. The sampled output changed from RGB
(176, 48, 48) to (32, 80, 160) after a pointer click. The unchanged
[first attempt](https://github.com/danbri/factoidal-builds/actions/runs/46262090467/job/141343840118)
stalled in the software Vulkan present call. Native Wayland presentation
and pointer delivery are verified in CI with nested Weston. The
intermittent software Vulkan stall is still open.
