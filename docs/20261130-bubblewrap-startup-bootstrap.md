# Probe the first X11 presentation before loading a launch URL

The exact 9254 Linux package stalled at the first Vulkan present when
launched on the long-link HTTPS fixture. The same package fetched that
page in a headless check and passed the full link replay when the URL was
typed into an already presented browser window. The blank-start replay
also passed. These results identify a startup dependency without locating
its cause in Mesa, wgpu or the window bridge.

Set `FOAFNAUT_NATIVE_BOOTSTRAP_URL=1` to enable this experiment for a Linux
`--browser URL` launch. The normal frame loop presents a provisional
Lean-rendered blank tab, pumps the window, then replaces the tab and
session using the original blocking launcher load. The window and GPU
surface remain in place. The provisional tab has no saved visit and
does not carry its history into the loaded tab. The original loader
still processes the explicit URL, redirects and downloads. A successful
launch still seeds session history and Home from the final URL. Startup
errors are returned by the same load path. The experiment does not
change the URL-less browser, file, headless or ordinary unflagged modes.

With `FOAFNAUT_NATIVE_PERF=1`, the bootstrap reports
`foafnaut-native-bootstrap-frame`. The requested page still owns the
first ordinary frame receipt and frame number. Wall-clock startup
measurements should include both frames.

## Hosted host-only trial

Use the existing `foafnaut-host-tests.yml` native-window lane. Set
`core_ref` to this host commit, `native_worker_sha` to
`9254b5ea96e2747cbbc89abf10cec24220667cce`, and `engines_run_id` to
`46508270425`. The worker artefact is `15425145848`. The workflow
can package a host descendant with that exact worker and records the
two source markers independently. This only compiles the new Rust host
and its existing window bridge. Keep the same-source candidate gate
separate from this mixed-source diagnostic.

Use the sealed X11 long-links fixture at
`66fff2ced6037e02d3b8576c9bdca08c49bbc5bd`. For this trial, check the
package manifest and compare the host and engine source markers
individually. The current fixture runner's single-source assertion
needs an explicit mixed-source diagnostic option. Forward the bootstrap
variable to the disposable Docker container and run the same host
binary twice on fresh Xvfb displays, with the flag off and on. Keep
Mesa, viewport, fixture, time budget and trust setup the same. Record the
package hash, both source commits, GPU traces, bootstrap and URL frame
receipts. Keep the normal 30-second failure budget.

The enabled arm needs the first URL frame, visible asset pixels, whitespace
click, Next and Back. Also verify a direct redirect starts with just its
final URL in history and uses it as Home. Exercise a refused TLS startup
and a download with an isolated profile. The flag remains an experiment
until these checks pass and the normal startup path is assessed.
