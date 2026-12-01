# Packaged X11 click cancellation replay

The sealed HTTPS fixture has an opt-in replay for the primary pointer
activation path. Use the archive built with the click fix.

```sh
bash labs/demos/foafnaut/native-desktop/replay-linux-https-acceptance.sh \
  path/to/foafnaut-native-linux-x86_64.tar.gz --cancel-click
```

The isolated browser opens a fixture with two distinct link targets. Clicking
the first link calls `preventDefault()`, changes its colour and leaves the
document on screen. The normal link must load a second page, show its
stylesheet colour and return with the toolbar Back button. The server log
must contain the normal link request and no request for the cancelled target.
The replay uses the packaged executable and renderer without profile storage.
The disposable staging directory grants the guest read and traverse access so
Python can find the sibling replay helper.

The existing HTTPS fixture invocations exercise their original pages. This
replay covers the primary button. Modifier activation needs separate evidence
from the browser and script event paths.

Use `--wayland-cancel-click` to run the same assertions through the proven
Weston kiosk route. Foafnaut connects directly to the Wayland socket. The
test sends input to and captures Weston's Pixman output through the outer
X server. The Wayland result is recorded separately from direct X11.

## Results for the combined Linux preview

Both replays used package artefact 15441792506, SHA-256
`d803bbab0dacad74ba3bd67cfcacee58ca722e8964f6226896577fe78103bd6f`, from Core
`0eb20528f4f6e335718e950aa1e6c88a14ed09b5`. The renderer passed the unchanged
paint budget, and all 30 installed Rust probes passed using the packaged
library. [Package and installed probes](https://github.com/danbri/factoidal-builds/actions/runs/46548082664)

- Direct X11 fetched the controlled HTML, CSS and image and passed both TLS
  refusal checks. Vulkan stalled at first presentation and the replay
  timed out before the first click. [Direct X11 log](https://github.com/danbri/factoidal-builds/actions/runs/46553313316/artifacts/15442900505)
- Native Wayland presented two 480 × 240 frames on Weston. Capture showed the
  expected red link, blue image and distinct ordinary link colours. The
  initial exact pixel locator timed out before the first click.
  [Wayland log](https://github.com/danbri/factoidal-builds/actions/runs/46553926877/artifacts/15443225099)

The visible cancellation and Back assertions remain unverified on Linux.

The cancellation page locates its visible origin along the unobstructed side
of the first red link, then checks samples inside all three colour bands. The
regular HTTPS replay keeps its original locator. The hosted cancellation
replay retains the full 480 × 240 compositor capture as a PNG file when the
capture is available. The capture is also kept if the later server-log
assertions fail.

The replay with the revised locator used the same archive on Weston. The
server returned the cancellation page, CSS and image, and both TLS refusal
checks passed. Vulkan stalled at first presentation before the locator ran.
The retained 480 × 240 capture contains 115,200 black pixels. This run gives
no visible cancellation result.
[Wayland log and capture](https://github.com/danbri/factoidal-builds/actions/runs/46554961870/artifacts/15442687377)
