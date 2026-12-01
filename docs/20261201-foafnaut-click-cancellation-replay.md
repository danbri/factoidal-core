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
