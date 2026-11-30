# BubbleWrap controls in a visible Linux window

Run the existing sealed HTTPS acceptance wrapper with a Linux x86-64 archive
and its full core source commit.

```sh
labs/demos/foafnaut/native-desktop/replay-linux-https-acceptance.sh \
  /path/to/foafnaut-native-linux-x86_64.tar.gz --controls SOURCE_SHA
```

The wrapper verifies the archive's file checksums and exact host and engine
source markers. The existing TLS trust and hostname probes run before the
desktop replay. The browser runs as the unprivileged fixture user with
software Vulkan on a private Xvfb display. The temporary profile and
download folders are separate from any installed browser. Deno is absent.
All URLs are served inside the disposable network namespace.

The replay checks:

- Ctrl+F paints the current Find match. Return scrolls the lower match and
  its green landmark into view. Escape removes the highlight.
- Clicking the gear opens a presented Settings frame with its fieldset
  border. Clicking Home restores the starting URL and its blue landmark.
- A deliberate fixture exception appears in the structured page diagnostics.
  Ctrl+Alt+J draws the Console header, warning and error tags. The next
  toggle restores the original page pixels.
- A typed bookmark command opens Bookmarks and writes the fixture title and
  URL alongside the earlier history visit. History opens inside the browser.
  Bookmarks opens again after a new browser process uses the same profile.
- A real HTTPS attachment saves a private file with exact bytes and leaves
  navigation on the initiating page. The Console shows the saved-download
  information tag. A second write into an unwritable download directory
  leaves the initiating page and existing attachment intact.

The measurements cover visible X11 pixels and structured host events on
software Vulkan. The bundled pixel and typography unit suites, shell
argument and syntax checks, synthetic pixel and profile predicates, and a
local server probe of the fixture HTML and attachment bytes pass. The
visible replay requires the matching Linux package.

The `--tabs SOURCE_SHA` mode runs independently on a package with tab
support. It opens a blank tab with Control-T and loads a second fixture
through the address bar. It compares the rendered tab label before and
after navigation and verifies the content pixels after a Control-Tab
switch, a tab-strip click and closing the active tab. The existing
archive checksum, commit markers and isolated HTTPS trust checks also
apply to this replay.
