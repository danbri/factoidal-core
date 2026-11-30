# BubbleWrap first-frame typography comparison

Use the exact
[Foafnaut 0.38.0 Linux x86-64 desktop release](https://github.com/danbri/factoidal-builds/releases/tag/build-023a9ce1211b-foafnaut-browser-linux-x86_64)
and a Linux x86-64 BubbleWrap package whose host and engine markers agree.
Verify each archive against its build record or Actions artefact before
extracting it. The comparison checks the extracted file checksums and
source identities again. The Foafnaut 0.38.0 archive SHA-256 is
`9fe644620fc62e206eec827c9b79edba34e80a630b79541128ef529c90c3e483`.

Run in an isolated X11 display on Linux with Python 3, Xvfb, xdotool,
ImageMagick and the native SDL/Vulkan dependencies from the
[HTTPS fixture image](../labs/demos/foafnaut/native-desktop/fixtures/https-acceptance/Containerfile).

```sh
xvfb-run -a -s '-screen 0 800x600x24' \
  python3 labs/demos/foafnaut/native-desktop/typography-parity-linux.py \
  /path/to/foafnaut-linux-x86_64 \
  --candidate /path/to/foafnaut-native-linux-x86_64 \
  --candidate-sha FULL_CORE_COMMIT --evidence /path/to/evidence
```

Omit both candidate arguments to capture only the historical release.
When starting Xvfb in a disposable container, use the runtime's
`--init` option so that the X server can signal readiness to its parent.

The local fixture has no script, image or animation. The check records
the first reported presentation and finds the static page's blue marker
in the actual window pixels. The marker locates the page below any
chrome. The report records the marker position, per-row text advance and
changes in the origin and shape of the ink. Each row's coloured inline
background measures text advance. It covers explicit sans-serif,
generic serif, two Liberation Mono width controls and Armenian text that
needs the bundled fallback. Each mono control measures 120 px at 20 px,
with 1 px tolerance. Page comparison allows 1 px in the sample origin
and advance, and 2% difference in the union of the dark-pixel masks.
Whole-window and separate chrome images are kept for inspection.

Pass `--url https://fixture.example:8443/typography.html` to load the
same fixture with address chrome in both hosts. Use the existing
[controlled HTTPS fixture server](../labs/demos/foafnaut/native-desktop/serve-https-acceptance.py)
with a certificate trusted by the test environment. The runner verifies
that the endpoint serves the same fixture bytes. The chrome images
contain the address and are separate from the automated page score
because the two hosts draw different surrounding controls. Compare the
same address text in the two chrome images. Live macOS windows need an
exact package and a desktop lease. The scaled
[Apple Silicon replay](20261130-foafnaut-macos-https-acceptance.md)
already captures real window pixels at the measured backing scale.

The exact Linux 0.38.0 native engine's CPU render drew advances of
225 px for sans, 209 px for serif, 120 px for both mono controls and
117 px for Armenian. All five samples contained glyph ink. The direct
engine check supplied the same bundled faces as the historical host.
The archived Deno window reached the fixture but timed out before a
reported present under amd64 emulation with llvmpipe. The paired window
and address captures still need a native Linux runner and the matching
BubbleWrap archive.
