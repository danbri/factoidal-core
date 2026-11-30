# Apple Silicon native HTTPS acceptance

Replay a packaged Apple Silicon candidate in an Apple Silicon desktop
session. Use the exact archive digest from its verified build record and
the full source SHA. The replay checks the archive and its file manifest,
both source markers and the Finder app signature. It runs the archived
launcher with a fresh home and a system path free of Deno.

The test uses the same HTTPS scene as the isolated Linux replay. Supply
an HTTPS endpoint that serves the four files from
`labs/demos/foafnaut/native-desktop/fixtures/https-acceptance`, with a
certificate trusted by the test machine and a destination admitted by the
browser. The existing `serve-https-acceptance.py` can serve the files in a
disposable test environment once its address, DNS and certificate are
provisioned. The Linux namespace bootstrap applies only to an isolated
Linux container. The Mac replay leaves system networking and trust stores
alone.

Use Python 3.12 or later, a terminal with Screen Recording and
Accessibility access, and the shared desktop lease. Keep the test window
in front. The replay compiles only the Quartz test probe.

```sh
python3 labs/demos/foafnaut/native-desktop/replay-macos-https-acceptance.py \
  /path/to/foafnaut-native-darwin-arm64.tar.gz \
  https://fixture.example/index.html \
  --archive-sha256 FULL_ARCHIVE_DIGEST --core-sha FULL_CORE_COMMIT
```

The test checks red linked CSS and blue image pixels, sends a native click
to the red link, checks the new frame and green CSS pixel, then clicks
toolbar Back and checks the restored red and blue pixels. It reports the
three presented frame numbers and the unchanged archive digest. It scales
the fixture samples and clicks from CSS pixels using the presented window's
measured backing scale. The Linux replay keeps its original 1× coordinates.

The Quartz probe compiled and the frame and pixel helpers passed synthetic
checks at 1× and 2× backing scales. The interactive replay awaits an exact
Apple Silicon package and a reachable controlled HTTPS endpoint.

[Native desktop host](https://github.com/danbri/factoidal-core/issues/1233) ·
[Isolated Linux replay and HTTPS scene](20261129-foafnaut-combined-https-acceptance.md)
