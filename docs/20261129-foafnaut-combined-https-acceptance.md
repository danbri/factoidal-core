# Combined native HTTPS navigation acceptance

The fixture uses one HTTPS origin. An external stylesheet paints a red link on
the first page and a green block on the second. A separate PNG paints a blue
swatch on the first page. The X11 harness reads the displayed pixels, clicks a
blank part of the red link and uses the window's Back button or Alt–Left. The
click falls within Lean's link region regardless of the glyph metrics. The
harness requires a new successful presentation for each URL transition and
checks both first-page pixels again after Back.

Use the unmodified Linux x86-64 archive from the native package workflow. One
verified starting archive is available in the [Linux package run](https://github.com/danbri/factoidal-builds/actions/runs/46314677649/artifacts/15332065160).
The harness does no Lean, Rust or browser builds. The test image installs the
display and fixture tools only.

On a Linux x86-64 Docker runner, run the combined check with address chrome.
Omit `--browser` for an older content-only build.

```sh
bash labs/demos/foafnaut/native-desktop/replay-linux-https-acceptance.sh \
  /path/to/foafnaut-native-linux-x86_64.tar.gz --browser
```

From the repository root:

```sh
desktop=labs/demos/foafnaut/native-desktop
archive_dir=/path/to/ci/download
podman build --platform linux/amd64 \
  -t localhost/foafnaut-https-acceptance:ubuntu24 \
  "$desktop/fixtures/https-acceptance"
tar --format=ustar -cf - \
  -C "$archive_dir" foafnaut-native-linux-x86_64.tar.gz \
  -C "$PWD/$desktop" run-https-acceptance-isolated.sh \
  smoke-linux-https-acceptance.py serve-https-acceptance.py fixtures/https-acceptance |
podman run --rm -i --platform linux/amd64 --network none --cap-add NET_ADMIN \
  localhost/foafnaut-https-acceptance:ubuntu24 bash -ec '
    mkdir -p /tmp/foafnaut-acceptance
    cd /tmp/foafnaut-acceptance
    tar -xf -
    tar -xzf foafnaut-native-linux-x86_64.tar.gz
    bash ./run-https-acceptance-isolated.sh ./foafnaut-native-linux-x86_64
  '
```

On the Mac, add `--connection foafnaut-linux-fresh` after `podman` if that is
the selected runner. The fixture bootstrap requires a disposable container
with only loopback. It binds a fixture-only address in that namespace and
adds its DNS name and fresh test CA inside the container. The HTTPS server and
browser run as an unprivileged user with their capability sets dropped. The
native host first refuses the untrusted issuer and then refuses the wrong
hostname, with normal verification enabled for the successful navigation.

## Run record

On Apple Silicon, the sealed x86-64 Podman run verified every archive checksum.
The packaged host refused the untrusted issuer and wrong hostname. With the
fixture root trusted inside the container, the headless host assembled one
stylesheet and one image. The emulated Vulkan window fetched
all three resources and timed out before its first presented frame.

On native Linux x86-64, the fixture verified the archive checksums, rejected
both certificate errors and observed one stylesheet and one image in the
headless render. Both the content-only package and the integrated package with
native chrome passed the pixel and input checks at frames 2, 3 and 4. The
combined macOS pixel run is pending. [Content-only replay](https://github.com/danbri/factoidal-builds/actions/runs/46375404991),
[chrome replay](https://github.com/danbri/factoidal-builds/actions/runs/46378887780).

The reusable Docker replay of the integrated package used the font-independent
click and the toolbar Back button. It passed at frames 1, 3 and 4, with the same
archive SHA-256 before and after the run
(`1dc06c5c588b9eabf45eda476228aa2b0f61089b7e318839084be98d8e4519a0`).
[Verified archive replay](https://github.com/danbri/factoidal-builds/actions/runs/46381900670/attempts/3).
