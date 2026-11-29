# Combined native HTTPS navigation acceptance

The fixture uses one HTTPS origin. An external stylesheet paints a red link on
the first page and a green block on the second. A separate SVG paints a blue
swatch on the first page. The X11 harness reads the displayed pixels, clicks the
link and sends Alt–Left. It requires a new successful presentation for each URL
transition and checks both first-page pixels again after Back.

Use the unmodified Linux x86-64 archive from the native package workflow. One
verified starting archive is available in the [Linux package run](https://github.com/danbri/factoidal-builds/actions/runs/46314677649/artifacts/15332065160).
The harness does no Lean, Rust or browser builds. The test image installs the
display and fixture tools only.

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
stylesheet, one image and 2,668 scene floats. The emulated Vulkan window fetched
all three resources and timed out before its first presented frame. The native
Linux replay and a combined macOS pixel run are pending. These are acceptance
checks of an existing build, with no new engine theorem or performance result.
