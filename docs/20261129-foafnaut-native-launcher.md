# Select the native Foafnaut package

The npm Foafnaut entry point can launch an extracted native desktop package
on Apple silicon or Linux x86-64.

```sh
FOAFNAUT_NATIVE_PACKAGE=/path/to/extracted/package foafnaut --native https://www.iana.org/help/example-domains
```

Set `nativePackage` in `~/.foafnaut/config.json` to keep using that package,
or place it at `~/.foafnaut/native`. The launcher's `--native --which`
checks the selection without opening a window. The launcher verifies the
package's `SHA256SUMS` and the required host and libraries. Obtain the package
from the matching successful CI run. [Apple silicon example](https://github.com/danbri/factoidal-builds/actions/runs/46314677457/artifacts/15331557148)
[Linux x86-64 example](https://github.com/danbri/factoidal-builds/actions/runs/46314677649/artifacts/15332065160)

The installed macOS Deno release is still the default. Explicit `--deno`
uses that same path on macOS. On Linux it launches the extracted standard
Deno release from `FOAFNAUT_DENO_PACKAGE`, `denoPackage` in the config file or
`~/.foafnaut/deno`. Native selection requires a usable native package.
Native release discovery and changing the default are later work. The CI
artefacts and existing macOS Deno release stream have different formats.
[Desktop migration issue](https://github.com/danbri/factoidal-core/issues/1233)

## Checks

All 20 launcher tests passed on Apple silicon and in an x86-64 Linux
container. This covered the existing macOS updater, host selection through
the normal launcher, argument forwarding, exit status and refusal of missing,
incomplete, corrupt or escaping package paths. The Linux container also
verified the real native CI archive through `--native --which`. The actual
Apple silicon launcher started the verified native package and presented
IANA's HTTPS page at 960 × 480. The reported time inside the host's first
frame was 14.85 ms.

A/B timing used the current macOS launch path and a stub for `open`.
These are process start to exit times for the launcher, including Node
startup and the stub. There were 25 interleaved observations per version
under the timing lock. There are too few samples for p99.

| Launcher | p50 | p95 | Max | CV |
| --- | ---: | ---: | ---: | ---: |
| Before | 125.30 ms | 140.53 ms | 143.95 ms | 4.5% |
| After | 126.42 ms | 138.92 ms | 148.23 ms | 4.4% |
