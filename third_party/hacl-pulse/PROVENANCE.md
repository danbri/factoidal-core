# HACL-Pulse source snapshot

This directory stores the unmodified C distribution of HACL-Pulse and its
companion C sources and headers. It is a separate upstream project from the
HACL* snapshot in [`third_party/hacl`](../hacl/PROVENANCE.md). The snapshot
has no build or runtime references.

| Field | Value |
| --- | --- |
| Upstream | [FStarLang/hacl-pulse](https://github.com/FStarLang/hacl-pulse) |
| Source commit | [`e6c2aaf90a6bbe0171b02be2b1b3ed6810af8421`](https://github.com/FStarLang/hacl-pulse/commit/e6c2aaf90a6bbe0171b02be2b1b3ed6810af8421) |
| Source archive | [Pinned GitHub source tarball](https://codeload.github.com/FStarLang/hacl-pulse/tar.gz/e6c2aaf90a6bbe0171b02be2b1b3ed6810af8421), SHA-256 `3b036802242d63db19ab33df7b2d1014e8cad49a0c337862a36fe08d422f9f4e` as downloaded on 2026-11-30 |
| Extraction toolchain | F* `nightly-2026-11-29` with Custard, on Ubuntu 24.04 x86-64 |
| Extraction run | [GitHub Actions run 46313427218](https://github.com/FStarLang/hacl-pulse/actions/runs/46313427218), Verify, extract, test (gcc, x86-64) |
| Extraction artefact | [`dist`, ID 15334941561](https://github.com/FStarLang/hacl-pulse/actions/runs/46313427218/artifacts/15334941561), 524,775-byte ZIP, SHA-256 `d0f7b2bb003fc150fe9c31625c2d04166bd06544525156ae186df5b1e1affe3f` |
| Licence | Apache-2.0. `LICENSE` is the source commit's original licence. The source tarball has no separate `NOTICE` file. |
| File mapping | The ZIP's `Hacl.c` and `Hacl.h` are in `dist/`. The tarball's `LICENSE` and all eight files under `c/` retain their paths. |

## Verify or regenerate

From this directory, run `shasum -a 256 -c SHA256SUMS` to check all
11 upstream files. To compare with the upstream downloads, run these commands
from this directory while the artefact is available. `gh` requires a GitHub
login and may stop serving the artefact after its retention period.

```sh
scratch=$(mktemp -d)
manifest="$PWD/SHA256SUMS"
pin=e6c2aaf90a6bbe0171b02be2b1b3ed6810af8421
curl -fsSL "https://codeload.github.com/FStarLang/hacl-pulse/tar.gz/$pin" \
  -o "$scratch/source.tar.gz"
gh api repos/FStarLang/hacl-pulse/actions/artifacts/15334941561/zip > "$scratch/dist.zip"
printf '%s  %s\n' \
  3b036802242d63db19ab33df7b2d1014e8cad49a0c337862a36fe08d422f9f4e "$scratch/source.tar.gz" \
  d0f7b2bb003fc150fe9c31625c2d04166bd06544525156ae186df5b1e1affe3f "$scratch/dist.zip" \
  | shasum -a 256 -c
tar -xzf "$scratch/source.tar.gz" -C "$scratch"
unzip -q "$scratch/dist.zip" -d "$scratch/hacl-pulse-$pin/dist"
(cd "$scratch/hacl-pulse-$pin" && shasum -a 256 -c "$manifest")
```

For regeneration, follow the
[pinned upstream workflow](https://github.com/FStarLang/hacl-pulse/blob/e6c2aaf90a6bbe0171b02be2b1b3ed6810af8421/.github/workflows/ci.yml).
Use that commit on Ubuntu 24.04 x86-64 with the
[pinned F* nightly](https://github.com/FStarLang/FStar-nightly/releases/tag/nightly-2026-11-29).
Set `FSTAR_ROOT` to the extracted F* directory, then run `make lint`,
`make -j"$(nproc)" verify` and `make -j"$(nproc)" extract` in the upstream
checkout. Compare the two resulting C distribution files with this manifest.
The snapshot was checked against the downloads. Local regeneration and
compilation did not run.
