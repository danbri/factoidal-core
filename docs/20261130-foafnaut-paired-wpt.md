# Foafnaut 0.38.1 and BubbleWrap 0.39.0 comparison

## Published WPT baseline

Use shipped Foafnaut 0.38.1 at core
`bd0d78dd12ff727140262b5f88934c69d1f2d005` for the 0.39.0 release
comparison. Both published runs used BubblePopJS and covered all
95,210 planned names and the same 2,275,702-subtest denominator.
The result records mark both runs complete and valid with zero server
failures. Re-scoring all 16 raw shards with the 0.38.1 scorer
reproduced both published totals and all directory results.

| Platform | Passed | Score | Excluding encoding | Excluding WebDriver | Crashes / stalls |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Linux x86-64](https://github.com/danbri/factoidal-builds/actions/runs/46164843294) | 2,112,286 | 92.8191% | 85.4885% | 93.2131% | 30 / 26 |
| [Apple Silicon](https://github.com/danbri/factoidal-builds/actions/runs/46142310707) | 2,112,303 | 92.8198% | 85.4900% | 93.2139% | 30 / 25 |

The downloaded `plan`, `wpt-result` and `wpt-inputs` artefacts
confirm the exact core and WPT revisions. Both `wpt-inputs` copies
are byte-identical. They pin WPT
`67903cd58bad06f6eb145dd58c5ff2822b5204b8` and Chrome run
`6294115172745216` (158.0.8127.88 on Linux 22.04).

| Input | SHA-256 |
| --- | --- |
| `full.list` | `f9191290dcfd560b6e8e9a6e5379ab47c4efc77faa846ade5d4c974990c51a06` |
| `chrome.json` | `de760cf668380f21f31071dad25803218069bacff55e53c5ebb1722c31dead42` |
| `inputs.json` | `3727ebd0a2f9a8ba91ac869952f51baf603ca37c3066bc3d8f38f06130a96f02` |

The plan and all shard records agree on the baseline core checkout.
The shard tool `tests/browser-wpt/wpt-score.py` has SHA-256
`f20fca2bb07647e2141ce278db9165bc261ac213f953a081ccdfcf7f79271d32`
on both platforms. The Builds workflow revisions and recorded native
engine files differ by platform.

| Platform | Builds workflow revision | Native release set | Native library SHA-256 |
| --- | --- | --- | --- |
| Linux x86-64 | `992d2b789f1ea101706c8382e1ce0571ca29fdcf` | [build-bd0d78dd12ff-foafnaut-linux-x86_64](https://github.com/danbri/factoidal-builds/releases/tag/build-bd0d78dd12ff-foafnaut-linux-x86_64) | `0c81ae4ae4292b70fd970e5b8d7d5f245e9209dd6d880dfb42e7609a228b716a` |
| Apple Silicon | `f95abb2bce8dcf0b5074c79e2c8fabdc704fb4be` | [build-bd0d78dd12ff-foafnaut-darwin-arm64](https://github.com/danbri/factoidal-builds/releases/tag/build-bd0d78dd12ff-foafnaut-darwin-arm64) | `39799efb861a6131499acc2a4329c6ff8bce64c7be6b7c820c61008644898c58` |

The shared [web support release](https://github.com/danbri/factoidal-builds/releases/tag/build-bd0d78dd12ff-foafnaut-web)
has archive SHA-256
`f2b121436df58c06fa35e753d16e42e41607257ec95d02d079e696f86037f8e6`.
The Linux library is self-contained and was built with Lean 4.33.1.

## Run the candidate on the same harness

For each platform, start with the published baseline and its raw
`wpt-shard-*` artefacts. Pin a manual comparison lane to that platform's
Builds revision and the whole 0.38.1 harness checkout. This includes
`tests/browser-wpt`, `labs/demos/foafnaut` and the imported
`docs/web/hub/foafnaut` modules. Match the baseline runner class
(`ubuntu-latest` reported Ubuntu 26.04 image `20261122.9.1`;
`macos-15` reported image `20261123.0558.1`), Deno 2.9.4, Python
3.13 (3.13.18 on Linux and 3.13.17 on macOS) and PyYAML 6.0.3.
Use twelve Linux or four macOS shards, three
test processes each, the 170-minute budget, classic WebDriver, and
the standard start checks and retry passes. On Linux use the same
systemd limits of 12 GiB memory and zero swap. Reserve a clean runner
for each shard and record any runner image drift.

Use a native library from a trusted Builds run for the candidate's
full core commit. Verify the producer workflow and run, source marker,
archive manifest and library SHA-256 before staging the file. Check
that the binary reports that commit. Record its Lean toolchain and
library linkage. Prefer the same build mode as the corresponding
baseline library, and report any difference. Use the 0.38.1 web support
release in both arms so the staged support files are identical.

The Builds shard driver accepts an explicit native library and skips its
usual engine/source equality check in this mode. The receipts above
establish the candidate source independently. Use the values recorded
above for each clean runner.

```sh
python3 builds/release-tests/release-tests.py wpt-shard \
  --inputs "$WPT_INPUTS" --core "$HARNESS" \
  --engine-dir "$STAGED_SUPPORT" --work "$SHARD_WORK" --out "$SHARD_OUT" \
  --engine-lib "$VERIFIED_LIBRARY" --web-tag build-bd0d78dd12ff-foafnaut-web \
  --index "$SHARD_INDEX" --shards "$SHARD_COUNT" --platform "$PLATFORM" \
  --script-engine bubblepop --jobs 3 --max-minutes 170 --pydeps "$PYDEPS" --webdriver
```

Attach the harness and engine receipts to each shard artefact. Use one
`wpt-full.py` checkout for both raw result sets with the pinned Chrome
data. The historical merge step checked out moving core `main`. To
remove scorer drift, score both sets with `tests/browser-wpt/wpt-full.py`
from the pinned 0.38.1 core commit. Apply the ordinary completeness,
server health and failure thresholds to both sets. Report passes and
denominator, both exclusion shares, crashes and stalls. The Deno
harness exercises the native engine; desktop rendering, the Rust host
and TLS require their own checks. Keep comparison results in workflow
artefacts and leave the scheduled release results on their usual path.

As of 30 November 2026 both input bundles and all 16 raw shard
artefacts are available. If the input bundles expire, use the
`chrome_run.results_url` in the [Linux result metadata](https://raw.githubusercontent.com/danbri/factoidal-builds/wpt-scores/runs/20261128T1622Z-wpt-linux-x86_64-gh46164843294a1/meta.json)
or [Apple Silicon result metadata](https://raw.githubusercontent.com/danbri/factoidal-builds/wpt-scores/runs/20261128T1157Z-wpt-macos-arm64-gh46142310707a1/meta.json) and the pinned
Builds driver's normal Chrome summary conversion and name selection.
Check the two scoring input files against the recorded hashes before
running. The published gzip results and metadata remain the release
baseline if the raw shards expire. Rerun 0.38.1 only if a comparable
score cannot be recovered from those records, or if candidate preflight
requires changing the common harness. In the latter case run both engines
with the revised harness and record the reason.

## Existing desktop timing comparison

The historical first-present benchmark used the installed 0.38.1 Deno
executable on Apple Silicon and loaded the same exact
`5364aadfd4ef` engine in both Deno and Rust. That shared engine differs
from the 0.38.1 WPT release engine. On an M1 Mac, five interleaved warm
launches of the click fixture at 480 × 240 points (960 × 480 backing
pixels) measured a spawn-to-first-present-report median of 549.3 ms
for Deno and 304.7 ms for Rust, with 380.1 and 166.3 MiB median peak
RSS. Deno ran its layered window with the splash, saved state and spare
worker disabled. Rust ran the fixture window with different chrome.
The timer ends on the present report and excludes scan-out. The
corresponding Linux run used 480 × 240 backing pixels, Xvfb and Mesa
llvmpipe. Its medians were 1,571.8 and 1,156.6 ms and 407.0 and
286.9 MiB. Five launches per host give a startup fixture comparison.
The worknote also records the separate sustained rendering and
click-to-pixel measurements.
[Desktop timing method and results](20261128-foafnaut-native-desktop.md#first-presented-frame-on-apple-silicon)
[Linux timing artefact](https://github.com/danbri/factoidal-builds/actions/runs/46259454647/artifacts/15309900272)

## Typography diagnostic against 0.38.0

The reported font change has its own 0.38.0 baseline at core
`023a9ce1211bef36b85b6fe97bc3244c1e12f67c`. It also needs a paired
CPU reftest comparison. The existing
`tools_ref` input to `reftests.yml` pins two test files. Both arms need
the same host modules, fonts, Deno pin, WPT manifest and support files.
Use a common 0.38.0 harness to compare the engine's
`css/css-fonts/`, `css/css-text/` and `svg/text/` populations.
Use the candidate driver with the exact candidate engine to check its
bundled-font plan. The candidate driver now uses that existing plan for
fallback faces and retains Noto Sans, Liberation Serif and Liberation
Mono in the existing reftest render path. Keep those CPU results beside
the first-frame desktop comparison covered by the
[typography fixture](https://github.com/danbri/factoidal-core/blob/a319ccabc2858b2b015632f301529fd1e88878ae/docs/20261130-bubblewrap-typography-parity.md).

Deno 2.9.4 type-checked the updated driver. A diagnostic local page
rendered a PNG with the earlier Apple Silicon engine in bitmap mode.
The exact candidate font-path render awaits the candidate engine build.

[Native desktop host](https://github.com/danbri/factoidal-core/issues/1233)
