# Foafnaut 0.38.0 and BubbleWrap WPT comparison

The historical run uses exact engine and harness source
`023a9ce1211bef36b85b6fe97bc3244c1e12f67c`. Its Builds workflow
source is `3dd8dfbf54adae870c43dc74974fd8e2d2b855a4`. The copied
`wpt-inputs` artefact pins WPT
`67903cd58bad06f6eb145dd58c5ff2822b5204b8`, Chrome run
`6294115172745216` and the 95,210 test names covering 2,275,702
subtests. Its SHA-256 values are:

| File | SHA-256 |
| --- | --- |
| `full.list` | `f9191290dcfd560b6e8e9a6e5379ab47c4efc77faa846ade5d4c974990c51a06` |
| `chrome.json` | `de760cf668380f21f31071dad25803218069bacff55e53c5ebb1722c31dead42` |

[Historical run and input artefacts](https://github.com/danbri/factoidal-builds/actions/runs/46420998817)

Use a manual comparison lane with the historical run's pinned Builds
checkout, plus the whole historical core harness checkout. This includes
`tests/browser-wpt`, `labs/demos/foafnaut` and the imported
`docs/web/hub/foafnaut` modules. Use the same `wpt-full.py` from that
checkout for both result sets. Both historical and candidate source hold
Deno 2.9.4. Match Ubuntu x86-64 runner class, Deno 2.9.4, Python 3.13
and PyYAML 6.0.3. Run twelve shards with three test processes each,
BubblePopJS, the classic WebDriver flag, the standard start checks
and retry budgets, and the same 12 GiB process scope as the release jobs.
Reserve a clean runner for each shard.

Each arm needs a verified native library. Use the published
`build-023a9ce1211b-foafnaut-linux-x86_64` archive for the historical arm.
Its recorded native library is self-contained with Lean 4.33.1 and has
SHA-256 `1dbb0d62bb147cabe685d818179873a61991778351714b78beb7dd57e9bea8f3`.
For a branch candidate use the trusted Builds run for its full commit.
Verify the producer workflow and run, source marker, manifest and library
SHA-256 before copying. Record the library linkage and Lean toolchain
and verify that the binary reports the candidate core commit. Prefer
the same build mode as the historical library. A difference in build
mode belongs in the report. Keep one verified web support release for both
native arms, `build-023a9ce1211b-foafnaut-web`, and preserve the pinned
artefact hashes. A failing harness preflight requires a different
common harness and a repeat of both arms.

The existing Builds shard driver accepts an explicit checked library
path. Run a command like this on each clean runner, using a checkout
of the pinned Builds workflow source and the values recorded above.

```sh
python3 builds/release-tests/release-tests.py wpt-shard \
  --inputs "$WPT_INPUTS" --core "$HARNESS" \
  --engine-dir "$STAGED_SUPPORT" --work "$SHARD_WORK" --out "$SHARD_OUT" \
  --engine-lib "$VERIFIED_LIBRARY" --web-tag build-023a9ce1211b-foafnaut-web \
  --index "$SHARD_INDEX" --shards 12 --platform linux-x86_64 \
  --script-engine bubblepop --jobs 3 --max-minutes 170 --pydeps "$PYDEPS" --webdriver
```

Attach the harness and engine receipts to each shard artefact along
with the existing per-shard metadata. Join the twelve shards with the
pinned scorer and the pinned Chrome data. The release workflow presently
checks out `main` for its merge step. Score both sets of raw shard results
again with the common scorer if that moving checkout differs. Apply the same completeness,
server health and failure thresholds as the ordinary release runs.
Report passes with the denominator, the share without encoding,
the share without WebDriver, and the crash and stall changes. Keep
comparison results in workflow artefacts and leave the scheduled release
job and results branch on their ordinary paths.

Typography also needs a paired CPU reftest comparison. The existing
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
