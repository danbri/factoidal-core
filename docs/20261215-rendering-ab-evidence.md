# Require complete evidence in rendering A/B gates

The rendering gate could accept invalid WPT results or incomplete frame
measurements. This matters to the shared browser repairs in
[PR 1694](https://github.com/danbri/factoidal-core/pull/1694): a successful
comparison must mean that both sides ran the required workload.

## WPT result and cache checks

`tools/foafnaut-ab.py` now checks each suite's format, validity, prefix, full
shard, native library hash, manifest hash, unique test names, recognised
statuses and internally consistent totals. The test population must exactly
match the manifest for that prefix. Harness-error coverage and an all-CRASH
non-excluded population remain failures. Explicit acceptance of a lost test
does not make invalid evidence acceptable.

Each suite also has an atomic `run.json` receipt. It starts as `running`,
becomes `failed` on a nonzero runner exit or invalid output, and becomes
`completed` only after exit zero and output validation. A completed receipt
binds the result bytes, library, manifest, commit, prefix and the three runner
files. This closes a producer-specific gap: the WPT runner can write
`results.json` before returning nonzero for a stale exclusion.

Failed or interrupted results stay available for inspection and cannot be
reused as a passing cache entry. Existing results without a successful
completion receipt are refused. Use a fresh cache for a new run; preserve the
failed directory as evidence. These receipts supplement the external source,
build and input provenance: a library filename alone does not attest its
source commit, WPT checkout, fonts or host inputs.

## Frame coverage

The A/B caller supplies the required page definitions to `frame-budget.py
compare`. Comparison rejects missing or unexpected pages, changed page-input
hashes, explicit page-level failures to run, and absent or non-finite required
metrics. It checks the base scene measures plus the quiet-period, named
layout-window, retained-scroll and in-window input counters requested by each
page definition. `reportOnly` counters must be present in their reported
location, but their values remain outside the numeric gate.

The existing 5% comparison threshold, 3% instruction threshold, zero-baseline
behaviour and report-only hot shares remain. Optional Callgrind, sample-frame,
IR and older audio-ABI measurements retain their existing NOT RUN behaviour.
Frame cache reuse checks the native library, page definitions and instruction
mode. It does not attest newly supplied optional IR content.

## Validation and remaining gates

The standard-library-only `tools/test_foafnaut_ab.py` contains 30 regression
cases. It uses tiny manifest/result fixtures and inert library bytes, with
subprocesses and engine loading blocked or explicitly simulated. The cases
include successful completion, failed and interrupted producers, immediate
reuse attempts, changed hashes, omitted conditional metrics, `reportOnly`
relocation and the existing numeric boundaries. All 30 pass; the unchanged
39 frame-budget tests also pass. Running the same new suite against the
previous proposal exposes 13 failures. Both test commands are included in
the existing tool-test CI step and the native/premerge test entry points.

Independent review checked the actual WPT and frame producers and all 20
default frame definitions. The review identified and the revision covers
26 definition-specific page/metric pairs and all four in-window input
workloads. This is validation of the gate itself, not a completed browser
A/B measurement.

Bounded local premerge ran both test files successfully again. Four of its
six groups passed; the native-network and Deno-check groups failed at Deno
startup with `Oilpan: CagedHeap reservation` under the retained 4 GiB
address-space cap. The pinned `wat2wasm` check was also NOT RUN because its
tool was unavailable. Logs and the real failure exit code were retained;
this is not a full premerge pass. The hosted gates remain required.

The full browser-size
[diagnostic run](https://github.com/danbri/factoidal-core/actions/runs/49426693270)
uses source `7594d443d08a1625ae464a268af9c05b0e820d92`; it was still running
when this note was written. The final source head still needs the required
Linux, native/proof, integration, rendering A/B and premerge gates before
landing. No size-budget or conformance conclusion follows from these Python
tests.
