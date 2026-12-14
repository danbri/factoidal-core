# Share computed-style updates without changing CSS results

Tracking: https://github.com/danbri/factoidal-core/issues/1085 (Ethereum landing).
Integration PR: https://github.com/danbri/factoidal-core/pull/1694 (shared build repairs).

This is a browser-size repair needed by the shared build. It makes no new
Ethereum conformance claim. The baseline is
`863d1436e00bb48eda39bb70ed6d80f28f026a91`.

## Stage 1: CSS application and property copying

`Rendering.Style` repeatedly reconstructs the 80-field `CSS.Computed` record
when changing one or two fields. Its generated C had 138 full-record
construction sites in `CSS.apply` and 60 in `CSS.copyProperty`. These are
static code sites, not a count of runtime allocations.

The change adds 39 typed `@[noinline]` helpers and uses them at the existing
update sites. Thirty-seven helpers change a single field; the other two
preserve the existing display/position and text-alignment/centre-block
updates. Display alternatives now share one construction. Unknown values,
parse failures and defaults retain their previous results. The existing
private `Computed.withBorderImage` helper already uses the same approach.

The 41 new definitional equalities state exactly which record each helper
returns. All use `rfl`; all 135 existing guards and proof sections remain.
There is no new runtime dependency, axiom, execution fuel, assertion
suppression, size allowance or optimisation-flag change.

Source SHA-256 values:

- Baseline: `1375b5b4ad0f7329cbe13f1fd56a3933f60025e8137b0a9b167a9271c80c07c5`.
- Stage 1: `ad19de9b029de6b4507fecfbe1b29aaff3c49257ee9cea4036b54589e089b4b3`.

## Measured size

The focused Lake build uses the pinned Lean 4.33.1 toolchain, normal package
prefix and native flags `-O3 -DNDEBUG -DLEAN_EXPORTING`. It completed in
136.2 seconds, including 79 seconds of Lean elaboration and 50 seconds for
the native object. All existing guards and new equalities passed.

Lake uses one worker and a 16 MiB thread stack. The external resource-only
configuration gives compiler subprocesses `-j1 -s131072`. Every process has
a 4 GiB address-space cap; the 4 GiB free-disk floor remains in force.

| Artifact component | Before, bytes | Stage 1, bytes | Reduction, bytes |
|---|---:|---:|---:|
| Generated C | 10,743,824 | 9,155,844 | 1,587,980 |
| Native object | 5,510,568 | 4,994,776 | 515,792 |
| Native `.text` | 2,903,553 | 2,422,289 | 481,264 |
| Native data | 79,145 | 79,145 | 0 |
| Wasm object CODE | 2,803,584 | 2,346,508 | 457,076 |
| Wasm object DATA | 73,959 | 73,959 | 0 |
| Entire relocatable Wasm object | 3,910,282 | 3,439,593 | 470,689 |

Both Wasm objects use Emscripten 6.0.8 and the builder's exact
`-O2 -DNDEBUG -DLEAN_EMSCRIPTEN -fwasm-exceptions` flags, verified runtime
headers, and required Nat rewrite/check. This is an object comparison
before link-time collection and final Wasm optimisation. It does not
establish a full-renderer or Brotli saving.

## Behaviour and native timing

The native comparison produces 780 full-record results per variant,
covering valid and invalid declarations, unknown properties, defaults,
three destination seeds and two property-copy sources. All 780 match
exactly. Each output is 5,610,456 bytes, with SHA-256
`360780a0f5a23086e1b6ec8b45cc4ac33ac03ca8d11cc74a99669deb0054b468`.

Three alternating process pairs were measured per workload. Every result
checksum agrees. Times below cover the workload, not process startup.

| Workload | Before median (range), ms | Stage 1 median (range), ms |
|---|---:|---:|
| Apply 50,000 declarations | 313.380 (297.505–327.231) | 314.343 (280.159–318.577) |
| Copy 200,000 mixed properties | 90.737 (87.326–106.577) | 68.349 (68.052–78.088) |
| Copy 200,000 unchanged fonts | 35.440 (34.380–37.879) | 27.863 (27.702–28.051) |

Apply is effectively unchanged within the observed spread. Both copying
workloads improve in this small sample. Three samples do not establish
browser p95/p99 latency. Recorded peak RSS is 26,548 KiB for every timed
process, at the common launcher floor; there is no memory-saving claim.

The helper equalities are checked by the normal module build. A separate
scratch full-function `copyProperty` equality also elaborated, but its
following private-name axiom-print command had a syntax error. That entire
scratch invocation is not counted as a passing proof-file check.

## Evidence and remaining gates

The comparison evidence directory is `style-record-update-comparison/` in
the session evidence bundle. It records exact commands, artifact hashes,
stdout hashes, process receipts and every timed run. The native harness
source is `StyleRecordUpdateRun.lean`, SHA-256
`6b14d6615b66aab6fb1480098e0ff582bf21790dc46da0e0395001ece5ec1a67`.
The consolidated `stage1-report.json` SHA-256 is
`de4455771e8bd1d47474ffe3a3dcbab677d69b2b611d7ea4994d2b009226c319`;
`native-report.json` SHA-256 is
`da538cd2142ec125df5f9c210941700634eae8b7fca5cf0fdca427e0138cb2c7`.

The full external run at
https://github.com/danbri/factoidal-builds/actions/runs/49374991606
(source `4e0912111e09ddb9097e406bc9dc77edc1f12f44`, before this repair)
failed the unchanged renderer budgets: raw Wasm was 61,862,100 bytes
against 60,336,538; Brotli q11 was 7,446,827 against 7,108,066. Its
publish guards reported that the source was ahead of main and published
nothing. Those results are not tests of this checkpoint.

The next source step shares the same updates in layout callers, with
exact equalities for preserved fields. Full linked-renderer raw/Brotli
measurement, affected rendering regressions, premerge checks and the
required final-head hosted gates remain before landing. Size ceilings,
assertions, compiler optimisation settings and release policy are unchanged.

## Stage 2: use the shared updates in layout callers

The next step starts at stage-1 checkpoint
`616f32219cf5c0a66edf69f760a8f44ab27089fe`. Seven existing helpers become
public, with unchanged bodies. A new `Computed.withInlineFragment` helper
groups the existing background, border-width and corner-length update.
Its exact three-field equality is proved by `rfl`.

`Generated`, `Fragment`, `GridLayout` and `Layout` reuse these constructors
at 12 source locations that previously produced 13 C construction sites.
The grouped inline-fragment update replaces one source expression emitted
in four loop bodies. All border and corner slicing calculations remain
unchanged. The display caller passes its original position style; the
text-alignment caller passes its original centre-block flag.

Five `Generated` default fallbacks use `default` instead of `{}`. An
unconditional equality proves that these are the same value. The other
two new caller equalities prove that the display and text-alignment
substitutions preserve their companion fields. There is no separately
established size benefit from the default spelling changes.

The normal Style native-object build passes in 130 seconds. Nine affected
Lean/C module builds pass in 42 seconds, including all 84 existing guards
in the four edited callers and the three new caller equalities. The 135
Style checks also pass. Independent source review found no changed field,
condition, default or corner calculation.

For comparison, the four original caller sources were compiled in an
isolated output tree, with the same common imports and original caller
import overrides. This took 28 seconds. Each regenerated C file is
byte-identical to its saved original; cached C alone was not accepted as
the baseline. Both variants use the same pinned Wasm compiler and flags
listed above.

| Module | Before Wasm CODE, bytes | Stage 2 Wasm CODE, bytes | Change, bytes |
|---|---:|---:|---:|
| Style, starting from stage 1 | 2,346,508 | 2,350,492 | +3,984 |
| Generated | 173,260 | 165,369 | -7,891 |
| Fragment | 143,841 | 139,847 | -3,994 |
| GridLayout | 159,095 | 154,986 | -4,109 |
| Layout | 1,236,874 | 1,167,325 | -69,549 |
| **Five-module total** | **4,059,578** | **3,978,019** | **-81,559** |

Data totals remain 94,975 bytes. Generated C totals fall from 16,959,870
to 16,576,261 bytes, a reduction of 383,609 bytes. Together, stages 1 and
2 reduce measured Wasm object CODE by 538,635 bytes. This still precedes
the final browser link and `wasm-opt`; neither the final raw nor Brotli
budget has been demonstrated to pass.

The corrected `stage2-axioms-v2` diagnostic now passes. It checks all 41
stage-1 helper equalities, the public
`L4Factoidal.Rendering.CSS.Computed.withInlineFragment_eq`, and a complete
equality of `copyProperty` to its original body. Its reports contain only
`propext`, `Classical.choice` and `Quot.sound`. Earlier scratch
private-name printing errors remain in the evidence and are superseded
by this successful check; no product proof was weakened to obtain it.

The consolidated `stage2-report.json` SHA-256 is
`3a16961c4a115505d71f8023138c035c7c861c7fe0309e01cde20002dcd485cd`.
It includes each source hash, regenerated-C provenance and command receipts.
The earlier stalled Layout native-O3 compile was not repeated for size
bookkeeping. Stage 2 has no new whole-layout native timing result; the
stage-1 native comparisons are not relabelled as tests of these callers.
Full current-head browser size, rendering regressions and hosted landing
gates remain required.
