# Ethereum landing: shared Lean recursion repairs

Tracking: https://github.com/danbri/factoidal-core/issues/1085.

This branch continues PR #1693 at
`34e6e41a77735811a4673f64340d6cbd9109bd81`, preserving the accumulated
Ethereum candidate and all unrelated history. Main at the start was
`7e814731cd8b4588322f1d1a0fb59ee5a2d82a11`. This is a shared-build repair;
it makes no new Ethereum conformance claim.

## Differentiation

The failed corpus run for #1693 was
https://github.com/danbri/factoidal-core/actions/runs/49342858005/job/151842648445.
Its general-power branch referred to the outer exponent binder after a nested
match. The termination goal instead contained the matched subterm. Binding the
fallback pattern as `exponent` and using that value preserves the existing
derivative equation and gives the termination checker the actual subterm.

`lake build L4Factoidal.Math.Diff` now succeeds. All six explicit reports
(`rowSize_lt`, `diffRowsRev_eq`, `diffRows_nil`, `diffRows_cons`,
`diffRows_eq_foldr`, `diff_mat_rows`) contain only `propext` and `Quot.sound`.
The emitted C for the real matrix arm calls the standard-library `mapTR`
specialisation, whose sibling-row traversal is a `goto _start` loop.
Individual expression/list differentiation retains its existing limitations.

## Expansion

The original `expandE`/`expandL` mutual specification is retained. A new direct
tail-recursive loop carries expression, list, row and assembly jobs plus a
typed value stack. `expandWork_eq` proves exact agreement for every pending
stack; `expandE_eq_work` and `expandL_eq_work` are compiler replacement
equalities. Their reports contain only `propext`, `Classical.choice` and
`Quot.sound`. The termination helper uses only `propext`.

The proof-only remaining-work measure is erased. It introduces no execution
fuel or additional input limit. Division keeps its existing denominator
simplification policy, integer powers keep the existing cutoff, and matrix
row boundaries, empty rows and ordering are preserved. The worklist does not
bound simplification cost, distribution output size or total heap usage.

Both the isolated compiler check and normal Lake module build pass. The
integrated C and native checks are recorded separately below; a successful
source proof is not a native-stack measurement.

## Reproducible verification environment

The isolated cloud workspace uses the exact pinned Lean 4.33.1 Linux release,
compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and Lake
`5.0.0-src+819816b`. The official release archive SHA-256 is
`890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235`.

Each build has a 4 GiB per-process virtual-memory cap and a 600-second timeout.
`LEAN_STACK_SIZE_KB=65536` avoids reserving the default 1 GiB per Lean thread;
`LEAN_NUM_THREADS=2` constrains Lake's workers. For the multi-target build, an
external copy of the lakefile adds only package
`weakLeanArgs := #["-j2", "-s65536"]`. Lake still runs from `formal/lean4`
with the normal package prefix, source paths and cache. The repository's
lakefile does not contain this resource override. The first multi-target
attempt without explicit compiler `-j2` was stopped after thread-creation
failures; it is not counted as a successful build.

Focused native regression entry point:

```sh
# Run from formal/lean4, after tests/stack/run.sh --control-only passes.
lake build l4math-recursion
env -u LEAN_MAIN_USE_THREAD LEAN_STACK_SIZE_KB=512 \
  .lake/build/bin/l4math-recursion 200000
```

The harness exercises the real matrix derivative dispatcher, including
ordered empty, unsupported and nested rows, and literal/general power rules.
Its large-input validator uses a left fold rather than serialising the tree.

## Verification status at the first checkpoint

| Check | Result |
|---|---|
| Pinned compiler identity and official archive hash | Verified |
| Diff module and six axiom reports | Pass |
| Expand isolated check and integrated module build | Pass |
| Existing Diff/Expand guards | Pass during elaboration |
| Native harness elaboration | Pass |
| Native executable/link, stack control and timing/RSS ladder | Pending |
| MathML `exprOfFuel` worklist refinement | Separate isolated proposal in progress |
| Full fresh corpus, recursion/replacement audits | Pending |
| TOAN/native integration, premerge, exact-head hosted Linux build | Pending |

The last successful whole-corpus recursion audit before this branch still
reported four findings: `MathML_exprOfFuel`, `Math_diffRowsRev`,
`Math_expandE`, and `Math_expandL`. Focused compilation does not establish a
new global count. No allowlist, proof statement, trust restriction or merge
gate is relaxed. Merge and release have not occurred.

## Integrated worklist and native checkpoint

The MathML implementation now retains `exprOfFuel` as its specification and
proves `exprOfFuel_eq_worklist` for every fuel and input node. Its one-step
scheduler and direct-tail loop carry pending reads, matrix rows, degree-aware
arguments and reconstruction on explicit lists. All nine new theorem reports
contain only `propext`, `Classical.choice` and `Quot.sound`. The original
reader, `maxDepth = 10000`, and public wrappers remain byte-identical.
The normal Lake module build passes with the new reports present.

The expanded native harness compiles and passes **40 of 40 named checks**:

- Three derivative cases, including 200,000 mixed matrix rows.
- Eighteen public expansion cases, plus wide expression/list/matrix traversals
  of 200,000 entries and a 20,000-layer mixed expression.
- Twelve MathML golden groups and three scale families. These include 200,000
  arguments/rows, success at 9,999 wrapper or reconstruction layers above a
  leaf, and refusal at 10,000 layers under the unchanged public fuel limit.

The complete run used a **512 KiB Lean main-thread stack**, with
`LEAN_MAIN_USE_THREAD` unset, and finished in 1.236 seconds in this cloud
workspace. The existing untouched stack control first confirmed that 100
non-tail elements run at that budget, 204,800 overflow with the specific
`Stack overflow` diagnostic, and the same large input runs at the default
budget. These observations qualify these exact inputs; they are not universal
stack or memory bounds and do not measure Wasm.

Native tests here link the 15 actual module objects named in the harness's
Lake `setup.json` import closure, using the pinned `lake env leanc`. The
package-wide executable target additionally compiles an unrelated portable
ML-KEM object into its aggregate FFI archive and was stopped while that work
was pending. The focused link uses the same generated module objects and
proves nothing about that aggregate build. The hosted corpus workflow now
builds the normal `l4math-recursion` and `l4toan` targets alongside its existing
native dispatch targets and runs the regression and calibrated canary tests.

Default cheap premerge passed commit
`e0c2271827c93099b658e54404d018dbaa7e5726`: six groups run, zero failed,
182 changed paths against the original main, 50.6 seconds. Its existing
optional Wasm assembler check reported `NOT RUN` because pinned `wat2wasm`
was absent. This premerge result predates the MathML/CI changes and must be
repeated on the complete committed candidate.

The focused recursion/replacement audit on the first 14 compiled modules
passed both gates, with the Diff row helper absent from the findings and the
Expand specification classified as replaced. The complete module set,
independent baseline comparisons, TOAN run, fresh hosted corpus and exact-head
Linux merge build remain to be recorded on the final candidate.

## Second blocker set from the full Linux audit

The complete first candidate was published as
`8ada3e1afc5d673274007fe6c862dbc218fab3d8` in
[PR #1694](https://github.com/danbri/factoidal-core/pull/1694).
Default cheap premerge on that exact revision passed all six groups, with
zero failures across 184 changed paths against the original main, in 48.9
seconds under Deno 2.9.4. The optional `wasm/build.sh --check` remained
`NOT RUN` because pinned `wat2wasm` was absent. The existing 19-module native
C closure also passed the recursion and replacement gates: 25 replacement
theorems resolved, 86 observed replacement uses and no new reach findings.
Those checks did not constitute a fresh full-corpus audit.

The subsequent
[full Linux run 49356957084](https://github.com/danbri/factoidal-builds/actions/runs/49356957084)
at that head reached the compiled-recursion gate and reported nine further
unlisted declarations at 18:29 UTC on 14 December:

| Family | Declarations | Observed compiled recursion |
| --- | --- | --- |
| Locale identifiers | `Intl.Tag.canonicalize`, `Intl.Tag.localeInfo`, `Intl.Tag.sortStrs` | Core `Array.qsort.sort` specialised at each owner |
| Canvas text selection | `PageCanvas.TextClusters.selectionSpans` | Core `Array.qsort.sort` specialised at the owner |
| Animation size parsing | `Rendering.Animation.Value.sizeOperand`, `sizeProduct`, `sizeSumRest`, `sizeSumOf`, `calcSizeOf` | Input-length self-recursion and the operand/product/sum cycle |

This is the next observed blocker set, not a prediction that the later full
build will have no others. No allowlist or gate was relaxed.

### Exact quicksort worklist

`Util/ArrayQSort.lean` keeps a local `qsort` specification definitionally
equal to the pinned core `Array.qsort`. `qsort_eq_builtin` records that
identity for every array, comparator and bounds; `qsort_eq_worklist` installs
the proved compiler replacement. The worklist calls the unchanged core
`qpartition`, then schedules `[lo, mid]` before `[mid + 1, hi]`, exactly as
the original recursive implementation does. The equality needs no ordering
laws. Duplicate-key tie order, unordered Float comparisons, signed zeros,
empty arrays and range clamping therefore retain the original semantics.
Replacing the unstable quicksort with a stable sort would not establish
this result.

The private `work_eq_resume` theorem covers every pending range list and
input vector. Its termination invariant sums `2 * (hi - lo) + 1` over
pending ranges: dropping a range or replacing it with the two original
subranges strictly decreases the sum. This measure is proof-only. The
implementation changes where pending work is stored; it does not improve
the algorithm's worst-case time or prove constant heap use.

All five new theorem reports contain only `propext` and `Quot.sound`.
Normal Lake builds of `L4Factoidal.Util.ArrayQSort`, `L4Factoidal.Intl.Tag`
and their two `:c.o` facets passed under the resource controls above, six
jobs in total. The utility has no warnings; the six existing `String.get`
deprecation warnings in Tag remain. All five sorting call sites in Tag now
use the local specification wrapper. The matching TextClusters call-site
substitution is prepared for the integrated build.

The separate read-only audit of those **two fresh C modules** passed both
existing gates. It found no live length, depth, counter or unknown
recursion. One original core quicksort self-call remains in the local
specification classified as replaced. The reach check resolved the new
theorem and found replacement uses from all three Intl owners, with zero
findings. Tag C contains five direct calls of `qsortWorklist` and no
`Array_qsort_sort` references. This is a two-module result; it does not
cover TextClusters, Animation or unbuilt consumers.

### Animation proof and pending integrated checks

The Animation implementation retains the original five parser definitions
and introduces explicit read and continuation tasks. The five compiler
replacement equalities now pass the kernel for every original fuel and
accumulator, including the exact remaining token suffix, arithmetic
rounding, dimensional refusals and nested `calc-size` bases. Each task
records the fuel of the original next call; sibling stages do not consume
a new shared budget. The termination weight is proof-only and is erased.
The five public compiler theorems and five helpers are registered in
[the theorem registry](theorem-registry.md#shared-lean-recursion-refinements-2026-12-14).
All ten explicit axiom reports contain only `propext`, `Classical.choice`
and `Quot.sound`.

The normal resource-configured Lake build of
`L4Factoidal.Rendering.Animation.Value:c.o` passed all five jobs without
warnings: 28 seconds for the Lean module and 17 seconds for its native
object. These are compilation times. Removing only the inserted worklist
block reproduces the original source byte-for-byte; all original parser
bodies, statements and 245 guard directives remain unchanged. The final
source SHA-256 is
`5cf2a8c1c613e5039e63c0d911fd7a85de863430470c435e576a7851d7b79682`.

Inspection of that emitted C found no reachable local self-call or mutual
cycle from any of the five worklist wrappers or the actual `lerpCalcSize`
and `addCalcSize` callers. Both callers route to `calcSizeOfWorklist`.
Neither the original parser specifications nor the proof-cost/specification
helpers are reachable from those seven entries. The sole worklist loop
has zero self-calls, zero self-closures and one tail `goto _start`. This
is a focused module result; the combined native harness and fresh full
compiled-recursion gate remain pending below.

`Harness/SharedRecursionRun.lean` is prepared with 16 named actual-entry
checks for the sorter, locale canonicalisation, selection spans and size
parsers. Its goldens include concrete unstable tie order, NaN payloads and
signed zero, subrange clamping, reversed/empty selections, token suffixes,
refusals and arithmetic. The proposed default scale is 8,192 sorting
entries and 10,000 parser layers. Source review confirms those expected
values and fuel boundaries against the original definitions; it is not
an executed native result.

| Check after the second blocker repairs | Status at this checkpoint |
| --- | --- |
| Generic quicksort proof, five axiom reports, utility/Intl module and C builds | Pass before the comment-only theorem-kind cleanup |
| Two-module quicksort/Intl compiled recursion and replacement scope | Pass, as bounded above |
| Animation proof, ten axiom reports, module and native C object build | Pass; all 245 original guards preserved |
| Animation seven-entry emitted-C reach inspection | Pass within the focused module scope above |
| Recompile comment-modified Expand, FromXml and ArrayQSort sources | Pending |
| Shared native harness compile/link, calibrated 512 KiB run and timing/RSS ladder | Pending |
| Repeated Math native regression and TOAN/native integration | Pending on the new candidate |
| Default premerge and full fresh corpus/replacement gates | Pending on the new committed head |
| Exact-head hosted Linux merge build, merge and release | Pending |

The earlier 40-case Math native checkpoint and previous-head premerge
results above remain historical evidence. They are not relabelled as
results for these new source changes.

### Deeper kernel checks under the same memory cap

The local TextClusters dependency build stopped at the unchanged
`JS.Str.decodeUnits_charUnits` with `(kernel) deep recursion detected`,
despite the theorem's existing `set_option maxRecDepth 20000 in`. The
one-worker control retained the 64 MiB compiler stack and failed in the same
place (`eth-evidence/shared-js-str-single.log`). Changing only that stack
to 128 MiB passed all three Lake jobs; `L4Factoidal.JS.Str` compiled in
4.0 seconds (`eth-evidence/shared-js-str-stack128.log`). Both probes kept
the 4 GiB virtual-memory cap and the pinned Lean 4.33.1 compiler.

The JS.Str source SHA-256 remained
`9b4cfdc7d41cfc8266595a1de112373193487bd63ba790716afd7aa10e14eb52`,
identical to revision `8ada3e1afc5d673274007fe6c862dbc218fab3d8`.
The same source had compiled in
[fresh corpus run 49355387001](https://github.com/danbri/factoidal-core/actions/runs/49355387001)
at 18:10:42 UTC using the same compiler commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
The pinned runtime's physical-stack and recursion-counter checks both
raise `stack_space_exception`, which the
[kernel exception conversion](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/kernel/kernel_exception.h)
reports as `deepRecursion`. The controlled result supports a local stack
resource diagnosis; no JS.Str source, proof, trust option or gate changed.

Remaining TextClusters dependencies resumed with external
`weakLeanArgs := #["-j1", "-s131072"]`, matching
`LEAN_NUM_THREADS=1 LEAN_STACK_SIZE_KB=131072`, explicit `formal/lean4`
working directory and the unchanged 4 GiB cap. The evidence-only
`eth-evidence/build-text-batches.py` follows
`eth-evidence/shared-text-batches.json` in topological batches of eight,
with a 180-second timeout per batch; each JSON report records the command,
limits, exit status, elapsed time and log hash. This compiler profile leaves
the native regression budget at **512 KiB**. It does not complete the
pending shared native harness or the fresh full-corpus and exact-head
merge gates listed above.

### Integrated source checkpoint and additional size gate

All fifteen TextClusters dependency batches now pass. The current
`Harness.SharedRecursionRun` and its native object also compile, together
with `PageCanvas.TextClusters:c.o` (165 Lake jobs, including replayed
dependencies). The comment-adjusted ArrayQSort source was rebuilt on this
path. Linking the complete 162-module native import closure, executing the
16 cases and comparing the historical implementations remain in progress.
These compilation results do not count as executed regression cases.

The earlier exact-head external build
[49356957084](https://github.com/danbri/factoidal-builds/actions/runs/49356957084)
finished with two failures: the nine compiled-recursion findings being
repaired here, and the browser renderer's binary-size gate:

| Output | Measured bytes | Permitted ceiling | Excess |
| --- | ---: | ---: | ---: |
| `web-render.wasm` | 61,851,305 | 60,336,538 | 1,514,767 |
| Brotli, quality 11 | 7,443,737 | 7,108,066 | 335,671 |

The raw reference is core `77862f8dd8a8` from 8 December; its measured
Brotli size was 7,090,073 bytes. The separate compressed reference remains
core `d20ad73dad8a` from 4 December. Recent exact-main `7e814731` engine
jobs failed before linking on the missing ICC prerequisite, so no measured
current-main renderer size is available from those runs. All three measured
reference/candidate jobs report Lean 4.33.1 and Emscripten 6.0.8. The
candidate's total overage cannot yet be attributed to this PR. The budgets
and optimisation flags remain unchanged while source retention and a
controlled comparison are investigated.

All 17 jobs of the old build are terminal. Both completed publication jobs
reported the exact branch revision as ahead of main and printed
`gates only, nothing published`; the Linux-browser publisher was skipped.
No pending publisher remains in that run. The branch is still unmerged.

The old core corpus workflow passed its required checks, including the
40-case Math native suite and 114-case TOAN suite. Its explicitly
report-only safety-scan step failed while compiling a temporary fixture:
the bare `lean` command had no selected Elan toolchain there. The small
driver repair now propagates the checkout's `lean-toolchain` through
`ELAN_TOOLCHAIN` for both fixture compilation and scanning. Environment
interception verifies the pin, existing `LEAN_PATH` handling and unchanged
parent environment; the real scanner self-test remains pending. No
classification, fixture, exit-code policy or required gate is relaxed.

### Narrower text import and completed local shared regression

The next local checkpoint completes the shared native checks that were
pending above. TextClusters now imports `Rendering.FontProvider` directly
in place of `PageCanvas.Text`. Its declarations, proofs and guards are
byte-identical after that first import line. The module uses
`FontProvider.Glyph`; its former import also brought in
`PageCanvas.Text → Rendering.SfntProfile → Rendering.Layout`, although
none of those additional APIs is used by TextClusters.

The recorded project import set falls from **155 to 10 modules** for
TextClusters. The actual shared harness closure falls from **162 to 17
modules**, including the harness itself. The two direct importers are
`Harness.SharedRecursionRun` and `PageCanvas.Canvas`; Canvas already imports
`PageCanvas.Text` explicitly, and the harness uses no Text or SfntProfile
declarations. The narrowed module, harness and all 17 native objects now
compile and link through the same pinned toolchain. No renderer source or
optimisation flag was changed to obtain this focused build.

These results identify a **local source snapshot**, including the
uncommitted import narrowing over `4e0912111e09ddb9097e406bc9dc77edc1f12f44`.
That Git head appears in the comparison metadata but is not the exact
source state tested. The relevant source SHA-256 values are:

| Source | SHA-256 |
| --- | --- |
| `Harness/SharedRecursionRun.lean` | `30b16025a6bca984ac789f15d8c7fe6808ebd02e9300e8350d7a7065ae255b71` |
| `L4Factoidal/Util/ArrayQSort.lean` | `2cb846ad99e76bca8e67426b5345012faea7e2c7f105563e5fb40b42702d2255` |
| `L4Factoidal/Intl/Tag.lean` | `c10986dbe54c39b94245b3b0940e3e7a304537f678d138a4e287d2781ac2ac7d` |
| `L4Factoidal/PageCanvas/TextClusters.lean` | `f4f16f6e9daa0aed147b0948c77782f20db0837d74ef57784d229fac74623d9b` |
| `L4Factoidal/Rendering/Animation/Value.lean` | `5cf2a8c1c613e5039e63c0d911fd7a85de863430470c435e576a7851d7b79682` |

The canonical native harness passed **16 of 16 cases** at width 8,192 and
depth 10,000 under a **512 KiB actual Lean main-thread stack**, with
`LEAN_MAIN_USE_THREAD` unset and the unchanged 4 GiB address-space cap.
The untouched stack control was rerun first: 100 non-tail elements passed
at 512 KiB, 204,800 produced the specific stack-overflow diagnostic there,
and 204,800 passed at the default budget. Local evidence is
`eth-evidence/shared-stack-control.log` and
`eth-evidence/shared-native-512.json`; the latter's SHA-256 is
`add4403656e20f4d926ade14f0e516a5c720a038276f0554a12b7a350ff4d8ff`.
The native binary SHA-256 is
`7c3d5eade351e16f0cce60b21c0d17687711892e93e6d4772b79d89887c6efca`.
This is a focused link of the actual module closure, with the package-wide
archive and hosted merge gates retaining their separate requirements.

### Independent comparison with the original shared algorithms

The independent baseline uses revision
`8ada3e1afc5d673274007fe6c862dbc218fab3d8`. Tag and Animation.Value are copied
byte-for-byte. Two explicit build adaptations make the component comparison
use the same import scope and the same final harness:

- Historical TextClusters changes only its first import from
  `PageCanvas.Text` to `Rendering.FontProvider`. Every subsequent byte is
  historical, including all definitions, proofs and guards. Its original
  SHA-256 is `eb7e05f48fa9e39ae8810ad5df966788ce0482a2c80825ea6ac398a09b7551ed`;
  the adapted SHA-256 is
  `2810061e2a5efcfa14520414b1b8b887cf31f3aeaaccbf69907f0bdb429c5474`.
- The generic sorting harness names the new ArrayQSort module, which did
  not exist at the baseline revision. An isolated same-name adapter has
  the same public signature, calls the original `Array.qsort` directly,
  and installs no compiler replacement. Historical Tag and TextClusters
  retain their original built-in sorting calls.

This compares the original algorithms, not a byte-exact historical whole
module/build or historical application startup. Untouched historical files
are preserved under `eth-evidence/shared-recursion-comparison/historical`;
the earlier preparation is preserved under `pre-import-narrowing` in that
directory. The driver records both adaptations and verifies the unchanged
TextClusters body. All other common dependencies are identical candidate
artifacts in the two variants.

The final harness source is copied identically into both variants. Explicit
Lake setup files preserve the package/module identity and redirect every
baseline import-artifact facet to the isolated modules. This includes all
five facets of the new module-system ArrayQSort wrapper, so the baseline
cannot silently reuse its candidate compiler replacement. Lean 4.33.1
compiles with `-j2 -s65536`; C compilation reuses the recorded canonical
command and `-O3` flags. Each process retains the 4 GiB address-space cap,
with a 180-second build limit and 120-second native-test limit. Input hashes
are checked before and after execution.

All **14 build/link commands** passed. Both binaries link 17 objects.
`nm` verifies that the baseline harness reaches the five old parser names
and the candidate reaches the five corresponding `Worklist` names.
Baseline sorting objects retain the original `Array_qsort_sort` entries.
Candidate harness, Tag and TextClusters objects call `qsortWorklist` and
contain no old sort entries. The ArrayQSort specification module itself
still contains old specification symbols; this is a caller-routing result,
not a claim that every old symbol disappeared from the binary.

Both variants produce identical **16-pass, zero-failure** output at the
full 8,192/10,000 scale with the default stack. The 512 KiB ladders are
bounded to widths 128, 512, 2,048, 4,096 and 8,192, and depths 100, 500,
1,000, 2,000, 5,000 and 10,000:

| Case | Historical algorithms at 512 KiB | Candidate at 512 KiB |
| --- | --- | --- |
| Generic sorting | All tested widths pass through 8,192 | All pass through 8,192 |
| Locale sorting | All tested widths pass through 8,192 | All pass through 8,192 |
| Selection spans | All tested widths pass through 8,192 | All pass through 8,192 |
| Unary signs | Pass through 5,000; overflow at 10,000 | All pass through 10,000 |
| Parentheses | Pass through 5,000; overflow at 10,000 | All pass through 10,000 |
| Products | All tested depths pass through 10,000 | All pass through 10,000 |
| Sums | All tested depths pass through 10,000 | All pass through 10,000 |
| Nested bases | Pass through 5,000; overflow at 10,000 | All pass through 10,000 |

The three historical overflows are actual signal-6 aborts with
`Stack overflow detected. Aborting.` in stderr. No larger case was run.
The sorting measurements establish no overflow threshold. The complete
experiment contains **110 native runs**: 107 successes and these three
expected historical failures, including the two full golden runs, 90
ladder runs and 18 timing runs.

Timing uses three alternating baseline/candidate pairs for each planned
case. A small native `wait4` helper records the child process's monotonic
elapsed time, CPU time and peak RSS without a Python memory floor. These
measurements include startup, input construction, operation, validation
and teardown. The medians are:

| Case | Historical elapsed | Candidate elapsed | Historical peak RSS | Candidate peak RSS |
| --- | ---: | ---: | ---: | ---: |
| Generic sorting, width 2,048 | 11.395 ms | 11.124 ms | 7,868 KiB | 7,944 KiB |
| Locale sorting, width 2,048 | 10.059 ms | 15.041 ms | 7,880 KiB | 8,040 KiB |
| Nested bases, depth 2,000 | 5.305 ms | 6.290 ms | 8,000 KiB | 7,936 KiB |

The locale cost recurs in all three pairs: historical elapsed times are
9.800–10.411 ms and candidate times are 15.001–15.137 ms. The other samples
are short and do not support broad speed claims. Larger single-run
observations also show a cost: selection spans at width 8,192 take
24.490 ms historically and 111.105 ms in the candidate; the default-stack
full golden run takes 272.718 ms and 476.948 ms respectively. These last
two comparisons are individual runs, not repeated benchmarks. The stack
repair preserves quicksort's partition semantics and worst-case time; it
does not establish faster execution, constant heap use or Wasm behaviour.

The complete commands, limits, source/object/binary hashes, symbol routing,
stdout, stderr and measurements are recorded in
`eth-evidence/shared-recursion-comparison/report.json`, SHA-256
`4c0812fc064c5092cbdbe54cb945490a7b96ecebd415b592546335354cd09531`.
The baseline binary SHA-256 is
`89ff1340acfe78495eeccba9f397701752bc42b7185b9b06e41e9df893a5a093`;
the independently linked candidate matches the canonical binary hash above.

The refreshed local compiled-code audit also passes both existing gates.
Its scope is **180 C files, 32,071 functions and 52,854 indexed Lean
declarations**; 251 compiler-replacement theorems belong to modules not
compiled here and remain untested in this local reach check. Evidence is
`eth-evidence/narrow-checkpoint-compiled-audit.{json,log}`. These are local
scope counts, not a new full-corpus result or a waiver of the hosted gates.

### Real safety-scan self-test

The scanner's real seven-fixture self-test now passes **7 of 7** under the
unchanged 4 GiB address-space cap, with `-j1 -s16384`. The broad
`import Lean` failed to map/read existing private oleans at that same cap.
`SafetyScan.lean` now imports
the six modules it uses directly: `Lean.Compiler.ExternAttr`,
`Lean.Compiler.ImplementedByAttr`, `Lean.Compiler.InitAttr`,
`Lean.Compiler.Old`, `Lean.Data.Json.Printer` and `Lean.Environment`.

Every byte from `open Lean` onwards remains unchanged. The SHA-256 of the
body after the `open Lean` line and its newline is
`d1526061b361f35e5ae7b5ba561839dcb8e28d29cb3fd3a7c033777b9b3a0cd3`.
The Python driver's checkout-specific Elan pin remains in place. Evidence
is `eth-evidence/safety-scan-narrow-import.json` and
`eth-evidence/safety-scan-narrow-import-self-test.log`. This validates the
existing fixture classifications; it does not change classification,
fixture expectations or the report-only workflow policy.

### Restored comparator specialisation

The pre-attribute worklist candidate above calls a generic `qsortWorklist`
from Tag and TextClusters. Its generic partition loop invokes the
comparator through `lean_apply_2`, while the original specialised callers
use direct comparisons. The follow-up changes exactly two attributes in
`Util/ArrayQSort.lean`: `@[specialize]` on private `work`, and `@[inline]`
on `qsortWorklist`. Removing those attributes reproduces every previous
source byte; all bodies, proofs and guards are preserved. The new source
SHA-256 is
`7f650b2f22b05a3a78ea26fd74b9e6c6e00d0922e561ca5f56c00cdfba7ba356`.

Before rebuilding, the experiment saved all 17 module source/C/object
hashes, copied the four affected modules' source, C, object, setup and
trace files, and preserved the pre-attribute native binary. All object
hashes match the objects used by the preceding comparison. Its historical
and candidate binaries, report and preparation remain untouched. This
stage compares the worklist candidate before and after the two attributes.

Normal Lake builds of ArrayQSort, Tag, TextClusters and the shared harness,
followed by the 17-object native link, all pass with the external
one-worker, 128 MiB compiler-stack profile and the same 4 GiB address-space
cap. All five ArrayQSort axiom reports still contain exactly `propext`
and `Quot.sound`. Source/C/object hashes of the other 13 modules are
unchanged.

The emitted callers now contain specialised `work` and `qpartition`
functions: Tag uses `lean_string_dec_lt`, and selection spans use
`lean_float_decLt`. The reviewed sorting loops contain no `lean_apply_2`
comparator calls, and the caller objects have no undefined references to
generic `qsortWorklist` or `work`. An independent review of the 112-function
local graph reachable from `sortStrs`, `canonicalize`, `localeInfo` and
`selectionSpans` finds no cycle or reachable old `Array_qsort_sort` entry.
Each specialised work body has three `goto _start` paths; its partition
loop has two. This inspection covers those callers, not the full engine.

Both preserved pre-attribute and new binaries pass the same **16 of 16
cases** at width 8,192/depth 10,000 under the calibrated **512 KiB** main
stack, with identical stdout. The unchanged positive/negative stack
control remains the one recorded above. All 20 native invocations in this
stage pass: those two golden runs and three alternating process pairs for
each of the following cases. No ladder was extended.

| Case | Before: median ms (range) | After: median ms (range) | Before median peak RSS | After median peak RSS |
| --- | ---: | ---: | ---: | ---: |
| Generic sorting, width 2,048 | 12.932 (12.723–13.651) | 5.886 (5.405–6.423) | 8,080 KiB | 7,916 KiB |
| Locale sorting, width 2,048 | 16.210 (16.090–16.898) | 11.056 (10.976–11.647) | 8,088 KiB | 7,896 KiB |
| Selection spans, width 8,192 | 122.043 (118.606–126.300) | 20.737 (19.602–21.334) | 9,972 KiB | 9,892 KiB |

The selection pair repeats the previously observed large cost at the same
width; it adds no larger input. All three cases have disjoint observed
before/after elapsed ranges. These process measurements retain startup,
input construction, validation and teardown, and use the same native
`wait4` method. Three pairs establish these observed costs, not a general
speedup or a changed quicksort complexity bound.

Specialisation increases generated code:

| Module | C bytes before | C bytes after | Increase |
| --- | ---: | ---: | ---: |
| ArrayQSort | 92,637 | 94,391 | 1,754 |
| Tag | 776,467 | 840,482 | 64,015 |
| TextClusters | 121,839 | 137,372 | 15,533 |
| Shared harness | 592,266 | 608,466 | 16,200 |

The three production modules' native `.text` sections total 153,089 bytes
before and 171,941 after (**+18,852 bytes**); their object files total
676,848 and 717,384 bytes. The complete native harness binary grows from
5,527,176 to 5,528,832 bytes (**+1,656 bytes**). Its new SHA-256 is
`c1a515bade871458af0b4efb2089cf2614daa0b077d0f5253910c82a8df33a84`.
The browser Wasm effect is **unmeasured** by this experiment; neither the
native binary delta nor C source growth predicts the linked/compressed
Wasm delta. The existing browser size gate remains required.

The refreshed compiled audit after these attributes passes both existing
gates across **180 C files, 32,070 functions and 52,854 indexed Lean
declarations**. The same 251 replacement theorems in uncompiled modules
remain unchecked locally. Evidence is
`eth-evidence/specialized-checkpoint-compiled-audit.{json,log}`.

Evidence is under `eth-evidence/shared-specialization-comparison`:
`before.json`, `attribute-edit.json`, preserved `pre`/`post` artifacts,
`inspection.json`, section-size listings, command logs and `report.json`.
The final report SHA-256 is
`08b5f6fdc27fa1807a4c050cdc39a8da42d60ecf89fa8ba8d3b4ebd84f6c6e09`.
The prior historical comparison report retains its recorded
`4c0812fc…` hash. These are source-hash-qualified local results; the new
committed revision still needs its own premerge and hosted gates.
