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
