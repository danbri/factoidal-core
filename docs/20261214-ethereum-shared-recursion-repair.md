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
