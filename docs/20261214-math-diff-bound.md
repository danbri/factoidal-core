# 14 December 2026 — matrix termination hypothesis

Landing: [#1085](https://github.com/danbri/factoidal-core/issues/1085). [Pre-code claim](https://github.com/danbri/factoidal-core/issues/1085#issuecomment-7705311323).

## Observed result

[PR 1691](https://github.com/danbri/factoidal-core/pull/1691), head f0dfdf9595744c126ebf9007378d0468f565fc87, passed 22 of 23 workflows. The [full corpus log](https://github.com/danbri/factoidal-core/actions/runs/49317820937/job/151752547193) shows failure at Diff.lean:74:6. The actual context has hrow : sizeOf row.val < sizeOf (Expr.mat rws), but the termination goal is sizeOf row.val < 1 + sizeOf rws. The separate rowSize_lt report is [propext, Quot.sound]; all five dependent reports include sorryAx and are rejected. The dispatcher linkage error at line 200 and skipped downstream gates are not passing evidence.

## Candidate

Implementation 09fd8ac96104749085b7b4755729d2eeceb6b435, source blob 9b0aabeb9dd40cc6a4dbe42ae01e56f59736e1d9. Give the local proof hypothesis the exact simplified bound printed by Lean, with simpa using the existing rowSize_lt theorem. One source file, one proof-only replacement (two added lines, one deleted). Exact inverse edit and remote source readback agree. No changes to executable equations, six theorem statements, four guards, dependencies or gates. Observable model remains ordered differentiation of empty, repeated and nested rows with arbitrary reversed prefix. Last compiling fallback remains [1688](https://github.com/danbri/factoidal-core/pull/1688); four confirmed compiled findings remain.

The previous [abstract model evidence](20261214-math-diff-measure.md) is historical, not rerun or new proof evidence. This repair has no new executable equations. The rowSize_lt axiom report above is from the failed parent build, not the candidate. Fresh Lean compilation, all six reports, guards, emitted recursion and replacement reach, native timings, premerge and coordinated exact-head Linux build are required. No local Lean, shared Mac lock/log or worker access. No protocol change, gate relaxation, merge or release. Both historical Ethereum integration tips were confirmed ancestors of main at 7e814731cd8b4588322f1d1a0fb59ee5a2d82a11; subsequent Cancun work remains unmerged.
