# 2026-12-13 — recover the Ethereum landing branch after the occurrence traversal compile failure

Tracking: #1085, #1593, #725, #652. Prior attempt #1664 is retained in history, not accepted as a verified improvement.

## Actual hosted result

[Full corpus job 151024246541](https://github.com/danbri/factoidal-core/actions/runs/49096384446/job/151024246541), for head `c2793dd0eda9bb82bc77739c043a6166bf3e7958`, failed compiling Math/Solve.lean. Lean 4.33.1 reports insufficient recursive application arguments at `occursL x` under `List.any`, then fails to infer a decreasing measure. The matrix linkage theorem is also unsolved. The reported `sorryAx` dependencies on the candidate occurrence theorems and retained solveRat_sound are consequences of failed elaboration, not acceptable evidence. The compiled recursion gate was skipped. None of the three candidate theorems is accepted. The earlier finite abstract model comparisons do not remedy the failure.

## Recovery

Restore the exact Math/Solve.lean blob `3f7c83b62b3245a12a10f102a1deef7fafcb0297` from #1663 `549d678e9e581feefd5157b5c8a07064f78143d9` without modifying any other source or gate. This retains the other verified matrix traversal repairs and preserves both commits. The original observable occurrence equations and existing theorem statements are unchanged from #1663. No new theorem is claimed; the last successfully compiled source had 13 unallowlisted recursion findings. A new compiled count and axiom audit must be observed on the recovery head. No performance claim. The remaining occurrence traversal, expression bounds and other recursion findings need a checked repair, not a weakened gate.

The original failure and earlier model evidence stay in docs/20261213-math-occurs-rows.md. Local compiler and shared Mac coordination log are not accessible in this session; the isolated branch is submitted for the existing hosted checks. No external dependency, gate change, release or merge. Exact-head Linux build, premerge and coordination remain required.
