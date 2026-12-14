# 14 December 2026 — expose fully applied recursive row call

Landing item [1085](https://github.com/danbri/factoidal-core/issues/1085); full-client [725](https://github.com/danbri/factoidal-core/issues/725) and execution [652](https://github.com/danbri/factoidal-core/issues/652) remain open.

## Observed failure

[PR 1689](https://github.com/danbri/factoidal-core/pull/1689), head bb20662ffab562529471e76389f42d561098638f, passed 22 of 23 workflows. The [full corpus job](https://github.com/danbri/factoidal-core/actions/runs/49293175990/job/151665798734) failed at library compilation. The termination checker reports insufficient parameters at recursive application `diffList x` and no inferred decreasing measure. The matrix dispatcher theorem also failed, and all five axiom reports contain sorryAx; none of those reports is accepted. Downstream hygiene, claims, compiled recursion and replacement-reach steps were skipped. Retain [1688](https://github.com/danbri/factoidal-core/pull/1688) as the last compiling fallback with four confirmed recursion findings.

## Candidate

[Pre-code claim](https://github.com/danbri/factoidal-core/issues/1085#issuecomment-7702265935). Implementation 60ab64954431fff4dc7a3bf7bffba33ec1a4f6cb changes only `formal/lean4/L4Factoidal/Math/Diff.lean` from blob b316e94100da109ccff41e28bfafd8ca68227a67 to 669f1ccda465686c858f3d53fad2a692f767ad15. One edit: `rws.map (diffList x)` becomes `rws.map (fun row => diffList x row)`. The purpose is to expose the fully applied recursive call to the termination elaborator, not to change the row operation. Inverse edit and source readback checked exactly. All five theorem statements and proof bodies, all four guards, all other derivative definitions and imports unchanged. This is a targeted candidate, not a claim that the compiler accepts the lambda. If it does not, a genuinely structural or measured recursion formulation is required.

Observable model remains ordered entrywise matrix differentiation, including empty and repeated rows, nested matrices and unsupported markers. Required evidence: Lean termination, five actual axiom reports with permitted axioms only, all retained guards, compiled recursion and replacement reach, native resource measurements, full corpus/premerge, and coordinated exact-head Linux integration. No protocol, dependency, gate, allow-list or runtime-boundary change.

## Test-only evidence

Re-executed the exact retained `tests/math/diff-row-map-model.mjs` blob 99c916f8aa6ed736a1c82abb76a6a18c6e43aad5 in an independent JavaScript isolate. 99,960 arbitrary-prefix comparisons and 7,140 matrix comparisons, zero discrepancies; all six mutations detected (76,440, 55,440, 20,790, 20,748, 92,820, 99,918 cases respectively); candidate-only 20,000-row abstract check passed. This tests finite abstract row maps, not Lean termination or runtime performance.

Main observed unchanged at 7e814731cd8b4588322f1d1a0fb59ee5a2d82a11. Both historical integration tips 9bb505b89e20ca8a3fafcd4e21886a902e0c8ee2 and d747b292dcf3c36d129f7776650c8e4860f0cdf7 remain ancestors (each behind_by=0 in comparison with main). No local Lean/Lake or network git, shared build lock or subagent access. Use isolated connector branch and hosted PR CI only; no shared build dispatch, no merge, no release. Four confirmed findings remain until fresh compiled evidence.
