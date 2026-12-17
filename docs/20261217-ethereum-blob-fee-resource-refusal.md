# Full Cancun block blob-fee resource refusal — 17 December 2026

Scope: [issue 858](https://github.com/danbri/factoidal-core/issues/858#issuecomment-7792422165).
Base `64cd80ef3d2e719bee7a4fad3d3e99ac98250691` (tree `153a3c8361331898fea77dc40531ea8c28b13fd6`, PR 1699). Isolated draft; not a landing candidate.

After the existing resource, witness and fork admission checks, the actual
`BeaconRootsPrelude.runSigned` now preserves HeaderRLP.blobFeeResourceLimit
as an indeterminate outcome with null transaction index and
`blob-fee-resource-limit` reason. Other header errors retain their old
label and all earlier checks retain precedence. The already present
full-block and replay wrappers carry indeterminate outcomes to JSON.
No fee arithmetic, cryptography, cap, successful transition or dependency
change. The legacy signed/list entry points are deliberately unchanged.

A new conditional theorem `run_signed_blob_fee_resource_refusal` states
the executable equation on that path, with the same admission hypotheses
as the existing SignedAdmissionProofs pattern. Its actual axiom report is
required in ordered CI. **Not yet compiled or kernel checked.** No new
active assurance-manifest claim until real source-pinned results exist.
The compiler/runtime and external parent anchor trust boundaries remain.

Executed the actual test helper declarations in V8 against the pinned
fixture blob `de9c38bab00f261f643d7ceaebb8af128a8953bd`, before and after edits: all 223 requests
and IDs byte-identical; only four expected refusal reasons change:
cap-plus-one-exact, cap-plus-one-missing-witness, reachable-first-exact,
reachable-first-missing-witness. All seven comparator selftests pass:
`[{"cases":10,"acceptedMockResponses":10,"rejectedMockResponses":462,"acceptedWireControls":54,"rejectedDuplicateWireControls":176},{"cases":13,"acceptedMockResponses":13,"rejectedMockResponses":564,"acceptedWireControls":63,"rejectedDuplicateWireControls":184},{"cases":22,"acceptedMockResponses":22,"rejectedMockResponses":1034,"acceptedWireControls":96,"rejectedDuplicateWireControls":344},{"cases":9,"acceptedMockResponses":9,"rejectedMockResponses":338,"acceptedWireControls":18},{"cases":42,"acceptedMockResponses":42,"rejectedMockResponses":1890,"acceptedWireControls":84},{"cases":39,"acceptedMockResponses":39,"rejectedMockResponses":1948,"acceptedWireControls":78},{"cases":88,"acceptedMockResponses":88,"rejectedMockResponses":6099,"acceptedWireControls":176}]`.
All four old collapsed mock responses rejected in a separate check.
These are mock-response and input construction checks, NOT native execution.
The existing 223 native cases and 747 retained creation cases must pass
in hosted CI, along with the actual theorem/axiom gate and runtime audit.
Local Lean/Lake and Git network access absent. No timing claim.

No external build dispatch, merge, release or gate change. Foreground
renderer ownership and the external Linux/premerge requirement remain.
