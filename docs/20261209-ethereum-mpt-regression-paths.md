# Ethereum MPT regression path selection — 9 December 2026

Parent `bcfa7e162df687c830eafc0d944069fe4facc3d0` (#1541). Issue #1043. Four dedicated sparse/path workflows ran on #1540 but not #1541. `MPT` imports `CanonicalRLP` and `Keccak`; `SparseReplace` and `MPTPathStore` import `MPT`, `SparseSequence` imports both, and `SparseSettlement` imports `SparseDelete` → `SparseInsert` → `SparseSequence`. Add three exact shared-source paths to each existing pull_request filter. Do not change test commands, permissions, protocol code or proof ledger.

Prepublication: 12 old-miss/new-hit path comparisons, 8 unrelated-path controls, and four exact reverse-edit comparisons passed. These check the literal filter changes, not GitHub scheduling or native execution. Fresh hosted runs on this candidate are necessary. This is a scoped repair, not a complete audit of every transitive path trigger. Keep #1540 and #1541 unchanged. No Linux build/premerge credit, no new dependency or release.
