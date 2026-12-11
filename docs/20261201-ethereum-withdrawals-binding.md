# EIP-4895 withdrawal body commitment — 2026-12-01

Issue #1219; base a44dde2bcbdf5bb2d659087739c01510ee646943. EIP-4895 specifies RLP withdrawal records and a nonsecure indexed trie keyed by list position, not the global withdrawal index.
The new test-only --withdrawals-bound-joint mode accepts an explicit bounded withdrawal list, validates field widths and nonzero amounts, computes its root in the existing independent Lean ordered MPT code and checks child header field 16.
Nonempty matching lists return indeterminate, not a valid or invalid block verdict: the required balance credits after transactions are not yet implemented. Empty matching lists delegate to the unchanged parent-bound joint execution checker. No previous test entry or dependency changes.
Three new selected linkage/refusal statements; actual axiom/native gates extended. Planned native tests: 1 empty success, 5 commitment mismatches, 3 nonempty unavailable, 7 shape/count refusals. Existing tests retained. No local Lean toolchain; fresh hosted native and axiom results required.
Still open: authenticated consensus list, global index continuity, actual nonempty balance credits, EIP-4788 and complete block validity. Existing Keccak/secp opt-in and compiler/runtime assumptions remain. No runtime proof search.
