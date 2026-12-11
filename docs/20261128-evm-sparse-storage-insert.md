# Authenticated nonzero storage insertion — 28 November 2026

Follow-on to #1174 / #1249, parent f62fccf4f1efbb301ce47866601d9cca84e99d63. Implements fixed-width secure trie insertion from actual signed settlement, with checked old absence and new membership. Empty root/child, divergent leaf and divergent extension are handled; original reference encoding is retained where possible. No deletion, account creation or complete block claim.

Model/theorem obligations recorded in #1174 before coding. Two new statements: SparseInsert.insert_checked and SparseInsert.walk_zero. Retain both previous settlement reports and native audit. Existing signed corpus must move from 25 to 26 full-root comparisons, retaining four deletion refusals, six first execution refusals and all five controls. Fresh compilation, differential, native audit and actual axiom reports are pending; no local Lean toolchain. Independent shape-specific differential and global canonical-trie refinement remain outstanding. Keccak/secp acceptance tokens, existing Lean runtime/toolchain and approved test-only oracles remain unchanged.

No new dependency, release or selected landing-candidate change.
