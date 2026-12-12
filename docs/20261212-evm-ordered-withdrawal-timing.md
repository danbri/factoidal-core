# 12 December 2026 — serialized ordered execution and withdrawal timing

Parent #1223, #725, #652; base #1646 head 6a86919e98a61ca8662898f460d435775b7e004d. Its hosted ordered job 150697261837 passed 635/635 native cases, 2888 rejected comparator mutations, 10 process controls and 20 actual signed-admission axiom reports (propext, Quot.sound). Native binary SHA256 0e4b12272c3aa8a7eb51ad30ce1951cdea0ce953d76d2174118d4756ebecfd7b.

## Model and evidence

EIP-4895 withdrawals are processed after transaction execution. Their values are denominated in Gwei, their trie keys are RLP-encoded payload positions, and repeated recipients receive each credit. A withdrawal must not fund a transaction's upfront fee requirement.

Source linkage at the base: BeaconRootsPrelude.lean blob 2ea1952eae735b6f6aec63be31a53d4a7914e5a1 (runBlock: withdrawal root check, runSigned, settleWithdrawals, SparseSettlement.project); CallTransaction.lean blob df674a63839c2d2f39aa92a167f6e29610917fb5 (admit); JointCommitments.creditOne and settleWithdrawals. No change to production or proof sources. Existing conditional linkage theorems do not prove normative EIP refinement.

Each of the 26 existing ordered positives gains four cases: valid credits (1 Gwei to caller, 2 and 3 Gwei to the newly created account); correct withdrawal root but omitted credits in post-state; reordered withdrawal body with unchanged commitment; authenticated caller balance of 1 wei with sufficient later withdrawal but inadequate upfront balance. Recompute both header digests for the low-balance case; require exact indexed insufficient-upfront-balance. Preserve raw signed bytes, receipts and transaction gas. The positive uses independently constructed state and withdrawal tries in the existing pinned test-only oracle. No keys, network or new implementation dependency.

Test script blob a59d5c0e7faa2ce2fec0f810728c09e367eb4333. Readback matches; isolated new block parsed as an async function, insertion and inventory changes checked reversible before final simplification of the recipient array. Local abstract model checked 104 diagnostic conditions across 26 combinations, detecting all 26 examples of each of omitted credits, last-credit-only and premature funding. These are not native execution results or a proof. Expected cumulative native inventory 739, with dynamic oracle and actual compiled kernel/native gates pending.

Main integration #1629 remains blocked by failed repository corpus recursion audit, unverified exact-head Linux build and changed-mode premerge, and unavailable shared coordination. No new dependencies, runtime proof search, gate changes, release or merge. The parent hash remains an external anchor; no consensus authentication or full-client conformance claim. Local Lean compiler and shared Mac coordination unavailable.
