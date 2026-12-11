# Ordered storage persistence and rollback in serialized Cancun blocks — 11 December 2026

Parent #1223 / #725 / #652. Test-only continuation of #1620 at b49507311f96577011d87732c7a4f9522ac5304f. Source change ac0e9cfc0285985a88a979f85ee3d726fb582242; comparator blob 3b8a5000774f6a0a94ca1170b236fcadd5c8d94b.

## Model

The authenticated parent proves that the derived creation address is absent; it supplies no storage keys for that address. Initcode begins with 602a600255 (slot 2 := 42), then returns eight bytes of runtime: 602b6002555f5ff3 (slot 2 := 43, RETURN) or 602b6002555f5ffd (same write, REVERT). The two signed transactions have independent recovered senders and are submitted in both orders. The initial witness remains identical within each order pair. Poststate slot 2 is 43 only for creation then successful call; it is 42 for the other three cases. No fabricated storage witness is inserted into the parent. The test exercises the creation journal and TransactionList.extendWitnesses / refreshSettledWitnesses; future refinement must relate the actual selected execution world's journal and values to the refreshed cursor and establish rollback, not merely root comparison.

Creation gas is 53000 + 21*16 + 2 + 17 + 22106 + 8*200 = 77061. The subsequent cold nonzero-to-different-nonzero SSTORE costs 2100 + 2900; two PUSH1 and two PUSH0 cost 10. Transaction gas = 26010. Empty call before creation = 21000. Block totals 103071 and 98061. Both storage variants have zero bloom; the reverting call receipt has status zero only when executed after creation. Compare existing independently constructed secure state/storage tries, transaction and receipt tries, and all retained fields. Four controls build a different valid trie with the opposite slot value and recompute the block header hash, in addition to 16 one-bit commitment mutations. All four positive and 20 negative additions are expected, not yet counted as native passes. Expected total 113 (89 retained + 24).

## Evidence

15 exact, unique source replacements and 21 local byte/inventory/arithmetic/source checks passed. An independent local Python narrow opcode model executed both bytecode sequences: init execution 22123 gas, runtime exactly the intended eight bytes, slot 2 = 42; call execution 5010 gas, empty result, commit 43 for RETURN and restore 42 for REVERT. This is a small synthetic model, not an Ethereum client, not a normative refinement proof. GitHub commit diff read back; no Lean, Lake, gh or Codex in this environment and GitHub DNS unavailable for a local checkout. Existing test-only oracle package lock unchanged. Dynamic oracle, actual native comparisons, retained proofs and runtime exclusions must be checked on hosted CI before counting new native cases. No new theorem or protocol code; no new runtime dependency. Unverified Keccak and secp256k1 opt-ins remain explicitly scoped. No releases or merge.

## Landing

Main 7e814731cd8b4588322f1d1a0fb59ee5a2d82a11 still has failed corpus run 48430103177 and assurance run 48430103360. #1540 remains 105 ahead / 228 behind. No refreshed exact-head Linux factoidal-builds or premerge evidence; shared coordination unavailable. Leave the selected candidate and predecessor branches unchanged. #725/#652 remain open.
