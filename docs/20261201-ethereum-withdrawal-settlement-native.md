# Restricted native signed withdrawal settlement (2026-12-01)

Parent #1219 / #725 / #652. Isolated experiment based on #1279 at `2fded17f18382a4998c5ebf875d914fc34d64c20`. Do not change the landing candidate or queue.

The new test mode `--settled-withdrawals-joint` takes the same schema-3 request as the retained empty-only mode. It authenticates the supplied parent anchor and child digest (external anchor, not a consensus verdict), checks the post-Merge constants and withdrawal commitment, executes actual signed bytes, credits the actual settled witness inventory, projects the resulting state from the admitted parent, and checks all final commitments. Missing account data refuses, rather than inventing absence. Recrediting a settled absent account records a storage reset. Balance shape and bounded counts are checked. The old mode and its refusal theorem are retained.

The test-only generator is derived from #1345; CI can use the existing pinned Node Keccak oracle in place of OpenSSL. It must reproduce the previous exact JSON digest. The native check requires the retained transaction-only case, the nonempty case, the two legacy verdicts and eleven refusal controls. The CI gate checks actual axiom reports for the two new statements and native entry symbols along with retained tests. No new package or runtime proof assistant.

This draft is a source implementation for hosted verification: no local Lean/Lake or Git network access; no new native run or axiom pass established at publication. It does not implement EIP-4788, prove normative Ethereum refinement, authenticate the external parent anchor, or constitute full block validity. No merge or release authorised by this draft. The exact-head shared Linux/web gate is separate.
