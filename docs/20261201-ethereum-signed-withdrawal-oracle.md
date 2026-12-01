# Retained signed transaction followed by EIP-4895 withdrawals — 2026-12-01

Parent #1219 / #725 / #652; test-only successor to #1343 at ab4f6e899ba8f5a07947ed3001336bcc0f778105. The previous four synthetic withdrawal witnesses are retained unchanged. This case uses the exact raw signed type-3 single-blobhash envelope in the 2026-11-24 retained list-execution evidence, rather than inventing an intermediate state. Source reference: #1279 candidate 2fded17f18382a4998c5ebf875d914fc34d64c20, evm-cleanroom/evidence/2026-11-24-transaction-list/list-execution.json and scripts/witness/transaction-lists.mjs. The latter pins the retained evidence SHA256 ff3e56deaec8c8ff4cb99725f8d8283565a0e0fcf1c4fed175596faba5a3f484.

Run with Python 3 and OpenSSL 3.5.5:
```sh
python3 formal/lean4/evm-cleanroom/scripts/witness/signed-withdrawal-oracle.py
```
Locally executed exact script SHA256 bb88f767000820eb1fdfbd6fcb31a828724cfcc71ca8d346addd3f7b0271a05e, Git blob e1397393a8737650e07118154dafda98e81c81a7, stdout SHA256 9a938f38fb55936c85c678537cf26102272693a0b40acb59b282e8551eb6e1cc. Exit 0. Independent fixed-case arithmetic and trie encoding reproduce three retained transaction, receipt and transaction-only state roots. No EVM execution or signature recovery in this oracle; gas used and actual signature/sender relationship come from the retained case, whose dated Geth/EthereumJS comparisons were not rerun. The hash implementation is test-only OpenSSL.

| Commitment | Hex |
|---|---|
| Parent state | 9981a41197774c60e21c050ff425b1805f8e95a7e52cda492154f09016be0617 |
| Signed transactions | 5aff3e9f790dba52062ba51fb072ee57d7332896e7d8a2ef311a6d41c2965658 |
| Typed receipts | dec17d695276a539a45b6b6383002c6083718659d264a0b7eea781c6e82b2f3c |
| Transaction-only state | 3323b2020e8d92a2a28cc32a4b5d3a686cfc8f8cdf07760151aff9bdb2c2854a |
| Withdrawals | eee72f1048e05a8d02fef6d12a4f2d89eb0dc1614c962e29cd6340132e92b3e1 |
| Settled state | ccc68a82b20fff429004c04cf125d17f89961e5521397982a56f94fd9426c9e6 |

Credits target the actual transaction sender and the contract whose storage the transaction changed, twice, plus an initially absent zero address with the maximum uint64 Gwei amount. Nonce and changed storage survive; balance conservation is checked. Three incorrect state-root variants (wrong unit, credit original instead of post-transaction state, skip repeated recipient) and one reordered body are distinguishable. Reversing credits preserves the final state but changes the ordered body root. The typed receipt and bloom remain transaction-derived.

Future executable obligation: augment the retained signed request with the authenticated absence proof for address zero (do not change the original parent root), then feed the accepted signed result into the bounded ordered credit fold before SparseSettlement.project and the final state-root comparison. The old empty-withdrawal mode is preserved. A missing recipient must be unavailable; no partial root. Still need actual Lean implementation, native build and axiom reports, retained tests and independent fresh native comparison. EIP-4788, canonical consensus inputs and full block validation remain open. This is not a full signed-plus-withdrawal request or an executed Lean test. No runtime dependency, landing selection, merge or release.
