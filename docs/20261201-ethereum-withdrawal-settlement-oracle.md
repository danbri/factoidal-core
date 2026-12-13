# Withdrawal settlement test vectors (2026-12-01)

Under #1219, #725 and #652. Test-only preparatory work while the exact Linux landing gate is outstanding. No client implementation or proof-engine dependency, no runtime use of Python or OpenSSL, no landing queue change.

Run from the repository root: `python3 formal/lean4/evm-cleanroom/scripts/witness/withdrawal-settlement-oracle.py` with OpenSSL 3.5.5 (Keccak-256). Local execution of exact script blob `df4fd89fd48894ee90447af41a989ef0bdfbbd01`, SHA-256 `2c43920e2128b3f38820938eb38f40505d51b82c75f94f1e6021e19042f1958d` passed. Three retained nonempty withdrawal-root known answers and the empty trie root pass. Four fixed-shape state-root cross-checks pass against the generic full-trie builder; both share the local RLP encoder and OpenSSL hash. This is not a second reference client.

Synthetic initial state: A=`00` followed by 19 bytes of `12`, nonce 3, 123 Wei, code `60006000fd`, storage slot 7 = 42; B=20 bytes of `34`, nonce 0, 2 Wei, empty code/storage; C=zero address initially absent; D=20 bytes of `ab`, nonce 8, 99 Wei, empty code/storage, unrelated and to be unopened in the sparse test. Four withdrawals in sequence: (127,128,A,1), (128,129,C,2), (129,130,A,3), (130,131,B,18446744073709551615), amounts in Gwei. A retains nonce, code and storage; C is created; B receives the full uint64 amount scaled to Wei; D stays unchanged. A second hypothetical post-transaction snapshot changes A nonce/balance to 4/100 and removes B; the same withdrawals must use that state, recreating B. This is a synthetic snapshot, not a claim of signed execution or valid consensus withdrawals.

| Test | Expected digest (hex) |
| --- | --- |
| Initial state | 8ca19d6bcb94bf003dcc15831742d784fd0a3404e4ac2415df3ddf823cc7f150 |
| Withdrawals | 3dfe5a8951d280df3f0cdda6a1012c07f3a8e66052124d24688941867cd5c218 |
| Settled state | f69f8cdf82e01b46fa18c60787f8d9cb7101587a7c3cea978b891271cc748235 |
| Hypothetical post-transaction state | a096aca8f1eb733a3f381633d728879f7b81566ffa300329089c54c0755cd725 |
| Post-transaction then withdrawals | 218b323d453d99c623ce1bbe027040f2b483931130d141e16a6a0a10dcf21f14 |
| Wrong Wei conversion | fefa1314088032bbdd1f9e1307bc86bf75d1792f508e275c9422a4e115da8eb1 |
| Overwrite rather than add | 834ad9cc8a9eb172220cf65fce29d1b6e2538a84f26b5a3201e5a9cddb947b29 |
| Clear code/storage | 655e5b10c5c20518100b60fa408a495ad6c08c2bc494781ff286323bf56779dd |
| Drop unopened account D | e40babcaceff871d8013a3e6d5c73e7546a9ec3b853db1aeb041117fd49b5676 |
| Skip repeated recipient | d36f38d191a4c94dbae2127b0603e2af9c7ec745a102c9c8cba865c88ebb1e51 |
| Reverse withdrawal body | 468ad239205d61d8b6a0c3f65e24d39999169aba2835a82edb9f2e9bf5dcaedc |
| Global index used as trie key | 65d2e7cf88a13d15d6144c95465abf26cff80479d27c7b864805caae3a1683a1 |

Seven mutation digests differ from the correct commitment; reversing the list changes its body root but not the settled state root. A's storage root is 77d0ab3d39d51d39dd9870f6b474e1dd4a06510b42f54b2336c1996f0f3c4846. Final balances A 4000000123, B 18446744073709551615000000002, C 2000000000 and D 99 Wei.

Next executable obligation: in a separately owned Lean implementation, consume actual authenticated signed settlement, then perform EIP-4895 credits before comparing the child state commitment. Do not use the existing `JointCommitments.run` as a precondition for nonempty withdrawals: it already compares the transaction-only state root. Preserve receipt/transaction/bloom commitments from that same signed execution. Construct membership/absence witnesses in the existing test-only oracle, cover the unavailable/missing recipient witness, late failure, repeated recipient, retained nonce/code/storage and unopened D, and add a genuine signed transaction case where its balance change and withdrawal affect the same account. No partial commitment on refusal. Full block prelude (including EIP-4788), consensus-authenticated withdrawals and normative refinement remain open. No new Lean theorem or native pass is claimed here.

Normative source: https://eips.ethereum.org/EIPS/eip-4895 (state transition and body commitment).
