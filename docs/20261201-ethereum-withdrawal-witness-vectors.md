# Withdrawal recipient witnesses (2026-12-01)

Test-only continuation of #1342 for #1219, #725 and #652. New isolated branch based on released head `af3b1e3e446e84c65a72185ab00a1018518efe6a`; no changes to #1279 or the landing queue.

Run from the repository root:

```sh
python3 formal/lean4/evm-cleanroom/scripts/witness/withdrawal-witness-vectors.py > /tmp/withdrawal-witness-vectors.json
```

Locally executed with Python and OpenSSL 3.5.5. Exact script Git blob `ea797baaf4dc2b3615e6b684e0ad8852f6cf6b50`, SHA-256 `ba19ed339e7662f9c6f1fb33188f1945e9380ded60553b4da71775b12ddf6850`. Output SHA-256 `f35761366e7b17d7e69b032e73d0158d5104dc593751b5acb31ce9eb1561c0e8`. Published script read back with identical blob.

- Four fixed-topology state roots reproduce the previously published full-trie oracle results.
- 9 account membership, 3 authenticated account nonmembership, and 4 storage membership checks passed against the serialized RLP paths and roots.
- 24 falsification controls (six per snapshot) fail to produce a membership or absence verdict: missing leaf, missing root, changed leaf bytes, changed root, unopened D requested using A path, and C path substituted for A.
- Unrelated D's leaf is omitted from every emitted proof bag, while its hash remains in the authenticated parent branch. A's code and slot-7 value are retained. B's absence after hypothetical transaction deletion is independently checked, as is C's prior absence.
- JSON account entries use the fields accepted by the actual OrderedCommitmentTestCLI at candidate `2fded17f18382a4998c5ebf875d914fc34d64c20` (decimal address and slot strings, hex code and account/storage proofs). The output is not yet a complete header/transaction request.

The fixture verifier is a restricted test-only RLP/path reader for these fixed hashed-child paths. It is not a general Ethereum proof verifier, a second client, an execution oracle for runtime, or a proof of Lean behaviour. Both fixture tools share OpenSSL Keccak; no runtime dependency is introduced. The post-transaction snapshot remains hypothetical, not an actual signed execution. No Lean compiler or native binary available locally, no new theorem or axiom report. Next obligation: use these witness inputs in the compiled settlement path with a genuine signed transaction changing the same recipient, retain all existing native and proof gates, and ensure missing witness data remains unavailable rather than protocol-invalid. EIP-4788 and independent CL authentication remain open.

The existing #1342 evidence is preserved unchanged. This successor is a test-only draft, not a selection for landing or release.
