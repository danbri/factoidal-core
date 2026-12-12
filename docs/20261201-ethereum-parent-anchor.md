# Expected parent execution hash for restricted signed execution — 2026-12-01

Issue [1219](https://github.com/danbri/factoidal-core/issues/1219). Base fa1e0f02a57d8828903e4024edde1ad8ccc4a364.
The old test-only block-hash entry checks an internally consistent pair of supplied headers. It does not compare the parent to a separately supplied anchor.
The new --parent-bound-joint test entry takes expectedParentHash (exactly 32 bytes), checks canonical parent RLP and repository Keccak before entering the existing child hash/signed execution/sparse state/commitments path. A mismatch is an anchor refusal, not a universal protocol-invalid verdict. No reference client participates at runtime. The parent digest is computed an additional time in this wrapper; no performance improvement is claimed.

Selected theorems: JointCommitments.parentBound_checked_source, parentBound_width_refused, parentBound_mismatch_refused. These are executable linkage/refusal statements, not normative cryptographic refinement. The existing Keccak and secp256k1 acceptance parameters remain explicit. The expected parent hash is supplied by the caller; authenticating it from consensus is still open. EIP-4788, withdrawals, full Prague/Fulu and network interoperability are not established.

Planned hosted verification: actual axiom reports and native symbol audit; retain all 36 signed lists/344 occurrences and existing negative controls. Added 4 positive anchored cases, 10 anchor refusals, 3 downstream refusals, 2 unanchored substitution controls. No passing result is claimed until the native job finishes. Local Git DNS and Lean unavailable.
