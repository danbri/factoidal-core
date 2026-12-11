# 3 December 2026 — state-changing Cancun replay test

Issue #1371; base #1370 b88fa8303c150787260180813e5a669e6ac43d2e. Test-only continuation; no changes to the Lean runtime or proof statements.

The first block reuses the signed transaction and exact EIP-4788 bytecode from the retained replacement case. The second block inserts two new ring-buffer slots and credits a 4 Gwei withdrawal. The third block has neither transactions nor withdrawals, but inserts two further ring-buffer slots. Every block has a different expected state root. Full test-oracle trie reconstruction makes the next block's proofs against the preceding computed root. The two successor blocks carry 2/1 account witnesses and 5/7 storage witnesses. The independent oracle checks missing and tampered witness roots.

Local Python fixture generation ran twice with OpenSSL 3.5.5 Keccak; byte-identical output SHA256 26d25d0689bbc71ed45c046b381acfd732ed083f95b19fdd856f588f1c66f437. Expected state roots in order:
- c6101679e74b55c2c6e97943022aa192af856c6bee7ec2fcc6c4d7a90e15ffc9
- d31d3589db74eeae7e1d97e5aa8c29e3d355d1125deafdc201e9db36d44bf689
- 884a779748018cbf59caaf2c7c9bb6d894ba82e6e57d59d4299454466324cf4a

Local generator blob 5be6d59bf6b845a64fbc946dafb46b96996064dc; retained input generator blobs 86dbc59ae6aada961202fc9bc03d76ff95ec61ad and 955bc43b9298c29764c3171161284d7036d388d8. Existing pinned Node test oracle remains in CI. Native test gate adds three standalone comparisons, three replay prefix comparisons and four refusal controls (stale witness, missing slot, changed withdrawal, skipped third prelude). Native and axiom results pending. No new protocol code, dependency or theorem; the existing proof trace and executable are tested, not independently refined to full Ethereum semantics. Synthetic chain, externally supplied anchor; no canonical history claim. No release or landing queue change.
