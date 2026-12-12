# Ordered signed nonce replay — 12 December 2026

Tracking: https://github.com/danbri/factoidal-core/issues/1223#issuecomment-7653722297.
Base 5e87f4745d52f411ab13bc0a1952bf2030beb93e, PR 1644. Actual hosted job 150659185084 (run 48982741156) passed 401 native cases, 1874 comparator mutation controls, 10 process controls and 20 signed-admission axiom reports (propext and Quot.sound). Actual checkout a2d90efb976538dea64e068c3caad1f0816ab089 has no changed paths against the base. Native binary SHA256 0e4b12272c3aa8a7eb51ad30ce1951cdea0ce953d76d2174118d4756ebecfd7b.

## Scope and model

Test-only additions to the existing executable full-Cancun wire path. In each of the 26 positive ordered creation/call configurations, repeat the first exact signed envelope, repeat it with a subsequent typed member 02c0 (valid outer transport, malformed inner envelope), and repeat the second exact signed envelope after both original entries. Recompute transaction trie and header hash using the existing pinned test oracle, keep parent anchor and witness unchanged, and supply matching fuel counts. Expected refusal invalid-sender-nonce at index 1, 1 and 2 respectively, with no partial output. A status-zero transaction still consumes its nonce.

Source obligations: CallTransaction.admit checks the current sender nonce; debitSender increments it before execution; settlement preserves the increment even on reverted execution; TransactionList.advance refreshes the witness from the settled world; SignedTransaction.loop returns the first indexed failure. The tests target the actual combined path, not a separate admission CLI. These are conditional source obligations, not new kernel results or a claim of normative Ethereum refinement.

## Evidence

Script edit 11981bd9f6ad1ca88530ede34e5d66eb00915a9f; blob 94a3fb4a15b83124a3630d3c7175aadbd0e45a77. Exact readback, four reversible source replacements, and isolated JavaScript function-body syntax parse passed. Independent abstract nonce-cursor diagnostic: 78 comparisons, three mutants detected (no nonce increment: 78; reset on REVERT: 4; eager later malformed envelope: 26). This is not a native or dynamic trie-oracle run. Retain all 401 earlier cases, add 78, expect 479. No local Lean compiler or shared build-owner coordination in this environment. Hosted verification required. No runtime, protocol, proof, dependency or gate changes. Landing candidate 1629 remains unchanged; no merge or release.
