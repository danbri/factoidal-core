# Two consecutive serialized Cancun blocks — 2 December 2026

Issue #1366, based on #1362 repair 6d7deaf5c82219be7835785b7d89415b9e819c43.
The native test entry schema 8 takes a first and second serialized block and fresh witness inventories. Only the first external parent header and expected hash are read. The second execution receives the first admitted header bytes and its already checked declared digest. Its admitted parent state root must equal the first computed state root. The result includes both actual execution equations. No intermediate result is exported on second failure. Transport admission of both bounded requests precedes execution.

One new source-linked theorem, mandatory actual axiom report and native entry symbol. Test-only independent trie/fee generator builds an empty successor to the retained signed no-code block. One full pair, one conflicting second-parent control and four refusal controls are required alongside all existing tests. No canonical chain or complete protocol claim. Runtime assumptions and Keccak/secp opt-ins unchanged. No new imports or implementation dependency. Local Lean unavailable; native/axiom/differential CI pending.
