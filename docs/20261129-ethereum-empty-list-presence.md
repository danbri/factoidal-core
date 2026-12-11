# Authenticated account presence in zero-entry signed lists — 2026-11-29

Tracking #1174, #652, #725. Base: 957f41a505946fff9b64a8e98a8f6fb1e905e318 (verified #1258). Source candidate, fresh compiler/native evidence required.

EIP-161 liveness is not account presence. A zero-user-transaction list performs no user touches. The signed adapter may admit present-empty accounts only when the raw list is empty; header fee checks, gas/blob totals, inventory/resource checks and parent-state authentication remain. The sparse projector may retain an existing present empty leaf but not insert or delete it under the restricted profile. The decoded and nonempty signed paths retain their refusal until rollback-aware lifecycle tracking is implemented.

The locked test-only full-trie oracle checks four cases, including unopened and opened storage, a proved absent account and an opaque sibling. Independent Python root pins distinguish the existing account from the globally pruned state. Sixteen controls challenge admission, declared gas and the nonempty guard. Existing retained suites are unchanged. Two new local model/executable statements require actual axiom output; historical selected claim records stay intact. This is not a complete block transition, withdrawal/system processing, canonical-chain authentication or full EIP-161 refinement. No new dependency or runtime proof engine.
