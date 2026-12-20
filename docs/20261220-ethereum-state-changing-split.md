# State-changing serialized replay split checks — 20 December 2026

Scope: https://github.com/danbri/factoidal-core/issues/1369#issuecomment-7886297118 .
Base `bb1ed4456acadebeef3c0bff062b7390349f4d7e` (#1708), previous native-qualified test source `fb4fbef0ebf7899b5081bdf19001e20f4dab6607`.

Use the retained independent fixture generators and the same schema-9 native executable. For the two splits in the three-block ring-buffer wrap/delete fixture and the split in the two-signed-block fixture, check both prefix and suffix against independent fixture header commitments. The suffix anchor is the fixture's exact previous header and digest, checked by the prefix result. All three boundary roots differ from their predecessors. Four mutations (three stale account witnesses and one wrong signed nonce) must refuse in both full and suffix replay; require exact equality of nested refusal details, with outer block index rebased to zero. The known wrong nonce must retain transaction index zero.

Expected new native comparisons: six successes and eight refusals. Actual native qualification pending. Existing workflow, runtime, dependency, proof inventory and fixture generators unchanged. V8 syntax and reverse-edit checks passed; two synthetic helper scenarios accepted and 16 falsification controls rejected (wrong prefix or suffix commitment, suffix count, outer index, nested reason, leaked root, inner transaction index, or acceptance). 60 mock invocations, not native execution. No new theorem, canonical anchor authentication or normative refinement claim. Local Lean and Git network unavailable; no shared build dispatch or landing change.

The test invokes the existing explicit unverified Keccak/secp256k1 opt-in boundary. Existing proof claims remain scoped.