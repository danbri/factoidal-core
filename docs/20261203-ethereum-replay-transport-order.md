# Ordered replay JSON refusal (2026-12-03)

[Issue 1373](https://github.com/danbri/factoidal-core/issues/1373) advances the
replay transport after [PR 1372](https://github.com/danbri/factoidal-core/pull/1372),
verified at `42694533e0618bf3b16cea2345a574446f69ca13`.

The previous test CLI decoded every row before invoking the Lean replay function.
A malformed later row returned an unindexed transport error before earlier
block execution could report its own refusal. The updated CLI decodes the maximal
valid prefix, calls the unchanged replay function once on that prefix, and
returns its first execution failure if present. If the prefix succeeds, a
subsequent row decoding failure yields an indexed `replay-input-refused`
with nested `indeterminate`; no successful prefix commitment is returned.
The empty-prefix failure needs no execution. This is JSON transport policy,
not a consensus validity decision. Top-level JSON syntax, envelope and whole
batch resource checks remain prior to row admission.

The native comparator adds five controls using the retained state-changing
fixture: missing block bytes at index 1 after a valid first block, missing
bytes at index 0, oversized transaction-fuel array at index 1, and earlier
block-hash refusal before each of the two invalid rows. Existing native
comparisons and proof/runtime gates remain intact. The actual Lean protocol
functions and proof statements are unchanged; no additional theorem claim is
made about the CLI. Hosted kernel/native execution is required for new evidence.

No new dependency or release. Initial anchor and unverified crypto opt-ins
remain explicit. This is not a network or historical replay milestone.
