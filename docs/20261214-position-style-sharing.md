# Share positioning-style enum updates

Tracking: https://github.com/danbri/factoidal-core/issues/1085 (Ethereum landing).
Integration: https://github.com/danbri/factoidal-core/pull/1694 (shared build repairs).

This browser-size repair follows the two measured
[computed-style steps](20261214-style-record-sharing.md). Its baseline is
`ba364a780e54a1d49520171d3b65b8d7ffb0816d`. It makes no new Ethereum
conformance claim.

## Change and refinement

`Rendering.BoxPosition` defines the 39-field `CSS.PositionStyle` record.
Its setter repeated the whole record construction across alternatives for
seven enum fields. Seven private, typed `@[noinline]` helpers now share
those updates: `withPosition`, `withFloat`, `withClear`, `withListStyle`,
`withLineBreak`, `withTextTransform` and `withWritingMode`.

Exactly 42 source expressions use the helpers. Parsing, reset values,
inherited identity returns, aliases, custom list-style fallback and refusal
branches remain unchanged. Independent reverse-normalisation reconstructs
the original file byte for byte. All 61 existing guards are unchanged.

Each helper has an unconditional `rfl` equality, named after the helper
with an `_eq` suffix in the private `PositionStyle` namespace. All seven
compile and their `#print axioms` reports are empty. These are exact Lean
record-update refinements; the compiler and runtime remain trusted.

Source SHA-256 values:

- Baseline: `df3ae2190a863e04afba524e083e546a0cb9e15a6d26a5f72d629e6e0ebe928c`.
- Candidate: `a54a5e9797b840dc37e64675673ae5b2aec9ac4a79b0cd6c4539cd81be976046`.

The canonical candidate module build passes in 12.0 seconds, including the
61 guards and seven new equalities. An isolated compilation of the original
source with the same common imports reproduces its saved C byte for byte.

## Measured code size

The comparison uses pinned Lean 4.33.1. Native objects use
`-O3 -DNDEBUG -DLEAN_EXPORTING`; Wasm objects use Emscripten 6.0.8 and the
builder's `-O2 -DNDEBUG -DLEAN_EMSCRIPTEN -fwasm-exceptions`, verified
runtime headers and mandatory Nat-literal rewrite/check. Optimisation
settings and browser size budgets are unchanged.

| Component | Baseline, bytes | Candidate, bytes | Reduction, bytes |
|---|---:|---:|---:|
| Generated C | 1,469,732 | 1,219,505 | 250,227 |
| Native `.text` | 264,726 | 207,560 | 57,166 |
| Wasm object CODE | 307,491 | 236,006 | 71,485 |
| Wasm object DATA | 14,156 | 14,156 | 0 |

Generated-C review confirms 42 calls to the seven helpers. Full record
construction sites in `PositionStyle.set` fall from 70 to 28; the whole
module falls from 82 to 47, including the seven shared helper bodies.
These count static code sites, not runtime allocations. The helpers
preserve the existing exclusive-object reuse path and all other fields.

Together with the two computed-style steps, measured Wasm object CODE
falls by **610,120 bytes**. This is before final linking and `wasm-opt`;
it does not establish the final browser raw or Brotli size.

## Behaviour and runtime

Both native binaries link the identical harness object and 86 identical
common objects, interchanging only BoxPosition. Inspection confirms that
the harness and the common `CSS.applyDeclaration` caller reach the public
setter, rather than an old inlined copy.

All **444 full-record comparison rows** and **75 explicit expectations**
pass in each variant. The 1,161,211-byte outputs are identical, SHA-256
`99a454986f54b5bb3218506cadedf393d079d1657928cb93af12f5ceb0ab9d12`.
They cover all edited alternatives, resets, aliases, invalid values,
unchanged inset/counter paths and three seeds. Rich seeds assign all 39
fields, including the four counter collections omitted by the existing
`PositionStyle.same` predicate. Full record output is supplemented by
float-bit checks for signed zero and NaN payloads.

Three alternating process pairs were measured per workload, after one
warmup per variant. Builds were paused. Results are consumed inside the
timed interval; formatting and checksums follow the stop clock.

| Workload | Calls | Baseline median (range), ms | Candidate median (range), ms |
|---|---:|---:|---:|
| Chained enum updates | 200,000 | 926.024 (810.544–937.203) | 820.229 (816.189–827.044) |
| Retained shared input/results | 50,000 | 235.164 (224.478–253.593) | 235.891 (218.876–249.289) |
| Unchanged inset control | 200,000 | 3,536.034 (3,475.782–4,228.719) | 3,557.984 (3,555.735–3,601.425) |

All 18 timed runs and six warmups pass with matching checksums. Shared-input
and inset medians are effectively flat within the observed ranges. The
chained median improves, but three process pairs do not establish a general
speed gain or browser p95/p99 latency. Shared-input peak RSS is about
52 MiB in both variants; these measurements support no memory-saving claim.

The checks retain a 4 GiB per-process address-space cap and 4 GiB free-disk
floor. Lake uses one worker and 16 MiB stacks; this module's compiler uses
one worker and 128 MiB stacks. Native measurements ran under a separate
600-second guard and finished in 84.1 seconds.

## Evidence and remaining gates

The evidence bundle contains `box-position-validation-ba364a/` and
`box-position-independent-review-20261214/`, including the exact commands,
source/object hashes, axiom output, complete golden output and every timed
sample. The corrected harness source SHA-256 is
`7603f2e60f6566fd3c5d0349ebd8c5fe2dbfc20bf940ff2c101f06480c6c70ea`.
The consolidated report SHA-256 is
`b0bb36e51bcd8b704334c0c304029a815a18c4c1e1be4d47f3364d199369ca0d`;
the timing report SHA-256 is
`9d2004acffecd75d0de7f1e25845e8a7db46cb3caf255a9d9a457d840d03a096`.

Two scratch harness syntax/name-resolution errors and a scratch driver's
zero-rewrite output-path error were corrected before these passing runs.
Their failed receipts remain in the evidence. No production expectation,
proof, compiler optimisation or gate was weakened.

Final linked raw/Brotli measurements, the required rendering comparisons,
premerge checks and exact-head hosted landing gates remain. This local
component comparison does not replace them. No merge or release is part of
this checkpoint.
