# Ordered created-slot clearing and refund rollback — 11 December 2026

Parent #1223 / #725 / #652. Source-pinned successor to #1621 at 07d2d9333cfdfad758252baf5df7329c3c109aab. All 18 parent workflows passed, including full Lean corpus https://github.com/danbri/factoidal-core/actions/runs/48770077980/job/149931645435. Model recorded before code in #1223 comment 7621401228.

## Observable model

The same authenticated absent creation target and two independently recovered signed envelopes are used in both orders. Initcode stores 42 in slot 2 and deploys seven bytes, 5f6002555f5ff3 (clear then RETURN) or 5f6002555f5ffd (clear then REVERT). Correct successful poststate omits the slot leaf; on REVERT or call before creation it retains 42. EIP-2200/2929/3529: cold clean nonzero-to-zero write costs 5000, refund 4800 (below one fifth of 26009); REVERT discards refund and write. Creation gas 76845; successful call charged 21209; reverted call 26009; call before creation 21000. Block totals respectively 98054, 102854, 97845. Compare secure state/storage roots, ordered receipt/transaction roots and fee balances using the retained test-only oracles. Four coherent alternate state roots toggle slot presence; 16 one-bit commitment controls; one coherent incorrect cumulative receipt gas omits the earned refund, with recomputed header hash. Expected 138 total native cases, 113 retained + 25; not yet observed. The theorem obligation remains a refinement from the selected execution journal and refund to actual authenticated cursor and settled receipt/fees; not proved by these tests.

## Evidence

Comparator commit ccc4463dafb649077971041c12332490eb0d7461, blob 778975385f3b6e23e3e5ce9ac94fee085dd93900, source read back. Fifteen unique exact replacements. Independent small V8 bytecode model executed both init/runtime variants and 33 assertions passed (includes opcode operand checks, memory return, journal rollback, refund, fees and case inventory). The model is restricted to the instructions exercised; no normative refinement or native Lean pass claimed. Existing pinned oracle packages unchanged; no protocol or theorem source changes, no new runtime dependencies. Hosted dynamic oracle, native tests, proof and linkage checks required before counting additions. The Keccak/secp opt-ins remain scoped and unverified. No local Lean or shared Mac coordination access.

## Landing

Main 7e814731cd8b4588322f1d1a0fb59ee5a2d82a11 still has failed corpus https://github.com/danbri/factoidal-core/actions/runs/48430103177 and assurance https://github.com/danbri/factoidal-core/actions/runs/48430103360. #1540 remains 105 ahead / 228 behind. No exact-current-head Linux factoidal-builds or premerge evidence and no shared coordination access; leave landing branches unchanged. No merge or release.
