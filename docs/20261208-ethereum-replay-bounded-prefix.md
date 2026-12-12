# Bounded replay entry inspection (2026-12-08)

Issue #1369, parent #725/#652. Candidate based on exact #1484 head `30e2282deb68c85ef38ffb055a66e64d8bb1289c`.
The previous pure replay entry traverses the complete input list to reject oversized lists. The replacement uses the existing repository-owned bounded-prefix predicate; it checks at most 17 cons cells before refusing an oversized list. The replay executor, arguments, output type, all error constructors, initial cursor and fixed 16-block policy remain unchanged.

Candidate statements: `EVMCleanroom.BeaconRootsPrelude.replay_count_fits` (predicate equivalence) and `EVMCleanroom.BeaconRootsPrelude.replay_entry_equiv` (whole-entry equality); the existing `replay_limit` statement is retained. The ordered workflow now requires both new actual axiom reports in addition to all prior checks. Source pins for the old prelude and unchanged TransactionList are `2ea1952eae735b6f6aec63be31a53d4a7914e5a1` and `d86170254efd8bf7edf95f7b491f462fdcae4237`.

Development evidence: exact source reverse-edit and workflow reverse-edit checks passed. Fresh independent linked-list model: 8385 predicate comparisons, 129 entry comparisons, four boundary/branch controls; oversized 250,000-cell list versus 17 inspected cons cells. These are model inspection counts, not native timings or kernel evidence. Reproduction and initial model: #1369 comment 7527973165.

Local Lean, Git checkout, shared build and coordination access are unavailable. This is a source-only isolated draft for hosted verification, not a passing native or proof checkpoint. No new imports, dependencies, protocol validity change, release, merge or gate waiver. Existing exact landing candidate is retained. Required: actual Lean compilation and axiom output, native ordered replay regressions, retained gates and shared landing checks. The compiler/runtime trust remains explicit.
