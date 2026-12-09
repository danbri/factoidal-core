# RLP validation fuel — development proof candidate, 9 December 2026

Issue https://github.com/danbri/factoidal-core/issues/1043, parent #1540 exact `c3bc2ea334984ffab604baad33bf0f2cb88b6689`.
Source-only proof candidate for hosted checking. No runtime decision or resource limit changed. Actual parser definitions and all existing selected statements and print reports retained; only the active source blob pin changes from `973a0360d2806707e828dfaa2af406dbc86b3b95` to `58d08fa079e37e278bdf78b30ae9497f6e2d5c11`. The three additional public claims are not entered in the selected inventory before actual compiler evidence.

The measure sums max(1, stop-start) over pending ranges, including malformed empty/reversed ranges. Each successful scalar/list step strictly reduces the measure, using concrete list-prefix and header-bounds lemmas. The exact-verdict theorem compares two sufficient fuels on arbitrary initial stacks; the whole-input corollary covers the existing size+1 budget. These are not grammar refinement, physical memory or elapsed-time bounds.

Development arithmetic model: 18,768 sibling cases including arbitrary retained-tail work, 12,240 nested-child cases, 78,829 excluded geometries and three detected mutations (prefix reuse, sibling duplication, zero work for empty range). Previous independent validation oracle evidence: https://github.com/danbri/factoidal-core/issues/1043#issuecomment-7535431283. No new native or kernel test executed locally. Dedicated CI checks actual elaboration, three print reports and six closed execution guards, in addition to existing witness/native/ledger workflows. No new implementation dependency, release or gate waiver.

## Compiler repair, 9 December 2026

The first dedicated proof run failed at two `split` tactics below local lets (https://github.com/danbri/factoidal-core/actions/runs/48217743104/job/148009811145). The repair changes only the two proof-local unfolding tactics to `dsimp only` before splitting. Source blob `3408d214229ea604740c8b89317e3ea9eb33df0c`; previous source blob `58d08fa079e37e278bdf78b30ae9497f6e2d5c11`. The actual parser, the three statement signatures, guards, and selected claim inventory are unchanged. The old proof run is failed evidence, not a theorem pass. Fresh hosted elaboration and axiom reports are required.
