# Replay commitment matrix — 13 December 2026

Parent #1654, `79e173c27705dd8a4efa2abb33f0dac48f14e9ef`; issue #1369 comment 7663334498 (model recorded before edits). Prior actual native job 150855381646 passed 747/747 ordered serialized cases and 31 parent-link scenarios; actual test-merge 4abb68f5efe80346e0ffb3f7acbf4ebc062971f4 has zero file differences to parent head.

For each of the sixteen independently constructed bounded replay rows, flip a bit in the serialized stateRoot or withdrawalsRoot and recompute the declared child hash using the existing test-only Keccak/RLP oracle. Preserve body and witness; require exact first indexed refusal, including nested reason, without prefix commitments. The comparator passed 32 synthetic mock comparisons and rejected six deliberately altered verdicts (status, index, reason, extra root, silent success, indeterminate nested status). Reverse edit restores the original comparator. Mock comparisons do not execute Lean. Fresh hosted native verification remains required.

No production code, Lean theorem, dependency, runtime or gate changes. Existing replay_source and replay_entry_equiv remain the source linkage, not normative Ethereum refinement. Main candidate #1629 unchanged; exact Linux build, premerge, compiled recursion and shared coordination remain blocked. No merge or release.
