# 13 December 2026 — remove three pending matrix row traversals

Landing #1085, Ethereum acceptance #725/#652; Math #1593/#1594. Cumulative isolated successor to #1659, not a second independent landing. Main 7e814731cd8b4588322f1d1a0fb59ee5a2d82a11; parent 80ff69319d8455d3712f3a3f5ed437c1838cc230. Hosted job https://github.com/danbri/factoidal-core/actions/runs/49069246530/job/150938723964 compiled all three simplifyRows theorems with propext, Classical.choice, Quot.sound and reduced recursion findings from 17 to 16. Downstream regression steps skipped; no passing corpus gate.

Change the actual matrix arms of subst, diff and expandE to the same ordered List.map pattern already compiled for simplify. Move their public row functions outside the mutual definitions and use the identical map. Nine source-connected theorem candidates preserve nil, cons and exact foldr equations. Three closed matrix guards exercise the actual entry points with empty and repeated entries. These are traversal refinements only, not normative mathematical correctness or a bound on nested expression traversal.

Source pins (old blob -> new blob; source commit):
- Subst.lean: 2e79334ae1032c4a67fa879f674afc2b9dc4a5b8 -> 3916f2636079819a10ee3a588c843419d06d0cb0; 1fef78f4d5bc754b0366d7d33f5ff020a96d5cd7.
- Diff.lean: e62d504c0d518ae1eecc16789aeac07849539b55 -> 37dc1a09a0d099f06775aab172da2f2d8e60657b; 77d9e90d9f7cf4548a6edc9ed36df863c69bd2c9.
- Expand.lean: 66caa6431ce2c99e6e8a1cb8f5ba994f215b184a -> 2b00292526e2acc978233a0a0c96180120b61617; 0e27102af5fb87512c9b095b364ddcd510d64563.

Independent abstract traversal diagnostic in JavaScript: all 65,641 matrices of up to 3 rows of up to 3 entries from {0,1,2}, for each of three mappers (replace 0 by 7; map 0 to 1 and other values to 0; add 1). Compare explicit recursive row-list traversal to map using exact ordered nested-list equality. All 196,923 comparisons pass. Reverse rows / drop empty rows / deduplicate output rows mutations detected respectively in 63,960 / 4,761 / 4,760 cases for substitution and expansion each, and 59,204 / 4,761 / 17,236 for differentiation. These mappers are abstract diagnostic functions, not a JS implementation of the actual CAS or a native benchmark.

Claim recorded before edits: #1085 comment 7667179490. No new imports or dependencies, compiler changes, gate edits or Ethereum source changes. No local Lean/lake, shared Mac coordination log or subagent executable available. New source and theorem candidates require hosted compilation, actual axiom output and compiled recursion audit showing removed findings and no new findings. Do not count model comparisons as kernel or native verification. No merge or release; exact-head Linux build, premerge and coordination remain mandatory. Ethereum PR #1657 remains unchanged.


## 13 December — hosted result and recovery

The historical section above describes the attempted #1660 head, not the recovered implementation. The actual full-corpus job https://github.com/danbri/factoidal-core/actions/runs/49075043833/job/150956992507 checked out merge efcdcdb2 (zero changed paths against 5674ad18afe7ce7af9ba0586bd3910b33326df7f). It compiled Subst and Expand, including their matrix guards, and printed:
- L4Factoidal.Math.substRows_nil, substRows_cons, substRows_eq_foldr: [propext, Quot.sound] each.
- L4Factoidal.Math.expandRows_nil, expandRows_cons, expandRows_eq_foldr: [propext, Classical.choice, Quot.sound] each.

Diff.lean:47:4 failed termination inference for the diff/diffProd/diffList mutual block. In particular Lean reported insufficient parameters at the higher-order recursive application diffList x. The full build failed; the recursion gate and retained subsequent regressions were skipped. The three differentiation theorem candidates and its guard are not checked evidence. Last observed recursion count remains 16 from #1659; do not count the two compiled module changes as removed findings until the full compiled audit runs.

Scoped recovery claim: #1085 comment 7667912536. Commit 64b551a6d7290d7862496390fb35c8be4fd596ad restores Diff.lean exactly to blob e62d504c0d518ae1eecc16789aeac07849539b55 from the last compiling #1659, preserving the failed attempt in the ancestry. Comparison to #1660 has precisely one implementation path changed. Subst and Expand changes retained. No new theorem or protocol claim in the recovery. Future differentiation work needs an explicit decreasing argument for the nested traversal and product-rule suffix, plus actual matrix-arm refinement. No gate or allowlist modification. Fresh full-corpus verification required; exact-head Linux, premerge and shared coordination remain outstanding. No timings or local Lean build available.
