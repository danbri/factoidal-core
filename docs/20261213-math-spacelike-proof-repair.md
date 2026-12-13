# 13 December 2026 — repair MathML frontier proof normalisation

Tracking #1085, #725, #652 and #1592. Parent 978704ea3f387fea7884ab1f7fb4280017b5dff9 (#1672); tree cdbaf4767d427965ea2117c3eb1502e484daa137; original MathLayout blob 939f6bc5a45a0639632b98bec2fb68022805d02c.

The full corpus job https://github.com/danbri/factoidal-core/actions/runs/49143865461/job/151174852702 failed at MathLayout.lean:164:4. The positive and negative goals contain decidable list membership and string equality after simplification, while the grouping hypothesis is still a Boolean expression. The five generated axiom reports from that failed build cannot establish a proof. The six other workflows passed.

This change splits on the two individual propositions before simplification. No definition, theorem statement, guard, protocol source, gate, toolchain or dependency changed. The proof text is the sole source delta (checked by reversing the replacement and comparing the complete source). All five original statements, including compiler replacement equality, remain obligations. The previous model evidence is retained, not a new native result.

An independent Boolean table checked 8 combinations of membership, mpadded equality and child verdict, with 0 differences between the original grouping rule and layer match. Dropping either disjunct or replacing OR with AND was detected in 1, 1, 2 cases respectively. This only checks the local Boolean split, not Lean proof elaboration or the DOM. The previous 29,760 abstract graph comparisons do not constitute a native result.

Pending: exact-head full Lean build, actual #print axioms of all five statements, seven guards, hygiene/claims, compiler replacement reach, recursion gate, native timings and memory (frontier deduplication and diagnostics), full retained regressions, premerge, source-matched Linux build and coordination. The last verified compilation (#1671) has eleven recursion findings. No new reduction is claimed. No local pinned Lean or shared Mac coordination/timing access in this run; no shared dispatch, merge or release.
