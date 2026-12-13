# 13 December 2026 — matrix occurrence row traversal
Tracks #1085, #1593, #725, #652. Base #1663 549d678e9e581feefd5157b5c8a07064f78143d9; old Solve blob 3f7c83b62b3245a12a10f102a1deef7fafcb0297.
The predecessor hosted full corpus job 151003718843 (run 49089870469) compiled the four exprKey row theorems, each [propext, Quot.sound]. Actual test-merge 914c895b53b7c4a264259825e4934973e9413fa0 has zero changed paths versus base. The compiled recursion gate found 13 remaining declarations; this is not a clean full corpus result.

## Candidate
Replace explicit mutual occursRows recursion with List.any over the existing occursL predicate, used directly in the actual matrix arm; keep exported occursRows as a wrapper. Preserve left-to-right short circuit, false for empty rows and lists, and the original Boolean nil/cons equations. Three proposed theorem statements in Solve.lean and four guards; no external dependencies, gate edits or protocol changes. The two other occurrence declarations, other depth/length recursions, resource bounds, compiler/runtime performance and polynomial solver completeness remain separate obligations.

## Evidence
An independent finite Boolean model enumerated every sequence of 0–4 rows of 0–3 Boolean entries: 54241 cases, 0 verdict mismatches, 0 visited-row trace mismatches. Recursive reference vs short-circuit some; mutants skip first, skip last, universal row quantifier, universal entry quantifier detected in 935, 935, 37797, 16204 cases respectively. This tests abstract traversal only, not the Lean binary. Existing solver guards retained. New guards cover empty, absent, later and nested matrix hits.

Local Lean/Lake, subagents, shared build coordination log and premerge are unavailable here. Actual Lean termination/elaboration, #print axioms, generated C audit, retained tests and before/after timing on exact tree remain unobserved. Do not count a reduction until hosted gate reports it. Exact-head Linux build and premerge still required; no merge or release.
