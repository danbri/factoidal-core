# Core operator single-path candidate — 14 December 2026

Issue #1085, parent acceptance #725/#652. The latest integration candidate
#1686 (c6171957cf939493dff50be1518e8e0abe9cac75; main base
7e814731cd8b4588322f1d1a0fb59ee5a2d82a11) passed 22 of 23 workflows.
Actual corpus job https://github.com/danbri/factoidal-core/actions/runs/49255430081/job/151535740108
compiled library/proofs/guards, hygiene, claims, native dispatch and audit
controls, then failed the compiled recursion gate at 10:06:24 UTC.
Five findings remain: MathML_exprOfFuel, Math_diffRowsRev, Math_expandE,
Math_expandL, Rendering_Layout_MathML_coreOperator. Numeric approximation
is absent from the findings, so 13 of the original 18 findings are removed.
The replacement-reach gate and downstream corpus steps are not credited.
Both historical EL and CL integration tips are ancestors of main.

The 12 approximation reports at Solve.lean:567–578 in the linked job
are valid actual reports: approxWeight_append, approxWeight_drop,
approxTakeDrop depend on propext; approxWeight_map_le and
approxWeight_expand on propext and Quot.sound; the seven remaining
reports depend on propext, Classical.choice and Quot.sound.
The three retained approxL_nil, approxL_cons and approx_app_ordered
reports also depend on those three axioms. The separate report-only
safety scan emits a missing-default-toolchain diagnostic; its step
conclusion is success, not a clean scan.

Source claim and statements before code:
https://github.com/danbri/factoidal-core/issues/1085#issuecomment-7696285326 .
This candidate adds only a new implementation and its seven candidate
theorems in MathLayout.lean. Original source blob
44a8cf0caba5913df9ec6fde49200c23c43a371c, new blob
84b2e5ead40e4c6e382c8b6051c98bd389656a13, implementation commit
5ab87d27353dc282caa755cd1aa7ba4ce49340e2. Readback and inverse insertion
restore the original source exactly. No original definition, claim,
gate, dependency, Ethereum source or toolchain changed.

The key invariant is disjointness of space-like and core-operator verdicts
at the same fuel. If a group has exactly one non-space-like child occurrence,
its operator is that child's operator; otherwise the original group
condition cannot succeed. Duplicates are not deduplicated. Scripted and
fraction nodes still use the first in-flow child. The fast path decreases
fuel in a single tail call; existing spaceLike checks remain in use.
The proposed compiler equality needs actual kernel and reach evidence.
No claim of full MathML conformance, stack/memory use, or time bound for
spaceLike work. The fast path allocates a filtered child list; measure
wide inputs and native layout before landing.

Reproduce the independent abstract model (not a Lean execution, not a
runtime dependency):

    python3 tools/test_math_core_operator_model.py

Actual local result: 162050 equivalence comparisons and 162050 disjointness
checks, zero discrepancies. Detected all six mutants: namespace 18828,
last scripted child 1327, deduplication 100, ignore side child 941,
ignore space-like filter 102, zero fuel 2821. Includes exhaustive two-node
abstract graphs, 2000 seeded graphs, shared nodes, cycles, missing/foreign
nodes, wide groups to 10002 children, and two candidate-only 10000-edge
script-chain checks (recursive oracle not run at this depth).
Model abstracts in-flow filtering and exact DOM/style access.
Model SHA256 from local execution:
d15936fe84ae6d481630266c541ce6a9b58a8d82a1512759b301066979f878f5.

New Lean proof statements and four guards are NOT compiled locally;
local Lean/Lake and shared Mac coordination log/lock unavailable.
Actual #print axioms, native regression, compiled recursion and csimp
reach, premerge and coordinated exact-head Linux build remain required.
Retain #1686 as compiling fallback. No merge/release or new protocol
functionality. This work removes a proposed cross-project landing
blocker, not an Ethereum acceptance criterion.
