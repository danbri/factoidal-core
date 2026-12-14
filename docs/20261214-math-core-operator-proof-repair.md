# Core operator proof repair — 14 December 2026

Issue #1085, parent #725/#652. Source claim before repair:
https://github.com/danbri/factoidal-core/issues/1085#issuecomment-7697998699

PR #1687, exact head 6cdb5dea4b466ccf299fe95af5a3eec41fdd0108:
22/23 workflows passed, including the dedicated Ethereum tests.
The full corpus failed at MathLayout.lean:391–462:
https://github.com/danbri/factoidal-core/actions/runs/49271258592/job/151589809238
The actual four independent reports (MathLayout.lean:465–468) give
coreGroup_filterMap and coreGroup_counts [propext, Quot.sound],
coreGroup_eq [propext, Classical.choice, Quot.sound],
coreGroup_not_scripted [propext].
The other three reports contain sorryAx and are rejected; the module did
not compile, so no usable compiler replacement or new gate reduction is
established. Five confirmed compiled blockers remain, from #1686.

The repair commit 5638b14309e5e7633ffa193b208a63b476f9d04b replaces
Boolean conditions in two proofs with the membership/disjunction
normal form used by simp (as in existing spaceLike_step), explicitly
reduces List.length_nil, and splits the filtered list in the final
compiler-equality proof. MathLayout old blob
84b2e5ead40e4c6e382c8b6051c98bd389656a13, new blob
09633d020cfc76f4a3f491b442d7b83065d8bf0b. Exact source readback and
inverse replacement verified that only the two proof bodies changed;
both statements, all executable definitions, the other five statements,
four guards, dependencies and gates are unchanged. No Ethereum source
change. Retain #1686 as compiling fallback.

Fresh execution of the exact existing abstract model (Git blob
e1fae1fce99922819e4157454a3df982fb890905, SHA256
d15936fe84ae6d481630266c541ce6a9b58a8d82a1512759b301066979f878f5):
`python3 tools/test_math_core_operator_model.py` in isolated scratch.
162050 equivalence comparisons and 162050 disjointness checks, zero
discrepancies. Six mutants detected: namespace 18828, last 1327,
dedup 100, ignore_side 941, ignore_space 102, zero 2821.
Wide maximum 10002 children; 10000-edge chain two candidate-only
checks. These are abstract model tests, not Lean/native execution.

Historical EL and CL integration tips 9bb505b89e20ca8a3fafcd4e21886a902e0c8ee2
and d747b292dcf3c36d129f7776650c8e4860f0cdf7 are both ancestors of
main by fresh comparisons (behind_by=0). Cancun improvements still
unmerged. No full-client claim.

No local Lean/Lake or shared Mac coordination log/lock available.
No subagent, native layout/timing/memory, exact-head kernel reports,
compiled recursion/replacement-reach, premerge or coordinated Linux
build verification for the repair yet. No shared build dispatch,
merge, release or new dependency.
