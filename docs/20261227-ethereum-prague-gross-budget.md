# Prague completed-trace gross budget — 27 December 2026

Issue #1719, parent #725 / #652. Base `7e814731cd8b4588322f1d1a0fb59ee5a2d82a11`.
Old PragueEnvelope blob `1dbd4c5ccca0ab3d74e84d848be3cf6f5c6f9bce`, proposed blob `a69356f5f7e6913e5f13ec11f755be71934e5274`.
Main and #1694 have identical old PragueEnvelope source.

The existing restricted fee CLI accepts caller-supplied execution and authorization counts.
Preserve its admission order, but reject gross intrinsic plus execution used beyond gas limit
before the final charged-gas check. Use `inconsistent-execution-trace`, not an interpreter
exception or a protocol-invalid signed-transaction verdict. Refunds cannot finance execution.

Candidate theorem `EVMCleanroom.PragueEnvelope.settle_gross_budget` states that actual
settle success implies the gross budget. No normative refinement claim; caller-supplied trace,
authorization results and ordinary Lean compiler/runtime remain assumptions.
The active ledger source pin is refreshed, historical 324 claims and provenance unchanged.
The new theorem is not added to that inventory until actual axiom output is checked.

Local checks: 13 concrete CLI expectation rows checked against separate arithmetic
(returned-gas formulation), four refund/floor-masked overspends detected in the old arithmetic.
Source change and retained workflow steps checked by exact anchored replacements.
Hosted workflow adds all 13 actual CLI invocations and new theorem axiom check, retaining
existing six Prague official fixtures and all other steps. These commands have **not** been
run locally: Lean/Lake/Codex and Git DNS unavailable. No native or axiom success claimed.
The separate draft must not land ahead of #1694; its manifest and workflow changes need
reconciliation with that integration. No dependency change, release, dispatch or merge.

## 20:04 UTC — proof repair candidate

Hosted job 161280497468 on the preceding draft failed before native execution:
PragueEnvelope.lean:152:2 simp maximum steps exceeded; the failed elaboration
reported sorryAx for settle_gross_budget. No successful axiom audit or CLI
result from that run. Replace the repeated split tactic with a local generic
one-guard Except success lemma and twelve explicit continuation steps. The
13th guard supplies the budget inequality; the statement, implementation,
workflow and all 13 CLI rows remain byte-identical. Do not increase tactic
limits. New PragueEnvelope blob 7ef81fb5bed4610ed4b60f2ea253157472b9cf24; manifest change is only this source
pin. Scratch Boolean guard-chain check enumerated 131072 assignments (1 success,
131071 refusals); removing gross guard admits the gross-only failing assignment.
This checks ordering/structure only, not satisfiability of all assignments,
Lean elaboration or protocol refinement. Native build and actual axiom output
are still mandatory. No local Lean or shared build access.


## 27 December 22:04 UTC — witness source-pin repair

The actual witness job [161304433223](https://github.com/danbri/factoidal-core/actions/runs/52164362412/job/161304433223) failed on the stale `.github/workflows/evm-cleanroom.yml` source pin. Repair only the repository workflow pin in the witness manifest (`7eff26a381a3d1739e0d19ffee9c4998b0d2c7b8` -> `fbbd31d3fc39a751f3c404470fa37d42541d7726`), then the witness-manifest pin in the active ledger (`3bce1c7c1bde06af8b062ad44edd2385c14e95f2` -> `4bfc88a28747417c5a81b2c0a3d8ca13de9175da`). Workflow blob remains `49eadb581068c0fdf3f6efddde243be39858ff80`; Prague Lean source and 324 historical theorem records remain unchanged. Reverse edit checks and six stale-pin/inventory mutation controls passed in scratch; fresh native CI still required. The landing candidate #1694 changes the same witness/active manifests; repeat both levels of repinning after composing its workflow. No theorem, executable, dependency or gate policy change.
