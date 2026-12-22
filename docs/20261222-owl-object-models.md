# OWL 2 Direct DL results with larger object domains

The [subsequent Direct DL review](20261222-owl-direct-coverage.md)
updates the results and per-task table. The numbers below record the
earlier model search.

Six more tasks have verified answers since the
[input conditions review](20261222-owl-input-conditions.md). The
[per-task record](test-results/owl-direct-witness-baseline.tsv)
preserves all 316 previous matches. Neither the catalogue nor the
document readings changed.

| Selection | Matches | Unknown | Disagreements | Approved matches |
|---|---:|---:|---:|---:|
| Verified RDF/XML, all Direct DL tasks | 322/411 | 88 | 1 | 278/350 |
| RDF/XML where normative | 322/385 | 62 | 1 | 278/329 |
| Functional-Style Syntax where normative | 103/103 | 0 | 0 | 78/78 |
| At least one normative syntax | 356/411 | 54 | 1 | 302/350 |
| Every normative syntax | 348/411 | 62 | 1 | 299/350 |

These are experimental verification results. The 411 tasks are the
Direct DL selection from 711 catalogue tasks. Of the 322 matches on
RDF/XML, 302 hold for arbitrary datatype maps with the stated vocabulary
assumptions. Twenty rely on further datatype conditions. The same
[disagreement on 909](20261214-owl-direct-909.md) remains. Its new
certificate case still forces a singleton if the new search ever
supplies the witness. The actual run found the earlier singleton.

| RDF/XML by question | Matches | Unknown | Disagreements |
|---|---:|---:|---:|
| Consistency | 181/208 | 27 | 0 |
| Inconsistency | 51/103 | 51 | 1 |
| Positive entailment | 79/89 | 10 | 0 |
| Negative entailment | 11/11 | 0 | 0 |

Among the 88 unknowns, 26 have no normative RDF/XML and 20 have
[identified input problems](20261222-owl-input-conditions.md).
Of the 42 open after mapping, 36 concern inconsistency, five
consistency and one positive entailment. The two strict gates still
fail. There is no claim of general completeness. Neither the public API
nor the native experimental tableau is measured here.

## What changed

The [new client](../formal/lean4/L4Factoidal/OWL/FiniteEdgeProposal.lean)
chooses a possible interpretation for a single asserted object relation,
then searches for compatible class memberships. It can identify names,
add an edge, or try an intermediate object for an existential restriction.
A search choice adds no logical requirement on the models of an ontology.
In particular there is no unique name assumption.

| WebOnt description-logic case | Result | Objects |
|---|---|---:|
| 202 | Consistent | 10 |
| 203 | Consistent | 4 |
| 206 | Consistent | 11 |
| 209 | Non-entailment | 14 |
| 662 | Consistent | 10 |
| 663 | Consistent | 4 |

Case 209 is Approved. Its countermodel satisfies the premise and excludes
the requested class assertion. The other five tasks are Extracredit.
In 663 the premise is readable on its own. Its consistency result leaves
the separate conclusion mapping failure intact.

The experimental review permits at most 24 objects, six candidate
relations, 512 search steps and 16,384 emitted clauses per relation,
and 512 written axioms for this client. It supports shallow definitions
over a single asserted relation. The existing one-to-four object search
keeps its own 128-step budget. Setting `maxEdgeSteps` to zero disables
the new search, as does disabling proposals altogether. Both limits
and the evidence kind appear in the audited log.

[Finite.verify](../formal/lean4/L4Factoidal/OWL/FiniteSearch.lean)
still checks all original axioms. A negative entailment needs failure
for every relevant assignment to anonymous individuals in the conclusion.
[FiniteWitnessSets](../formal/lean4/L4Factoidal/OWL/FiniteWitnessSets.lean)
gives the invariance of this verification for presentations of the same
axiom sets. A bounded producer may try different candidates for different
orders or spend a budget on repeated input. In that case it may return
no answer. Its choices cannot authorise an unchecked answer.

## Verification

The 447-job focused Lean build, 24 controls on the new search, 18 witness
audit tests, nine syntax audit tests, 17 foundation tests and the Lean
hygiene audit passed. The catalogue and family audit suites also passed
in the [preceding review](20261222-owl-input-conditions.md). The complete
mapping replay was reconciled with the unchanged structural replay and
input diagnostics. The paired-syntax comparison table was byte-identical.
The foundation gate has 183 independent modules and 59 existing allowed
violations. The reachability check reported the same 30 unrelated
modules. The full repository build was not run.

Use the [input review commands](20261222-owl-input-conditions.md#reproduction)
with the current targets and the updated regression floors in
[check-w3c-semantics.sh](../tools/check-w3c-semantics.sh). Add
`--strict` to the witness audit to require all 411 matches.
