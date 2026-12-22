# OWL compatibility evidence, 13 December 2026

The [22 December review](20261222-owl-compatibility.md) gives the current native results, the full Functional-Style Syntax replay and the separate Direct DL witness measurements. Numbers here describe the earlier runs.

The [datatype update](20261214-owl-datatype-semantics.md) supersedes
the earlier structural results. Of 103 Functional-Style DL tasks,
72 now match for arbitrary maps, 24 more match under stated datatype
laws and seven remain unknown. The checked RDF/XML API is unchanged.

The [14 December follow-up](20261214-owl-direct-semantics.md) reproduces
the checked API result and separately tests the structural semantics on
the 103 Direct DL units with normative Functional-Style Syntax.
The [DL conditions guide](20261214-owl-dl-conditions.md) describes
the structural requirements and additional classifier controls.

**The checked API leaves 366 of 411 Direct DL checks unresolved.**
No definite answer disagreed with its label. All 350 approved checks
matched the experimental DL probe, including 178 consistency or negative
matches for which the probe did not require a model. Use the checked
result to assess how much reasoning the Lean proofs cover.

For the [separate RDF/XML witness review](20261222-owl-direct-witnesses.md),
see the [per-task evidence](test-results/owl-direct-witness-baseline.tsv).
That review covers the same Direct DL task keys with a different
input path and verifier. Its results do not change the native probe.

The [specification review guide](20261213-specification-boundary.md)
identifies the mathematical definitions and the separate implementation
and scoring claims.

## Reproduce the measurement

Run these commands with `formal/lean4` as the working directory.

```sh
lake build l4owl-probe
.lake/build/bin/l4owl-probe --capabilities
python3 ../../tools/owl-catalogue-audit.py
python3 ../../tools/test-owl-catalogue-audit.py -v
python3 ../../tools/check-owl-compatibility.py --output-dir /tmp/owl-evidence
```

The last command is a **strict fixture check**. It returns nonzero on
the recorded shortfalls. Add `--regression` to check the reviewed floors
while retaining every shortfall in the output. The report directory
contains `summary.json`, `capabilities.json`, `catalogue.json`, the logs,
exit codes and `checked.json` with every Direct answer, reason and expected
polarity. The `diagnostics` field in `summary.json` records the task
count, closure budget hits and parse failures for each measured regime.
A nonzero count for either failure makes both strict and regression
checks fail, even when every score reaches its floor. Well-formed
diagnostics with a failure still produce a report. Missing, duplicate
or malformed counters invalidate the measurement. The default
`--cap-ms` and the per-command switches are recorded in
`capabilities.json` and the job list.
Avoid concurrent timing-sensitive runs on a busy machine.
`bash ../../tools/check-w3c-semantics.sh` separately checks the Lean proofs
and the pinned RDF, SPARQL, RL and SHACL regressions.

For a single Direct check, use
`.lake/build/bin/l4owl-probe --owl-version 2012 --checked-direct --case chain2trans1 all.rdf`.
The checked runner returns 0 when every selected answer matches, 1 for an
incomplete result and 2 for an invalid selection. Budget exhaustion,
an error or an empty selection cannot give full credit.

## Versions and obligations

[OWL 2 Conformance §§2–4](https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/)
distinguishes document membership, checker class, semantics, result and
test status. The working target is the 2012 second edition. The
[2009 catalogue](https://www.w3.org/2009/11/owl-test/) is test evidence.
The probe rejects requests for other editions. Neither the date of a
fixture nor the presence of an OWL 1 example establishes support for a
historical version.

| Edition | Language choices | Probe support |
|---|---|---|
| 2004 OWL | Lite, DL, Full | No independent engine |
| 2009 OWL 2 | DL, Full, EL, QL, RL | No independent engine |
| 2012 OWL 2 | DL, Full, EL, QL, RL | Partial, default |

`OWL.ConformanceSpec` defines `Edition.hasLanguage`. In the reporting
module `OWL.Conformance`, `Edition.mem_languages_iff` proves that the
enumeration in the report matches the edition relation. Availability
in the probe is recorded separately.

`OWL.ConformanceSpec` represents the required input languages for Full, DL,
EL, QL and RL checkers as Full, DL, EL, QL and Full respectively.
Direct Semantics requires a structural ontology. The RL checker's
recommendation about Unknown under RDF-Based Semantics depends on
derivability in the RL/RDF rules. The restriction to RL-labelled tests
is a measurement choice. No checker class is certified complete.

`Harness.OwlOptions` exposes the actual probe switches and their defaults
and rejects incompatible combinations. The report also lists 27
RDF, RDFS, SPARQL and SHACL features, their versions, options, evidence and
limits in `Standards.Core`. Only finite simple entailment under the two RDF
editions has the implemented label. This inventory covers the reviewed
features. It does not establish support for every historical specification,
datatype map, serialisation or query regime. In particular the two OWL
choices in the SPARQL runner share an execution path.

## Count the right things

The eleven RDF/XML files have 3,348 reasoning occurrences. Their union
has 489 cases and 711 distinct pairs of case IRI and reasoning type.
Seven cases have import tests only. A positive entailment test often
shares its premise with a separate consistency test. A case can carry
several profile or semantics labels. Do not sum across files or profiles.

The independent XML audit reconciles the slices with `all.rdf`, including
negative property assertions. Seven cases in `semantics-direct.rdf` carry
only the RDF-Based semantics label. The checked population uses positive
DIRECT and DL assertions on the case. The audit checks each answer's IRI,
ID, type, expectation, status and profiles and independently counts both
summaries. Missing, duplicate and contradictory records fail the audit.
`RL-RDF-rules-tests.rdf` has zero test cases.

## Checked Direct Semantics

| All statuses | Correct | Wrong | Unknown | Error | Total |
|---|---:|---:|---:|---:|---:|
| Consistency | 35 | 0 | 173 | 0 | 208 |
| Inconsistency | 3 | 0 | 100 | 0 | 103 |
| Positive entailment | 7 | 0 | 82 | 0 | 89 |
| Negative entailment | 0 | 0 | 11 | 0 | 11 |
| Total | 45 | 0 | 366 | 0 | 411 |
| Approved subset | 36 | 0 | 314 | 0 | 350 |

The previous source at `ccf77f1b` answered 29 and 24 correctly in those
last two rows. The 16 changed answers all moved from unknown to correct.
Among the Direct DL units with an EL annotation the API answered 38 of
114. For QL it answered 33 of 81, and for RL 30 of 120. These are
overlapping slices of the same Direct operation. The public Lean operations now handle atomic class
equivalence, equality and disequality between named individuals,
subsumption through aliases and more existential goals. The equality
proofs quantify over arbitrary carriers and give finite counterexamples
for satisfiable inputs in the fragment. Distinct names alone do not
entail distinct individuals. All unknowns here cite unsupported syntax
(362) or punning (4).

`Harness.OwlChecked.correct_entailment` and `correct_consistency` use
the public JSON fields. For a scored correct result they prove admission
and the corresponding logical judgement on the **sets of triples**
of the loaded default graphs. Every model of the premise must satisfy
an entailed conclusion. A negative entailment needs a countermodel.
The proofs stop at the graph and JSON value boundaries. RDF/XML parsing,
local import resolution, functional syntax conversion, expected labels,
wire serialisation and released binaries require separate testing.
The loader only follows listed, locally available premise imports.
Some unsupported datatypes or resource limits can produce Unknown
where §2.2.1 requires Error. Follow
https://github.com/danbri/factoidal/issues/761 and
https://github.com/danbri/factoidal/issues/764.

## Other measurements

These rows count agreement or derivation in the named mode. They are
not additive. The refuter used its default depth budget of 64 and a
3,000 ms cap per call. The checked API used 20,000 fuel.

| Mode | Matches / checks | Remainder |
|---|---:|---|
| Experimental closure and refutation, all cases | 697 / 711 | 13 failures, 1 skip |
| Experimental Direct DL, all statuses | 410 / 411 | 1 extra-credit inconsistency missed |
| Experimental approved Direct DL | 350 / 350 | 178 matches without a required model |
| DL versus Full document classification | 488 / 489 | 1 local override |
| EL membership | 403 / 418 | 15 mismatches |
| QL membership | 408 / 418 | 10 mismatches |
| RL membership | 411 / 417 | 6 mismatches, 1 additional unlabelled case |
| RL closure on the RL-labelled file | 126 / 126 | 60 approved consistency or negative matches without a required model |
| RL closure on the QL-labelled file | 87 / 87 | No independent QL engine tested |
| RL closure on the EL-labelled file | 118 / 121 | 2 failures, 1 skip |
| RL closure on the whole catalogue | 560 / 711 | 150 failures, 1 skip |
| RDF-Based rules | 203 / 699 | 124 failures, 370 not refuted, 2 local overrides |
| RDF-Based with balanced refutation | 266 / 699 | 61 failures, 370 not refuted, 2 local overrides |
| Functional input and corresponding RDF/XML input | 84 / 103 each | 19 failures each |

The one missed DL unit is `WebOnt-description-logic-909`, which encodes
integer multiplication with cardinality constraints. Replaying it with
the default 20,000 ms cap still misses the inconsistency. Across all
711 checks the experimental refuter supplied 131 matches.
Its certificate checker accepted 79 and left 52 unchecked. The
RDF-Based rows retain consistency and negative units as not refuted.
A missing derivation does not establish a countermodel. See
https://github.com/danbri/factoidal/issues/731 and
https://github.com/danbri/factoidal-core/issues/523.

The classification code now proves invariance under reordering or
repeating RDF triples within one blank-node scope. The profile grammars
check operand counts and built-in exclusions. EL range comparisons
use structured keys with unordered intersections. The RL clash rules
for disjoint collections require distinct positions in one full list
reading. Two traversals down different branches cannot supply a pair.
Repeated values at two positions can still cause a clash.

`RoleChainViolationLumen` lacks either polarity for RL. Earlier code
counted this as a successful exclusion. The five premise and two
conclusion disagreements in the RDF/XML versus functional syntax
comparisons remain visible. In `FS2RDF-domain-range-simple-ar` the
RDF/XML declares data properties whose ranges include classes. The
functional document uses object and annotation property axioms.
[Mapping Tables 9 and 16](https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/)
do not justify silently interchanging those roles. There are no paired
OWL/XML cases. See https://github.com/danbri/factoidal/issues/710 and
https://github.com/danbri/factoidal/issues/773.

Local overrides remain outside the pass counts. The document dispute is
[WebOnt-I5.5-005](https://github.com/danbri/factoidal/issues/711).
The RDF-Based disputes are [WebOnt-I5.5-001 and WebOnt-I5.5-002](https://github.com/danbri/factoidal/issues/734).

## Qualified maximum cardinality

[OWL 2 Profiles §4.3 Table 6](https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/#cls-maxqc3)
requires `cls-maxqc3` and `cls-maxqc4`. On
`rdfbased-sem-restrict-maxqcr-inst-obj-one` the previous closure
missed the equality of x1 and x2. With the two rules the closure matches
both units. The RDF-Based run derives the equality and still records
consistency as not refuted. The full RL and RDF-Based scores each
increased by one. See https://github.com/danbri/factoidal/issues/1113.

Under the identity condition on `owl:sameAs`, the first rule is equivalent
to the set of qualifying successors being a subsingleton. The second
follows when `owl:Thing` is universal. Without the latter conditions,
two separating models show why neither raw rule subsumes the other.
The rules use the table's typed cardinality literal and IRI predicates.
They do not establish the converse classification of every subject
satisfying a cardinality bound. Herbrand completeness here still assumes
graphs without literal objects. The theorem registry now locates Lean
theorems for 52 of 52 tracked IDs. This checks names only.

The scanning and indexed engines include both rows. Tests cover missing
qualification, a shared blank-node class, zero cardinality, different
subjects and qualification after the first round. The comparison
`.lake/build/bin/l4owl-probe --srl-diff profile-RL.rdf` agrees on all
90 available premises for the shared table. `WebOnt-imports-013` has
no premise graph. The extended library derives additional facts on all
90 premises. It is compared separately.

## Next evidence to require

The strict check records the outstanding failures against
https://github.com/danbri/factoidal/issues/651. Prioritise a proved
structural reading for complex class and property expressions, then
model and countermodel checks for datatypes and number restrictions.
Require a separate measured path for each semantics and version before
claiming support. A finite corpus cannot prove completeness on all
valid inputs.
