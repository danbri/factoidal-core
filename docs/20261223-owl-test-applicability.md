# OWL 2 test applicability and approval, 23 December 2026

[Compatibility](20261222-owl-compatibility.md) ·
[Profile results](20261223-owl-profile-families.md) ·
[Catalogue](../third_party/testing/owl/all.rdf)

The [2009](https://www.w3.org/TR/2009/REC-owl2-conformance-20091027/#Applicable_Semantics)
and [2012](https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/#Applicable_Semantics)
Recommendations agree on §§3.2.4, 3.2.8 and 3.4. The applicability
assertions describe the tests. They supply no proof of the expected
answers, species or profile memberships.

All 489 cases have exactly one polarity for each semantics. Of these,
475 apply under both, six under Direct alone, seven under RDF-Based
alone and one under neither. There are 355 cases marked `Approved`,
19 `Extracredit`, 86 `Proposed`, none `Rejected` and 29 with no status.
Section 3.4 treats extra credit as approval without an expectation of
successful execution. The compatibility tables use `Approved` for the
literal status. Here are both counts.

| Selected by assertions | All reasoning tasks | Approved | Extracredit | Both approved statuses |
| --- | ---: | ---: | ---: | ---: |
| Direct, any species | 697 | 507 | 31 | 538 |
| Direct, DL | 411 | 350 | 31 | 381 |
| RDF-Based | 699 | 500 | 31 | 531 |

The rows overlap. Each case can supply several tasks. The separate
RL/RDF sample requires an RL label, RDF-Based applicability and
`Approved`. It contains 98 reasoning tasks. The RL checker input
class in §2.2.1 is Full.

The [profile audit](../tools/owl-profile-family-audit.py) intersects
the DL checks, applicable prefix checks and logical evidence across
every normative form. It finds **339/411** overall, **301/350** with
status `Approved` and **25/31** in extra credit. Counting both approved
statuses gives **326/381**. All 57 extra credit profile labels agree,
giving **1,078/1,122** agreements on the two approved statuses together.
These results retain the [assumptions on readings, XML and XSD](20261223-owl-profile-families.md).

## Alternative tests

Section 3.2.4 asks for an alternative when a semantics is excluded.
The published export contains twelve links in six pairs. Each pair
has complementary applicability. Four pairs link an Approved test to
a Proposed test. Both members of each other pair are Proposed.

| Case | Status | Missing linked test |
| --- | --- | --- |
| `WebOnt-I4.6-003` | Proposed | Direct |
| `RoleChainViolationLumen` | absent | Direct and RDF-Based |

The [specification](../formal/lean4/L4Factoidal/OWL/TestApplicability.lean)
distinguishes the instruction to supply a test from the two existential
restrictions printed in the Recommendation. The restrictions quantify
over a symmetric, functional property. The target must have the
required semantics. These clauses do not say it has a test record in
the file. If both semantics are excluded, functionality forces one
partner to have both. The theorem `Laws.same_partner` also proves that
this partner differs from the original subject.

The theorem `Assertions.compatible_iff` characterises when the
given denotations admit an extension satisfying the stated metadata
clauses. It checks for sign clashes, conflicting status values,
functionality after adding reverse links and shared exclusions that
rule out a forced partner. A fresh partner for each unlinked subject
suffices. All other links are preserved. The theorem concerns the
specified predicates only. It does not establish consistency of the
whole test ontology. Distinct strings denote distinct keys in this
audit. An application with aliases must first choose denotations.
OWL does not impose a unique name assumption.

## Client checks

The [client](../formal/lean4/L4Factoidal/OWL/TestApplicabilityCheck.lean)
proves equivalences for the finite tests. Statements are sets.
Reordering or repeating rows cannot change the model or provision
checks. The [examples](../formal/lean4/L4Factoidal/OWL/TestApplicabilityTests.lean)
include an unlinked subject that excludes both semantics. Lean proves
both that the file lacks the alternatives and that a model exists.

The [harness](../formal/lean4/Harness/OwlApplicability.lean) examines
the pinned flat export. An [independent audit](../tools/owl-applicability-audit.py)
checks full IRIs, assertions, statuses, alternative links and all three
probe filters against the RDF/XML source. This comparison tests the
reader on this export. It does not verify a general RDF/XML parser.

The [probe](../formal/lean4/Harness/OwlProbe.lean) previously used status
alone for the RDF-Based breakdown after selecting the tasks to execute.
Its earlier execution filter already selected the 699 tasks on this
export. The reporting predicate now requires explicit applicable
semantics too. The DL and RL filters require unambiguous positive
labels. FULL-only needs an explicit DL exclusion. Negative, missing
and conflicting RL assertions have separate buckets. Changes to these
filters leave the experiment and answer procedures alone.

From `formal/lean4`, with the vendored catalogue available, run

```sh
lake build Harness.OwlProbe L4Factoidal.OWL.TestApplicabilityTests
lake env lean Harness/OwlApplicability.lean > /tmp/owl-applicability.log
python3 -I ../../tools/owl-applicability-audit.py --log /tmp/owl-applicability.log
python3 -I ../../tools/owl-applicability-audit.py --log /tmp/owl-applicability.log --strict
python3 -I ../../tools/test-owl-applicability-audit.py
```

The ordinary comparison passes. The strict check exits with status 1
for the three missing alternatives. The separate model check succeeds.
The selected build completed 1,158 jobs. The hygiene check read 4,211
axiom reports and found no violations. All 15 applicability audit
tests, 17 profile audit tests and 17 foundation tests passed.

### Native probe controls

The 2012 `profile-RL.rdf` run matched 126/126 tasks, including
98/98 selected by the RL reporting filter. The probe itself reports
**58** consistency or negative matches without the required model
in this subset. This is a check on the reporting and fixture answers.
The matches alone cannot establish the model-theoretic obligations.

I also ran the native probe on `WebOnt-Thing-004`,
`WebOnt-Thing-005` and `bnode2somevaluesfrom` together. Both
commands returned status 1. Neither hit a cap or failed to parse.

* The experimental DL run matched the three selected tasks, with
  two model obligations open. It skipped the RDF-Based-only task.
* The RDF-Based rule run proved the inconsistency of
  `WebOnt-Thing-005` (Proposed). On the two selected Approved tasks
  for `bnode2somevaluesfrom` it left consistency unrefuted and did
  not derive the requested restriction. The [separate model check](test-results/owl-rdf-joint-models.tsv)
  establishes consistency and gives a countermodel to that entailment
  under the formalised conditions.

These runs exercise the new filters. The earlier full reasoning
measurements retain their separate [evidence and limitations](20261222-owl-compatibility.md).
