# OWL 2 profile identification across input documents, 23 December 2026

[Compatibility](20261222-owl-compatibility.md) ·
[All 418 cases](test-results/owl-profile-families.tsv) ·
[Structural family conditions](20261223-owl-family-membership.md) ·
[Input conditions](20261222-owl-input-conditions.md)

An identification test asks about every required document in all
normative forms. An entailment test includes its conclusion or
non-conclusion. A consistency question using the same premise can
succeed without that second document. We count one identification
question per case and profile, independently of those reasoning tasks.

The [pinned catalogue](../third_party/testing/owl/all.rdf) has **418
profile identification cases and 1,253 explicit labels**. The RL label
for `RoleChainViolationLumen` is absent. It supplies neither polarity.
The review includes 572 required RDF/XML inputs and 103 Functional
Syntax inputs. They include a standalone `inputOntology` with no
premise. No OWL/XML serialisation is normative in this export.

**1,175 of 1,253 explicit labels agree** with the selected readings
and input checks. The other 78 disagree across 42 cases. The strict
comparison fails. All 1,253 have a result under the assumptions below.
The single absent label is outside both totals.

| Profile | Agree / labelled | Disagree | Agree / Approved labels | Approved disagreements |
| --- | ---: | ---: | ---: | ---: |
| EL | 385/418 | 33 | 333/355 | 22 |
| QL | 397/418 | 21 | 346/355 | 9 |
| RL | 393/417 | 24 | 342/355 | 13 |
| Total | 1,175/1,253 | 78 | 1,021/1,065 | 44 |

Approved here is the literal catalogue status. The
[applicability audit](20261223-owl-test-applicability.md) gives the
second count including all 57 extra credit labels.

Of **675 inputs**, 492 have a selected reading. Of these, 483 meet the
modelled DL family conditions and nine fail them. Each of the other
183 RDF/XML inputs has independent evidence of a syntax or mapping
failure under the default reading. These failures affect 112 cases.
Prefix failures affect 50, six of which also have an RDF/XML failure.
Together they rule out 156 cases, yielding 408 agreements with negative
labels and 59 disagreements with positive labels. The one absent
label is also in this group.

### Which differences need investigation?

Among the **78 disagreements**, 41 involve a prefix obstruction alone,
12 an RDF/XML obstruction alone and six both kinds. All 59 carry a
positive profile label. Of the remaining 19, fifteen have a positive
label and a rejected selection. Four have a negative label and a
certified selection. The distinction matters when investigating
possible alternative readings.

* In `FS2RDF-no-builtin-prefixes-ar` the prefix bindings conflict.
  The chosen structural family agrees with the EL and RL labels.
  Both disagreements appear once we check the written declarations.
* In `FS2RDF-propertychain-2-ar` the headers pass. Both normative
  premise readings contain a property chain. The QL grammar excludes
  it, while the catalogue gives a positive QL label.
* In `New-Feature-Keys-007` both EL premises pass. The Functional
  Syntax non-conclusion lacks a declaration required by §5.8.1.
  The RDF/XML non-conclusion passes. The test requires both.

For EL, compare `ELLabel` and `EL`, then follow `ELOutcome`,
`ELWithHeaders` and `ELReviewed`. QL and RL use the same columns.
Classifying a case from its expected species, borrowing a declaration
from another required document or counting an absent profile label
as negative would each change the question.

### Consequence for Direct DL

The same prefix evidence applies to the Functional Syntax readings
in the [Direct review](20261223-owl-family-membership.md). Among its
488 inputs, 463 meet the modelled DL family conditions and **415**
also pass the applicable declaration checks. We intersect these facts
with the required roles of each reasoning task. A conclusion header
cannot invalidate a separate consistency question on the premise.

| Evidence required in every normative form | All 411 tasks | Approved, 350 |
| --- | ---: | ---: |
| Modelled DL family conditions | 387 | 336 |
| Plus Functional Syntax header checks where applicable | 340 | 301 |
| Plus logical answer support and separate consistency evidence | 339 | 301 |

The [Direct answer count](20261222-owl-direct-coverage.md) remains
390/411 across all normative forms. Counting answers, checking a
structural family and checking the original serialisation are distinct
measurements. Even the last row assumes accurate front ends, faithful
datatype meanings and the stated XML and XSD grammar laws.

## Reading the evidence

The [table](test-results/owl-profile-families.tsv) preserves three
successive measurements. Each column keeps the same original labels.

1. The structural result uses the [selected families](20261223-owl-family-membership.md)
   on the joint datatype map with the XML and XSD grammar laws.
   A profile needs all of DL plus its own restrictions. We check
   each source with its imports. Other test inputs cannot supply
   declarations. One failed required reading excludes this selection.
   Otherwise a missing reading leaves the result pending. These
   observations yield 909 agreements, 35 disagreements and 309 pending
   labels.
2. The `WithHeaders` columns also apply the Functional Syntax constraints
   of [Structural Specification §3.7](https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Functional-Style_Syntax).
   Of 103 written headers, 51 pass the strict diagnostic, 51 more pass
   only the tolerant diagnostic, and one fails both. The 52 failing
   headers affect 50 cases. There are 878 agreements, 66 disagreements
   and 309 pending labels at this point.
3. The `Reviewed` columns also use independent RDF/XML syntax and
   canonical parsing obstructions. A missing mapping alone gives no
   negative credit. A recorded obstruction rules out the required
   document in every profile for the default reading and fixed
   retrieval. This does not change the answer to a reasoning task.

The `DL` and profile columns retain the structural judgements throughout.
`inputExcluded` records whether a declaration or mapping obstruction
rules out every candidate. The default uses an IRI or blank node in the
`rdf:first` row of Table 5. The `both` bit records which findings also
hold under the broader [Table 5 reading](20261223-owl-table5-comparison.md).
Only the premise of `WebOnt-oneOf-004` has a finding limited to the
default. We do not transfer the whole score to the alternative.

## What the proofs establish

[ProfileReadings](../formal/lean4/L4Factoidal/OWL/ProfileReadings.lean)
defines a selection of a family per input. Each family has its own
resolution relation, axiom closure and scope for anonymous individuals.
The datatype map is shared. `Test.selected_constant` recovers the
earlier common-family judgement. `Test.AdmitsProfile` permits a choice
among admissible families per document. The theorem `Test.no_reading_iff`
explains what is needed to refute it. There must be a required input
on which **all** admissible readings fail.

[ProfileInputFailure](../formal/lean4/L4Factoidal/OWL/ProfileInputFailure.lean)
relates this statement to the mapping specification. It quantifies over
the choices of root, document index and structural family. It preserves
the separate RDF/XML syntax obligation. A graph can fail the structural
mapping and still be an OWL 2 Full input.

The following clients use those definitions.

* [JointIdentification](../formal/lean4/L4Factoidal/OWL/JointIdentification.lean)
  proves the aggregation rule, including the empty and missing cases.
  Reordering and repeating observations cannot change the result.
  [JointProfileReadings](../formal/lean4/L4Factoidal/OWL/JointProfileReadings.lean)
  connects the standalone and resolved presentations to the independent
  family specification. Positive identification requires readability
  and coverage of the required inputs. A single excluded input suffices
  to refute the selected combination.
* [JointProfileHeaders](../formal/lean4/L4Factoidal/OWL/JointProfileHeaders.lean)
  proves that repeated names or redeclaration of a reserved prefix
  preclude profile membership for any IRI predicate. The separate
  spelling diagnostic still has the [IRI limitations](20261214-owl-profile-semantics.md)
  of the reader. A coherent repeated declaration is an implementation
  option. It still fails §3.7.
* [JointProfileFailure](../formal/lean4/L4Factoidal/OWL/JointProfileFailure.lean)
  lifts the syntax and mapping findings to a profile test. The retrieval
  and XML projections have to describe the actual source. In particular
  a timeout, a parser error or a search limit cannot serve as a finding.

## Two type triples

In `WebOnt-differentFrom-002` four people in an `owl:AllDifferent`
list also have type `first:Person`. The premise has no declaration
of that class. [MappingClassFailure](../formal/lean4/L4Factoidal/OWL/MappingClassFailure.lean)
proves a necessary condition on IRI-subject type triples. It accounts
for markers, declarations, annotation and property assertions, and
the possible class assignment. Auxiliary triples of sequence and
compound rules cannot hide such a triple.

In `RoleChainViolationLumen` three blank nodes for inverse properties
are also explicitly typed `owl:ObjectProperty`. Table 11 can consume
the inverse edge. The extra type triple remains. A declaration needs
an IRI. [MappingInverseFailure](../formal/lean4/L4Factoidal/OWL/MappingInverseFailure.lean)
also rules out alternative assignments for this kind of triple under
explicit premises. This is a mapping obstruction before any question
about the regularity of the chain.

The [class check](../formal/lean4/L4Factoidal/OWL/MappingClassFailureCheck.lean)
and [property check](../formal/lean4/L4Factoidal/OWL/MappingInverseFailureCheck.lean)
both refuse to conclude when imports or alternative assignments leave
the triple unexplained by the proof. Both depend only on the graph set.
The replay also repeats each graph finding with the input reversed
and duplicated.

## Reproduction

The [regression script](../tools/check-w3c-semantics.sh) builds the clients
and combines `Harness/OwlDirectExamples.lean`, `Harness/OwlMappingReview.lean`
and `Harness/OwlHeaderReview.lean`. Given those three logs concatenated
as `profiles.log`, run from the repository root.

```sh
python3 -I tools/owl-profile-family-audit.py --log profiles.log --tsv |
  diff -u docs/test-results/owl-profile-families.tsv -
python3 -I tools/owl-profile-family-audit.py --log profiles.log --strict
python3 -I tools/test-owl-profile-family-audit.py
```

The table comparison checks reproducibility. The strict command
requires agreement on every explicit label. The input audit independently
enumerates required roles and forms, checks the origins of retrieved
graphs and compares the 488 overlapping observations with the Direct
replay. For the 385 shared RDF/XML inputs it checks agreement under
both Table 5 readings and compares the obstruction or its absence.
The 18 unavailable shared inputs account for 21 task-level findings.
This does not prove that the XML and Functional Syntax parsers
faithfully implement all of the W3C grammars.

The selected Lake build completed 1,098 jobs. All 190 foundation and
OWL audit controls passed. The hygiene audit read 4,082 axiom reports
and found no violations. The regenerated tables matched the checked
results. The separate `--strict` comparison exited with status 1
because of the 78 disagreements above.
