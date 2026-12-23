# From RDF/XML readings to checked OWL 2 Direct answers

23 December 2026

The new checker connects an RDF graph and its supplied imports to a
selected OWL 2 DL axiom set. It reports a proved obstruction separately
from an unsuccessful search. **336 of 411** tasks match in every
required form with the existing Table 5 interpretation, strict prefixes
and no extra grammar laws. The most permissive comparison gives **387
of 411**. Neither result establishes full compatibility.

## What is specified

The [2012 Mapping](https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/#Mapping_from_RDF_Graphs_to_the_Structural_Specification),
[Direct Semantics §§2.4–2.5](https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/)
and [Conformance §§2.2.1 and 3.1.2](https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/)
give three distinct questions.

| Question | Lean definition | Conditions |
| --- | --- | --- |
| Can these documents be read as a DL question? | [FirstReading.Question](../formal/lean4/L4Factoidal/OWL/MappingFirstTasks.lean) | Each required role has a valid RDF/XML input, scoped vocabulary, resolved and populated family, DL conditions and the stated axiom closure. |
| What is the Boolean answer? | [FirstReading.Truth and Answers](../formal/lean4/L4Factoidal/OWL/MappingTaskAnswers.lean) | A consistency query asks for satisfiability. An entailment query asks whether the premise entails the specified target. False also needs a reading. |
| Is this the correct test label? | [FirstReading.DLTask](../formal/lean4/L4Factoidal/OWL/MappingFirstTasks.lean) | On the same reading the expected polarity must hold. Entailment tests require both documents to be consistent. |

These are relations on sets, interpretations and possible readings.
They do not import a parser, a finite search, fixture data or a scoring
procedure. `Answers` is existential. The theorem `Answers.unique`
shows why agreement on logically equivalent readings suffices for a
unique result. The theory assumes no unique parse. A blocked required
role excludes both answers under the selected interpretation. It need
not exclude RDF-Based reasoning on the graph.

## What the Lean client checks

[CheckedMapping](../formal/lean4/L4Factoidal/OWL/CheckedMapping.lean)
accepts a snapshot with a retrieval function and a table of finite
graphs. Their lookup results must coincide, including missing entries.
Each graph is a finite **set** of triples. Lifting the standalone
reader through the quotient requires a proof of invariance under
reordering and repetition. The proof for a [standalone
document](../formal/lean4/L4Factoidal/OWL/CheckedMappingStandalone.lean)
excludes ignored imports. The [import proof](../formal/lean4/L4Factoidal/OWL/CheckedMappingImports.lean)
uses a resolved closure and, for the alternative reading, a comparison
on the retrieval. Agreement on the unexpanded root would be insufficient.

[CheckedMappingResponse](../formal/lean4/L4Factoidal/OWL/CheckedMappingResponse.lean)
checks only the premise for either consistency task. A positive task
uses its conclusion and a negative task uses its non-conclusion.
A proved obstruction at either required role takes precedence over an
unavailable role. With no separate reported failure the three
outcomes have different meanings.

* **Definite.** [Config.answered](../formal/lean4/L4Factoidal/OWL/CheckedMappingSound.lean)
  supplies the DL reading and its truth value. A positive entailment
  also needs a premise model to pass the test. A negative one needs a
  target model. `Config.validated` establishes the corresponding
  `DLTask` for a confirmed judgement.
* **Error.** `Config.rejected` rules out both Boolean answers on these
  documents and this interpretation for any vocabulary. If a caller
  reports a separate execution failure, the reply is also Error, but
  that exclusion theorem no longer applies.
* **Unknown.** A missing input, a missed certificate or a limited
  search without a positive obstruction gives no semantic judgement.
  If a caller has detected an actual computation failure, it must
  supply that failure. The client does not detect all failures.

[CheckedMappingArity](../formal/lean4/L4Factoidal/OWL/CheckedMappingArity.lean)
adds a separate diagnostic for a source that maps but cannot meet the
structural multiplicities. `Config.rejectedDL` excludes every DL question
when either stage reports an error without an external failure.
`Config.inspectDL_base` preserves the original review and
`Config.answeredDL` certifies definite answers.

For a designated admissible reading, `Config.mapping_permitted`
links this result to the §2.2.1 response rules if all admissible
readings are logically equivalent on the required roles.
`Config.mapping_must` then excludes the opposite Boolean for a valid
test. This conditional statement leaves both agreement and validity
as proof obligations. It does not assume that the supplied label is
correct merely because a test has Approved status.

The caller supplies `Material.Matches`, including agreement with the
input documents and the XML judgement for parsed graphs. The catalogue
extraction, XML reader and transfer of the original bytes into those
graphs remain outside the proof. The datatype interpretation must
satisfy the selected policy. The grammar fragments policy assumes
the additional XML and pattern laws described in the [structural
review](20261223-owl-checked-structure.md). None of these adapter
assumptions is a W3C conformance level.

## Measured results

The [RDF/XML replay](test-results/owl-checked-mapping.tsv) contains
770 rows, one for each of the 385 tasks on each interpretation of
[Mapping Table 5](20261222-owl-mapping-readings.md). The unqualified
variable in the `rdf:first` row motivates comparing the two readings.
W3C defines no selector for this distinction. We retain the existing
IRI-or-blank reading as the baseline.

| Table 5 object | Grammar | RDF/XML matches / 385 | Approved / 329 | Error | Unknown | Disagreement |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| IRI or blank | Universal | 358 | 313 | 23 | 3 | 1 |
| Any object | Universal | 360 | 315 | 21 | 3 | 1 |
| IRI or blank | Fragments | 361 | 316 | 23 | 0 | 1 |
| Any object | Fragments | 363 | 318 | 21 | 0 | 1 |

The two recovered Approved tasks share the `WebOnt-oneOf-004`
premise. A minimum cardinality of one requires a value in both
`{1,2,3,4}` and `{4,5,6}`. Their intersection is `{4}`.
Under the broader reading, [the checked example](../formal/lean4/L4Factoidal/OWL/CheckedMappingExamples.lean)
establishes consistency and entailment. The
[positive check](../formal/lean4/L4Factoidal/OWL/EnumerationOverlapCheck.lean)
rules out omission of the forced value. The
[negative check](../formal/lean4/L4Factoidal/OWL/EnumerationCounterCheck.lean)
finds a model of the premise and a clash with the assertion of 5 for
the named subject. The named-subject restriction matters because the
conclusion may reassign anonymous individuals. The example also tests
`04`, `05`, duplicated triples and reversal. Neither certificate receives
a case identifier.

On the broader reading, [three tasks](20261223-owl-arity-obstructions.md)
have a `mappedArity` role. This records an exclusion at CP 6 after
successful mapping. The remaining 18 errors involve 19 required roles.
Five fail an assignment
condition, four lack a header, three fail blank node conditions, three
fail at an imported header, two have no list sequence, one has
ambiguous headers and one fails XML syntax. See the [obstruction
table](test-results/owl-direct-blocked.tsv). An error counts as a
missing match even when the checker is justified in rejecting the input.

### All required forms

The [audit](../tools/owl-checked-mapping-audit.py) combines the selected
RDF/XML results with 103 [Functional Syntax readings](test-results/owl-checked-structural.tsv)
and their [role-specific input checks](test-results/owl-checked-functional.tsv).
The [Functional Syntax review](20261223-owl-functional-inputs.md)
states the assumptions about the header and proposed structure.
A task must match on **every** normative form. There are 411 tasks,
including 350 with the literal status Approved. For a task with mixed
outcomes, disagreement takes priority over error, then a missing side
model, then unknown. No matching entailment lacks its side model.

| Table 5 object | Grammar | Prefixes | All / 411 | Approved / 350 | Error | Unknown | Disagreement |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: |
| IRI or blank | Universal | Strict | 336 | 298 | 71 | 3 | 1 |
| Any object | Universal | Strict | 338 | 300 | 69 | 3 | 1 |
| IRI or blank | Fragments | Strict | 339 | 301 | 71 | 0 | 1 |
| Any object | Fragments | Strict | 341 | 303 | 69 | 0 | 1 |
| IRI or blank | Universal | Tolerant | 381 | 332 | 25 | 4 | 1 |
| Any object | Universal | Tolerant | 383 | 334 | 23 | 4 | 1 |
| IRI or blank | Fragments | Tolerant | 385 | 335 | 25 | 0 | 1 |
| Any object | Fragments | Tolerant | 387 | 337 | 23 | 0 | 1 |

The single disagreement is [WebOnt-description-logic-909](20261214-owl-direct-909.md)
(Extracredit). The selected reading has a model despite its
inconsistency label. No Approved task disagrees. The last row classifies
all 411 tasks. Its 13 Approved errors have the following causes.

| Required check | Affected Approved cases | Tasks |
| --- | --- | ---: |
| Assignments on the conclusion | `New-Feature-ObjectPropertyChain-001`, `New-Feature-ObjectPropertyChain-BJP-003` | 2 |
| List sequence on the premise | `New-Feature-Rational-002`, `New-Feature-Rational-003` | 2 |
| Blank node conditions | `owl2-rl-anonymous-individual`, `owl2-rl-valid-oneof` | 2 |
| Missing header on premise and conclusion | `WebOnt-I5.5-005` | 2 |
| Structural arity on the conclusion | `WebOnt-I5.26-009` | 1 |
| Ambiguous root or imported header | `WebOnt-miscellaneous-001`, `WebOnt-miscellaneous-002` | 2 |
| Conflicting Functional Syntax prefix bindings | `FS2RDF-no-builtin-prefixes-ar` | 1 |
| Undeclared class in the Functional Syntax non-conclusion | `New-Feature-Keys-007` | 1 |

The [property chain comparison](20261223-owl-chain-conclusions.md)
proves the first two obstructions on the same graphs that have valid
RDF-Based answers. A scoped parse that only borrows a declaration still
fails the mandatory typing requirement on the resulting closure.

The [rational number comparison](20261223-owl-rational-lists.md)
proves the next two obstructions on both readings. The original
RDF/XML graphs have models, and just one of those results agrees
with its Approved label.

A new model search alone cannot resolve a proved mapping obstruction.
Review the XML projection and the exact mapping clause against the
original document first. Keep any repaired document as a separate
experiment. For example, inserting a header changes the graph being
tested.

The last two tasks have matching RDF/XML answers. A reading in a
different form cannot supply the missing Functional Syntax input.
Four other Functional Syntax errors coincide with RDF/XML errors.
Using just one successful form would give 393 matches, a different
statistic. The three unknowns in the first row are
`WebOnt-miscellaneous-202`, `203` and `204`. The
[XML fragment laws](20261222-owl-grammar-scope.md) supply the
additional assumptions used to answer them.

## Reproduction

From `formal/lean4`, with the pinned catalogue in place, use Bash.

```bash
lake build L4Factoidal.SemanticsImports L4Factoidal.OWL.CheckedMappingArity \
  L4Factoidal.OWL.CheckedMappingTests L4Factoidal.OWL.CheckedMappingExamples \
  L4Factoidal.OWL.MappingArityFailureTests Harness.OwlFamilyInputs Harness.OwlStructuralInputs \
  L4Factoidal.OWL.FunctionalCheckTests L4Factoidal.OWL.FunctionalReviewTests
set -eo pipefail
lake env lean Harness/OwlCheckedMappingReview.lean | grep $'^ROW\t' | cut -f2- |
  diff -u ../../docs/test-results/owl-checked-mapping.tsv -
lake env lean Harness/OwlStructuralReview.lean | grep $'^ROW\t' | cut -f2- |
  diff -u ../../docs/test-results/owl-checked-structural.tsv -
lake env lean Harness/OwlFunctionalReview.lean | grep $'^ROW\t' | cut -f2- |
  diff -u ../../docs/test-results/owl-checked-functional.tsv -
python3 -I ../../tools/owl-checked-mapping-audit.py
python3 -I ../../tools/test-owl-checked-mapping-audit.py
```

The [replay](../formal/lean4/Harness/OwlCheckedMappingReview.lean)
supplies at most one document per import record plus the root and
allows 256 pairs per document. Proposal limits match the structural
review. With `--json` each score includes an `outstanding` array with
one entry per unresolved task. Each entry includes all normative
forms, even those that passed. `baselineDL` records the independent
membership table on its original reading. `mapping` describes the
selected RDF/XML reading. `prefix` records the Functional Syntax header
and `functional` records the diagnostic for each required role.
For the 24 tasks above use `anyObject.fragments.tolerant.all.outstanding`.
`--strict` exits unsuccessfully while any policy combination
lacks full coverage. The public atomic graph probe remains separate
and unchanged at 45 matches and 366 unknowns.

## Checks before the arity extension

The [Functional Syntax worknote](20261223-owl-functional-inputs.md)
records the latest checks. At the earlier checkpoint 366 OWL and import review targets built, including 53 new Lean
guards. Both TSV files reproduced byte for byte. The probe executable
and its checked Direct output also matched the previous checkpoint.
All 237 tests in the 13 OWL audit suites passed. The independent
import gate passed with 376 specification modules. The repository-wide
tail-recursion gate still flags the same 102 declarations as at the
previous checkpoint. No allowance was added.
