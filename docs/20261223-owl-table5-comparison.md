# Two readings of OWL 2 Mapping Table 5, 23 December 2026

Allowing any RDF object for `y` in the `x rdf:first y` row of
[Table 5](https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/)
changes two Approved answers on one premise. The [earlier analysis](20261222-owl-mapping-readings.md)
explains the ambiguity and the evidence from OWL 1 list translation.
Both readings require a resource for the rest edge. This is a comparison
of interpretations of the 2012 text. It adds no W3C profile or tool option.

| RDF/XML reading | All tasks | Approved | Normative RDF/XML | Approved with normative RDF/XML | Disagreements | Unresolved |
|---|---:|---:|---:|---:|---:|---:|
| [IRI or blank node, default](test-results/owl-direct-witness-baseline.tsv) | 364/411 | 317/350 | 364/385 | 317/329 | 1 | 46 |
| [Any RDF object](test-results/owl-direct-table5-any-object.tsv) | 366/411 | 319/350 | 366/385 | 319/329 | 1 | 44 |

Counts measure agreement with catalogue answers. Neither row establishes
full DL conformance. Both retain the singleton model in
`WebOnt-description-logic-909` where the catalogue expects inconsistency.
Both include 26 tasks without normative RDF/XML in the unresolved total.
## Counting normative syntaxes

The [comparison by task](test-results/owl-direct-table5-syntax.tsv)
joins the alternative RDF/XML reading and the same Functional Syntax
answers by case IRI and test type. Each task counts once. A blank
syntax column means the case has no normative document in that form.
An unknown documents an outstanding answer for a required form.

| Reading of `rdf:first` | At least one form | Every form | Approved, at least one | Approved, every form |
| --- | ---: | ---: | ---: | ---: |
| [IRI or blank node](20261222-owl-direct-coverage.md) | 398/411 | 390/411 | 341/350 | 338/350 |
| Any RDF object | 400/411 | 392/411 | 343/350 | 340/350 |

Both increases concern the consistency and positive entailment tasks
for `WebOnt-oneOf-004`. Only their RDF/XML input interpretation changes.
These are counts of answers. Document alignment, logical scope and
validation of consistency obligations remain specific to the reviewed
reading in each of the earlier tables.

## What Lean proves

[MappingFirstTasks](../formal/lean4/L4Factoidal/OWL/MappingFirstTasks.lean)
relates [canonical parsing](https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Canonical_Parsing_of_OWL_2_Ontologies)
to the [test conditions](https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/).
For each required document, `DLInput` relates the RDF/XML syntax judgement,
a population meeting CP 6, its entire axiom closure and vocabulary scope.
`DLTask` uses one vocabulary and datatype map for all those closures and
requires the semantic result, including the consistency conditions for an
entailment test. The premises of separate tasks can be shared.

* `dlTask_iff` proves that agreement on every required retrieval preserves
  this judgement in both directions. Two mappings can agree by admitting
  no population. Agreement supplies no existence or consistency proof.
* `DLTask.of_logicalIds` transfers the logical part across equivalent
  axiom sets. A target document still needs independent evidence of
  syntax, mapping, DL conditions and scope.
* The [executable client](../formal/lean4/L4Factoidal/OWL/MappingFirstDLCheck.lean)
  proves `numericPairDL_tasks`. Given successful checks and the supplied
  syntax, graphs and resolution, the **same** closures justify consistency
  and positive entailment for every choice of the joint map parameters.
  Its [tests](../formal/lean4/L4Factoidal/OWL/MappingFirstDLTests.lean)
  also prove exclusion under the narrow reading for a one-cell example.

## What the replay checks

There are 482 uses of 385 distinct case and role pairs, comprising 288
premises, 86 conclusions and 11 non-conclusions. That last total of
385 pairs happens to equal the number of tasks with normative RDF/XML.
The [shared adapter](../formal/lean4/Harness/OwlFamilyInputs.lean) keeps the
original graph for 380 standalone inputs and separates blank node scopes
in four import families. Reordering or duplicating triples preserves the
prepared family by `prepare_congr`. One syntax failure,
`FS2RDF-literals-ar`, supplies no graph.

The comparison succeeds on 379 standalone inputs and all four import
families. For the exceptional premise `WebOnt-oneOf-004`, the broader
reading allows the list types to be consumed. The two enumerations have
only the integer 4 in common and the minimum cardinality forces a value.
The original documents supply the consistency and positive entailment
answers without deleting any statements or adding declarations.

The alternative table identifies the source of each answer.

| Source | Tasks | Evidence |
|---|---:|---|
| `agreement` | 365 | Existing witness result, with agreement checked for every required document. Includes the disagreement. |
| `listReading` | 2 | Separate checks for the exceptional pair, including source and closure conditions, scope and reasoning on the joint map. |
| `unmapped` | 18 | No answer on the required inputs. |
| `noNormativeRdfXml` | 26 | No normative RDF/XML form to test. |

The transfer preserves the limitations of the original witnesses. It
does not certify CP 6 for every original input. All 91 matching RDF/XML
entailment answers have [consistency evidence](test-results/owl-direct-validity.tsv).
Of 364 original matches, 361 have [scope evidence](test-results/owl-direct-scope.tsv)
for arbitrary external parameters. `WebOnt-miscellaneous-202` through
`204` require the [additional grammar assumptions](test-results/owl-direct-grammars.tsv).
The replays exercise the XML reader. The transfer theorems begin with
supplied graphs and syntax judgements.

## Reproduction

After building the targets in [the gate](../tools/check-w3c-semantics.sh),
run these commands from `formal/lean4`.

```sh
lake env lean Harness/OwlHeaderReview.lean > /tmp/owl-header.log
lake env lean Harness/OwlMappingReview.lean > /tmp/owl-mapping.log
python3 -I ../../tools/owl-witness-audit.py --log /tmp/owl-mapping.log \
  --input-log /tmp/owl-header.log \
  --preserve ../../docs/test-results/owl-direct-witness-baseline.tsv
python3 -I ../../tools/owl-witness-audit.py --log /tmp/owl-mapping.log \
  --input-log /tmp/owl-header.log --table5-tsv |
  diff -u ../../docs/test-results/owl-direct-table5-any-object.tsv -
lake env lean Harness/OwlDirectExamples.lean > /tmp/owl-functional.log
cat /tmp/owl-functional.log /tmp/owl-mapping.log |
  python3 -I ../../tools/owl-syntax-audit.py --log - --input-log /tmp/owl-header.log --table5-tsv |
  diff -u ../../docs/test-results/owl-direct-table5-syntax.tsv -
```

The audit checks labels, required roles, routes and evidence metadata.
It rejects missing or duplicate comparisons. The strict test continues
to require all 411 default answers to match.
