# OWL 2 RDF-Based consequences, 22 December 2026

The [2012 Recommendation](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/)
uses a single interpretation of all the names in a graph. A triple
set, an RDF collection and a search over a finite presentation of a
graph serve different purposes. In particular, the same list cell
can have more than one first or rest edge.

## What the specification says

The independent [OWL imports](../formal/lean4/L4Factoidal/OWL/Spec.lean)
include four more modules of consequences over arbitrary interpretations.
They add no conditions to the definition of an OWL model.

* [BooleanLaws](../formal/lean4/L4Factoidal/OWL/RdfBased/BooleanLaws.lean)
  and [OneOfLaws](../formal/lean4/L4Factoidal/OWL/RdfBased/OneOfLaws.lean)
  give the extension of a class for each reading of a sequence
  (Tables 5.4 and 5.5). A subclass judgement also needs both class
  memberships. Operand inclusion works in opposite directions for
  intersections and unions. Two enumerations can agree even when
  their sequences have different orders or repeat elements.
* [PropertyConsequences](../formal/lean4/L4Factoidal/OWL/RdfBased/PropertyConsequences.lean)
  identifies a singleton chain with a subproperty assertion given a
  sequence witness. It also proves that a functional property with
  domain equivalent to its own has-value restriction has a fixed
  value everywhere on that domain. Two such properties can thus be
  equivalent without being the same resource. An inequality between
  values of a functional property forces inequality of their subjects.
* [DataClash](../formal/lean4/L4Factoidal/OWL/RdfBased/DataClash.lean)
  treats disjointness as exclusion of a common ordered pair and proves
  consequences for sequence positions. A negative property assertion
  requires the three describing edges at the same resource. Object
  comparison in these statements is equality in the interpretation.

## What the clients establish

[ResourceEvidence.positive](../formal/lean4/L4Factoidal/OWL/RdfBased/ResourceEvidence.lean)
proves that a successful resource entailment check gives
`Rdf2004.Entails` for every supplied datatype map and either tuple
option. Its congruence theorem proves that the route as well as its
answer depends only on triple membership in the two graphs.

* [WitnessCheck](../formal/lean4/L4Factoidal/OWL/RdfBased/WitnessCheck.lean)
  checks one proposed substitution across the entire conclusion.
  The proof composes it with the premise assignment using the RDF
  interpolation lemma. Candidate selection uses named endpoints and
  may miss other choices. The kernel example verifies a supplied
  witness directly. The search also has a regression where the two
  edges separately have witnesses but no common one.
* [ChainCheck](../formal/lean4/L4Factoidal/OWL/RdfBased/ChainCheck.lean)
  applies a proved schema for any positive number of steps. Its
  default depth counts distinct rest triples. A cyclic reading may
  require a greater depth. The empty and singleton cases and the
  transitivity case require no list comprehension assumption.
* [BooleanCheck](../formal/lean4/L4Factoidal/OWL/RdfBased/BooleanCheck.lean)
  tries one reading per declaration in a canonical presentation.
  [OneOfCheck](../formal/lean4/L4Factoidal/OWL/RdfBased/OneOfCheck.lean)
  checks bounded readings ending at nil. Both can miss proofs.
* [DataClashCheck](../formal/lean4/L4Factoidal/OWL/RdfBased/DataClashCheck.lean)
  checks a common projected object and establishes inconsistency for
  every compatible RDF 2004 preimage under the joint datatype map.
  Other spellings of equal data values can escape this check.

## Replay of the pinned catalogue

The [rule replay](test-results/owl-rdf-rule-transfer.tsv) gained 23
positive entailments. Eight use Boolean expressions, six use additional
implications, four use chains, three use enumerations and two use blank
node substitution. The [joint replay](test-results/owl-rdf-joint-models.tsv)
gained three Approved inconsistencies, `New-Feature-DisjointDataProperties-001`,
`New-Feature-NegativeDataPropertyAssertion-001` and `rdfbased-sem-npa-dat-fw`.
Every changed row was previously unresolved.

| OWL 2 RDF-Based tasks | Rules | Joint map | Both | Matches | Disagreements | Unresolved |
|---|---:|---:|---:|---:|---:|---:|
| All 699 | 144 | 153 | 0 | 297 | 16 | 386 |
| Approved 500 | 114 | 96 | 0 | 210 | 10 | 280 |

There are 175 unresolved resource tasks, 172 involving other terms,
26 lacking normative RDF/XML, 12 with import context and one with
[malformed input](20261222-owl-mapping-readings.md). The 16 disagreements
remain visible. Requiring new lists or restrictions to exist can
change those answers. The extra conditions of §8 are informative.

The replays exercise parsing and execution on the catalogue, including
reversal and duplication controls. The kernel proofs start at the graph
or the stated projection boundary. The external datatype parameters
and the original XML bytes are separate validation obligations. These
results are independent of [Direct DL](20261222-owl-direct-coverage.md)
and of the OWL RL closure tests.

Reconcile the two tables from the repository root with

```sh
python3 -I tools/owl-catalogue-audit.py \
  --rdf-rule-table docs/test-results/owl-rdf-rule-transfer.tsv \
  --rdf-joint-table docs/test-results/owl-rdf-joint-models.tsv
```
