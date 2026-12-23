# What a qualified maximum tells us about a complement

23 December 2026

In `New-Feature-ObjectQCR-002`, Peter has at most one child who is a
Woman. Meg and Stewie are children of Peter. Meg is a Woman and
Stewie is explicitly different from Meg. Both semantic accounts
exclude Stewie from Woman. The two conclusion documents ask for
different things.

## Direct Semantics

Under [2009](https://www.w3.org/TR/2009/REC-owl2-direct-semantics-20091027/)
and [2012](https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/)
Direct Semantics, the expression `ObjectComplementOf(:Woman)` denotes
the complement of the class extension. If Stewie belonged to Woman,
the qualified maximum of one would identify him with Meg. Therefore
Stewie belongs to the complement. The [Direct proofs](../formal/lean4/L4Factoidal/OWL/DirectQualifiedTests.lean)
instantiate the structural axioms, check vocabulary scope and give
a premise model. Without the inequality a model may identify the
children. This is also a regression test against assuming distinct
denotations for distinct names.

## RDF-Based Semantics

The [earlier entailment criterion](20261223-owl-imports-and-complements.md#qualified-maximum-and-a-complement)
requires an actual resource linked by `owl:complementOf` to Woman.
The [2012 interpretation tables](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/)
constrain the extension of such a resource if it exists. The additional
Boolean comprehension conditions in informative §8.2 supply one.

The [countermodel](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/QualifiedRole.lean)
interprets `fatherOf` as the universal relation and Woman as a
singleton containing just the denotation of `rdf:nil`. Meg denotes
that member. Stewie denotes a different resource. Every individual
has exactly one successor in the qualifying class. The maximum
restriction can therefore denote the universal class. Its qualified
numeral row allows one and two. Its unqualified maximum predicate is
empty. No resource has an `owl:complementOf` edge to Woman, even
among the datatype and assertion resources of the expanded model.
No assignment to the conclusion blank can satisfy that statement.

[The fixture theorem](../formal/lean4/L4Factoidal/OWL/RdfBased/QualifiedModelTests.lean)
uses the same twelve premise statements and five conclusion statements
as the entailment criterion. It proves consistency and non-entailment
on those RDF 2004 graphs. Permuting or repeating the input triples
does not affect the [assignment checker](../formal/lean4/L4Factoidal/OWL/RdfBased/QualifiedModelCheck.lean).
The [soundness proofs](../formal/lean4/L4Factoidal/OWL/RdfBased/QualifiedModel.lean)
apply to every valid premise graph with the checked projection.
The countermodel explains why the expected positive entailment
disagrees with these conditions. The replay records an Approved disagreement.

## An Approved negative test

In `WebOnt-allValuesFrom-002`, the individual i belongs to a subclass
of the restriction that all p-successors belong to c. The
non-conclusion asks for a p-successor of i who belongs to c.
One blank represents the successor in three statements. A separate
blank denotes an ontology instance.

[UniversalSuccessor](../formal/lean4/L4Factoidal/OWL/RdfBased/UniversalSuccessor.lean)
proves a criterion in any interpretation of the premise. The complete
goal holds exactly when i has a p-successor. The subclass condition
ensures its type, and the premise already provides an ontology instance.
Changing just the quantifier to `owl:someValuesFrom` makes the goal
follow in every model. The [fixture proofs](../formal/lean4/L4Factoidal/OWL/RdfBased/UniversalSuccessorTests.lean)
apply both results to the same ten premise and seven goal statements.

The [countermodel checker](../formal/lean4/L4Factoidal/OWL/RdfBased/AllValuesCounter.lean)
uses a property with no pairs. The universal restriction then holds
for every individual. It checks a second assignment for the full goal
to meet the independent consistency obligation. The choice of an
empty relation is a model construction. A missing assertion in an
input graph would not justify concluding that the relation is empty.

The [regression proofs](../formal/lean4/L4Factoidal/OWL/RdfBased/AllValuesCounterTests.lean)
connect the finite presentations to those graph sets. The controls
also try an asserted successor, an existential restriction and a
contradiction in the goal. Each prevents this proposal from receiving
credit.

## Two Proposed negative tests

* [WebOnt-someValuesFrom-002](../formal/lean4/L4Factoidal/OWL/RdfBased/SomeValuesCounterTests.lean)
  uses `premises002#o` in the premise and `premises001#o` in the
  non-conclusion. A singleton relation and singleton filler class
  satisfy the restriction. The other IRI can denote an individual
  outside the class. The regression test changes the queried IRI to
  the premise spelling and checks that the same proposal fails. This
  failure gives no information about entailment for that spelling.
  An existential restriction only requires one qualifying successor.
* [WebOnt-Ontology-003](../formal/lean4/L4Factoidal/OWL/RdfBased/NoOntologyCounterTests.lean)
  requires an anonymous instance of `owl:Ontology` in the conclusion.
  The [header criterion](../formal/lean4/L4Factoidal/OWL/RdfBased/OntologyHeader.lean)
  separates the six consequences of class equivalence and membership
  from the existence of an ontology instance. The header blank must
  be fresh in the rest of the graph.
  A [model with an empty ontology class](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/NoOntology.lean)
  satisfies the premise. A missing explicit header alone would prove
  nothing. For example, an `owl:imports` statement also requires an
  ontology instance.

Each negative test has a separate consistency proof for its entire
non-conclusion, as required by [OWL 2 Conformance §3.1.2.2](https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/).
Both checks require a single assignment throughout each graph.
Blank nodes in separate graphs have independent scopes.

## Disjoint data properties

The independent [DataGroupEntailment](../formal/lean4/L4Factoidal/OWL/RdfBased/DataGroupEntailment.lean)
specification derives pairwise difference of the three subjects when
the same data value occurs with three disjoint properties. The
[fixture proof](../formal/lean4/L4Factoidal/OWL/RdfBased/DataGroupEntailmentTests.lean)
preserves the plain literal `"Peter Griffin"` in the RDF 2004 graph.
It characterises the remaining obligation for the full
`owl:AllDifferent` graph of `New-Feature-DisjointDataProperties-002`.
The model must contain the required sequence of subjects. The list of
properties in the premise cannot supply that witness by itself.
Sequence comprehension in informative Table 8.1 suffices. Neither
catalogue task receives credit from this conditional theorem.
The [subsequent model construction](20261223-owl-disjoint-data.md)
proves consistency and refutes the full conclusion under the stated
RDF-Based conditions.

## Results

These are the counts at the two checkpoints below. See the [updated totals](20261223-owl-disjoint-data.md#results).

Across these two checkpoints the [joint replay](test-results/owl-rdf-joint-models.tsv)
changes five of the 699 answers. The four new matches are one Approved
consistency, one Approved negative entailment and two Proposed negative
entailments. The fifth change is the Approved positive disagreement.
No previously answered task changed its verdict. Combining this evidence with [the rule proofs](test-results/owl-rdf-rule-transfer.tsv)
gives the following counts.

| Graph projections | Tasks | Matches | Disagreements | Unknown |
| --- | ---: | ---: | ---: | ---: |
| Consistency | 347 | 243 | 0 | 104 |
| Inconsistency | 128 | 111 | 2 | 15 |
| Positive entailment | 201 | 130 | 29 | 42 |
| Negative entailment | 23 | 15 | 0 | 8 |
| All | 699 | 499 | 31 | 169 |
| Approved only | 500 | 373 | 20 | 107 |

Each of the 130 positive matches has a premise model. Each of the 15
negative matches has a non-conclusion model. The strict graph audit
fails on 200 tasks. [The compatibility review](20261222-owl-compatibility.md)
reports the separate counts after adding exact XML evidence and after
following supplied import links. The [RL-labelled review](20261223-owl-rl-first-order.md)
now has independent model support for 56 of the 58 Approved answers
based on absence in the closure run, or 57 with the linked import.

## Scope and verification

The Direct proofs assume the transcribed structural objects. The
RDF-Based proofs use the [joint datatype specification](20261222-owl-rdf-expanded-model.md)
with its external standards, XML witnesses, both RDF readings and
either setting for tuple support. The catalogue replay tests the
reader and the proposed assignments. It does not certify the RDF/XML
parser or turn these model constructions into a complete reasoner.

From `formal/lean4`, build these targets with Lake, then run the
joint replay. The regression gate also compares the individual rows
with the checked-in table.

```sh
lake build L4Factoidal.SemanticsImports L4Factoidal.OWL.DirectQualifiedTests \
  L4Factoidal.OWL.RdfBased.DataGroupEntailmentTests \
  L4Factoidal.OWL.RdfBased.UniversalSuccessorTests \
  L4Factoidal.OWL.RdfBased.AllValuesCounterTests \
  L4Factoidal.OWL.RdfBased.NoOntologyCounterTests \
  L4Factoidal.OWL.RdfBased.SomeValuesCounterTests \
  L4Factoidal.OWL.RdfBased.QualifiedModelTests Harness.OwlRdfReplay
lake env lean Harness/OwlRdfJointReview.lean
```

From the repository root run the audits for each choice of inputs.
Adding `--strict-rdf` to the first command requires complete coverage.

```sh
python3 -I tools/owl-catalogue-audit.py \
  --rdf-rule-table docs/test-results/owl-rdf-rule-transfer.tsv \
  --rdf-joint-table docs/test-results/owl-rdf-joint-models.tsv
python3 -I tools/owl-plain-audit.py
python3 -I tools/owl-import-audit.py
python3 -I tools/owl-rl-evidence-audit.py
```
