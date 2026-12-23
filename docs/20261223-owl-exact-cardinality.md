# Exact counts and OWL test evidence, 23 December 2026

[Previous checkpoint](20261223-owl-cardinality-refutations.md) ·
[Compatibility review](20261222-owl-compatibility.md) ·
[Independent imports](20261222-specification-imports.md)

[Next checkpoint](20261223-owl-unit-models.md) adds countermodels
in the reverse direction. The [Table 8.4 analysis](20261222-owl-comprehension-scope.md#table-84-alone)
explains why the conditional proofs now isolate individual rows.

## What an exact count means

If a subject has exactly two distinct successors, it has at least
two and at most two. The converse also holds. The hard part of
`WebOnt-cardinality-003` is that its RDF conclusion asks for
two restriction resources. Case 004 also needs an RDF list to represent
a singleton intersection. An interpretation can
satisfy the counting equivalence without supplying those resources.

Under the [2009](https://www.w3.org/TR/2009/REC-owl2-direct-semantics-20091027/)
and [2012](https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/)
Direct Semantics, [DirectExactBounds](../formal/lean4/L4Factoidal/OWL/DirectExactBounds.lean)
proves mutual entailment for the separate superclass axioms, their
intersection, and the corresponding equivalence axiom. These results
cover zero, unqualified counts and counts qualified by a class or
data range. They allow a shared context containing keys. The proof
checks that the replacement preserves named individual occurrences
relevant to the first edition. A singleton intersection denotes its
operand, but the OWL 2 structural production requires at least two
operands. The semantic identity alone cannot admit a document into DL.

There is also a [profile boundary](../formal/lean4/L4Factoidal/OWL/RdfBased/ExactBoundsTests.lean).
At zero the exact restriction has the same extension as the maximum
restriction. OWL 2 RL permits the latter in superclass position when
the property and qualifier satisfy its grammar. EL, QL and RL all
exclude the exact-count syntax and its expansion as an intersection
with a minimum. This holds for both object and data properties.

Under the [2012 RDF-Based Semantics](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/),
[ExactBounds](../formal/lean4/L4Factoidal/OWL/RdfBased/ExactBounds.lean)
uses sets of RDF 2004 statements for both graphs. Each graph has
its own blank-node assignment. The two graphs use the same typed
literal. Its value is a nonnegative integer in any premise model by
the vocabulary and datatype conditions. No lexical parser is assumed
by the transfer theorem.

| WebOnt cardinality case | Premise | Required evidence in every premise model |
| --- | --- | --- |
| 001 | Exact count 1 | Upper and lower restriction nodes for 1 |
| 002 | Upper and lower bounds 1 | Exact restriction node for 1 |
| 003 | Exact count 2 | Upper and lower restriction nodes for 2 |
| 004 | Intersection of bounds 2 | Exact restriction node for 2 and a singleton sequence |
| 006 | Named intersection of bounds 1 | Exact restriction node for 1 and a singleton sequence |

`entails_iff` is a necessary and sufficient condition for the graph
forms in either direction, including the named intersection. The
nodes need not be different. When one node supplies both bounds,
every subject must have the exact count. `with_cardinalities` uses
the unqualified rows of informative Table 8.4 to supply restrictions.
Table 8.1 supplies sequence readings for the intersection cases.
The stronger `with_comprehension` assumption excludes every model.
Neither is added to the default interpretation. A conditional
entailment also leaves the premise consistency obligation open.

## Concrete model

[ExactModel](../formal/lean4/L4Factoidal/OWL/RdfBased/ExactModel.lean)
uses the joint datatype map, its external lexical parameters and
two distinct legal XML forms. It works in both tuple modes. The
property denotes the universal object property. Each individual
therefore has arbitrarily many distinct successors, witnessed by
the nonnegative integers. Every finite exact count picks out the
empty class. The named class and the restriction can both denote
`owl:Nothing`. The minimum and maximum predicates have empty extensions.

This supplies a premise model for 001 and 003. No assignment can
satisfy even one required bound edge in that model. The two positive
tasks therefore disagree with their expected answers under these
formalised conditions. Adding comprehension changes the model class.
The reverse cases 002, 004 and 006 remain open in this replay.

The same model also satisfies the `WebOnt-equivalentClass-005`
premise. Two classes are each subclasses of an exact-one restriction
on the same property. Both classes may be empty. The theorem `comparison_iff`
shows that a countermodel needs an individual with the exact count
on which the classes differ. The universal role forces agreement,
so the separate negative entailment task remains open. The Direct
Semantics replay has its own countermodel for that task.

The [search](../formal/lean4/L4Factoidal/OWL/RdfBased/ExactModelCheck.lean)
chooses a single assignment for all occurrences, checks each triple
and validates every numeral against its datatype. Its congruence
theorems require equality of triple membership alone. In particular,
duplicate triples cannot raise a count. The replay reruns each
successful method with reversed and doubled inputs.
[The three concrete certificates](../formal/lean4/L4Factoidal/OWL/RdfBased/ExactModelCheckTests.lean)
also check the full statement sets for 001 and 003 and the premise of
`WebOnt-equivalentClass-005` with Lean's kernel.
The passage from an XML file to these sets is still a reader obligation.

## Plain literals

RDF 2004 distinguishes a plain literal such as `"x"` from
`"x"^^xsd:string`. Projection to the shared triple type loses this
distinction. On the original documents the equality proof applies
to `WebOnt-sameAs-001` (Approved), `WebOnt-FunctionalProperty-002`
and `WebOnt-InverseFunctionalProperty-002` (both Proposed).

[PlainXmlInput](../formal/lean4/L4Factoidal/OWL/RdfBased/PlainXmlInput.lean)
checks both XML trees, rules out datatype attributes, admits only
resources and untagged plain strings, and requires the same graph
from the RDF/XML reader with the original base. This is a sufficient
test on a restricted input language. XML and RDF/XML parsing remain
implementation steps. The proof does not certify a general parser.
[PlainXmlCheck](../formal/lean4/L4Factoidal/OWL/RdfBased/PlainXmlCheck.lean)
provides entailment and a premise model for those readings.
For every success, `projection_limit` also supplies a consistent
alternative premise with the same projection which fails to entail
the decoded target. The [vocabulary argument](../formal/lean4/L4Factoidal/OWL/RdfBased/PlainVocabulary.lean)
uses the requirement that the same vocabulary cover the target.
Even when the two terms denote the same value, a vocabulary covering
the typed literal can omit the plain spelling. An extra closure
assumption for plain spellings would change this argument. Hence the
document proof has its own score.

## Results

| OWL 2 RDF-Based evidence | Covered | Disagreements | Unknown |
| --- | ---: | ---: | ---: |
| All RDF 2004 preimages of the projections | 490 / 699 | 28 | 181 |
| Approved, same condition | 368 / 500 | 18 | 114 |
| Including the three exact-document proofs | 493 / 699 | 28 | 178 |
| Approved, including exact documents | 369 / 500 | 18 | 113 |

The [rules](test-results/owl-rdf-rule-transfer.tsv) contribute 170
matches and the [joint map](test-results/owl-rdf-joint-models.tsv)
320. All 130 positive matches have a premise model, and all ten
negative matches have a model of the non-conclusion. The 181 unknowns
include 102 inputs with non-resource terms, 40 with no evidence,
26 lacking normative RDF/XML, twelve requiring imports and one
premise parse failure. There are 26 countermodels to positive tasks
and two models of expected inconsistencies.

The [exact-document replay](test-results/owl-rdf-plain.tsv) covers
all 201 positive tasks. Of 194 parsed pairs, three have proofs and
191 have no proof by this method. Four require imports and three lack
normative RDF/XML. The audit requires each additional proof to fill
an unknown in both graph tables and have a joint model of the same
premise. The two totals in the table are alternative views of the
same 699 tasks.

## Verification

Run `tools/check-w3c-semantics.sh` for the build, replays and table
comparisons. These narrower commands check the saved ledgers from
the repository root. Both strict commands return 1 at this checkpoint.

```sh
python3 -I tools/test-owl-catalogue-audit.py
python3 -I tools/test-owl-plain-audit.py
python3 -I tools/owl-catalogue-audit.py \
  --rdf-rule-table docs/test-results/owl-rdf-rule-transfer.tsv \
  --rdf-joint-table docs/test-results/owl-rdf-joint-models.tsv --strict-rdf
python3 -I tools/owl-plain-audit.py --strict-documents
```
