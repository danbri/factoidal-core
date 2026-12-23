# Minimum cardinality, 23 December 2026

Three questions about a cardinality restriction have different answers.
Is the expression in a profile grammar? What does it mean in every
interpretation? Can we exhibit one model of a particular graph?
The first two questions belong to the independent specifications.
The third is a client of those specifications.

## Grammar and meaning

[ProfileMinimum](../formal/lean4/L4Factoidal/OWL/ProfileMinimum.lean)
proves that EL, QL and RL exclude object and data minimum and exact
cardinality expressions, including the qualified forms. This covers
all class expression positions of the [2012 grammars](https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/).
The RL superclass production for [maximum zero or one](20261223-owl-maximum-cardinality.md)
does not cover a minimum of one.

The Approved test identified as `owl2-rl-valid-mincard` uses
`SubClassOf(:C ObjectMinCardinality(1 :OP))`. Its case IRI contains
`invalid-mincard`. Neither label is a reliable classification.
The [tests](../formal/lean4/L4Factoidal/OWL/RdfBased/MinimumCheckTests.lean)
prove separately that the structural axiom is excluded from all three
profiles and that the RDF graph has a model. They transcribe the
graph and axiom independently. The [Direct scope review](test-results/owl-direct-scope.tsv)
also records a consistency match and three profile exclusions.

[MinimumLaws](../formal/lean4/L4Factoidal/OWL/RdfBased/MinimumLaws.lean)
uses arbitrary interpretations of the [RDF-Based tables](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/).
Its statements are independent of the catalogue reader, name assignment
and any limit on search.

* Every resource has at least *n* distinct successors under the
  universal property, for every natural *n*. The distinct nonnegative
  integer values are enough. No assumption of distinct IRI denotations
  is required.
* A minimum of one and an existential restriction to `owl:Thing`
  on the same property have equal extensions when both descriptions
  are present. This is a semantic equivalence. Profile checking still
  examines the constructor supplied.
* Suppose properties *p* and *q* are subproperties of *r*, with
  disjoint ranges. At any member of both minimum restrictions, the
  two families of successors must be disjoint. Concatenating the
  injective families gives at least *n + m* distinct successors of
  *r*. If the restrictions and the intersection list exist, Table 5.8
  gives the corresponding subclass edge.

## Why the four description logic cases differ

| WebOnt test suffix | Minimum for p | Minimum for q | Claimed minimum for r | Direct DL replay | RDF-Based replay |
|---|---:|---:|---:|---|---|
| 901 | 2 | 3 | 5 | Entailed | Countermodel, disagreement |
| 902 | 2 | 3 | 6 | Not entailed | Countermodel and consistent non-conclusion |
| 903 | 200 | 300 | 500 | Entailed | Countermodel, disagreement |
| 904 | 200 | 300 | 600 | Not entailed | Countermodel and consistent non-conclusion |

The [Direct proof](../formal/lean4/L4Factoidal/OWL/DirectDisjointBounds.lean)
evaluates structural expressions. The RDF-Based conclusion instead asks
for resources describing the restrictions and a list. The premise
allows a model with an empty extension of `rdf:first`. No assignment
to the blank nodes of that conclusion can work there. The conditional
addition law therefore leaves the positive disagreements visible.
The comprehension conditions of the informative correspondence
appendix would change the existence question.

For 902 and 904 the expected answer is negative. [OWL 2 Conformance
§3.1.2.2](https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/#Semantic_Tests)
also requires consistency of the proposed non-conclusion. That graph
is considered on its own. In particular, the premise's disjoint
ranges do not constrain this second model.

## The two models and the checker

[MinimumModelCheck.paired](../formal/lean4/L4Factoidal/OWL/RdfBased/MinimumModel.lean)
combines a premise countermodel with a separate model of the target.
Both use the same joint datatype map, RDF reading and tuple option.
The theorem includes existence of RDF 2004 preimages and covers every
preimage of the accepted graphs.

In the second model the property names can denote the universal
property. The class and restriction names can denote `owl:Thing`.
Two list cells read as two occurrences of that same class. RDF graphs
are extensional sets of triples. Two positions in a sequence can
still denote the same object.

The [model](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/MinimumExistence.lean)
shares property calculations with the maximum model. In the maximum
model the restriction uses identity and selects one and two. In the
minimum model it uses the universal property and the whole
nonnegative value space. The finite sample used to check some
property comparisons does not bound that space. The domain, range
and negative assertion conditions use the actual extensions.

The [regression proofs](../formal/lean4/L4Factoidal/OWL/RdfBased/MinimumCheckTests.lean)
give an explicit premise assignment for 902 and 904. All three
properties have empty extensions, and the two disjoint ranges are
empty. The tests also run the executable assignment search separately.
Both paths use the same proof of the additional model obligation.

The [checker](../formal/lean4/L4Factoidal/OWL/RdfBased/MinimumModelCheck.lean)
proposes a natural number from a literal, then independently checks
its datatype, lexical form and exact value. The [shared verification](../formal/lean4/L4Factoidal/OWL/RdfBased/CardinalityModelCheck.lean)
checks the subject, predicate and object of every triple under one
assignment. The assignment and result are invariant under changes
of list presentation preserving membership. Failure only rejects a
candidate. The catalogue reader and search are implementation code.

## Results

| RDF-Based tasks | Matching answers | With required models | Disagreements | Unknown |
|---|---:|---:|---:|---:|
| All 699 | 409 | 408 | 22 | 268 |
| Approved 500 | 293 | 292 | 12 | 195 |

The [joint replay](test-results/owl-rdf-joint-models.tsv) adds one
consistency match and supplies missing models for two existing
negative matches. The 149 [rule matches](test-results/owl-rdf-rule-transfer.tsv)
are unchanged. All nine matched negative tasks have independent
models of their non-conclusions. The catalogue has 23 negative tasks
in total. Of 130 matched positive tasks, 129 have premise models.
The exception is `WebOnt-I4.5-001`. The strict check still fails on
291 tasks, including 208 Approved tasks.

These results assume the external datatype and lexical parameters,
including two distinct legal XML forms. They start from parsed
graphs. They do not establish end-to-end parser correctness, the
coverage of the public reasoner or complete OWL conformance. The
[Direct DL counts](20261222-owl-direct-coverage.md) are separate.

## Remaining premise

In `WebOnt-I4.5-001`, the rule proof obtains Kinnock's membership of
`EuroMP` using the inverse of `hasEuroMP` and an existential
restriction. Proving that membership leaves a separate problem of
satisfying the whole premise. Its six country names may co-refer.
The RDF collection still needs a reading with six positions. The
edge from the UK to Kinnock also rules out the empty-property
assignment used for 902 and 904. A candidate model needs simultaneous
proofs for the enumeration, the nonempty inverse pair, the domain
and the existential restriction.

## Verification

From `formal/lean4` run the Lean checks and replays.

```bash
lake build L4Factoidal.SemanticsImports L4Factoidal.OWL.RdfBased.MinimumCheckTests \
  L4Factoidal.OWL.RdfBased.MaximumCheckTests \
  $(awk '/^import / {print $2}' Harness/OwlRdf{Rules,Joint,Model}Review.lean | sort -u)
lake env lean Harness/OwlRdfRulesReview.lean
lake env lean Harness/OwlRdfJointReview.lean
lake env lean Harness/OwlRdfModelReview.lean
```

The [semantics gate](../tools/check-w3c-semantics.sh) compares the rows.
From the repository root the following audits test the separation of
imports and evidence. The last command exits with status 1 while
any obligation remains open.

```sh
python3 -I tools/foundation-gate.py
python3 tools/test-owl-catalogue-audit.py
python3 tools/owl-catalogue-audit.py \
  --rdf-rule-table docs/test-results/owl-rdf-rule-transfer.tsv \
  --rdf-joint-table docs/test-results/owl-rdf-joint-models.tsv --strict-rdf
```
