# OWL 2 RDF-Based inconsistency from class membership, 23 December 2026

Twenty-one Approved cases now have proofs of inconsistency under
[OWL 2 RDF-Based Semantics, Second Edition](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/).
The argument uses Definition 4.4 and the semantic conditions in §5.
Each proof works for any supplied RDF 2004 datatype specification
and either choice of support for tuple vocabulary. This review
does not change the Direct Semantics, OWL 1 or any profile grammar.

## Consequences of the W3C conditions

The [independent specifications](20261222-specification-imports.md)
include two new modules that quantify over arbitrary interpretations.

* [NominalPair](../formal/lean4/L4Factoidal/OWL/RdfBased/NominalPair.lean)
  uses Tables 5.5 and 5.9. Suppose one complete reading of a class
  enumeration includes two resources known to differ. Any two-entry
  reading of that class must have distinct entries. If they coincided,
  the extension would be a singleton. Two distinct names alone give
  no such inequality.
* [ModalWitness](../formal/lean4/L4Factoidal/OWL/RdfBased/ModalWitness.lean)
  uses Tables 5.6, 5.8, 5.12 and 5.13. Membership in an existential
  restriction supplies an edge to a member of the filler. Failure
  of a universal restriction supplies an edge to a nonmember.
  A universal can hold without any edges. The witnesses range over
  the entire resource domain. Two edges from the same resource must
  have equal targets when their properties share a functional
  superproperty. The proofs also cover inverse properties.

A helpful example is `WebOnt-description-logic-003`. Two existential
restrictions require targets inside and outside the same class. A
third restriction uses a subproperty of both functional properties.
Its target must equal both of the first two targets. Without that
common edge the two restrictions could use different resources.

In `WebOnt-I4.5-002`, the asserted edge from the UK to Kinnock and
the inverse property supply a witness in `owl:Thing`. The class
equivalence entails that Kinnock is a EuroMP. An explicit type
assertion puts Kinnock in its complement. The proof needs neither
distinct country names nor a closed-world assumption.

## Checking a finite presentation

[PointCheck](../formal/lean4/L4Factoidal/OWL/RdfBased/PointCheck.lean)
is an implementation client. Its input is a finite presentation of a
graph. The theorem `check_congr` proves identical answers for any two
presentations with the same triple membership. A single blank-node
assignment must satisfy the entire graph. The harness independently
replays each success with the triples reversed and with every triple
duplicated.

At one resource the checker represents equality with a term and
membership in its class by separate propositional variables. It
generates necessary conditions from the assertions and the complete
list readings it can establish. It never treats an unfinished list
as a shorter expression. The cases `502` and `504` in the WebOnt
description logic series use enumeration and class encodings,
respectively. Both can require propositional case splits.

[EdgeClauses](../formal/lean4/L4Factoidal/OWL/RdfBased/EdgeClauses.lean)
and [PathEffects](../formal/lean4/L4Factoidal/OWL/RdfBased/PathEffects.lean)
address resources by finite paths. Only a proved activation condition
permits a witness edge. Unused paths impose no edge requirement.
The valuation may assign the same resource to different paths.
For case `023`, three successive edges allow universal restrictions
on their inverses to carry a condition back to the starting resource.

[ClauseCheck](../formal/lean4/L4Factoidal/OWL/RdfBased/ClauseCheck.lean)
proves that a successful refutation excludes every satisfying valuation.
Given a putative model, the proofs construct such a valuation. This
contradiction proves inconsistency. A failed search supplies no model.

The following limits describe the current client. They are independent
of the semantic conditions.

* The client checks resource-only presentations of at most 768 distinct
  triples. It starts from subjects of selected type assertions and
  skips several vocabulary declarations as starting points.
* The first pass permits twelve nonunit decisions per branch. It can
  use existential witnesses and universal counterexamples one edge
  away. It stays local if the restriction index has over sixteen
  entries or the triple count times one plus the number of entries
  exceeds 2,048.
* For graphs of at most 140 triples with at most six positive steps,
  the one-edge pass can be followed by a three-edge pass. The deeper
  pass follows only existential restrictions selected by unit
  propagation. Every generated implication retains its guard.

## Results

Only the [rule table](test-results/owl-rdf-rule-transfer.tsv) gained
matches. All 21 changed rows previously lacked evidence. They are
`WebOnt-I4.5-002` and the `WebOnt-description-logic-` cases
`001–004`, `010–013`, `023`, `027`, `032–033`, `040`, `101–104`,
`110`, `502` and `504`. The other 678 rows stayed unchanged.
The 170 rule matches and 263 [joint-map matches](test-results/owl-rdf-joint-models.tsv)
are disjoint. The separate example datatype map contributes no credit.

| OWL 2 RDF-Based tasks | Matches | Disagreements | Unknown | Total |
|---|---:|---:|---:|---:|
| Consistency | 233 | 0 | 114 | 347 |
| Inconsistency | 61 | 2 | 65 | 128 |
| Positive entailment | 130 | 22 | 49 | 201 |
| Negative entailment | 9 | 0 | 14 | 23 |
| All statuses | 433 | 24 | 242 | 699 |
| Approved only | 317 | 14 | 169 | 500 |

All 130 matching positive entailments have premise models. All nine
matching negative entailments have models for the non-conclusion.
The joint map retains its external datatype assumptions.

Of 53 parsed resource-only inconsistency tasks, 51 match. The two
Proposed [list cases](20261223-owl-rdf-list-edges.md), `WebOnt-I5.5-003`
and `WebOnt-I5.5-004`, have models under the formalised conditions.
The 65 remaining inconsistency inputs include 51 with non-resource
terms and fourteen without normative RDF/XML. The 46 unresolved
tasks on parsed resource inputs are now 28 consistency, eleven
positive entailment and seven negative entailment tasks.

## Verification

[PointClausesTests](../formal/lean4/L4Factoidal/OWL/RdfBased/PointClausesTests.lean)
and [PointCheckTests](../formal/lean4/L4Factoidal/OWL/RdfBased/PointCheckTests.lean)
include negative controls for incomplete sequences, unproved
inequalities, missing inverse or functionality declarations,
vacuous universals, and distinct blank-node labels. Lean checks a
concrete contradiction for either tuple option by kernel reduction
of a one-edge search on the displayed presentation. Reducing the
presentation sort for that example got stuck. The catalogue rows
are executions of the proved checker, with no claim of a separately
kernel-reduced theorem for each document or a verified RDF/XML reader.

From `formal/lean4` run

```sh
lake build L4Factoidal.SemanticsImports L4Factoidal.OWL.RdfBased.PointClausesTests \
  L4Factoidal.OWL.RdfBased.PointCheckTests L4Factoidal.OWL.RdfBased.ValidityTransferTests \
  Harness.OwlRdfReplay $(awk '/^import / {print $2}' Harness/OwlRdf{Rules,Model,Joint}Review.lean | sort -u)
lake env lean Harness/OwlRdfRulesReview.lean
lake env lean Harness/OwlRdfModelReview.lean
lake env lean Harness/OwlRdfJointReview.lean
```

From the repository root run

```sh
python3 -I tools/foundation-gate.py
python3 -I tools/test-owl-catalogue-audit.py
python3 -I tools/owl-catalogue-audit.py \
  --rdf-rule-table docs/test-results/owl-rdf-rule-transfer.tsv \
  --rdf-joint-table docs/test-results/owl-rdf-joint-models.tsv --strict-rdf
```

The strict command still exits with status 1. It reports 266
outstanding tasks, including 183 Approved. See the
[compatibility review](20261222-owl-compatibility.md) for the distinct
Direct DL denominators and remaining work.
