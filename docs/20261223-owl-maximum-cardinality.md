# Maximum cardinality, 23 December 2026

The Approved OWL 2 test `owl2-rl-invalid-leftside-maxcard` asks two
different questions about the same ontology. It has a model. It is
outside the EL, QL and RL profiles. It is listed as DL. A check of
one of these statements does not settle the others.

## Independent specifications

[ProfileMaximum](../formal/lean4/L4Factoidal/OWL/ProfileMaximum.lean)
uses the grammar of [OWL 2 Profiles, §§2–4](https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/).
The statements concern the expression as written, before rewriting
or searching for a model.

| Position | Object and data maximum restrictions |
|---|---|
| EL class expression | Excluded |
| QL subclass or superclass expression | Excluded |
| RL subclass or equivalent class expression | Excluded |
| RL superclass expression | Allowed for 0 or 1, subject to the property and filler productions |

The test puts `ObjectMaxCardinality(2 :op)` on the left of
`SubClassOf`. A bound of one on that side would still be excluded.
Moving the original bound to the right would still fail the numerical
condition. The [Lean examples](../formal/lean4/L4Factoidal/OWL/RdfBased/MaximumCheckTests.lean)
check these separately. They use a structural transcription for the
grammar and an RDF graph transcription for the model proof. They do
not certify a parser or the whole RDF-to-structural mapping.

[DirectMaximum](../formal/lean4/L4Factoidal/OWL/DirectMaximum.lean)
derives consequences of Tables 4, 6 and 7 of Direct Semantics in the
[2009](https://www.w3.org/TR/2009/REC-owl2-direct-semantics-20091027/)
and [2012](https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/)
editions. A functional property has at most one value for each
source. Inverse functionality applies that condition to the converse
relation. A positive maximum on any subset of the values then holds.
For the reverse direction a qualifier must cover the values being
counted, or another premise must prevent missed values. A range
axiom suffices for forward edges and a domain axiom for the converse.
Structural conditions on simple roles in OWL 2 DL are separate.

The [counterexample](../formal/lean4/L4Factoidal/OWL/DirectKeyTests.lean)
has three named objects. Each relates to the same object under p.
A nonempty class selects just one predecessor. Every object satisfies
the qualified maximum of one on the converse of p, while p fails
inverse functionality.

[MaximumLaws](../formal/lean4/L4Factoidal/OWL/RdfBased/MaximumLaws.lean)
uses [RDF-Based Semantics, Tables 5.1, 5.3, 5.6, 5.8 and 5.13](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/).
Given the restriction edges and a maximum of one, functionality is
equivalent to the restriction class containing every resource.
The statement assumes those edges. It cannot generate a restriction
node from a functional property. For a qualified bound the range
assertion gives the corresponding equivalence for `owl:onClass`
and `owl:onDataRange`. The latter case uses the datatype property
condition to establish membership in the literal value space.
A pair of fillers counts twice only when their denotations differ.

## One interpretation used by a client

The [previous model](20261223-owl-key-semantics.md#results) could not
supply the two maximum predicates by reassigning IRIs while preserving
the chosen type and datatype interpretations. The
[new construction](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/MaximumRole.lean)
changes property extensions. It keeps the original resource domain
and class extensions.

* The restriction denotes owl:Thing. Its property denotes identity.
  Every source has exactly one successor before qualification.
  In this interpretation `owl:onClass` denotes class equivalence.
* The maximum and qualified maximum predicates have the same extension.
  They relate owl:Thing to the [two distinct integer values](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/MaximumNumbers.lean)
  1 and 2. Other nonnegative integers still occur in the datatype.
  This specific choice permits a nonfunctional maximum predicate.
  A statement of maximum two does not entail maximum one in general.
* Both integers share a point in the finite comparison tables. In
  the full domain the [range proof](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/MaximumDomain.lean)
  checks that each datatype range contains **both** values. Identifying
  the two integers from their common point would give a false proof of
  functionality.
* The [negative assertion proof](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/MaximumProperties.lean)
  uses the changed relations even when one negative assertion refers
  to another. The [assembled interpretation](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/MaximumExistence.lean)
  checks the semantic tables for either tuple setting and RDF reading.

The [search](../formal/lean4/L4Factoidal/OWL/RdfBased/MaximumModelCheck.lean)
chooses a single assignment of names and blank nodes. It verifies every
triple. Its acceptance depends only on the members of the graph, so
permuting and repeating triples has no effect. Rejecting a graph gives
no semantic verdict. In particular, the two chosen integers impose no
bound on cardinalities in the specifications.

The [soundness and pairing proofs](../formal/lean4/L4Factoidal/OWL/RdfBased/MaximumModel.lean)
establish existence of RDF 2004 preimages and cover every such reading
of the accepted graphs. Consistency and entailment use the same
datatype parameters. As in the [key proofs](20261223-owl-key-semantics.md),
the replay fixes the IRI and language tag checks and assumes the
external datatype meanings, including two distinct legal XML lexical
forms. The executable catalogue replay starts from parser output.

## Results

Exactly three Approved consistency rows changed from unknown in the
[joint table](test-results/owl-rdf-joint-models.tsv).

| Test | Effect on strict coverage |
|---|---|
| `rdfbased-sem-restrict-maxcard-inst-obj-one` | Consistency and the premise model for the existing equality entailment |
| `rdfbased-sem-restrict-maxqcr-inst-obj-one` | Consistency and the premise model for the existing qualified equality entailment |
| `owl2-rl-invalid-leftside-maxcard` | Consistency, independently of the negative profile labels |

The two positive entailments already matched. A consistent premise
is an additional requirement of [OWL 2 Conformance §3.1.2](https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/#Semantic_Tests).
The audit joins only evidence methods with a proved pairing under
the same assumptions. The tests remove premise models and substitute
incompatible proof methods to check that distinction.

| RDF-Based tasks | Matching answers | Matches with required models | Disagreements | Unknown |
|---|---:|---:|---:|---:|
| All 699 | 408 | 405 | 22 | 269 |
| Approved 500 | 292 | 290 | 12 | 196 |

The 149 rule answers and 259 joint model or inference answers do not
overlap. Of the positive matches, 129 of 130 have a premise model.
Of the negative matches, seven of nine have an independent model of
the non-conclusion. The strict check fails on **294 tasks**. Three
matching answers still need models.

* `WebOnt-I4.5-001` needs a premise model involving an enumeration,
  an inverse property and an existential restriction.
* `WebOnt-description-logic-902` and `WebOnt-description-logic-904`
  need models of non-conclusions involving minimum bounds, intersection
  and subclass. Each non-conclusion stands alone. Its premise's
  disjointness constraints do not carry over to that model.

The [Direct DL results](20261222-owl-direct-coverage.md) are unchanged.
These tests do not measure the public reasoner's coverage.

## Verification

From `formal/lean4`, the following Bash commands build the proofs and
the imports used by the replays.

```bash
lake build L4Factoidal.SemanticsImports L4Factoidal.OWL.DirectKeyTests \
  L4Factoidal.OWL.RdfBased.MaximumCheckTests \
  $(awk '/^import / {print $2}' Harness/OwlRdf{Rules,Joint,Model}Review.lean | sort -u)
lake env lean Harness/OwlRdfRulesReview.lean
lake env lean Harness/OwlRdfJointReview.lean
lake env lean Harness/OwlRdfModelReview.lean
```

The [semantics gate](../tools/check-w3c-semantics.sh) compares the
per-task evidence with the checked-in rows. From the repository root,
run the audits below. The last command returns status 1 while any
obligations remain.

```sh
python3 -I tools/foundation-gate.py
python3 tools/test-owl-catalogue-audit.py
python3 tools/owl-catalogue-audit.py \
  --rdf-rule-table docs/test-results/owl-rdf-rule-transfer.tsv \
  --rdf-joint-table docs/test-results/owl-rdf-joint-models.tsv --strict-rdf
```
