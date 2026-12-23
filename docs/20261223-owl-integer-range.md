# OWL 2 RDF-Based integer ranges, 23 December 2026

## What the negative test requires

`WebOnt-I5.8-007` asks whether a datatype property with
`rdfs:range xsd:short` must have range `xsd:unsignedByte`.
A model with 256 among the property values refutes the entailment.
The conclusion also needs its own model under
[Conformance §3.1.2.2](https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/).
An empty extension suffices for the unsigned-byte range by itself.
Both arguments use the same datatype meanings.

## From interpretations to a search procedure

[IntegerRangeModel](../formal/lean4/L4Factoidal/OWL/RdfBased/IntegerRangeModel.lean)
uses the joint 33-name map and parameterises the existing interpretation
of maximum restrictions by two positive numbers. Interpret the ordinary
property name by the same resource as `owl:maxCardinality`. An RDF-Based
interpretation may give different names the same denotation. The two
values are 1 and a number at least 2. Both cardinality constraints on
the identity relation hold. The proof checks the other interpretation
conditions as well. For an integer datatype, the range assertion holds
exactly when both numbers lie within its bounds.

[IntegerRangeCounter](../formal/lean4/L4Factoidal/OWL/RdfBased/IntegerRangeCounter.lean)
is an implementation using this family of models. It tries 2 and values
immediately above the finite positive bounds of the integer family.
All constraints of the premise have to hold in a single interpretation.
A ground range triple in the goal must fail. A separate check on the
whole goal supplies the second model. Failure of the search leaves the
question open. For example, a counterexample that needs zero or a
negative value lies outside this family.

The [tests](../formal/lean4/L4Factoidal/OWL/RdfBased/IntegerRangeCounterTests.lean)
give a proof of both semantic results for the example graph sets,
parametric in the external XML witnesses, language-tag predicate, reading
and tuple setting. They prove invariance under reordering and repetition
of input triples. The 21 guards also exercise incompatible simultaneous
ranges, names with fixed meanings, blanks and malformed inputs.

## Results

These counts record the integer range checkpoint. The
[qualified and existential models](20261223-owl-qualified-and-existential-models.md#results)
update the live tables and address both `ObjectQCR-002` tasks.

In the [joint replay](test-results/owl-rdf-joint-models.tsv), exactly
one of 699 rows changed. The Approved negative test moved from unknown
to supported. The new counts include **325 matches** on the joint
map, of which **232** are Approved. The joint evidence covers 242
consistencies, 60 inconsistencies, eleven positive entailments and
twelve negative entailments.

| Evidence | All 699 | Approved 500 |
| --- | ---: | ---: |
| Joint map and rule transfer combined | 495 | 371 |
| Including exact-document gains | 499 | 372 |
| Disagreements | 30 | 19 |
| Remaining unknowns including exact-document gains | 170 | 109 |

The [RL-labelled file](20261223-owl-rl-first-order.md) now has 101
supported answers among 122 applicable tasks, including 84 among 98
Approved. Of the 58 Approved consistency or negative results without a
model from the extended closure, independent models now cover 55.
The [separate import comparison](20261223-owl-imports-and-complements.md)
addresses one exclusion outside the main replay.
The three remaining consistency tasks in the main replay are `WebOnt-imports-011`,
`New-Feature-ObjectQCR-002` and `New-Feature-DisjointDataProperties-002`.

## Reproduction

In `formal/lean4`, run
`lake build L4Factoidal.OWL.RdfBased.IntegerRangeCounterTests Harness.OwlRdfReplay`
then `lake env lean Harness/OwlRdfJointReview.lean`.
The [gate](../tools/check-w3c-semantics.sh) compares every row, including
disagreements and unknowns. From the repository root the catalogue,
plain literal and RL fixture audits check task identities and evidence.
Downgrading this countermodel to one without a goal model must lose
the paired result. Neither the RDF/XML parser nor the external XML and
datatype standards are certified by this replay.
