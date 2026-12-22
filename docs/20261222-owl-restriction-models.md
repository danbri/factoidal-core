# OWL 2 RDF-Based models with and without restriction links

22 December 2026

Consider this graph.

```turtle
@prefix owl: <http://www.w3.org/2002/07/owl#> .
_:r a owl:Restriction ;
    owl:onProperty owl:topObjectProperty ;
    owl:someValuesFrom owl:Thing .
```

There is an interpretation that satisfies the graph. There is also
an interpretation of the empty graph in which no blank node assignment
can satisfy it. The two models use the same OWL 2 datatype map, RDF
reading and tuple option. This is the basis of a valid negative
entailment test under OWL 2 Conformance §3.1.2.2.

## Why the two models are possible

[Table 5.6](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/)
constrains the extension of a restriction when certain edges exist.
An arbitrary interpretation need not create a resource for each
syntactically possible restriction. No [extra comprehension conditions](20261222-owl-comprehension-scope.md)
are needed in either direction here.

* The first assignment sends `owl:onProperty` to a property with no
  pairs. This preserves the earlier countermodels to conclusions
  requiring an `owl:onProperty` link.
* In the [second assignment](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/Linked.lean)
  the extension of `owl:onProperty` is the singleton pair consisting
  of the universal class and the universal object property. The
  extension of `owl:Restriction` is the set of classes. The three
  properties `owl:someValuesFrom`, `owl:allValuesFrom` and
  `owl:hasValue` denote the same resource as `owl:equivalentClass`.
  These are choices for one interpretation.

For the second assignment take any filler linked to the subject of
that pair. Its class extension equals that of the universal class.
Every resource has a successor in the filler, every successor belongs
to the filler, and every resource is related to the filler itself.
This verifies all three equivalences in [the restriction proof](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/LinkedTables.lean).
The remaining rows have empty triggering properties.

## What is checked where

The [generator](../tools/gen-owl-model.py) proposes finite relations.
The Lean model verifies their use in both interpretations. Property
15 supplies the new pair. Property 17 also carries `owl:members` and
`owl:distinctMembers`. Its link from the universal class to `rdf:nil`
supplies the empty sequence witnesses for Table 5.10. The actual
resource domain of the [expanded model](20261222-owl-rdf-expanded-model.md)
includes the datatype values and is independent of this finite
indexing scheme.

[LinkedExistence](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/LinkedExistence.lean)
rechecks the interpretation conditions, preserving the RDF and RDFS
axioms, all container membership properties, datatype meanings and
facets. It uses the same external IRI, tag and datatype parameters and
the same assumption of two distinct legal XML forms. The W3C table
predicates are unchanged.

[RestrictionModelCheck](../formal/lean4/L4Factoidal/OWL/RdfBased/RestrictionModelCheck.lean)
is an implementation client. It proposes one assignment for a whole
resource graph, then checks membership in a collection of 17 ground
facts. The [soundness proof](../formal/lean4/L4Factoidal/OWL/RdfBased/RestrictionModel.lean)
establishes every one of these facts in the second model. The search
depends only on set membership. It is incomplete, for example for
cardinality constraints and data literals.

[ValidityTransferTests](../formal/lean4/L4Factoidal/OWL/RdfBased/ValidityTransferTests.lean)
pairs the two evidence types for the graph above. Adding an impossible
class membership defeats the conclusion consistency check. Using the
same restriction as the premise defeats the countermodel check.

## Consistency and OWL 2 RL

Three Approved fixtures check both consistency and profile membership.
The catalogue records explicit negative as well as positive membership
assertions. The independent XML audit checks those assertions alongside
the consistency results.

| Fixture | OWL 2 RL label | RDF-Based consistency |
| --- | --- | --- |
| `owl2-rl-invalid-leftside-allvaluesfrom` | Outside | Consistent |
| `owl2-rl-invalid-rightside-somevaluesfrom` | Outside | Consistent |
| `owl2-rl-valid-rightside-allvaluesfrom` | Inside | Consistent |

The [OWL 2 RL grammar](https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/#OWL_2_RL)
distinguishes subclass and superclass positions. RDF-Based consistency
asks for an interpretation of a graph. Checking the second question
contributes no credit toward implementing the first.

## Results

The [recorded joint replay](test-results/owl-rdf-joint-models.tsv)
has 19 new consistency answers relative to the [class identity
review](20261222-owl-rdf-premise-models.md). Seventeen are Approved.
Fourteen supply the missing premise model for an existing positive
entailment answer. Both the [rules](test-results/owl-rdf-rule-transfer.tsv)
and [substitute-map examples](test-results/owl-rdf-example-models.tsv)
reproduce their previous tables. Only the rules and joint map count.

| Tasks | Rules | Joint map | Distinct matches | Disagreements | Unresolved |
| --- | ---: | ---: | ---: | ---: | ---: |
| All 699 | 149 | 196 | 345 | 16 | 338 |
| Approved 500 | 118 | 130 | 248 | 10 | 242 |

Of the positive answers, 99 of 130 have the premise model required by
OWL 2 Conformance §3.1.2.1. The figure for Approved tasks is 79 of 98.
For negative answers the independent non-conclusion model is available
in one of six cases, or one of two Approved. The replay exercises the
RDF/XML parser. It applies the same checks after reversal and after
doubling all triples. The logical claims are conditional on the input
graphs and datatype parameters.

The remaining cases include 127 resource inputs without evidence, 172
with non-resource terms, 26 without normative RDF/XML, 12 requiring
imports and one premise parse failure. For example, the universal
property used here cannot satisfy the functional property requirements
of `WebOnt-equivalentProperty-004` and `WebOnt-equivalentProperty-005`
on this non-singleton domain. An independent model for those premises
is still needed.
