# A model with nonempty RDF collections, 22 December 2026

## Which repetitions matter

An RDF graph is a set of triples. If two documents assert exactly the
same triples, reversing their order or writing each triple twice cannot
change satisfaction. A sequence read from a graph can still contain the
same value at two positions. For instance, the following graph uses two
different cells to list one class twice.

```turtle
@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
@prefix owl: <http://www.w3.org/2002/07/owl#> .
_:head rdf:first owl:Thing ; rdf:rest _:tail .
_:tail rdf:first owl:Thing ; rdf:rest rdf:nil .
```

In [OWL 2 RDF-Based Semantics, Second Edition](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/),
Tables 5.4–5.5 give the same extension for the intersection and
union of repeated copies of a class. The enumeration of those copies
contains the class resource itself. Tables 5.9–5.10 compare positions.
The two positions in this example cannot be pairwise disjoint because
`owl:Thing` has a member. Two copies of an empty class can be pairwise
disjoint. Neither pair meets the distinctness condition for
`owl:AllDifferent`.

[RepeatedClasses](../formal/lean4/L4Factoidal/OWL/RdfBased/RepeatedClasses.lean)
proves these statements for arbitrary nonempty lists of equal
denotations. The names in the graph may differ. A common extension
alone does not imply a common denotation. This specification module
uses neither a parser nor an algorithm for traversing collections.

## A consistency witness

The construction described here is the original six-cell chain.
The [later interpretation](20261223-owl-rdf-class-witnesses.md)
adds a separate singleton containing the empty class. Its scope
and results are recorded separately.

[ClassList](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/ClassList.lean)
gives one possible interpretation at the same datatype map as the
[restriction models](20261222-owl-restriction-models.md). Its six
successive cells end at `rdf:nil` and each has `owl:Thing` as its
first value. In this interpretation `rdf:List` denotes the universal
class. The [ground proof](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/ClassListExistence.lean)
checks the seven affected RDF and RDFS axiom rows and preserves
all container membership properties.

The [sequence proof](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/ClassListEdges.lean)
classifies every finite reading. Only the last cell has a singleton
reading. The [Boolean conditions](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/ClassListTables.lean)
also require the converse implications. In this domain no class has
just the resource denoting `owl:Thing` as its extension. That fact
justifies the absence of an enumeration link for a nonempty reading.
The [relation proofs](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/ClassListRelations.lean)
check the empty reading and the singleton separately. For example,
the singleton has an all-disjoint-classes witness. It has no
all-disjoint-properties witness because its entry is outside the
property extension.

[ClassListCarrier](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/ClassListCarrier.lean)
assembles the conditions of §§4–5. The result is parameterised by
the joint datatype assumptions including an XML value pair, both
RDF 2004 readings and both settings for optional tuple extensions.
It does not impose informative comprehension conditions from §8.

## Where search enters

[ClassListCheck](../formal/lean4/L4Factoidal/OWL/RdfBased/ClassListCheck.lean)
uses distance to `rdf:nil` to propose assignments. It checks every
triple against a common interpretation, including shared tails,
protected names and conflicting edges. The theorem `check_congr`
makes acceptance invariant under equality of triple sets. The
[soundness proof](../formal/lean4/L4Factoidal/OWL/RdfBased/ClassListConsistency.lean)
keeps the first relation during renaming and checks stability at
all active facets. Search failure gives no inconsistency result.

The [negative control](../formal/lean4/L4Factoidal/OWL/RdfBased/ValidityTransferTests.lean)
uses an empty premise and a singleton list conclusion. At the same
parameters there is a model of the conclusion and a different model
of the premise without a first edge. This checks both obligations of
[OWL 2 Conformance §3.1.2.2](https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/).

## Catalogue evidence

The [joint replay](test-results/owl-rdf-joint-models.tsv) gains 17
consistency answers over the [previous review](20261222-owl-restriction-models.md).
Twelve are Approved. The gains cover the seven `WebOnt-I5.26` cases,
five `rdfbased-sem-bool` cases, `WebOnt-intersectionOf-001`,
`WebOnt-unionOf-001` and `002`, and two tests of unions outside
the RL grammar. A negative profile label is compatible with
RDF-Based consistency.

| Task set | Rules | Joint | Matches | Disagreements | Unknown |
|---|---:|---:|---:|---:|---:|
| All 699 | 149 | 213 | 362 | 16 | 321 |
| Approved 500 | 118 | 142 | 260 | 10 | 230 |

The [rule evidence](test-results/owl-rdf-rule-transfer.tsv) for
eight Boolean entailments now has independent premise models.
This brings the count of paired positive answers to 107/130 overall
and 84/98 Approved. In `WebOnt-I5.5-007` the non-conclusion
describes nested collections sharing a tail. The countermodel
previously established non-entailment. A model of the non-conclusion
now establishes the other validity condition, bringing the count to
2/6 overall and 1/2 Approved. This extra evidence does not add a task.

The remaining unknowns comprise 172 inputs with non-resource terms,
110 resource tasks without evidence, 26 without normative RDF/XML,
12 with imports and one unparsed premise. The
[example-map replay](test-results/owl-rdf-example-models.tsv) is
unchanged and excluded from these scores. The graphs still come from
the RDF/XML reader. The proofs concern its graph output.
