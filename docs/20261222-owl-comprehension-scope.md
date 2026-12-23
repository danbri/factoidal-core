# OWL RDF-Based models and additional existence assumptions

22 December 2026

[OWL 2 RDF-Based Semantics §8](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/#Appendix:_Comprehension_Conditions_.28Informative.29)
calls its comprehension conditions informative and warns that the
combination can be inconsistent. Two different pairs of existence
requirements already suffice.

## Table 8.4 alone

[RestrictionComprehension](../formal/lean4/L4Factoidal/OWL/RdfBased/RestrictionComprehension.lean)
derives a contradiction without any Boolean constructor, list, or
multiple-property restriction. The two relevant rows quantify over
all properties. In particular, the qualified maximum row with
`owl:onClass` admits the identity relation.

1. The self row supplies R with `owl:onProperty rdf:type`. By Table
   5.6, x belongs to R exactly when x belongs to itself.
2. R is a class. The qualified maximum row supplies C with
   `owl:onProperty owl:sameAs`, `owl:onClass R` and bound zero.
3. The only identity successor of x is x itself. Thus x belongs to C
   exactly when x does **not** belong to R.
4. Substituting C for x yields C ∈ C if and only if C ∉ C.

The five edges in steps 1 and 2 suffice for the contradiction.
The informative assumptions force their existence, even for an empty
graph. The normative interpretation conditions alone leave their
existence open. [Lean controls](../formal/lean4/L4Factoidal/OWL/RdfBased/RestrictionComprehensionTests.lean)
check the difference at a map with a known model. Full Table 8.4
would make every entailment vacuous. Its use cannot resolve a test.

The `someValues`, `selfRestrictions` and `unqualifiedCardinalities`
selectors let proofs assume just the relevant rows. For instance,
`ExactBounds.target_with_rows` needs the exact row in one direction
and just the lower and upper rows in the other. Showing that the
selected conditions have a model is a separate obligation.

## The self and complement rows

1. A resource exists and belongs to `owl:Thing`. Therefore `rdf:type`
   has an edge and denotes a property.
2. The self row in Table 8.4 provides a restriction R on `rdf:type`.
   In Tables 5.2 and 5.3 the subject of the `owl:onProperty` edge is
   a restriction and hence a class.
3. For every x, Table 5.6 says that x belongs to R exactly when x
   belongs to itself.
4. The complement row of Table 8.2 provides a class C complementary
   to R. By Table 5.4, C belongs to C exactly when C does not belong
   to R. Applying step 3 to C yields a contradiction.

The [proof over interpretations](../formal/lean4/L4Factoidal/OWL/RdfBased/ComprehensionScope.lean)
works with every supplied datatype map, either setting of tuple support
and even an empty collection of graphs. The argument requires no
uniqueness condition on restrictions or names. With both extra tables
enabled, universal quantification over interpretations proves any
entailment vacuously. This cannot justify a positive conformance test.

[PropertyConsequences.no_self_complement](../formal/lean4/L4Factoidal/OWL/RdfBased/PropertyConsequences.lean)
isolates the normative part. If the following edges occur together,
the graph is already inconsistent, without any existence assumption.

```turtle
@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
@prefix owl: <http://www.w3.org/2002/07/owl#> .
_:r owl:hasSelf true .
_:r owl:onProperty rdf:type .
_:c owl:complementOf _:r .
```

The self row of Table 8.4 supplies the typed Boolean true. Table 5.6
uses the presence of the `owl:hasSelf` edge with any object. The
[kernel example](../formal/lean4/L4Factoidal/OWL/RdfBased/ComprehensionScopeTests.lean)
uses an IRI object to test the resource-only client. Controls remove
each edge, reverse the complement, change the property and split the
restriction across different blank nodes. Failure to find this
contradiction leaves consistency open.

## Which conditions apply

`Comprehension.Clause` identifies Tables 8.1 to 8.6 and separates the
two optional multiple-property rows of 8.4. A set of those assumptions
can restrict the interpretations quantified over by `ConsistentWith`
and `EntailsWith`. This is a way of studying additional hypotheses.
It confers no implementation status or profile on a reasoner.
The normative tuple parameter remains independent.

* With the empty selection the two relations are equivalent to
  Definitions 4.4 and 4.5. Weakening a selection preserves consistency.
  Strengthening a selection preserves entailment.
* A singleton union example uses only the sequence condition. Its
  control has a countermodel for the ordinary conditions at a separate
  example map. The conditional implication does not prove that the
  stronger hypotheses have a model.
* [NominalWitnesses](../formal/lean4/L4Factoidal/OWL/RdfBased/NominalWitnesses.lean)
  distinguishes the property conclusions of `WebOnt-SymmetricProperty-002`
  and `WebOnt-TransitiveProperty-002` from construction of the anonymous
  expressions also required in their conclusions. No additional
  assumption contributes a match to the RDF-Based score.

## Semantic tests

[OWL 2 Conformance §3.1.2](https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/#Semantic_Tests)
requires both ontologies of a positive or negative entailment test to
be consistent. [TestInputs](../formal/lean4/L4Factoidal/OWL/RdfBased/TestInputs.lean)
derives two equivalent forms of these conditions for arbitrary RDF
graph collections at a fixed map.

| Expected result | Required evidence | What follows |
|---|---|---|
| Entailment | Entailment and a premise model | That model satisfies the conclusion |
| Non-entailment | A countermodel and a conclusion model | The countermodel satisfies the premise |

[ValidityTransfer](../formal/lean4/L4Factoidal/OWL/RdfBased/ValidityTransfer.lean)
combines selected client proofs for the same resource graphs, datatype
parameters, reading of RDF 2004 and tuple setting. One assumption on
model construction is `XmlPair`. The audit pairs positive evidence
with consistency evidence by case IRI, independently of row order.
There is no consistency replay on all non-conclusions. A consistency
result for the premise cannot discharge that obligation.

## Further normative consequences

The [assignment lemmas](../formal/lean4/L4Factoidal/RDF/AssignmentAgreement.lean)
now live below the finite RDF entailment implementation. They apply to
any set of triples. The projection from a finite graph still computes
the same blank-node occurrences, as proved by
[the membership equivalence](../formal/lean4/L4Factoidal/RDF/Semantics.lean).

* [ExistentialWitness](../formal/lean4/L4Factoidal/OWL/RdfBased/ExistentialWitness.lean)
  extends a conclusion assignment using the successor guaranteed by
  an existing existential restriction. It keeps the chosen denotations
  of earlier subjects and targets. A fresh goal label can share its
  spelling with a premise label. Reusing the premise assignment at
  that label is unnecessary. The finite client follows one choice at
  a time up to the number of distinct goal triples. It can miss proofs
  when choices compete.
* [NominalLaws](../formal/lean4/L4Factoidal/OWL/RdfBased/NominalLaws.lean)
  handles enumerated ranges with self edges, and exclusion of one
  disjunct of a binary disjoint union. The latter supports a membership
  conclusion without introducing any new list cells.
* [JointRange](../formal/lean4/L4Factoidal/OWL/RdfBased/JointRange.lean)
  uses the injectivity of the shared embedding of data values.
  Intersecting two integer ranges restricts the same object to both
  ranges. A string range disjoint from a numeric range forces the
  property to be empty, making it a subproperty of every property.
  The [client](../formal/lean4/L4Factoidal/OWL/RdfBased/JointRangeCheck.lean)
  checks finite integer endpoints and requires the proposed
  superproperty to be typed.

## Catalogue results

The [previous checkpoint](20261222-owl-rdf-consequences.md) recorded
297 matches. Five additional positive answers in the
[rule replay](test-results/owl-rdf-rule-transfer.tsv) use existential
witnesses, inheritance of a universal restriction or elimination of a
disjoint union. Four more positive answers in the
[joint replay](test-results/owl-rdf-joint-models.tsv) use datatype
ranges. All nine changed rows were previously unresolved.

| RDF-Based tasks | Rule matches | Joint matches | Overlap | Distinct matches | Disagreements | Unknown |
|---|---:|---:|---:|---:|---:|---:|
| All 699 | 149 | 157 | 0 | 306 | 16 | 377 |
| Approved 500 | 118 | 99 | 0 | 217 | 10 | 273 |

The 377 unknowns comprise 166 resource cases without evidence, 172
other inputs without evidence, 26 lacking normative RDF/XML, 12
requiring import context and one failed premise parse. The 16
[disagreements](20261222-owl-compatibility.md) remain visible.

Of 130 matching positive answers, 73 also have a premise model at the
joint map in the two reports. This includes 58 of the 98 Approved
positive matches. All nine new answers still need premise models.
The audit reports this second count independently and gives it no extra
credit. A missing model certificate leaves consistency open. The
proofs apply to graph inputs under the stated parameters. Parsing,
catalogue selection and the join between reports remain executable
checks.

The combined build completed 448 jobs. The Lean hygiene audit checked
1,672 axiom reports. The foundation gate counted 261 independent modules
with unchanged exceptions. The existing 30 unreachable modules are
unchanged. The full joint and rule replays took 237 and 209 seconds
respectively while sharing the machine with builds. Both replays check
the reversed and duplicated presentations of answered tasks.
