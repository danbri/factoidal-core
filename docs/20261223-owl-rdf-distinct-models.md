# OWL RDF-Based models for lists and literal values, 23 December 2026

[OWL 2 Conformance §3.1.2](https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/#Semantic_Tests)
requires more than a yes or no answer. A matching positive answer still
needs a consistent premise. A matching negative answer needs a model
of its non-conclusion as well as a countermodel. These proofs have
to use compatible parameters.

## Lists of distinct individuals

[Table 5.10 of RDF-Based Semantics](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/)
quantifies over every reading of a list. A witness for a group of
distinct individuals can use either membership predicate. The
[general results](20261223-owl-enumeration-size.md) hold independently
of any model search.

For one interpretation the three new cells at points 29, 30 and 33
lead into an existing cell at 27. The four entries denote, in order,
the empty class, the class of properties, the universal class and
`rdf:nil`. These are four different resources in this interpretation.
The source graph does not have to mention any of those terms. A model
can assign fresh names to these resources, but must respect every
other assertion about the names.

Each nonempty suffix has distinct members. The example uses
`rdf:nil` for the group witness. In this interpretation that resource
is neither a class nor a property. This prevents additional disjoint
class or property obligations on the new suffixes. The three new lists cannot
be enumerations of any class in this model. Each contains the
universal class as a member but omits the class of classes, and the
model has no class with that combination of memberships. The final
singleton at point 27 still enumerates the class containing only
`rdf:nil`.

The [finite data](../tools/gen-owl-model.py) describe a sample. The
[reading proof](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/ClassListEdges.lean)
classifies all readings in the expanded interpretation.
[The table proofs](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/ClassListRelations.lean)
also check the converse directions and the other possible group
types. The [search](../formal/lean4/L4Factoidal/OWL/RdfBased/DistinctListCheck.lean)
proposes an assignment from the positions and checks the entire
graph. Its current limit of four positions belongs to that search.
It places no limit on RDF graphs, list lengths or domain size in
the specification.

## Keys and strings

The [key model](../formal/lean4/L4Factoidal/OWL/RdfBased/KeyListModel.lean)
uses the singleton class containing `rdf:nil`. Two different property
names can denote the universal relation. A key containing those
properties then holds on that class, and both resource and literal
objects can occur in assertions. This provides a premise model.
The equality conclusion still needs a separate proof in every model.

The [literal model](../formal/lean4/L4Factoidal/OWL/RdfBased/LiteralAlias.lean)
assigns an auxiliary IRI to an arbitrary resource. The renaming proof
can then assign fresh names to a string value that previously had no
IRI. All RDF, RDFS, OWL and XSD names remain fixed.
The [checker](../formal/lean4/L4Factoidal/OWL/RdfBased/LiteralAliasCheck.lean)
uses identity as a fresh property and checks all its given assertions
at a common string value. This suffices for an inverse-functional
property. It can also refute a statement that changes the string,
while another interpretation satisfies the changed statement.
RDF term identity is unchanged.

Both methods require existence of RDF 2004 preimages. The proofs
quantify over all such preimages of the RDF 1.1 projections. They
use the [joint datatype map](20261222-owl-rdf-expanded-model.md) with
its external parameters and two legal XML forms. The choices of RDF
reading and support for tuples are shared across both sides of each
test. The catalogue reader and the process of running it are clients
of these proofs.

## Blank nodes after rule application

A conclusion can name a blank node differently from the premise.
[DerivedWitness](../formal/lean4/L4Factoidal/OWL/RdfBased/DerivedWitness.lean)
first establishes that all derived triples hold together under one
premise assignment. It then checks one substitution for the whole
conclusion. The original premise still determines vocabulary coverage.
Repeated uses of a conclusion blank must have the same witness.
Failure of the bounded search leaves the answer open.

The fallback runs only when a conclusion triple with a blank node
is absent from the premise. It handles a renaming of the ontology
header in `WebOnt-differentFrom-002`. The unmodified catalogue already
had a proof for that document. The rule replay is unchanged.

## Results

The [joint replay](test-results/owl-rdf-joint-models.tsv) changes
eight previously unknown answers. All other rows including the 22
disagreements are unchanged.

| New evidence | Tests | Additional effect |
| --- | --- | --- |
| Four consistency proofs for distinct lists | `FS2RDF-different-individuals-3-ar`, `WebOnt-AllDifferent-001`, `WebOnt-differentFrom-002`, `WebOnt-distinctMembers-001` | Premise models for the three WebOnt positives |
| One consistency proof for a mixed key | `rdfbased-sem-key-def` | Premise model for an Approved positive |
| One consistency proof for an inverse-functional property | `owl2-rl-rules-ifp-askey` | Premise model for a Proposed positive |
| Two negative answers with models of the non-conclusions | `WebOnt-miscellaneous-301` and `-302` | The changed string is consistent in a different interpretation |

| RDF-Based tasks | Previous | Current | Approved subset now |
| --- | ---: | ---: | ---: |
| Answer matches | 390/699 | 398/699 | 282/500 |
| Matches with required model evidence | 377/699 | 390/699 | 275/500 |
| Positive matches with a premise model | 119/130 | 124/130 | 92/98 |
| Negative matches with a non-conclusion model | 4/6 | 6/8 | 1/2 |
| Disagreements | 22 | 22 | 12 |
| Unresolved | 287 | 279 | 206 |

Of the 309 outstanding tasks, 279 are unresolved, 22 disagree and
eight lack an additional model. The unresolved tasks include 168
with a non-resource term, 72 without evidence from the current
methods, 26 without normative RDF/XML, 12 requiring an import context
and one premise that failed to parse.

The six missing premise models are `New-Feature-Keys-001` and
`-003`, `rdfbased-sem-char-inversefunc-data`,
`rdfbased-sem-restrict-maxcard-inst-obj-one`,
`rdfbased-sem-restrict-maxqcr-inst-obj-one` and `WebOnt-I4.5-001`.
The two missing non-conclusion models are for
`WebOnt-description-logic-902` and `-904`. The first three premise
cases need data properties. The identity relation used in the
string witness contains pairs whose objects are outside the literal
value space, so that choice does not establish these cases.

## Verification

From `formal/lean4`, run

```sh
lake build L4Factoidal.SemanticsImports Harness.OwlRdfReplay \
  L4Factoidal.OWL.DirectEnumerationSizeTests \
  L4Factoidal.OWL.RdfBased.EnumerationCardinalityTests \
  L4Factoidal.OWL.RdfBased.DistinctListCheckTests \
  L4Factoidal.OWL.RdfBased.DerivedWitnessTests \
  L4Factoidal.OWL.RdfBased.KeyListCheckTests \
  L4Factoidal.OWL.RdfBased.LiteralAliasCheckTests \
  L4Factoidal.OWL.RdfBased.ValidityTransferTests \
  L4Factoidal.OWL.RdfBased.EnumerationListCounterTests \
  L4Factoidal.OWL.RdfBased.DisjointComplementWitnessTests \
  L4Factoidal.OWL.RdfBased.DataClashCheck \
  L4Factoidal.OWL.RdfBased.DistinctMaximum \
  L4Factoidal.OWL.RdfBased.InverseMaximumCheck \
  L4Factoidal.OWL.RdfBased.JointRestrictionCheck \
  L4Factoidal.OWL.RdfBased.MaximumCheck \
  L4Factoidal.OWL.RdfBased.JointRangeCheckTests
lake env lean Harness/OwlRdfRulesReview.lean
lake env lean Harness/OwlRdfJointReview.lean
```

The repository gate compares the individual rows with the recorded
evidence. From the repository root, run

```sh
python3 tools/test-owl-catalogue-audit.py
python3 tools/owl-catalogue-audit.py \
  --rdf-rule-table docs/test-results/owl-rdf-rule-transfer.tsv \
  --rdf-joint-table docs/test-results/owl-rdf-joint-models.tsv --strict-rdf
```

The strict command exits with status 1 while the outstanding tasks
remain. The Direct DL and profile results are separate.
