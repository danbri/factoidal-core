# OWL 2 RDF-Based collections and restrictions, 23 December 2026

The [2012 Recommendation](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/)
talks about every interpretation and every reading of a sequence.
An RDF graph is a set of triples. The positions of a sequence read
from that graph can repeat, including when two different names denote
the same resource.

## What follows from the specification

[EnumeratedUnion](../formal/lean4/L4Factoidal/OWL/RdfBased/EnumeratedUnion.lean)
proves a conditional equivalence for any finite list of classes given
by enumerations. Suppose that a class C enumerates all the entries
of those lists concatenated together. Tables 5.4 and 5.5 then imply

* C has an `owl:unionOf` link to a head with the specified component
  classes **if and only if** there exists a reading of that class list.
* In the reverse direction, given the union, the corresponding
  `owl:oneOf` link exists **if and only if** there exists a reading
  of the concatenated entries.

Both statements allow empty lists, repetition, co-denoting names
and multiple readings of a single head. The class C is given in each
direction. The separate theorem `with_sequences` supplies both readings
using Table 8.1 from the informative appendix. The definition of an
OWL 2 RDF-Based interpretation leaves that assumption out. The
[appendix review](20261222-owl-comprehension-scope.md) explains the
problem with requiring all of §8 together.

Two other results have no dependency on a particular interpretation.

* [ComplementaryClasses](../formal/lean4/L4Factoidal/OWL/RdfBased/ComplementaryClasses.lean)
  proves that the positional test on two classes agrees with binary
  disjointness and applies to complements. A class with an empty
  extension can pass the test against itself.
* [UniversalPaths](../formal/lean4/L4Factoidal/OWL/RdfBased/UniversalPaths.lean)
  proves that a nonempty path of universal properties connects all
  pairs. A key made of such properties holds exactly when the class
  has at most one member. Two distinct positions containing universal
  properties fail the positional disjointness test.

## What one interpretation can witness

[ClassList](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/ClassList.lean)
is a client of the semantic tables. Its finite set of list cells sits
inside the expanded domain of the [joint datatype model](20261222-owl-rdf-datatype-models.md).
The interpretation makes `rdf:List` universal and assigns the singleton
extension containing `rdf:nil` to a separate class. These are choices
for the witness. Nothing in the specification bounds the length of
RDF lists or requires the two class extensions to be as chosen here.

| Nonempty list readings in the witness | Number of heads |
| --- | ---: |
| One to six copies of `owl:Thing` | 6 |
| Just `owl:Nothing` | 1 |
| `owl:Thing` followed by `owl:Nothing` | 1 |
| One or two copies of `owl:topObjectProperty` | 2 |
| One to three copies of `rdf:nil` | 3 |

The three individual lists all enumerate the same singleton. Only
the shortest satisfies the pairwise distinctness condition. The empty
sequence still has its own reading at `rdf:nil`. The
[proof of exhaustiveness](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/ClassListEdges.lean)
checks every possible reading on the whole domain against the proposed
relations. The checks for the [Boolean](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/ClassListTables.lean),
[enumeration](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/ClassListEnumeration.lean)
and [relation and property tables](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/ClassListRelations.lean)
include the converse implications. In particular, Table 5.10 needs
witnesses for groups of disjoint classes and groups of disjoint
properties even when the input graph asserts neither.

A separate [restriction model](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/EmptyRole.lean)
lets two functional properties denote the same empty relation. The
restriction requiring an edge to a specified value has empty
extension. This accounts for the compatibility of the premises in
`WebOnt-equivalentProperty-004` and `-005`. It gives no general rule
identifying properties from equality of selected restrictions.

## Where the catalogue and the model differ

`WebOnt-unionOf-003` describes A and B by singleton enumerations and
a third class by the two entries together. The conclusion requires a
list of the classes A and B. The individual names can both denote
`rdf:nil` and all three classes can denote its singleton class. In
this interpretation that class never occurs as the first element of
a sequence. No choice of the existential list nodes can make the
conclusion true.

[The countermodel check](../formal/lean4/L4Factoidal/OWL/RdfBased/EnumerationListCounter.lean)
proves omission of the required union edge for every possible target.
[The separate tests](../formal/lean4/L4Factoidal/OWL/RdfBased/EnumeratedUnionTests.lean)
locate the exact additional sequence hypothesis that would give the
expected answer. The countermodel gives no answer for the reverse
case `WebOnt-unionOf-004`.

The joint replay uses the existing parameters for lexical spaces,
XML values, IRI and language-tag checks, both RDF 2004 readings and
both settings of the optional tuple clauses. Parsing and running the
assignment search remain implementation steps. The search checks all
original triples with a common assignment. The proofs of invariance
use membership equivalence, and the replay also reverses and doubles
each accepted input.

## Equality on RDF 2004 statements

[EqualityPropagation](../formal/lean4/L4Factoidal/OWL/RdfBased/EqualityPropagation.lean)
uses `owl:sameAs`, functionality or inverse functionality to transport
an assertion to another subject. The proof covers the new subject in
the vocabulary, keeps the exact object term and reuses a common
premise assignment for the conclusion. It works with any datatype
map under the stated RDF-Based conditions.

The [native examples](../formal/lean4/L4Factoidal/OWL/RdfBased/EqualityPropagationTests.lean)
transcribe the graph shapes of `WebOnt-FunctionalProperty-002`,
`WebOnt-InverseFunctionalProperty-002` and `WebOnt-sameAs-001`. They
use RDF 2004 plain literals. An RDF 1.1 string can also be the
projection of an explicitly typed RDF 2004 literal. The native
checks therefore give no additional credit to the replay, which
requires a proof for every supported preimage.

[PlainVocabulary](../formal/lean4/L4Factoidal/OWL/RdfBased/PlainVocabulary.lean)
gives a precise obstruction. Every model of a collection can retain
the same interpretation and assignments while limiting the plain
literals in its vocabulary to those actually present in that
collection. Therefore a consistent collection cannot entail a graph
using a new plain literal. The W3C correction about coverage of
well-typed literals preserves this distinction. It does not require
the corresponding plain literal to be present.

For each of the three transcriptions Lean also proves that the
premise has a different reading with the same RDF 1.1 projection
that is consistent and fails to entail the native conclusion. A
reader that preserves the RDF 2004 term forms can avoid this loss.

The [RDF Semantics 2004 inference rules](https://www.w3.org/TR/2004/REC-rdf-mt-20040210/#xsdstringlitnote)
give both substitutions for recognised string lexical forms. Section
7 is informative. [StringCoverage](../formal/lean4/L4Factoidal/OWL/RdfBased/StringCoverage.lean)
proves a necessary and sufficient condition for each rule to preserve
truth of singleton graphs in an OWL 2 RDF-Based interpretation. If
the source term is in the vocabulary, so must be the target. The
necessity proof uses the universal property to make an assertion
with the source term true. The converse uses equality of the two
values. For xsd 1a, the corrected datatype clause already covers the
typed term. For xsd 1b, the converse coverage requirement is extra.
[The fixture](../formal/lean4/L4Factoidal/OWL/RdfBased/StringCoverageTests.lean)
exhibits the reverse failure even with the correction.

## Results by task

The [joint replay](test-results/owl-rdf-joint-models.tsv) adds 18
consistency witnesses. Six use property lists, nine use enumerations,
one uses a mixed class pair and two use the separate empty restriction
interpretation. Twelve previously matched positive entailments now
have a premise model. The model of the non-conclusion in
`WebOnt-Class-005` supplies the fourth fully supported negative
match. The additional model for the conclusion in `WebOnt-Class-006`
leaves its countermodel and disagreement intact.

| RDF-Based tasks | Previous | Current | Approved subset now |
| --- | ---: | ---: | ---: |
| Answer matches | 372/699 | 390/699 | 280/500 |
| Matches with required model evidence | 346/699 | 377/699 | 272/500 |
| Positive matches with a premise model | 107/130 | 119/130 | 91/98 |
| Negative matches with a non-conclusion model | 3/6 | 4/6 | 1/2 |
| Disagreements | 21 | 22 | 12 |
| Unresolved | 306 | 287 | 208 |

The 322 outstanding obligations comprise 287 unresolved tasks, 22
disagreements and 13 matching answers without all the additional
model evidence. The combined audit lists each missing model with the
test identifier and the role of the graph. With `--json`, the
`rdfMissingModels` array also includes the test IRI, task type,
approval status and the evidence for the answer. The 11 missing
premise models include seven cases involving literals, three list
cases requiring four distinct individuals and `WebOnt-I4.5-001`.
The two missing non-conclusion models belong to
`WebOnt-description-logic-902` and `-904`.

Among the unresolved tasks, 172 involve non-resource
terms, 26 lack normative RDF/XML, 12 require an import context, one
failed premise parsing and 76 have no evidence from the current
methods. This accounting is separate from Direct Semantics, profile
membership and any result of the public reasoner API.

## Reproducing the review

From `formal/lean4`, run the following checks with the pinned toolchain.

```sh
lake build L4Factoidal.SemanticsImports Harness.OwlRdfReplay \
  L4Factoidal.OWL.RdfBased.EnumeratedUnionTests \
  L4Factoidal.OWL.RdfBased.EnumerationListCheckTests \
  L4Factoidal.OWL.RdfBased.EnumerationListCounterTests \
  L4Factoidal.OWL.RdfBased.MixedListCheckTests \
  L4Factoidal.OWL.RdfBased.PropertyListCheckTests \
  L4Factoidal.OWL.RdfBased.EmptyRoleModelCheckTests \
  L4Factoidal.OWL.RdfBased.StringCoverageTests \
  L4Factoidal.OWL.RdfBased.EqualityPropagationTests \
  L4Factoidal.OWL.RdfBased.ValidityTransferTests \
  L4Factoidal.OWL.RdfBased.DisjointComplementWitnessTests \
  L4Factoidal.OWL.RdfBased.JointRestrictionCheckTests \
  L4Factoidal.OWL.RdfBased.MaximumCheckTests \
  L4Factoidal.OWL.RdfBased.InverseMaximumTests \
  L4Factoidal.OWL.RdfBased.SharedValueCheckTests \
  L4Factoidal.OWL.RdfBased.DistinctMaximumTests \
  L4Factoidal.OWL.RdfBased.DataClashCheckTests
lake env lean Harness/OwlRdfRulesReview.lean
lake env lean Harness/OwlRdfJointReview.lean
```

The repository gate compares every emitted row with the stored tables.
To validate the tables from the repository root, run

```sh
python3 tools/test-owl-catalogue-audit.py
python3 tools/owl-catalogue-audit.py \
  --rdf-rule-table docs/test-results/owl-rdf-rule-transfer.tsv \
  --rdf-joint-table docs/test-results/owl-rdf-joint-models.tsv --strict-rdf
```

The strict command exits with status 1 while any task lacks a matching
answer or the required model evidence.
