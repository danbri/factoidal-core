# Import availability and complement resources, 23 December 2026

## Document or collection

[OWL 2 Conformance §2.2](https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/)
defines Ont(d) for RDF/XML and RDF-Based Semantics as the RDF graph
corresponding to the document. Section 3.1.2 discusses access to imported
ontologies. An `owl:imports` assertion relates two ontologies under
[OWL 2 RDF-Based Semantics §5](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/).
That assertion gives no semantic rule for fetching or parsing another
document. Definitions 4.4 and 4.5 also allow a collection of graphs.

[GraphCollections](../formal/lean4/L4Factoidal/OWL/RdfBased/GraphCollections.lean)
proves consistency and both sides of entailment invariant under a merge
of a finite collection. The collection is a set of graph sets. Any
finite enumeration witnesses a presentation, and each binary merge can
use arbitrary isomorphic copies with disjoint blank-node scopes. Each
graph has an independent existential blank-node assignment. All graphs
share one interpretation, vocabulary, literal assignment and datatype
map. Adding an available graph preserves entailments but can remove
countermodels.

### WebOnt-imports-011

The root asserts that Socrates is a Man and names an auxiliary ontology
with `owl:imports`. The auxiliary document declares the classes and
makes Man a subclass of Mortal. The conclusion types Socrates as Mortal
and also contains a class declaration and an anonymous ontology header.

| Premises | Consistency | Positive entailment |
| --- | --- | --- |
| Root graph, including the import link | Consistent | Countermodel |
| Root and supplied auxiliary graph | Consistent | Entailed |
| Any RDF merge of the two | Consistent | Entailed |

[ImportExampleModel](../formal/lean4/L4Factoidal/OWL/RdfBased/ImportExampleModel.lean)
uses the joint datatype map and the same external hypotheses as the
other model constructions. For a common model, interpret Man and
Mortal by the universal class. A second interpretation makes Mortal
empty while satisfying the root, including its import edge. It covers
all conclusion names, so the failure is independent of vocabulary
omission. [ImportExampleTests](../formal/lean4/L4Factoidal/OWL/RdfBased/ImportExampleTests.lean)
also proves the entailment with the supplied document for any
specification and either tuple option.

[OwlImportExample](../formal/lean4/Harness/OwlImportExample.lean) is a
client. It matches all three graph sets and resolves the wrapper and
ontology IRI against the local catalogue. The conclusion permits any
label for the anonymous ontology node. The matching rule never inspects
the case identifier or expected answer. Its scope is deliberately
narrow. It checks a proved example against documents and does not
implement general import resolution. The reader is tested, with no
claim of a verified RDF/XML parser.

### Accounting for these tasks

The [import comparison](test-results/owl-rdf-imports.tsv) covers the
12 tasks excluded for import context by the [joint review](test-results/owl-rdf-joint-models.tsv).
Two Approved tasks match the proved example. Ten have no answer from
this comparison. The [import chain review](20261223-owl-import-chains.md)
addresses six of these separately. The [main review](20261222-owl-compatibility.md)
keeps all 12 out of its single-document readers. As a separate measure,
combining the main evidence with either explicit selection gives the
following counts. Each task is counted once.

| RDF-Based questions | Matches | Disagreements | Unknown |
| --- | ---: | ---: | ---: |
| Main readers, 699 tasks | 504 | 32 | 163 |
| Also use the root alone for this example | 505 | 33 | 161 |
| Also supply the auxiliary graph for this example | 506 | 32 | 161 |
| Approved, auxiliary graph supplied, 500 tasks | 377 | 21 | 102 |
| RL-labelled, auxiliary graph supplied, 122 tasks | 105 | 7 | 10 |
| Approved RL-labelled, auxiliary graph supplied, 98 tasks | 88 | 7 | 3 |

With the auxiliary graph supplied, the separate model evidence covers
all 58 Approved consistency and negative matches by absence in
the extended closure run. The [disjoint data property model](20261223-owl-disjoint-data.md)
closes the last consistency gap in this sample.
An answer about one premise collection is never transferred silently
to the other.

## Qualified maximum and a complement

[QualifiedComplement](../formal/lean4/L4Factoidal/OWL/RdfBased/QualifiedComplement.lean)
works directly with the semantic tables. Suppose x has at most one
q-successor in C and two explicitly different q-successors a and b.
If b belongs to C, then a cannot also belong to C. Distinct IRIs
alone do not supply the required inequality.

The [ObjectQCR-002 proof](../formal/lean4/L4Factoidal/OWL/RdfBased/QualifiedComplementTests.lean)
instantiates this with all twelve premise and five conclusion
statements. Peter's qualified maximum, Meg's membership and her
explicit difference from Stewie exclude Stewie from Woman.
For any interpretation satisfying the premise, the whole RDF
conclusion holds **if and only if** there is a resource linked by
`owl:complementOf` to Woman. The Boolean comprehension conditions in
informative §8.2 imply that existence. The proof keeps the hypothesis
visible. The [separate model proof](20261223-owl-qualified-and-existential-models.md)
now establishes consistency and refutes the entailment under the
formalised tables without that additional condition.

## Verification

From `formal/lean4` build
`L4Factoidal.SemanticsImports`, `L4Factoidal.OWL.RdfBased.ImportExampleTests`,
`L4Factoidal.OWL.RdfBased.QualifiedComplementTests` and `Harness.OwlRdfReplay`.
Run `lake env lean Harness/OwlImportExample.lean`. The
[regression gate](../tools/check-w3c-semantics.sh) checks its rows
against the table and reconciles the identifiers, task types, statuses
and IRIs with every import exclusion in the joint review.
