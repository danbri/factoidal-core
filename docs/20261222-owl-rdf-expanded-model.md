# An RDF-Based interpretation of the joint datatype map

22 December 2026

[Expanded.interpretation](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/Existence.lean)
constructs an interpretation satisfying [OWL 2 RDF-Based Semantics
§§4–5](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/),
including the [RDF Semantics 2004](https://www.w3.org/TR/2004/REC-rdf-mt-20040210/)
background, for the [shared 33-name datatype map](20261222-owl-rdf-datatype-models.md).
It proves the model-existence premise left by the [name assignment
reduction](20261222-owl-rdf-name-models.md). A model of the empty
collection is significant here. Even without any input statements the
interpretation must satisfy every semantic condition simultaneously.

## Quantifiers and assumptions

* Choose either supported RDF 2004 reading and either value of the
  multiple-property option. The proofs quantify over those choices.
* Choose the external parameters of `JointDatatypes.Options`, including
  the string and language-tag treatment, pattern semantics, language
  range filtering and canonical XML language. Supply two distinct
  admissible canonical XML forms. The XML 1.0 repertoire and floating
  point reference rounding choices remain those of the joint map.
* The RDF syntax must admit all required vocabulary IRIs, including
  every positive container ordinal. It can use a separate language-tag
  predicate. Choose any set of valid RDF 2004 plain literals.
* The resulting RDF 2004 vocabulary includes all valid IRI references,
  the selected plain literals and all legal lexical forms of mapped
  datatypes. The proof constructs the literal assignment required by
  the 2004 clauses. The `iLit` field of the shared resource structure
  is incidental to these clauses. There is no claim about an input
  graph requiring arbitrary ill-typed or unmapped typed literals.

The proof is a client of the specification. None of its universe,
cardinality assumptions, name assignments or search bounds are
additional conditions on general OWL interpretations. In particular
`XmlPair` is a premise of this witness construction.

## How the infinite structure is checked

1. [TwoValues](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/TwoValues.lean)
   exhibits two distinct members for every mapped datatype. This is
   needed for the converse of the empty key condition in Table 5.14.
   An empty key identifies all instances of its class.
2. [Resources](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/Resources.lean)
   uses the 69 representatives from the earlier [infinite model](20261222-owl-rdf-infinite-model.md).
   It adds datatype entities, literal values, distinct facet properties
   and inductively generated negative assertions of any finite depth.
   [Values](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/Values.lean)
   proves that the embedding is injective. Values shared by different
   datatypes have just one image. For each mapped name its class
   extension is exactly the image of the corresponding value space.
3. [Bounds](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/Bounds.lean)
   proves that the sample is induced for every property. For arbitrary
   pairs the [masks](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/Masks.lean)
   give separate necessary and sufficient conditions. Projected
   equality can lose distinctions. For example, two fresh datatype
   classes can project to 41 while having disjoint extensions.
   The original sample values 46–48 are outside all new datatypes.
4. [Classes](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/Classes.lean)
   compares actual extensions. [Subproperty](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/Subproperty.lean)
   distinguishes each facet by omitting its own source from the
   universal data relation. These properties agree on all sample
   pairs. The omitted sources establish proper inclusion and prevent
   any forced equality between distinct facet names. The name
   assignment is specific to this witness.
5. [Vocabulary](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/Vocabulary.lean),
   [Relations](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/Relations.lean)
   and [Properties](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/Properties.lean)
   discharge the table conditions, including converses and witnesses.
   [Schema](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/Schema.lean)
   checks the RDF and RDFS axiomatic triples. The earlier
   [basis construction](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Basis.lean)
   supplies the number, tuple and facet interpretations from the same map.

Here `rdf:first`, `owl:onProperty` and `owl:onDatatype` have empty
extensions. The only sequence is the empty one at `rdf:nil`.
This makes the model useful for counterexamples and gives limited
coverage of graphs with expression lists. The separate [Table 5.7
finding](20261222-owl-rdf-datatype-models.md#consequences-that-distinguish-the-semantics)
applies to all interpretations at this map.

## From graphs to catalogue rows

[AliasJoint](../formal/lean4/L4Factoidal/OWL/RdfBased/AliasJoint.lean)
proves consistency and non-entailment for accepted resource premises.
The premises are checked for absence of `rdf:first` in every position.
A countermodel requires a goal with that predicate. The general theorems
take a validity proof for the particular premise. The replay instantiates
an IRI predicate accepting the required vocabulary and the project's
absolute-IRI recogniser. Exact agreement of that recogniser with
RFC 3987 is outside the proof.

The joint model makes two further choices. It interprets
`owl:Ontology` and `owl:NamedIndividual` as universal classes.
[AliasUniversal](../formal/lean4/L4Factoidal/OWL/RdfBased/AliasUniversal.lean)
proves that their type declarations, along with membership in
`owl:Thing` or `rdfs:Resource`, hold for every subject in that
model. The search can skip these declarations. Every original
statement must still pass the syntax and omission checks, and
the final proof uses one assignment on the entire premise. A
blank node in a declaration can also occur in other triples.

[AliasFacts](../formal/lean4/L4Factoidal/OWL/RdfBased/AliasFacts.lean)
supplies five additional consequences of the tables involving
`owl:Nothing`. Two disjoint classes can both denote the empty class.
An empty property can have the empty class as a range. The joint
search adds that fourth candidate for fresh names and blank nodes.
The older search and its three candidates remain available for the
substitute-map review. Both searches retain at most 32 partial
assignments after each triple.

For the original countermodels that omit list edges, the
[projection proof](../formal/lean4/L4Factoidal/OWL/RdfBased/AliasProjection.lean)
requires existence of a projectable RDF 2004 graph and proves
uniqueness. It rejects ambiguous shared `xsd:string` objects,
directional strings and triple terms. A language tag must be in
canonical lower case and pass the subtag shape check. Registration
is outside that test. `AliasJoint.recovered` proves validity for the
selected syntax and non-entailment. `AliasJoint.projected` proves
non-entailment for every reading with the checked projection, since
a required first edge survives projection. It needs no argument
about the numeric value of a literal in the conclusion.

The [literal and restriction clients](20261222-owl-rdf-literals.md)
allow multiple preimages. They verify the reported answer for all
possible readings. This also extends the model with assignments for
data properties, annotations and explicitly different individuals.

The RDF graphs are sets. `check_congr` and `counter_congr` prove the
decisions invariant under changes of presentation preserving membership.
The [harness](../formal/lean4/Harness/OwlRdfReplay.lean) also reverses
and doubles the triples for every returned certificate. Reading the
catalogue, RDF/XML parsing, IRI resolution and projecting each document
to triples are implementation steps. The Lean results apply to the
graphs produced by those steps. A successful replay alone does not
verify the parser or the external parameters.

## Catalogue results

The [joint replay](test-results/owl-rdf-joint-models.tsv) and the
[universal rule replay](test-results/owl-rdf-rule-transfer.tsv)
each preserve all 699 catalogue tasks. The independent audit joins
them by IRI and task kind. It rejects duplicate tasks, mismatched
metadata, inconsistent reader diagnostics, mixed evidence labels and
contradictions between methods. The substitute-map example is excluded.

| OWL 2 RDF-Based task | Tasks | Matches | Disagreements | Unknown |
|---|---:|---:|---:|---:|
| Consistency | 347 | 132 | 0 | 215 |
| Inconsistency | 128 | 36 | 0 | 92 |
| Positive entailment | 201 | 98 | 16 | 87 |
| Negative entailment | 23 | 5 | 0 | 18 |
| **Total** | **699** | **271** | **16** | **412** |
| Approved subset | 500 | 190 | 10 | 300 |

The [inverse maximum proof](20261222-owl-reading-validity.md) adds
the inconsistency of WebOnt-description-logic-909 to this replay.
The joint map contributes 150 distinct matches, including 93 Approved.
Of those 150, 132 have models, five have countermodels, six have
proofs of inconsistency and seven have positive entailment proofs.
The 121 universal rule matches are independent of the witness
construction. No matches overlap in these replays.
This combined count is conditional on the interpretation and input
choices above. The audit partitions the remaining tasks by the first reason
the two reviews could not settle them.

| Reason | Unknown | What remains |
|---|---:|---|
| Non-resource terms | 175 | Extend proofs for mixed graphs, including class expressions and literals outside the witness's lexical fragment. |
| No evidence | 198 | Extend proof rules and model search on resource-only graphs. |
| No normative RDF/XML | 26 | Establish the appropriate semantics and mappings for other normative inputs. |
| Imports | 12 | Interpret the import closure with the correct document and blank-node scopes. |
| Premise parse failure | 1 | Review [FS2RDF-literals-ar](20261222-owl-input-conditions.md). The supplied RDF/XML combines `rdf:datatype` with child element content. |

Failure to find a model never establishes inconsistency.

The [literal review](20261222-owl-rdf-literals.md) adds 37 matches
since `84a2d5121` and preserves all previous matches. It also identifies
eight additional disagreements requiring restriction resources.

In the earlier changes from `37b3912f5` to `84a2d5121`, the expanded
search added 35 consistency and three negative entailment matches. No
previous evidence was lost. Five conclusions with literals have checked
RDF 2004 projections. Two are expected non-entailments,
`WebOnt-description-logic-902` and `WebOnt-description-logic-904`.
Three are expected entailments, `WebOnt-Restriction-006`,
`WebOnt-description-logic-901` and `WebOnt-description-logic-903`.
They carry the separate evidence label `joint projected countermodel`.
The [independent transcription of WebOnt-Restriction-006](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/Tests.lean)
also has a countermodel. It does not contribute a second result.

### What the disagreements mean

All eight [paired expectations about lists](20261222-owl-rdf-name-models.md)
now have individual results. The consistency answers agree with the
catalogue. The positive entailment answers disagree. The three Approved
list cases are `WebOnt-I5.5-005`, `WebOnt-equivalentClass-006` and
`WebOnt-description-logic-901`. Four others are Proposed and one is
Extracredit. The audit checks both tasks for each catalogue IRI.

The other eight [paired expectations about restrictions](20261222-owl-rdf-literals.md#what-changes-with-comprehension)
have the same split. Seven are Approved. All 16 disagreements have
a separate consistency result for the premise. The independent audit
also checks the relevant syntax in the original XML.

For example, `WebOnt-I5.5-005` asks for a singleton union. Its RDF
encoding requires a list cell. The formalised normative clauses admit
a model of the premise without any `rdf:first` edges, so no assignment
of the conclusion's blank nodes can satisfy it. The additional
comprehension conditions in §8 are informative and are kept separate.
The comparison is between the catalogue and the formalised reading.
An independent review of the specification, errata, input graphs and
historical test assumptions is warranted before attributing the
disagreements to the standard or its tests. The finding applies to
RDF-Based entailment only. A Direct Semantics class expression does
not require the corresponding list resources to exist.

## Reproduction

Run from `formal/lean4`.

```sh
lake build Harness.OwlRdfReplay L4Factoidal.OWL.RdfBased.ResourceEvidence \
  L4Factoidal.OWL.RdfBased.Model.Expanded.Tests L4Factoidal.OWL.RdfBased.AliasJointDataTests \
  L4Factoidal.OWL.RdfBased.JointRestrictionCheckTests L4Factoidal.OWL.RdfBased.MaximumCheckTests \
  L4Factoidal.OWL.RdfBased.SharedValueCheckTests L4Factoidal.OWL.RdfBased.DistinctMaximumTests \
  L4Factoidal.OWL.RdfBased.ComprehensionRestrictionTests L4Factoidal.OWL.RdfBased.RestrictionWitnessTests
lake env lean Harness/OwlRdfJointReview.lean
lake env lean Harness/OwlRdfRulesReview.lean
python3 ../../tools/owl-catalogue-audit.py \
  --rdf-rule-table ../../docs/test-results/owl-rdf-rule-transfer.tsv \
  --rdf-joint-table ../../docs/test-results/owl-rdf-joint-models.tsv
python3 ../../tools/test-owl-catalogue-audit.py RdfRuleCatalogue RdfJointCatalogue
```

[check-w3c-semantics.sh](../tools/check-w3c-semantics.sh) also checks
every replay row against its saved table. A green regression check
confirms reproduction of the disagreements. It does not count them
as passing OWL tasks.
