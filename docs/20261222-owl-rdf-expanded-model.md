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
   retains 64 representatives from the earlier [infinite model](20261222-owl-rdf-infinite-model.md).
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
proves consistency and non-entailment for accepted resource graphs.
The premises are checked for absence of `rdf:first` in every position.
The countermodel check requires a goal with that predicate. The
general theorems take a validity proof for the particular premise.
The replay instantiates an IRI predicate accepting the required
vocabulary and the project's absolute-IRI recogniser. Exact agreement
of that recogniser with RFC 3987 is outside the proof.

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
| Consistency | 347 | 74 | 0 | 273 |
| Inconsistency | 128 | 30 | 0 | 98 |
| Positive entailment | 201 | 89 | 4 | 108 |
| Negative entailment | 23 | 2 | 0 | 21 |
| **Total** | **699** | **195** | **4** | **500** |
| Approved subset | 500 | 143 | 1 | 356 |

The joint model contributes 76 distinct matches, including 47 Approved.
The rule results are independent of the witness construction. This
combined count is conditional on the interpretation and input choices
above. The number of unknowns includes inputs that could not be read,
imports, unsupported terms, and searches that found no witness.
Failure to find one never establishes inconsistency.

Four positive entailment expectations admit a countermodel here.
`WebOnt-I5.5-005` is Approved. `WebOnt-Class-006`, `WebOnt-I5.24-002`
and `WebOnt-equivalentClass-007` are Proposed. All four premises have
models and all four conclusions require a nonempty RDF list. In
particular the first case asks for a singleton union. The formalised
normative clauses admit a model without any `rdf:first` edges.
The [additional comprehension conditions](20261222-owl-rdf-name-models.md)
are informative and are kept separate. These findings concern the
RDF-Based labels only. They do not transfer to Direct Semantics.

A fifth counterexample is checked [on a transcription](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/Tests.lean).
The Proposed `WebOnt-Restriction-006` premise has a model and its
conclusion requires a nonempty list. The transcription retains the
typed cardinality literal in the conclusion. Its positive entailment
task remains unknown in the resource-only table. This separate theorem
does not increase the replay count.

## Reproduction

Run from `formal/lean4`.

```sh
lake build Harness.OwlRdfReplay L4Factoidal.OWL.RdfBased.Model.Expanded.Tests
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
