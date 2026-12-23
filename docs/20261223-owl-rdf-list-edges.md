# RDF collection edges in OWL 2, 23 December 2026

## What does a first or rest edge imply?

The [OWL 2 RDF-Based Semantics sequence convention](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/#topic-semcond-convention-seq)
associates the empty sequence with the denotation of `rdf:nil`.
A nonempty reading needs a first value and a rest edge at each
position. The final rest edge must reach the denotation of `rdf:nil`.
The note immediately following the definition explicitly allows
structures that are ill-formed as lists. See also
[RDF Semantics (2004) §3.3.3](https://www.w3.org/TR/2004/REC-rdf-mt-20040210/#collections).

This leaves three different questions.

* Does the RDF graph assert any `rdf:first` or `rdf:rest` triple?
* Does the interpretation provide a finite reading for the subject?
* Does the interpretation assign either property to the extension of
  `owl:FunctionalProperty`?

The first answer alone determines neither of the others.
The independent specification quantifies over every sequence reading.
Once a reading exists, conditions such as pairwise disjointness and
distinctness apply to its positions. A cycle of rest edges in a graph
does not by itself supply a finite reading.

## A witness with no path ending at nil

The [interpretation](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/OpenList.lean)
assigns `rdf:first` and `rdf:rest` the same denotation as `rdf:type`.
The list class is universal. In this model every resource has a type
and the denotation of `rdf:nil` is outside the class extension.
Thus the denotation of `rdf:nil` has outgoing first and rest edges,
while no rest edge can end there. The [sequence proof](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/OpenListTables.lean)
uses induction on length to exclude every nonempty reading. Only
the zero-length reading of `rdf:nil` remains.

The [ground proof](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/OpenListExistence.lean)
checks the affected RDF and RDFS axiom rows. The
[carrier proof](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/OpenListCarrier.lean)
assembles the OWL conditions. This construction and the
[model with six cells](20261222-owl-collection-models.md) share a
[renaming argument](../formal/lean4/L4Factoidal/OWL/RdfBased/BasisAssignment.lean)
that preserves the graph's first edges and the datatype facets.

These are OWL 2 Second Edition §§4–5 results at the joint datatype
map with the stated external syntax, datatype and XML parameters.
The proofs apply in both RDF 2004 readings and both tuple modes.
OWL 2 §8 comprehension and the mandatory comprehension conditions of
OWL 1 Full are separate questions.

## What the tables do require

[SequenceReadings](../formal/lean4/L4Factoidal/OWL/RdfBased/SequenceReadings.lean)
formalises the W3C condition as a sequence of indexed resources.
For n entries, positions 0 through n give the n cells followed by
the endpoint. Each of the first n positions has the specified
first and rest edges. Lean proves equivalence to `SeqIs` for every
RDF interpretation. This proof does not assume that cells are
distinct or that a reader can select a unique path.

The extra OWL conditions imply stronger results.

* By Tables 5.2 and 5.5, the empty class enumerates the empty
  sequence at `rdf:nil`. Any nonempty reading there would make
  that class inhabited. Thus if both edges leave `rdf:nil`, the
  target of the rest edge can have no finite reading at all.
* When both properties are explicitly typed as functional, the
  values of every two readings at the same head agree in order and
  length. Existence of a reading is a separate condition.
* A cell with a first edge and a rest self-loop could repeat a step
  twice ahead of any finite reading. Table 5.10 requires readings of
  the same head to agree on distinctness. No such reading can have
  pairwise distinct entries.

The [controls](../formal/lean4/L4Factoidal/OWL/RdfBased/SequenceReadingsTests.lean)
include an RDF reduct with several readings that cannot satisfy
the OWL tables, a two-position reading with equal entries and
a model with edges at `rdf:nil` but no path back.

## Replay on the pinned catalogue

The [joint replay](test-results/owl-rdf-joint-models.tsv) changed
exactly five rows relative to the [previous results](20261222-owl-collection-models.md).
All five cases are Proposed in the catalogue. Their identifiers
do not participate in selecting evidence.

| WebOnt case | Catalogue expectation | Checked evidence |
|---|---|---|
| I5.5-001 | Functionality of `rdf:first` | A countermodel to the entailment |
| I5.5-002 | Functionality of `rdf:rest` | A countermodel to the entailment |
| I5.5-003 | Inconsistent with a rest edge from `rdf:nil` | A model of the premise |
| I5.5-004 | Inconsistent with a first edge from `rdf:nil` | A model of the premise |
| I5.5-006 | Non-entailment of a cyclic list | Countermodel and an independent model of the non-conclusion |

The [assignment check](../formal/lean4/L4Factoidal/OWL/RdfBased/OpenListCheck.lean)
and [functionality check](../formal/lean4/L4Factoidal/OWL/RdfBased/OpenListCounter.lean)
are sufficient tests on graph presentations. The
[proofs](../formal/lean4/L4Factoidal/OWL/RdfBased/OpenListModel.lean)
give consistency and non-entailment at the joint map. The last row
strengthens a previously matched answer. It brings the number of
negative matches with a separate model of the non-conclusion to
3/6 overall and 1/2 Approved. The other four rows move from unknown
to disagreement.

| RDF-Based tasks | Matches | Disagreements | Unknown |
|---|---:|---:|---:|
| All 699 | 362 | 20 | 317 |
| Approved 500 | 260 | 10 | 230 |

Of the unknowns, 172 involve non-resource terms, 106 resource tasks
have no evidence yet, 26 lack normative RDF/XML, 12 have an import
context and one has a premise parse failure. The rule and
substitute-map tables are unchanged. The latter contributes no
matches to the combined score. No change was made to catalogue
expectations, approval status or the separate Direct DL score.
