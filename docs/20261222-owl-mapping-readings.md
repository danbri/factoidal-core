# OWL list types and document validity, 22 December 2026

The Direct DL catalogue contains 385 document uses in normative RDF/XML,
counting one role once per case. One use fails an RDF/XML grammar
condition. On the remaining 384, a sufficient condition establishes
agreement of two readings of OWL 2 Mapping Table 5 on 383 retrieval
families. On the other premise, `WebOnt-oneOf-004`, the readings
provably differ. Two Approved reasoning tasks use this premise.

## Why the distinction matters

[OWL 2 Mapping §1 and Table 5](https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/)
define `x` for IRIs and blank nodes and `xlt` for RDF objects. The
list-type row uses `x rdf:first y` without explicitly giving the sort
of `y`. [FirstReading](../formal/lean4/L4Factoidal/OWL/MappingListReadings.lean)
keeps `rdf:rest` resource-valued in both readings. Only the sort of
the first object varies. This is a question of interpretation. The
Recommendation offers no such user-selectable conformance option.

The [2004 Transformation Table](https://www.w3.org/TR/2004/REC-owl-semantics-20040210/mapping.html#transformation)
uses `T(SEQ v₁ … vₙ)` for literal enumerations and marks each
`rdf:type rdf:List` triple optional. [MappingSequence2004](../formal/lean4/L4Factoidal/OWL/MappingSequence2004.lean)
models this subproduction with 2004 plain and typed literals, distinct
cells, and a **set** of statements. The cells carry an ordered sequence
that may repeat a value. Supply any conversion of the literals to
modern literal terms. On that isolated sequence the broader reading
returns exactly the first and rest edges for every choice of optional
markers, with a proof of the corresponding Table 3 pattern. The
narrower reading retains all the markers. The two remainders agree
exactly when no cell is marked. This is structural evidence
for the broader reading under the OWL 1 compatibility objective.
It gives no value-space guarantee for the conversion, and covers
only this part of the 2004 translation.

## Which facts transfer

* [MappingFirstReading](../formal/lean4/L4Factoidal/OWL/MappingFirstReading.lean)
  applies Table 5 **after** header selection, using the same rule in
  every imported document. The IRI-or-blank reading agrees with the
  existing graph mapping and CP 1–5 relations in both directions.
  Ordinary and reified declarations at CP 3.1 agree for both readings.
* [MappingListHeader](../formal/lean4/L4Factoidal/OWL/MappingListHeader.lean)
  and [MappingFirstEquivalence](../formal/lean4/L4Factoidal/OWL/MappingFirstEquivalence.lean)
  justify a shortcut on standalone documents. When the graph does not
  declare `rdf:type` an `owl:OntologyProperty`, applying the base
  mapping to a filtered presentation realises the broad relation on
  the original graph. Without this guard, removing a list type may
  change Table 4. A [six-triple counterexample](../formal/lean4/L4Factoidal/OWL/MappingListHeaderTests.lean)
  has a unique header before removal and two candidates afterwards.
* [MappingFirstFamily](../formal/lean4/L4Factoidal/OWL/MappingFirstFamily.lean)
  handles inclusion of fresh copies and retrievals throughout the
  imports closure. If no retrieved graph has a list type, merges
  cannot create one. If each graph has a header and is unchanged
  by the filter, no merge can create a new cell. Merely testing
  each file in isolation is insufficient. A shared IRI can join
  a list type in one file to first and rest edges in another.
  A blocked root precludes either CP 2 analysis.
* [MappingFirstConformance](../formal/lean4/L4Factoidal/OWL/MappingFirstConformance.lean)
  lifts population agreement to equal document conditions for Full,
  DL, EL, QL and RL, hence equal checker input conditions. Agreement
  can mean both readings fail. It confers no profile membership.
  [MappingInputFailure](../formal/lean4/L4Factoidal/OWL/MappingInputFailure.lean)
  connects proved obstructions under the base mapping to failure
  of DL and all three profiles. For a Direct entailment request a
  parsing failure on either side requires Error. RDF/XML validity
  alone still suffices for Full and for the RDF-Based input class
  of a Full or RL checker. This says nothing about the answer.
* [MappingFirstStandalone](../formal/lean4/L4Factoidal/OWL/MappingFirstStandalone.lean)
  proves that, for a retrieved, resolved root without imports, CP 1–5
  give exactly the mappings with no extra declarations. A separate
  premise in the retrieval environment cannot type the conclusion.

## Executable checks

The [checked mapping replay](20261223-owl-checked-mapping.md) now
compares both interpretations on all 385 normative RDF/XML reasoning
tasks. It preserves the IRI-or-blank baseline and records the two
additional Approved matches in a separate comparison.

The [finite reader](../formal/lean4/L4Factoidal/OWL/MappingFirstCheck.lean)
and [family check](../formal/lean4/L4Factoidal/OWL/MappingFirstFamilyCheck.lean)
live outside the specification. The reader respects equality of
triple sets. A refusal supplies no proof of impossibility. An
independent obstruction rules out the narrow reading of the
`WebOnt-oneOf-004` premise. The
[positive check](../formal/lean4/L4Factoidal/OWL/MappingFirstEvidence.lean)
on the two original graphs under the broad reading supplies witnesses
for CP 1–5, logical scope on the joint datatype map, consistency and
positive entailment. The common integer value 4 is forced by the
two enumerated ranges and the minimum cardinality. The premise
model also witnesses consistency of the conclusion. External lexical
parameters remain explicit.

### CP 6 on the two original readings

[MappingFirstDL](../formal/lean4/L4Factoidal/OWL/MappingFirstDL.lean)
connects a reading without imports to the OWL 2 DL conditions on a
populated family. The source of its root and its full axiom closure
must coincide with those used by the reasoning proof. Other documents
that happen to be retrievable cannot contribute declarations.
[DataEnumerationDL](../formal/lean4/L4Factoidal/OWL/DataEnumerationDL.lean)
proves the source and closure obligations for a structural fragment
with declarations, data enumerations, minimum cardinality and
assertions. It covers both documents in this test.

The [client](../formal/lean4/L4Factoidal/OWL/MappingFirstDLCheck.lean)
now checks these obligations under the broad reading together with
the two earlier reasoning witnesses. One [control](../formal/lean4/L4Factoidal/OWL/MappingFirstDLTests.lean)
replaces the individual name with `rdf:first`. The earlier reasoning
and scope checks still succeed. The new check declines a reserved
individual name under [OWL 2 Structural Specification §5.6.1](https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Named_Individuals).
Neither this sufficient check nor membership in the fragment is a
definition of OWL 2 DL.

Both original graphs pass in their original order, in reverse order
and with duplicated triples. The document language theorem assumes
the RDF/XML syntax judgement, retrieval of those graphs and resolution
of the start IRI. The graph proof does not verify the XML parser.
The narrow reading and the standalone totals are unchanged.

[OwlHeaderReview](../formal/lean4/Harness/OwlHeaderReview.lean)
compares the actual catalogue retrievals. [OwlScopedReview](../formal/lean4/Harness/OwlScopedReview.lean)
repeats the positive check after reversal and duplication. The
[audit](../tools/owl-witness-audit.py) joins the exception rows to
the two obstructed task-role keys and verifies the observation.
It keeps this result, the earlier changed-graph experiment and the
two supplied-declaration experiments outside the baseline. No cases
were relabelled. The [Direct DL score](20261222-owl-direct-coverage.md)
still uses the IRI-or-blank reading.

## RDF/XML syntax

[XmlPropertySyntax](../formal/lean4/L4Factoidal/RDF/XmlPropertySyntax.lean)
states the projected alternatives of §§7.2.14–21 in the printed
[2004](https://www.w3.org/TR/2004/REC-rdf-syntax-grammar-20040210/#propertyElt)
and [2014](https://www.w3.org/TR/2014/REC-rdf-syntax-grammar-20140225/#propertyElt)
Recommendations. The 2004 omission of empty typed literals is
[recorded in the errata](https://www.w3.org/2001/sw/RDFCore/errata#datatyped-empty-literals).
The two editions agree on the case here.
[XmlPropertyCheck](../formal/lean4/L4Factoidal/RDF/XmlPropertyCheck.lean)
decides this projection of immediate properties under an `rdf:RDF`
wrapper. The checker trusts the XML parser and namespace expansion.
It leaves out other constraints, including nested node grammar,
attribute values and ID uniqueness. Passing it establishes no
general RDF/XML validity.

In `FS2RDF-literals-ar`, the property with `rdf:datatype` contains
an element. No projected production permits both. This exclusion
does not depend on a diagnostic string or on the datatype's spelling.
The lower-case `#xmlliteral` IRI in that RDF/XML is different from
the `#XMLLiteral` IRI in the Functional-Style Syntax.

The [RDF/XML reader](../formal/lean4/L4Factoidal/Syntax/RdfXml.lean)
now rejects a property with both `rdf:nodeID` and `rdf:datatype`.
An explicit `rdf:resource` or `rdf:nodeID` requires an empty property.
The new guard rejects visible child elements and nonempty character
events, including whitespace. Comments and processing instructions
make no such events. The guard leaves XML literal content opaque.
There is no general proof of the bytes-to-graph parser.

## Reproduction

Use the [regression gate](../tools/check-w3c-semantics.sh) from
`formal/lean4`. The [input review commands](20261222-owl-input-conditions.md#reproduction)
run both the default audit and the list comparison. The RDF/XML
manifests can be replayed independently with the
[focused review](../formal/lean4/Harness/RdfXmlPropertyReview.lean).

```sh
lake build Harness.Manifest L4Factoidal.RDF.Isomorphism \
  L4Factoidal.Syntax.RdfXmlTests L4Factoidal.RDF.XmlPropertyCheckTests
lake env lean Harness/RdfXmlPropertyReview.lean
```

| Pinned manifest | Reader matches | Wrapped projections | Exclusions among negative cases |
|---|---:|---:|---:|
| RDF 1.1 RDF/XML | 166/166 | 165/166 | 3/40 |
| RDF 1.2 RDF/XML evaluation | 31/31 | 31/31 | 0/2 |

Positive entries require graph isomorphism with the N-Triples result.
Negative entries require a reader rejection. No projection excluded a
positive entry. The 1.2 run checks regression behaviour on newer inputs.
The independent grammar covers the 2004 and 2014 editions.

## Checks on this branch

The focused Lean build completed 481 jobs. The hygiene audit read
1,761 axiom reports with only the standard Lean axioms. The foundation
gate recognises 250 independent modules and 45 clients, with the
existing 59 legacy exceptions. All 17 foundation controls and 94
OWL audit controls passed. The reachability gate still lists the
same 30 unrelated modules outside the build roots.

The fresh RDF/XML replay agreed byte for byte with the earlier log
across 692 document records and 411 Direct DL tasks. The audit checked
21 unavailable task-role pairs on 18 document uses affecting 20 tasks.
The sole disagreement after successful mapping is
[`WebOnt-description-logic-909`](20261214-owl-direct-909.md).
Combining this run with the unchanged Functional-Style Syntax log
again gives 386/411 with checked logical scope in every required
form, or 390/411 with the XML and pattern premises. Both strict
audits still fail. No whole-repository build or general OWL
conformance result is claimed.

The rebuilt `l4owl-probe profile-RL.rdf` matched 126/126 RL closure
answers, including 102/102 Approved. Of these Approved matches, 60
were consistency or negative answers for which the probe required
no model. This is a separate fixture result.
