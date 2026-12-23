# OWL 2 rational numbers and open lists, 23 December 2026

[Compatibility review](20261222-owl-compatibility.md) ·
[Independent specifications](20261222-specification-imports.md) ·
[Direct input checks](20261223-owl-checked-mapping.md) ·
[Previous cardinality results](20261223-owl-cardinality-refutations.md)

Two Approved tests have different logical content across their normative
forms. [The catalogue](../third_party/testing/owl/all.rdf#L5278)
records both Direct and RDF-Based Semantics, DL and Full, and supplies
both Functional Syntax and RDF/XML. Keep all four documents unchanged.

| Test | Expected | Functional axioms, Direct 2009 and 2012 | RDF/XML to Direct, both Table 5 readings | RDF/XML, RDF-Based 2012 |
|---|---|---|---|---|
| New-Feature-Rational-002 | Inconsistent | Inconsistent | Mapping blocked | **Consistent, disagreement** |
| New-Feature-Rational-003 | Consistent | Consistent | Mapping blocked | Consistent, match |

The Direct results concern the written axioms. Reading the supplied
Functional Syntax requires accepting coherent redeclarations of reserved
prefixes. Neither test earns an all-forms Direct match, even when that
prefix policy is selected. No OWL 1 result follows from this comparison.

## What changes between the documents

Both examples require the individual `:a` to have at least two distinct
values of `:dp`. The Functional Syntax also requires every such value to
belong to a two-entry enumeration.

* In 002, `0.5` as a decimal and `1/2` as an OWL rational have the same value.
* In 003, the finite decimal is exactly 3333333333333333/10000000000000000.
  Multiplying its numerator by three gives 9999999999999999, one less
  than its denominator. It differs from 1/3.

In **both** RDF/XML documents the second list cell ends with

```xml
<rdf:rest rdf:resource="http://www.w3.org/1999/02/22-rdf-syntax-ns#"/>
```

The IRI is missing the local name `nil`. The XML reader retains it. The
RDF graph contains all 16 distinct triples, including this one.

## Independent specifications

[DirectEnumerationPair](../formal/lean4/L4Factoidal/OWL/DirectEnumerationPair.lean)
proves the necessary and sufficient condition for this axiom set under
both [2009](https://www.w3.org/TR/2009/REC-owl2-direct-semantics-20091027/)
and [2012](https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/)
Direct Semantics. With an ordinary data property and two defined literal
values, satisfiability is equivalent to inequality of the values.
The reverse direction constructs an interpretation. The comparison
fixes the same datatype map across editions.

[MappingOpenList](../formal/lean4/L4Factoidal/OWL/MappingOpenList.lean)
separates two claims about [reverse mapping §3](https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/).
The asserted head has no Table 3 sequence in any subgraph, since the
only rest path stops at the wrong IRI. The whole graph also fails the
canonical parsing steps. It has no imports, reification, list type
triples or subject declarations that could allow the bad edge to be
consumed in another role. This second proof covers both readings of
the variable in Table 5. A failed reader alone would leave the
existence of another derivation open.

[EnumerationMinimum](../formal/lean4/L4Factoidal/OWL/RdfBased/EnumerationMinimum.lean)
uses [RDF-Based Semantics §5, Tables 5.5 and 5.6](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/).
The minimum and universal restrictions on the same property at the
same individual require a common set of distinct successors in every
sequence represented by the head. The condition permits a head with
no reading. Membership in the extension of `rdf:List` alone does not
supply a path ending at the denotation of `rdf:nil`.

Distinct IRI spellings may denote one resource. In 002 the two
restrictions **force** the last object to denote something other
than `rdf:nil`. Otherwise there would be a reading with the same half
in both positions. Even if other readings existed, this one would
constrain all values to a singleton. [RationalListTests](../formal/lean4/L4Factoidal/OWL/RdfBased/RationalListTests.lean)
applies the proof to the numeric literals and proves a ground
consequence from the original graph. The following Turtle statement
uses the standard RDF and OWL prefixes.

```turtle
<http://www.w3.org/1999/02/22-rdf-syntax-ns#> owl:differentFrom rdf:nil .
```

Replacing the last object with `rdf:nil` therefore makes the 002
control inconsistent. The extra entailment has no catalogue score.

## Model construction and verification

[OpenPair](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/OpenPair.lean)
constructs a witness for the open graphs. In this interpretation the
class of literal values covers the resource domain. The chosen data
property relates every pair, and the restriction and range denote the
universal class. The embedded nonnegative integers supply enough
distinct successors for any finite lower bound.

The witness assigns the type relation to `rdf:rest`. No type edge ends
at the denotation of `rdf:nil`, so only the empty sequence at that
resource is possible. The [table proof](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/OpenPairTables.lean)
still checks the biconditional for that empty case. The interpretation
of `rdf:first` admits every pair, including both asserted literal
values. The aliases are choices in a particular model. They introduce
no restrictions on other interpretations. The sequence comprehension
principles in the informative appendix are outside this claim.

[OpenEnumeration.checkGraph](../formal/lean4/L4Factoidal/OWL/RdfBased/OpenEnumerationCheck.lean)
proposes one assignment for the entire input and verifies the edges
against that model. It takes a finite set of triples, with no catalogue
identifier, expected result or Functional Syntax input.
[OpenEnumeration.checkGraph_sound](../formal/lean4/L4Factoidal/OWL/RdfBased/OpenEnumeration.lean)
proves existence of a preimage under the RDF 2004 projection and
consistency for every preimage. The proof is conditional on the
[joint 33-name datatype map and external parameters](20261222-owl-rdf-expanded-model.md#quantifiers-and-assumptions),
including two distinct admissible XML forms. It covers the published
and corrected RDF 2004 readings and both settings for multiple data
properties. The proof checks the literals even for universal edges.
It gives no answer on rejection.

The [DL fragment](../formal/lean4/L4Factoidal/OWL/DataEnumerationDL.lean)
now admits a unary `DataAllValuesFrom` assertion with a nonempty
`DataOneOf` filler. [RationalComparisonTests](../formal/lean4/L4Factoidal/OWL/RationalComparisonTests.lean)
checks the written ontologies against the source and closure conditions.
The minimum restriction excludes both from EL, QL and RL. These are
structural judgements. The DL labels do not repair the RDF/XML mapping.

## Replay

[OwlRationalReview](../formal/lean4/Harness/OwlRationalReview.lean)
compares both parsed axiom sets and both complete graph projections
with the proof inputs. It repeats the checks with reversed and repeated
triples. [FiniteGraphEquality](../formal/lean4/L4Factoidal/RDF/FiniteGraphEquality.lean)
decides equality of finite sets of triples. The underlying proof
checks both inclusions and lifts the comparison through the quotient
on both arguments. The comparison uses the reader's blank node names
and does not search for isomorphisms.
The XML and Functional Syntax readers remain implementation dependencies.

Changing just the final object to `rdf:nil` in a separate copy gives
matching axiom sets for both Functional Syntax inputs under both
readings of Mapping Table 5. Neither control enters a score.
The 003 RDF-Based result on the original graph cannot on its own
test decimal precision.

## Results

These counts describe the rational list checkpoint. The
[subsequent restriction review](20261223-owl-opposed-bounds.md#results)
reports the current table.

The [joint replay](test-results/owl-rdf-joint-models.tsv) changes two
of 699 rows. It contributes 331 matches alongside 170 from the
[rule transfer](test-results/owl-rdf-rule-transfer.tsv). The other
697 joint rows and all Direct counts are unchanged.

| RDF-Based evidence | Matches | Disagreements | Unresolved |
|---|---:|---:|---:|
| Graph projections | 501 | 33 | 165 |
| Approved projections | 375 | 22 | 103 |
| Including exact RDF/XML results | 505 | 33 | 161 |
| Also following reachable supplied imports | 513 | 33 | 153 |
| Also using tolerant Functional Syntax for the 26 single-form tasks | 518 | 33 | 148 |
| Approved with all three additions | 383 | 22 | 95 |

Of 128 inconsistency tasks, 111 are proved, three have models and
the remaining fourteen have no normative RDF/XML. This is the first
checkpoint with a result on every parsed RDF/XML inconsistency input.
There are 102 unresolved consistency tasks, 41 unresolved positive
entailments and eight unresolved negative entailments in the graph
projection review. All 130 matching positive and fifteen matching
negative entailments have their required model evidence.

## Reproduction

From `formal/lean4`, with the pinned Lean toolchain and catalogue,
run `bash ../../tools/check-w3c-semantics.sh` for the full gate.
With the targets built, the two relevant replays are

```sh
lake env lean Harness/OwlRationalReview.lean
lake env lean Harness/OwlRdfJointReview.lean
```

From the repository root, the following audit returns a failure
while any disagreement or unknown remains. At this checkpoint there
are 198 outstanding tasks, including 125 Approved.

```sh
python3 -I tools/owl-catalogue-audit.py --strict-rdf \
  --rdf-rule-table docs/test-results/owl-rdf-rule-transfer.tsv \
  --rdf-joint-table docs/test-results/owl-rdf-joint-models.tsv
```

## Verification at this checkpoint

The targeted build covered 369 OWL and specification import targets.
The hygiene audit checked 5,303 axiom reports. All 238 OWL audit tests
and 17 foundation tests passed. The foundation inventory classifies
383 of 547 modules as independent specifications. The finite graph
replay reproduced the 699-row joint results table byte for byte.

Both strict compatibility audits still fail. The repository-wide
tail recursion check also reports the same 102 declarations as
before this change. The full non-OWL suite was not rerun.
