# OWL 2 datatype semantics and evidence, 14 December 2026

The [float and double extension](20261214-owl-floating-semantics.md)
adds two names and brings the structural result to 99 of 103.

**The checked RDF/XML API still resolves 45 of 411 Direct DL reasoning
tasks.** The separate structural checks on normative Functional-Style
Syntax now match 96 of 103 labels, up from 59. Seven are unknown.
Neither run returned a wrong definite answer. The strict OWL
compatibility check fails.

## Read the mathematics on its own

The reference is the 2012 second edition of the
[OWL 2 Structural Specification §§4 and 5.7](https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/),
[Direct Semantics §§2.1–2.3](https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/),
[XSD 1.1 Part 2](https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/)
and [rdf:PlainLiteral](https://www.w3.org/TR/2012/REC-rdf-plain-literal-20121211/).
This is a project formalisation. The W3C texts remain authoritative.

Save the following under `formal/lean4` and run `lake env lean` on that
file. The import graph excludes readers, ontology tools, finite witness
search, APIs, catalogue code and the numerical conversion algorithm.

```lean
import L4Factoidal.OWL.Spec
open L4Factoidal.OWL.DS

#check Numeric.RealValue
#check Numeric.RealValue.ofRat_eq
#check Numeric.RealValue.ofRat_le
#check Numeric.IntegerForm
#check Numeric.DecimalForm
#check Numeric.RationalForm
#check Numeric.numericMap
#check Numeric.lexical_image
#check Numeric.real_no_lexical
#check Numeric.Agrees.same_value
#check Numeric.Agrees.facet_iff
#check Numeric.Agrees.interval_iff
#check Numeric.Agrees.saturated_interval
#check Numeric.Support.Full
#check Numeric.Support.Minimum
#check Numeric.Support.Disclosures
#check Strings.Laws.literal_string_plain_iff
#check L4Factoidal.OWL.BooleanSemantics.exact_two_iff
#check Primitive.disjoint
```

All modules below live under [L4Factoidal/OWL](../formal/lean4/L4Factoidal/OWL/).

| Question | Independent definitions and proofs |
| --- | --- |
| Which numbers exist? | `RealValues` defines real numbers by Dedekind cuts of exact rationals. `NumericSpaces` gives decimals as integers divided by powers of ten. `IntegerTypes` gives the thirteen integer types, bounds and strict inclusions. |
| Which literal denotes which number? | `NumericLexical` specifies three grammatical relations, proves functionality and obtains their mappings by choice. `NumericSemantics` defines the map. `Numeric.lexical_image` in `NumericSupport` establishes surjectivity at every real-family datatype except `owl:real`, which has no lexical forms. |
| Which values pass a bound? | `NumericRestrictions` transfers the four normative comparisons into arbitrary interpretations. An OWL rational threshold can be any real. XSD bounds use the base value space. |
| How many values count? | `FiniteCardinality` proves the finite counting lemmas. `NumericCardinality` shows that filling an integer interval to capacity forces each member, even in an infinite interpretation. Other successors may lie outside the interval. |
| What is a Boolean? | `BooleanSemantics` gives two values and four spellings. Exact qualified cardinality two entails both Boolean values. |
| When do strings coincide? | `StringSemantics` relates XML 1.0 character strings to untagged plain literals. A tag adds a distinct component, normalised to lowercase. The BCP 47 grammar is a parameter. |
| Can the families coexist? | `PrimitiveSpaces` requires disjointness and agreement. `PrimitiveMap` constructs a joint witness for all three families, for any supplied tag grammar. |

The distinction between an OWL term and its value matters. For example,
`"0.5"^^xsd:decimal` and `"1/2"^^owl:rational` have different syntax
but can supply only one filler. The finite decimal `0.3333333333333333`
and the rational `1/3` supply two distinct values. The three spellings
`"1"^^xsd:boolean`, `"1"^^xsd:integer` and `"1"^^xsd:string` also denote
distinct values. `PrimitiveMapTests` proves these facts for any Direct
interpretation of the joint witness. It also checks inclusive and
exclusive endpoints and signed integer zero.

This witness covers 19 names in the 33-name OWL 2 map. Its string
component specifies lexical and value spaces only. String facets, the
seven unresolved tasks below, other datatype families, full profile
validation, complete OWL 1 semantics and RDF-Based coverage remain
open. The [DL conditions](20261214-owl-dl-conditions.md) require a
separate complete reference map. The partial witness cannot stand in
for that map.

## Support levels and implementation choices

OWL §4.1 permits full support and requires a minimum. It bounds the
written numerator and denominator of required rational forms by
`xsd:long`, before cancellation. For the XSD types it refers to lexical
forms in XSD §5.4. That clause lists values without choosing spellings.
`Numeric.Support.XsdForms` makes this reading explicit. It requires
representatives of the specified decimal values that lie in the base
type. `allSpellings` is a stronger available choice. `Full` implies
`Minimum` for every such choice. The predicates on exceeding and
disclosing limits are distinct from the truth conditions. The grammar
works on raw forms. XML white-space processing is a separate step.

The reader lives in `NumericReader` and `NumericCode`.
`Numeric.readCode_eq` proves agreement on every input, including
rejected forms. The implementation can change without redefining
the grammar. The proof concerns a literal already on the term carrier.
It does not certify the parser from document bytes.

## What the catalogue establishes

The [structural harness](../formal/lean4/Harness/OwlDirectExamples.lean)
selects every reasoning unit in `all.rdf` labelled FUNCTIONAL, DIRECT
and DL. It first tries `StructuralCheck`. Only an unknown result invokes
`DatatypeCheck`. Both take parsed local ontologies. The soundness
theorems concern the denoted axiom sets. For a W3C judgement the caller
must still establish faithful parsing, vocabulary scope, valid literals,
DL eligibility and the appropriate map. The harness does not prove
those premises. A missed witness or failed clash check stays unknown.

| Task | Any map | Additional matches with map laws | Unknown | Wrong | Total |
| --- | ---: | ---: | ---: | ---: | ---: |
| Consistency | 44 | 10 | 2 | 0 | 56 |
| Inconsistency | 11 | 11 | 5 | 0 | 27 |
| Positive entailment | 15 | 3 | 0 | 0 | 18 |
| Negative entailment | 2 | 0 | 0 | 0 | 2 |
| Total | 72 | 24 | 7 | 0 | 103 |

The 24 additional matches require real-family agreement (17), Boolean
agreement (2), string laws (2) or the disjoint families together (3).
`DatatypeCheck.Evidence.requires` states the exact premise. The audit
records it in `requiredMap` and rejects evidence attributed to the
wrong client or task. The harness enforces separate regression floors
for the 72 arbitrary-map matches. The new unrestricted cases use
explicit assertion models, subclass clashes, disjoint unions and
object cardinalities. The numeric model search can generate at most
256 candidates per cardinality constraint. This search limit has no
effect on the mathematical cardinality definitions.

Of the 78 approved Functional-Style tasks, 73 match. Across all statuses,
12 of the 96 matches also have a checked RDF/XML answer and 84 are
unknown through that API. The checked API has 366 unknowns overall.
The experimental Direct probe matches 410/411, including 350/350
approved labels. It did not require a model for 178 approved consistency
or negative matches. The [broader audit](20261213-owl-compatibility.md)
covers the remaining profile, species and RDF-Based shortfalls.

| Unresolved Functional-Style cases | Further work |
| --- | --- |
| Consistent-dateTime, Contradicting-dateTime-restrictions | Specify time zones, fractional seconds and the XSD temporal order. |
| Datatype-Float-Discrete-001, Minus Infinity is not in owl:real, Plus and Minus Zero are Distinct | Model floating-point identity, discreteness and bounds in separate value spaces. |
| Inconsistent String Pattern with Disjoint Dataproperties | Establish the XSD pattern range and prove that no disjoint filler is available. |
| FS2RDF-literals-ar | Establish scope and lexical validity for the mixture of datatypes including XMLLiteral. |

## Reproduction

Run from `formal/lean4` with the pinned test data available.

```sh
bash ../../tools/check-w3c-semantics.sh
lake env lean Harness/OwlDirectExamples.lean > /tmp/owl-structural.log
python3 ../../tools/owl-catalogue-audit.py --structural-log /tmp/owl-structural.log --json
lake build l4owl-probe
python3 ../../tools/test-owl-catalogue-audit.py -v
python3 ../../tools/check-owl-compatibility.py --output-dir /tmp/owl-datatypes
```

The last command checks strict coverage and returns 1. With
`--regression` the existing floors pass. Eight catalogue controls pass.
The main regression build completed 1,189 jobs and passed all 996
pinned RDF, SPARQL, OWL RL and SHACL checks, counting the two runs
of the 353 queries once. The separate OWL-related build completed
394 jobs. The dependency guard rejected all 32 deliberate import
violations. Lean hygiene was clean. The standalone reachability check
still lists the same 30 pre-existing modules outside the build roots.
