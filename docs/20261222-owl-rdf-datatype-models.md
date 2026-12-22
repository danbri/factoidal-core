# Shared datatype meanings for OWL 2, 22 December 2026

Lean now constructs one parameterised map for the **33 standard names**
in the [2012 Structural Specification §4](https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Datatype_Maps).
[JointDatatypes](../formal/lean4/L4Factoidal/OWL/RdfBased/JointDatatypes.lean)
exposes it to [Direct Semantics §2.1](https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/#Vocabulary)
and [RDF-Based Semantics §§4.1–4.2](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/#Datatype_Maps).
For each name the two views have the same value space, partial lexical
mapping, facet arguments and restriction extensions. The earlier
`Time.witness` has just 23 of the names. It remains available for
clients of that fragment.

The [expanded interpretation](20261222-owl-rdf-expanded-model.md)
now satisfies the RDF, RDFS and OWL tables simultaneously with these
meanings, assuming two legal XML forms and the required vocabulary.
The [example model](20261222-owl-rdf-infinite-model.md) has deliberately
different meanings, and Lean now proves exactly why that interpretation
cannot realise even a single standard real-family entry.

## What is specified

[DirectMap](../formal/lean4/L4Factoidal/OWL/RdfBased/DirectMap.lean)
checks the name sets against one another. Agreement on a restriction
uses the test **intersected with the base datatype**. A raw test can
hold at values outside that datatype. Direct maps may cover a subset.
A reference for RDF-Based Semantics must include all the standard
names. Additional entries remain permitted by the general specification.

| Standard entries | Count | Construction and checks |
| --- | ---: | --- |
| Real, rational, decimal and integer types | 16 | Preserve numeric agreement, including the empty lexical space of `owl:real`. Bounds on `owl:rational` can use irrational real values. |
| Float and double | 2 | Preserve the reference rounding rule and disjointness from real values. |
| Boolean | 1 | Preserve Boolean agreement and absence of normative facets. |
| Date and time | 2 | Preserve the shared value space of instants, including the time zone requirement on `dateTimeStamp`. |
| XSD strings and `rdf:PlainLiteral` | 8 | [DerivedStrings](../formal/lean4/L4Factoidal/OWL/DerivedStrings.lean) and [TextFamilies](../formal/lean4/L4Factoidal/OWL/TextFamilies.lean) give the six derived types the same string values as the base type. |
| Binary types | 2 | [BinarySemantics](../formal/lean4/L4Factoidal/OWL/BinarySemantics.lean) uses two disjoint copies of all finite octet sequences. |
| URI references | 1 | [UriSemantics](../formal/lean4/L4Factoidal/OWL/UriSemantics.lean) preserves the original XML character sequence in a separate space. No base resolution or IRI syntax test. |
| XML | 1 | [XmlLiteralSum](../formal/lean4/L4Factoidal/OWL/XmlLiteralSum.lean) gives a bijection for the supplied canonical XML language, disjoint from the other mapped spaces. |

[DatatypeFamily](../formal/lean4/L4Factoidal/OWL/DatatypeFamily.lean)
allows facet arguments to come from another family. All three length
facets use the existing nonnegative integers. They measure octets
for binary data and characters for strings and URI references.
[FacetCoverage](../formal/lean4/L4Factoidal/OWL/FacetCoverage.lean)
tracks two obligations through the construction. Every required
facet name has an admissible argument and every argument belongs
to some value space of the map. The construction uses exactly the
normative facet names. The general specification does not impose
that restriction on other maps.

[HexSemantics](../formal/lean4/L4Factoidal/OWL/HexSemantics.lean)
and [Base64Semantics](../formal/lean4/L4Factoidal/OWL/Base64Semantics.lean)
formalise [XSD 1.1 §§3.3.15–16](https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/#hexBinary).
Lean proves functionality and surjectivity of both lexical relations.
The tests include nonzero padding bits and invalid spacing. An XML
Schema validator's prior whitespace processing is separate from these
relations on lexical forms.

## Direct profiles and the RDF-Based map

[JointProfiles](../formal/lean4/L4Factoidal/OWL/RdfBased/JointProfiles.lean)
selects the predefined Direct datatype names permitted by
[OWL 2 Profiles §§2.2.1, 3.2.1 and 4.2.1](https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/).
Each selected entry preserves its full meaning, including the facet
extensions. These are example choices of Direct map. The grammar of
each profile separately restricts which expressions can occur.

| 2012 selection | Boolean literal `"true"` | `owl:real` | `rdfs:Literal` |
| --- | --- | --- | --- |
| EL | Outside map | Values, no lexical forms | Top range |
| QL | Outside map | Values, no lexical forms | Top range |
| RL | In map | Outside map | Top range |

Lean proves the EL and QL selections are equal, and the union of EL
and RL names is exactly the 33-name map. Every selection omits at
least one name required by RDF-Based §4.1. No map with just the
selected entries meets that requirement, even when the input is in
the profile. [Controls](../formal/lean4/L4Factoidal/OWL/RdfBased/JointProfileTests.lean)
check the table above. The older editions and the checker input
languages remain distinguished in [ConformanceSpec](../formal/lean4/L4Factoidal/OWL/ConformanceSpec.lean).

## Parameters and readings

* The map uses the XML 1.0 character repertoire and fifth edition name
  productions. The XSD `language` production has a different grammar
  from the language tags on literals. The external tag grammar,
  XSD regular-expression grammar and matching relation, and canonical
  XML syntax are inputs. Their interfaces alone do not certify those
  standards. [JointPatterns](../formal/lean4/L4Factoidal/OWL/RdfBased/JointPatterns.lean)
  proves agreement with the earlier pattern fragment whenever the
  supplied language extends it, and exhibits that limited language.
  The RDF syntax predicates for IRIs and tags are supplied
  separately. A deployment must choose compatible tag policies.
* [PlainFacets](../formal/lean4/L4Factoidal/OWL/PlainFacets.lean)
  restricts `rdf:langRange` arguments to **basic** ranges as required by
  OWL §4.3. [RDF Plain Literal §3](https://www.w3.org/TR/2012/REC-rdf-plain-literal-20121211/)
  specifies **extended** filtering but says in its example that
  `de-DE` excludes `de-latn-de`. The proved example accepts the tag
  under [RFC 4647 §3.3.2](https://www.rfc-editor.org/rfc/rfc4647#section-3.3.2)
  and rejects it under §3.3.1. Both settings are explicit to permit
  review. The latter tests the example's reading. Only tagged pairs
  can match the wildcard. Length and pattern ignore the tag.
* [DirectReference](../formal/lean4/L4Factoidal/OWL/RdfBased/DirectReference.lean)
  permits coherent datatype aliases. The particular
  [assembly](../formal/lean4/L4Factoidal/OWL/RdfBased/AssembledReference.lean)
  chooses distinct entities outside the value spaces. It excludes the
  whole non-XML part of the carrier from XML values, a sufficient
  overestimate of the external disjointness requirements. This works
  for both RDF 2004 readings. The general specification retains their
  different vocabulary and XML conditions. The earlier
  [empty lexical space issue](20261222-rdf-2004-owl-models.md) remains.
* The modules contain propositions, mathematical functions and proofs.
  Readers, finite models, catalogue dispatch and application code are
  outside the independent import list. The joint map makes no claim
  about earlier OWL editions, additional implementation datatypes,
  syntax round trips or an editor.

## Consequences that distinguish the semantics

The [Direct binary example](../formal/lean4/L4Factoidal/OWL/RdfBased/JointDatatypeTests.lean)
uses the two axioms from OWL §4.5. A property with range
`xsd:base64Binary` cannot have the value `"0203"^^xsd:hexBinary`.
Replacing the assertion with `"AgM="^^xsd:base64Binary` admits a
model for an ordinary property. Both values have length two, although
each spelling has four characters. The [string checks](../formal/lean4/L4Factoidal/OWL/RdfBased/JointStringTests.lean)
use `"a"` across the seven XSD types and `"a@"^^rdf:PlainLiteral`.
Their value coincides with the RDF 2004 plain literal. The same URI
spelling denotes a distinct value. An initial space prevents a string
from being a lexical form of `xsd:token`.

The [printed guard of RDF-Based Table 5.7](20261222-owl-rdf-based-tables.md#review-finding-on-table-57)
allows **any property** at every position of a restriction sequence.
Every position therefore admits the top object property and any target.
Three independent arguments expose the implications.

1. [NumericFacetConsequences](../formal/lean4/L4Factoidal/OWL/RdfBased/NumericFacetConsequences.lean)
   proves that the four bounds have pairwise distinct denotations.
   A nonempty sequence would force a bound's extension to be independent
   of the threshold. Two ordered values contradict that consequence.
   Only the selected real-family entry needs to agree.
2. [FloatingFacetConsequences](../formal/lean4/L4Factoidal/OWL/RdfBased/FloatingFacetConsequences.lean)
   uses real zero, which is outside both floating-point bound spaces.
   This only needs agreement with the real and chosen floating entries.
3. [JointRestrictions](../formal/lean4/L4Factoidal/OWL/RdfBased/JointRestrictions.lean)
   proves that such a sequence would require every active element,
   even a datatype entity, to be a facet argument. The joint construction
   reserves entities outside **all** value spaces. Here the result
   covers all 33 mapped names. It is conditional on that construction.
   Neither arbitrary blank-node datatype expressions nor other choices
   of the map are ruled out by this last argument.

The Approved `Datatype-Float-Discrete-001` premise is the only normative
RDF/XML document with an `owl:withRestrictions` element in the pinned
RDF-Based selection. Its [15-triple transcription](../formal/lean4/L4Factoidal/OWL/RdfBased/FloatingFacetTests.lean)
is inconsistent on this reading. Removing both explicit bound
assertions still gives an inconsistency. Just the two restriction links
and four list edges suffice. Consequently this proof gives the expected
polarity **without testing floating-point discreteness**. A Python
audit checks the XML structure, datatype and spellings. It does not
prove that a parser yields this graph. The generic 699-row rule audit
still returns unknown on this case. A restriction to recognised facet
properties would change the antecedent and needs standards review.

## From a map to a model

The [construction modules](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/)
are clients of the independent specification. The results below are
existence criteria for either tuple setting at a fixed datatype map.
They do not limit which interpretations the semantic definitions allow.

| Client | Result |
| --- | --- |
| [Carrier](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Carrier.lean) and [Completion](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Completion.lean) | Construct the RDF vocabulary and literal assignment from the resource interpretation and an embedding of the active values. Conversely extract the required conditions from a model. |
| [CarrierGraphs](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/CarrierGraphs.lean) | Transport consistency of sets of graphs whose typed terms are mapped and well typed. To transport entailment, require that every allowed premise vocabulary covers the conclusions. |
| [FacetImage](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/FacetImage.lean) | Characterise when the images of the facet spaces and restrictions can coexist. Co-denoting facet properties must agree on common admissible arguments. |
| [Basis](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Basis.lean) and [NormalForm](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/NormalForm.lean) | For readable graphs omitting `rdf:first`, derive the number map, facets and tuple parameters. One may choose a model with no first edges when the name is free. The empty sequence condition at `rdf:nil` remains necessary. |
| [Standard](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Standard.lean) | Reduce facet agreement to tests on the original Direct domain. For the earlier [checked assignments](20261222-owl-rdf-name-models.md), the common remaining model question is exactly existence of a basis satisfying the resource laws. |

A graph is a **set of triples**. The proof works for an arbitrary set
of graphs. It keeps a single interpretation across that set and a
shared blank-node assignment within each graph. Ordered lists in the
proofs represent semantic sequences or input records.

Two [counterexamples](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/CompletionTests.lean)
explain the guards. An ill-typed term can occur in a consistent graph
that no completed vocabulary covers. Also a bare plain literal does
not force coverage of its typed spelling under the published RDF 2004
reading. Completing the vocabulary without the guard would silently
change an entailment answer. The example model can be reconstructed
under both readings and tuple settings, but its
[aliased minimum bounds](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/ReferenceTests.lean)
preclude standard numeric meanings.

[Expanded.Existence](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/Existence.lean)
discharges the remaining basis and table obligations. It preserves
distinct facet properties and realises overlapping and disjoint value
spaces together. See the [model and replay](20261222-owl-rdf-expanded-model.md)
for the new evidence and its external assumptions.

## Original map checks before the expanded model

From `formal/lean4` the focused new targets are

```sh
lake build L4Factoidal.SemanticsImports \
  L4Factoidal.OWL.Base64Tests L4Factoidal.OWL.DerivedStringsTests \
  L4Factoidal.OWL.RdfBased.JointDatatypeTests \
  L4Factoidal.OWL.RdfBased.JointStringTests \
  L4Factoidal.OWL.RdfBased.JointProfileTests \
  L4Factoidal.OWL.RdfBased.Model.Standard \
  L4Factoidal.OWL.RdfBased.Model.CompletionTests \
  L4Factoidal.OWL.RdfBased.Model.ReferenceTests
```

The [catalogue replay instructions](20261222-owl-rdf-name-models.md#reproduction)
cover the two separate RDF-Based reports. From the repository root
the input cross-check alone can be run with

```sh
python3 -I tools/test-owl-catalogue-audit.py RdfRuleCatalogue.test_float_restriction_fixture
```

The [Direct DL strict criteria](20261222-owl-direct-coverage.md)
still fail on the saved reader logs. Of 411 tasks, 398 match in at
least one normative form and 390 in every form. Twelve have no answer
in any form and `WebOnt-description-logic-909` has a contrary answer.
Both fresh 699-row RDF-Based replays and the eight paired findings
matched their separate saved tables. There are still 119 generic
proofs and 580 unresolved tasks. The [substitute map](20261222-owl-rdf-name-models.md#earlier-rule-and-substitute-map-replays)
has 76 matches and four disagreements. These counts are independent
of the new graph and axiom examples.

## Verification on the work branch

The combined focused build passed 625 Lake jobs. All 33 warnings
refer to unchanged files. The Lean hygiene audit passed on 2,019
axiom reports. The foundation gate passed with 226 independent
modules and the previous 59 exceptions. All 17 gate tests and 31
catalogue audit tests passed. Every new module was reachable. The
repository reachability gate still fails on the same 30 pre-existing
modules. The entire repository and full W3C suite were not rebuilt.
