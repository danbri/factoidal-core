# Which OWL inputs have a structural reading?

The [OWL 2 reverse mapping](https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/)
is a relation. A failed attempt by a finite reader leaves open the
possibility of another derivation. The following review separates
three questions.

1. Did the RDF/XML parser produce a graph?
2. Does the graph have a structural reading with the specified imports?
3. Given a structural reading, does a semantic consequence hold?

The XML parser and its interpretation of base IRIs, literals and blank
node scope remain trusted. The mapping theorems begin at a set of triples.
A test label supplies neither a missing declaration nor a parsing rule.

The [checker review](20261223-owl-checker-domain.md) relates each
[blocked document role](test-results/owl-direct-blocked.tsv) to its
reasoning task. `MappingTaskCheck.task` requires a faithful observation
of the corresponding source and coverage of the chosen Table 5 reading.
`MappingImportFailure` covers forced imports at arbitrary depth, subject
to the header and inclusion conditions at each step. A cycle alone
and a bad header outside the imports closure are insufficient.

## All unavailable normative RDF/XML inputs

[OwlHeaderReview](../formal/lean4/Harness/OwlHeaderReview.lean) checks
385 uses of documents by case and role in the Direct DL selection.
The [catalogue](../third_party/testing/owl/all.rdf) also yields 385
reasoning tasks with normative RDF/XML. These counts coincide, although
multiple tasks can share one premise and an entailment needs two documents.

| Condition | Documents | Distinct affected tasks |
|---|---:|---:|
| Missing or ambiguous Table 4 header, including failed imports | 6 | 7 |
| No admissible assignment for an IRI-subject triple | 5 | 5 |
| Unconsumed blank-node triple | 3 | 3 |
| Rest edge ending at an IRI other than rdf:nil | 2 | 2 |
| List type retained by Table 5 | 1 | 2 |
| RDF/XML syntax error | 1 | 1 |
| Total | 18 | 20 |

The two documents of `WebOnt-I5.5-005` both lack the required ontology
type. Its consistency and entailment tasks count once each. Also affected
are the conclusion of `WebOnt-description-logic-663` and the ambiguous
header in `WebOnt-miscellaneous-001`, including its use in `002` and
`011`. The [header proof](../formal/lean4/L4Factoidal/OWL/MappingHeaderFailure.lean)
uses reachable imports and the supplied retrieval results.

The four new specification modules give conditions on possible
derivations, independently of the order of destructive parsing steps.

* [MappingAssignmentFailure](../formal/lean4/L4Factoidal/OWL/MappingAssignmentFailure.lean)
  overestimates available declarations, including reifications. A name
  can have several possible roles. A data property range still needs a
  data range. This catches the two `FS2RDF-domain-range-*-ar` cases,
  `FS2RDF-equivalent-classes-3-annotation-ar` and the two property
  chain conclusions discussed below.
* [MappingSimpleBody](../formal/lean4/L4Factoidal/OWL/MappingSimpleBody.lean)
  proves when every remaining triple needs its own Table 16 row. The
  blank subject of `owl2-rl-anonymous-individual` cannot declare an
  owl:NamedIndividual. The enumeration in `owl2-rl-valid-oneof` lacks
  the class type needed by the blank-node production. In
  `FS2RDF-ontology-annotation-annotation-ar` the undeclared annotation
  properties leave an owl:Annotation frame. Each proof accounts for
  alternative class and property assertions.
* [MappingListFailure](../formal/lean4/L4Factoidal/OWL/MappingListFailure.lean)
  characterises when a specified head admits no Table 3 sequence in
  any subgraph. The finite decision procedure permits branching and
  cycles with exits. This fact alone need not exclude an ontology.
* [MappingListTypeFailure](../formal/lean4/L4Factoidal/OWL/MappingListTypeFailure.lean)
  rules out a whole derivation by showing that a particular triple
  cannot be consumed at any stage. In `New-Feature-Rational-002` and
  `003` the last rdf:rest points at the RDF namespace IRI. An independent
  Functional-Style Syntax reading is available. In `WebOnt-oneOf-004`
  the cell types remain when `y` in Table 5's `x rdf:first y` is read
  like `x`, as an IRI or blank node. Their first values are literals.
  [Mapping §1](https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/#Introduction)
  defines `x` and `xlt`, but does not explicitly type `y`. RDF graph
  nodes include literals, so calling `y` a node would leave this open.
  The [two readings](../formal/lean4/L4Factoidal/OWL/MappingListReadings.lean)
  are explicit in Lean. Permitting any object for `rdf:first` while
  keeping an IRI or blank node for `rdf:rest` gives the same Table 5
  remainder as cleaning literal-cell types first. The subsequent
  [comparison across the full mapping](20261222-owl-mapping-readings.md)
  establishes when that transformation can safely precede header
  extraction. The measured mapping still uses the IRI-or-blank reading.

For the body checks the graph contains no import edge and the external
declaration set is empty. Each positive result of the corresponding
`Check` client excludes every `Mapping.Maps` result in that context.
The graph condition and the finite search are in separate modules.
Each client proves invariance under changes of presentation preserving
the set of triples. A negative result of a failure check is inconclusive.

The remaining input, `FS2RDF-literals-ar`, uses rdf:datatype on a
property element containing an XML element. The parser rejects it
under [RDF/XML §7.2.16](https://www.w3.org/TR/2004/REC-rdf-syntax-grammar-20040210/#literalPropertyElt).
A [projected grammar check](20261222-owl-mapping-readings.md#rdfxml-syntax)
now excludes the observed XML events in both the 2004 and 2014
editions. There is no parsed graph on which to apply a mapping theorem. The [corresponding Functional Syntax
reading](20261222-owl-direct-scope.md) has a distinct problem with
the lexical space of a typed XML literal.

## Separate experiments

[OwlScopedReview](../formal/lean4/Harness/OwlScopedReview.lean)
keeps changed preconditions out of the scores. It checks the original,
reversed and doubled presentations.

* The two `New-Feature-ObjectPropertyChain` conclusions map with an
  expressly supplied object property declaration from the premise,
  `hasAunt` in `001` and `p` in `BJP-003`. The resulting assertions
  follow by [Direct chain semantics](../formal/lean4/L4Factoidal/OWL/DirectChainAssertion.lean).
  The chain checker declines both examples if the chain is removed.
  That control does not prove non-entailment. A premise is not an import.
* Removing seven redundant rdf:List types from the literal lists of
  `WebOnt-oneOf-004` yields a readable graph. The
  [equivalence proof](../formal/lean4/L4Factoidal/OWL/RedundantListTypes.lean)
  uses the RDFS domain of rdf:first or rdf:rest. It preserves satisfaction
  under RDF 1.1 and 1.2 RDFS. The tests give a counterexample under simple
  semantics. This does not licence a change to the original reverse mapping.
  On the resulting structural input a checked model witnesses consistency.
  The two data ranges share only the integer 4 and the minimum cardinality
  is one. The [entailment proof](../formal/lean4/L4Factoidal/OWL/DirectEnumerationOverlap.lean)
  excludes a model missing the required edge. Both checks require
  `DS.Numeric.Agrees` and the usual vocabulary assumptions.

## Earlier Recommendation

[Conformance2004](../formal/lean4/L4Factoidal/OWL/Conformance2004.lean)
formalises [OWL Test Cases §4](https://www.w3.org/TR/2004/REC-owl-test-20040210/#conformance)
relative to supplied OWL 1 syntax, retrieval, datatype and interpretation
relations. The imports closure is the least closed collection containing
the root under a fixed Web snapshot. Satisfying that collection is
equivalent to satisfying some closed collection containing the root.
A cycle needs no arbitrary depth limit.

| 2004 consistency checker | Input | Theory | Mandatory datatypes |
|---|---|---|---|
| Lite | Lite | Direct | xsd:integer, xsd:string |
| Complete Lite | Lite | Direct | xsd:integer, xsd:string |
| DL | DL | Direct | xsd:integer, xsd:string |
| Full | Full | RDF-compatible | xsd:integer, xsd:string, rdf:XMLLiteral |

The syntax checker must report the most restrictive applicable class
or Other. Lean proves uniqueness and the implication from DL consistency
checker conformance to Lite conformance. The optional warnings and
recommendations are separate from mandatory conditions. A complete Lite
checker has to decide under sufficient finite resources in the absence
of network errors. Its soundness obligation applies at every resource
level. A [control](../formal/lean4/L4Factoidal/OWL/Conformance2004Tests.lean)
shows how such a checker can still answer Unknown below its threshold.

These are conditional specifications. Defining their parameters does
not implement a 2004 parser or instantiate its full model theory. A
2004 checker class, a 2009 or 2012 OWL 2 profile, a test status and a
resource limit are distinct concepts.

## Reproduction

From `formal/lean4`, build the targets in
[the regression gate](../tools/check-w3c-semantics.sh), including
`Harness.OwlScopedReview`, then run the two reviews and check the results
against the catalogue. The first review never supplies the answer to
the second.

```sh
lake env lean Harness/OwlHeaderReview.lean > /tmp/owl-inputs.log
lake env lean Harness/OwlMappingReview.lean > /tmp/owl-mapping.log
python3 ../../tools/owl-witness-audit.py --log /tmp/owl-mapping.log \
  --input-log /tmp/owl-inputs.log \
  --preserve ../../docs/test-results/owl-direct-witness-baseline.tsv
```

The audit joins each finding to its case IRI, task and document role.
It rejects missing, duplicated or misplaced findings, including a
missing conclusion diagnostic when the premise also failed. The 18
unavailable documents give 21 task-role pairs. Each reasoning task is
counted once. The 26 tasks without normative RDF/XML stay outside the
input review and remain in the overall denominator.

## Direct entailment replay

The [previous result](20261222-owl-interpretations.md) had 304 matches.
[DirectMembership](../formal/lean4/L4Factoidal/OWL/DirectMembership.lean)
now derives class membership in an arbitrary interpretation satisfying
a set of premise axioms. The rules use intersection, class implications,
explicit exclusions and existential witnesses at the ends of asserted
edges. In particular, if membership in A and non-membership in B would
entail D, membership in A and explicit exclusion from D imply membership
in B. Missing information alone supplies no exclusion.

[MembershipCheck](../formal/lean4/L4Factoidal/OWL/MembershipCheck.lean)
uses eight rounds on at most 64 distinct subjects of class or object
assertions. Its soundness and invariance under reordering and repetition
are proved separately. These bounds concern only the search. It adds
twelve positive entailments from the description-logic series, namely
201–206, 208, 661, 662, 664, 665 and 667. Six are Approved. The checks
use the unmodified independently mapped documents, with no declaration
supplement, list transformation or alternative serialisation.

| Direct DL selection | Match | Unknown | Disagree | Approved matches |
|---|---:|---:|---:|---:|
| RDF/XML, all tasks | 316/411 | 94 | 1 | 277/350 |
| RDF/XML where normative | 316/385 | 68 | 1 | 277/329 |
| Functional-Style Syntax where normative | 103/103 | 0 | 0 | 78/78 |
| At least one normative syntax | 350/411 | 60 | 1 | 301/350 |
| Every normative syntax | 342/411 | 68 | 1 | 298/350 |

Of the 94 unknown RDF/XML results, 48 remain open after mapping. The
[disagreement on 909](20261214-owl-direct-909.md) remains visible.
The alignment table is unchanged. Of 316 matches, 296 hold for an
arbitrary datatype map under the existing vocabulary conditions. The
other 20 use additional datatype laws. None of these scores establishes
general DL completeness, profile recognition or RDF-Based coverage.

The 443-job focused build, 58 Python audit controls across the four OWL
suites, 17 foundation tests and Lean hygiene audit passed. The foundation
gate now counts 182 independent specification modules and retains 59
previously allowed import violations. The reachability check lists the
same 30 unrelated modules. No full repository build is claimed.
