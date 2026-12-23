# OWL 2 Direct DL logical scope, 22 December 2026

The [entity typing replay](20261223-owl-checker-domain.md) intersects
these logical results with the §5.8.1 decisions on each required axiom
closure. It preserves separate counts for the optional §5.8.2 check.

**386 of 411 tasks have a supported label and checked logical scope
in every normative form.** This is a stricter question than whether the
client returned the expected Boolean. The [raw answer review](20261222-owl-direct-coverage.md)
still reports 390. The new [table](test-results/owl-direct-scope.tsv)
accounts for every normative form of every Direct DL reasoning task in
the [pinned catalogue](../third_party/testing/owl/all.rdf). It concerns
the 2012 Recommendation and the selected structural readings.

The [separate grammar audit](20261222-owl-grammar-scope.md) gives
390/411 when the external interpretation satisfies additional XML
and pattern laws. The table below retains the unrestricted result.

| Selection | Raw matches | With scope checked | Total |
|---|---:|---:|---:|
| RDF/XML task and syntax pairs | 364 | 361 | 385 |
| Functional Syntax task and syntax pairs | 103 | 101 | 103 |
| All task and syntax pairs | 467 | 462 | 488 |
| Approved pairs | 395 | 392 | 407 |
| Tasks with at least one matching form | 398 | 393 | 411 |
| Tasks with every form matching | 390 | 386 | 411 |
| Approved tasks with every form matching | 338 | 335 | 350 |

A row earns credit here if the complete label has evidence and
the joint datatype map discharges all document and certificate
requirements for every choice of the external parameters. The
preconditions of the underlying map construction still apply. The
`verdict` column records support **assuming** the reading, scope and
map conditions. Check `scope` and `credited` before counting a row.

| Logical scope | Pairs | Credited | Interpretation |
|---|---:|---:|---|
| checked | 463 | 462 | [Case 909](20261222-owl-reading-validity.md) has a model despite its inconsistency label |
| conditional | 4 | 0 | XML lexical judgements for WebOnt 202–204 and pattern agreement for the disjoint data properties case |
| outside | 1 | 0 | The Functional Syntax reading of `FS2RDF-literals-ar` violates a necessary XML condition |
| unavailable | 20 | 0 | [18 missing structural readings](20261222-owl-input-conditions.md) affect 20 RDF/XML tasks |
| unsupported | 0 | 0 | The sufficient scope check could not certify a construct |

Counted by **input role** there are 465 checked, four conditional,
one outside and 18 unavailable. That total also happens to be 488.
A consistency and an entailment task can use the same premise. The two syntax forms
of one task can have different failures. In particular the XML case
was already missing its RDF/XML reading, so losing credit for its
Functional Syntax form changes the any-form count only.

| Catalogue label | Tasks with at least one form credited | Tasks with every form credited |
|---|---:|---:|
| Approved | 338/350 | 335/350 |
| Proposed | 8/9 | 8/9 |
| Extracredit | 27/31 | 27/31 |
| No status | 20/21 | 16/21 |
| EL | 111/114 | 107/114 |
| QL | 79/81 | 76/81 |
| RL | 115/120 | 111/120 |

Profiles overlap. These are Direct DL reasoning results on labelled
subsets. The separate [profile recognition tests](20261222-owl-compatibility.md)
ask whether documents belong to the language. The report distinguishes
positive, negative and absent profile labels. The JSON output also
gives the status and profile breakdowns.

## What Lean proves

[Direct Semantics §§2.1–2.5](https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/)
allows an interpretation to have a larger vocabulary than a particular
ontology uses. That matters for keys, which quantify over named objects.
[DirectVocabularyExtension](../formal/lean4/L4Factoidal/OWL/DirectVocabularyExtension.lean)
proves vocabulary independence on scoped inputs, with one fixed
datatype map. It covers consistency, entailment, countermodels on the
same domains, class satisfiability, subsumption, instance checking and
[Conformance §3.1.2](https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/#Semantic_Tests)
test validity. All documents required by the task must be in scope.
Changing the datatype map would need a different argument.

The construction assigns additional individual names an existing
named value if there is one. Otherwise it chooses a single object
from the nonempty object domain. A set of one named object cannot
violate a key. The proof treats the same IRI used for different kinds
of entity independently and preserves the choice of anonymous
assignments. [Tests](../formal/lean4/L4Factoidal/OWL/DirectVocabularyExtensionTests.lean)
cover both an initially empty named set and an actual key violation.
This justifies using the all-names vocabulary in the logical proofs
when the corresponding restricted vocabulary covers the inputs.

[DirectXmlCanonical](../formal/lean4/L4Factoidal/OWL/DirectXmlCanonical.lean)
states a necessary condition on the external XML syntax. These two
modules belong to the independent [specification](../formal/lean4/L4Factoidal/OWL/Spec.lean).
Neither imports the executable checks, the catalogue or the scores.

## What the clients check

[JointScope](../formal/lean4/L4Factoidal/OWL/JointScope.lean) collects
sufficient premises for a reading on the joint map of the 33 standard
datatype names. Its soundness proof covers nested logical expressions,
data ranges, facet arguments, keys and assertions. It deliberately
leaves declarations and annotations to the document checks. A datatype
name allowed in a definition need not be legal in a restriction.
Reordering or repeating written axioms preserves membership in the
set of premises, the Boolean check and the XML rejection set. The
reported raw axiom count is an occurrence count used to cross-check
the family reader. The pinned table omits that count.

* [Literal scope](../formal/lean4/L4Factoidal/OWL/JointLiteralScope.lean)
  retains exact XML spellings and language tags. An explicit
  `rdf:PlainLiteral` splits at the last `@`. Directional literals have
  no OWL 2 mapping through this client.
* [Binary scope](../formal/lean4/L4Factoidal/OWL/JointBinaryScope.lean)
  proves both directions for the raw spellings of `xsd:hexBinary` and
  `xsd:base64Binary` under the binary datatype laws. The
  [controls](../formal/lean4/L4Factoidal/OWL/JointBinaryScopeTests.lean)
  cover spaces, empty values, pad bits and leading zeroes. The same
  octets in the two datatypes denote distinct values.
* [Facet scope](../formal/lean4/L4Factoidal/OWL/JointFacetScope.lean)
  checks the facet argument's value against the space of the restricted
  datatype. The external pattern language must recognise the fragment
  and agree on its meaning. [JointPatterns](../formal/lean4/L4Factoidal/OWL/RdfBased/JointPatterns.lean)
  constructs a witness for this fragment. Full XSD regular expression
  semantics remains external.
* [VerifiedReading](../formal/lean4/L4Factoidal/OWL/VerifiedReading.lean)
  combines the premises for each required input with a definite
  consistency or entailment result. The positive and negative entailment
  theorems also require the [second consistency certificate](20261222-owl-reading-validity.md).
  The only certificate adding a requirement on this particular map is
  the pattern clash. The table keeps the obligations from the evidence
  and the documents separate even when both require the same law.

## The typed XML case

`FS2RDF-literals-ar` has two different problems. In the Functional
Syntax reading the string typed as `rdf:XMLLiteral` starts with
`<rdf:RDF` and a line feed before namespace declarations. [OWL 2
Structural Specification §4.8](https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#XML_Literals)
uses the [2004 RDF lexical space](https://www.w3.org/TR/2004/REC-rdf-concepts-20040210/#section-XMLLiteral).
[Canonical XML §2.3](https://www.w3.org/TR/2001/REC-xml-c14n-20010315#ProcessingModel)
requires one U+0020 at this point. Exclusive canonicalisation keeps this
separator rule. The typed string is already the proposed lexical form.
Reserialising it would change the question.

[XmlCanonicalCheck](../formal/lean4/L4Factoidal/OWL/XmlCanonicalCheck.lean)
proves a one-way test for violations at the first start tag. The
[concrete example](../formal/lean4/L4Factoidal/OWL/XmlCanonicalCheckTests.lean)
proves rejection for the decoded spelling. Under `CanonicalStart`,
[JointScopeRefusal](../formal/lean4/L4Factoidal/OWL/JointScopeRefusal.lean)
excludes logical scope for a reading containing such a positive or
negative data property assertion at **any** vocabulary over that map.
This is distinct from proving inconsistency. A missed violation gives
no evidence of canonicality.

The same case's RDF/XML input uses `rdf:datatype` with element
content and fails [before mapping](20261222-owl-input-conditions.md).
It also spells the local names `hexbinary`, `base64binary` and
`xmlliteral` in lower case. The successfully checked binary literals
`C010` and `b3ds` are from the Functional Syntax document, which uses
the standard datatype IRIs.

The three WebOnt XML inputs use `rdf:parseType="Literal"`. Their
[exact output strings](../formal/lean4/L4Factoidal/OWL/JointLiteralScopeTests.lean)
still require the full XML predicates. The 203 and 204 clash proofs use
injectivity for distinct **denoting** strings. Whitespace and embedded
`xml:lang` survive the comparison.

## Reproduction

From `formal/lean4` with the targets of
[the regression script](../tools/check-w3c-semantics.sh) built, run

```sh
report=$(mktemp)
lake env lean Harness/OwlDirectExamples.lean > "$report"
lake env lean Harness/OwlMappingReview.lean >> "$report"
python3 ../../tools/owl-scope-audit.py --log "$report"
python3 ../../tools/owl-scope-audit.py --log "$report" --tsv |
  diff -u ../../docs/test-results/owl-direct-scope.tsv -
python3 ../../tools/owl-scope-audit.py --log "$report" --strict
```

The strict command must still fail on this revision. The ordinary
regression check compares the full table, including the spelling of
the remaining premises. The [audit](../tools/owl-scope-audit.py) first
validates the answer and mapping protocols and the independent side
checks. It then requires exactly one observation per catalogue IRI,
normative form and required role. A shared premise can serve more than
one task. A missing observation is an audit error. A present observation
with a null reading records an unavailable input.

The proof statements are universal conditional results. The report
joins observed client outputs. It does not reconstruct kernel proofs
from log lines. The bytes-to-graph or bytes-to-structure readers, the
choice of mapping, imports environment, complete external standards
and remaining structural DL conditions require separate validation.
The XML exclusion uses the stated necessary law. None of these counts
establishes tool conformance.

The focused build completed 711 jobs. The hygiene audit read 2,388
axiom reports with no new trust exceptions. All 89 OWL protocol tests
and 17 foundation tests passed. The foundation gate counted 231
independent modules and the same 59 allowed exceptions. The separate
reachability gate still flags the same 30 previously unreached modules.
All new modules are reachable. This verification covered the affected
OWL targets and their dependencies.
