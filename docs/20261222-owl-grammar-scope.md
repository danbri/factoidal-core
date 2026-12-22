# OWL 2 DL readings with explicit datatype grammars

**390 of 411 tasks have supporting evidence in every normative
form under the grammar laws.** The earlier
[unrestricted scope audit](20261222-owl-direct-scope.md) remains at
386. Four logical readings gain a proof of their remaining premises.
The [five-row supplement](test-results/owl-direct-grammars.tsv) also preserves
the excluded Functional Syntax reading of `FS2RDF-literals-ar`.

## Interpreting the counts

The [pinned OWL 2 catalogue](../third_party/testing/owl/all.rdf)
contains 411 Direct DL tasks and 488 normative task and syntax pairs.
All columns use the same structural readings, decision procedures
and test labels. The second and third require the label conditions
of [Conformance §3.1.2](20261222-owl-reading-validity.md) and check
logical scope under the stated parameters.

| Selection | Matching answers | All external parameters | With grammar laws |
|---|---:|---:|---:|
| RDF/XML | 364/385 | 361/385 | 364/385 |
| Functional Syntax | 103/103 | 101/103 | 102/103 |
| Individual pairs | 467/488 | 462/488 | 466/488 |
| At least one form per task | 398/411 | 393/411 | 397/411 |
| Every form per task | 390/411 | 386/411 | 390/411 |
| Approved pairs | 395/407 | 392/407 | 395/407 |
| Approved tasks in every form | 338/350 | 335/350 | 338/350 |

Among the 488 pairs, 467 are in logical scope with the grammar laws.
One of those disagrees with the catalogue because
[case 909](20261222-owl-reading-validity.md) has a Direct model.
Twenty pairs lack a structural reading. The remaining pair contains
a noncanonical typed XML string. Its RDF/XML form already failed to
parse, so it loses its only matching form. This explains why the
every-form count agrees with the raw answer count while the any-form
count is one lower.

The [original table](test-results/owl-direct-scope.tsv) is unchanged.
Its `credited` column still means the result holds for arbitrary
external parameters admitted by the map construction. In the new table
`grammarCredited` uses the additional laws below. A missing input,
an excluded reading or disagreement still receives no credit.
To reconstruct the aggregate, start with the original table and
replace credit on the five rows keyed by `id`, `type` and `syntax`
with `grammarCredited`. Group the result by `id` and `type` for tasks.

## Independent specifications

[JointGrammarMap](../formal/lean4/L4Factoidal/OWL/JointGrammarMap.lean)
gives three laws on the external parameters.

1. XML admits every lexical form derived by the content fragment.
2. Its canonical output satisfies the initial start-tag rule.
3. Its pattern language gives every expression derived by the XSD
   grammar the denotation derived for it.

The laws permit larger interpretations. Their application to a full
implementation of the external standards would require separate proofs.
`JointFragments.parameters` constructs a specific witness with all
four parameters instantiated, including a BCP 47 edition and an
RFC 4647 filtering mode. `realised` proves the laws are jointly
satisfiable. The construction is deliberately partial in its XML
and XSD coverage. No parser, catalogue or score is imported by the
[specification entry point](../formal/lean4/L4Factoidal/Spec.lean).

### XML literals

[DirectXmlContent](../formal/lean4/L4Factoidal/OWL/DirectXmlContent.lean)
states separate predicates for the three conditions in
[RDF Concepts 2004 §5.1](https://www.w3.org/TR/2004/REC-rdf-concepts-20040210/#XMLLiteral-lexical-space).
The input is an ordered forest. Its serialization has balanced tags
and distinct attribute names. Exclusive canonicalisation considers
the whole forest with comments and an empty inclusive prefix list.
Canonical bytes are compared as UTF-8.

Each root declares its nonempty default namespace. An element below
it renders just a change of namespace. No declaration passes from
one sibling to another. Unprefixed attributes stay unqualified.
`xml:lang` uses the predefined XML namespace. Attributes are ordered
by namespace URI and then by local name. `any_host` proves that
expansion under **any** ambient default namespace recovers the same
expanded forest. Here an embedding has matched host tags and obeys
the reserved XML bindings. The other ambient prefix bindings are
unobservable in this grammar. The theorem concerns namespace
expansion on these trees. Correct parsing of a host document and
registry validity of a language code are separate questions.

The fragment uses a subset of ASCII names, absolute HTTP(S) namespace
names, directly representable text and attribute characters, and
two-letter values of `xml:lang`. It leaves out other prefixes,
comments, processing instructions and character references. Failure
to recognize a spelling gives no negative semantic conclusion.
The independent [necessary start-tag condition](../formal/lean4/L4Factoidal/OWL/DirectXmlCanonical.lean)
can provide such a conclusion.

[DirectXmlFunctional](../formal/lean4/L4Factoidal/OWL/DirectXmlFunctional.lean)
proves an exact consistency criterion for an individual and a functional
data property with a set of denoting XML fillers. The property must
differ from both `owl:topDataProperty` and `owl:bottomDataProperty`.
The set may be infinite.
Assuming XML value injectivity, the theory has a model exactly when
the set has at most one lexical form. The reverse direction constructs
a model on the domains of any starting interpretation.

### String patterns

[DirectXsdPattern](../formal/lean4/L4Factoidal/OWL/DirectXsdPattern.lean)
defines a relation between expressions and languages of complete
character sequences, following [XSD 1.1 Part 2 Appendix G](https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/#regexs).
The grammar has literals, concatenation, empty branches, alternatives,
nested groups, dot and the single-symbol quantifiers `?`, `*` and `+`.
Escapes, bracketed classes and numeric quantities remain outside it.
Unique denotation is proved from the grammar. The embedding theorem
derives the same language for every legal finite form already used by
the OWL client. The [bridge](../formal/lean4/L4Factoidal/OWL/JointXsdPattern.lean)
then proves that the grammar contract implies the earlier pattern
assumption. [Tests](../formal/lean4/L4Factoidal/OWL/DirectXsdPatternTests.lean)
show the converse can fail.

[DirectPatternClash](../formal/lean4/L4Factoidal/OWL/DirectPatternClash.lean)
proves inconsistency if every possible value of a required facet has
already been asserted at the same individual for a disjoint property.
The assertion and the restriction may use different lexical forms
of a value. No closed-world or unique-name assumption is needed.

### Language tags

[RDF.Bcp47](../formal/lean4/L4Factoidal/RDF/Bcp47.lean) distinguishes the
normal `langtag` production from `Language-Tag`, which can also admit
private-use-only and grandfathered forms. The
[September 2006 RFC](https://www.rfc-editor.org/rfc/rfc4646#section-2.1)
and [2009 revision](https://www.rfc-editor.org/rfc/rfc5646#section-2.1)
place the first extended language subtag differently in the grammar.
Lean proves the same language of normal tags in both.
[DirectLanguageTag](../formal/lean4/L4Factoidal/OWL/DirectLanguageTag.lean)
derives identical `rdf:PlainLiteral` lexical and value pairs for the
production named by OWL 2 §2.3 and rdf:PlainLiteral §2.

The broader processor obligations differ. For example
`en-a-xx-A-zz` repeats an extension identifier. RFC 4646 §2.2.9
requires the well-formedness processor to catch it. RFC 5646 §2.2.9
allows the spelling at the grammar level and requires uniqueness for
validity. The 2006 grandfathered registration set is a parameter.
The 2009 grammar lists 26 grandfathered forms. No registry validity
check is claimed. The [reader proofs](20261222-owl-language-tags.md)
now establish two-way agreement for the RDF 1.1 language-tag
reader and the separate OWL string and tag checks.

## Executable checks and regression evidence

[XmlContentCheck](../formal/lean4/L4Factoidal/OWL/XmlContentCheck.lean)
uses the XML parser to propose an expanded forest. The verified check
requires the grammar predicates and an exact match to the original
string after canonical rendering. A proposal from an incorrect reader
still has to meet both conditions. The [kernel tests](../formal/lean4/L4Factoidal/OWL/XmlContentCheckTests.lean)
also supply the forests directly, independently of the reader.

[JointFragments](../formal/lean4/L4Factoidal/OWL/JointFragments.lean)
proves scope and the map obligations of the reasoning evidence under
the same laws. The general check keeps language tags as independent
requirements. The [fully instantiated example](../formal/lean4/L4Factoidal/OWL/DirectLanguageTagTests.lean)
uses RFC 4646 and the extended filtering rule in the rdf:PlainLiteral
table. It proves acceptance of `en` and `fr`, including the explicit
`rdf:PlainLiteral` in the excluded Functional Syntax reading. The
typed XML string in that document still violates the separator rule.

[Four examples](../formal/lean4/L4Factoidal/OWL/JointFragmentsTests.lean)
have proofs for the complete logical axiom sets on one common map.

| Input | Result | Reason |
|---|---|---|
| WebOnt-miscellaneous-202 | Consistent | The two XML inputs yield the same canonical forest |
| WebOnt-miscellaneous-203 | Inconsistent | Leading and trailing line feeds distinguish the fillers |
| WebOnt-miscellaneous-204 | Inconsistent | The text differs inside the nested element |
| Inconsistent String Pattern with Disjoint Dataproperties | Inconsistent | The only matching strings are `ab` and `ac`, both already used by the other property |

[OwlHeaderReview](../formal/lean4/Harness/OwlHeaderReview.lean)
compares the actual readings to the proved examples, including the
shared anonymous subject. The RDF/XML checks repeat with reversed and
duplicated triples. Fixture identifiers select regression cases only.
The [general scope report](../formal/lean4/Harness/OwlScopeReport.lean)
applies the same check to every required role without access to the
expected result. Neither the log audit nor a proof on an observed
axiom set establishes total correctness of the syntax readers, all
structural DL conditions or completeness of the reasoning algorithms.

## Reproduction and limits

Run the following in `formal/lean4` after building the targets listed
in [the regression script](../tools/check-w3c-semantics.sh).

```sh
set -eo pipefail
report=$(mktemp)
lake env lean Harness/OwlHeaderReview.lean
lake env lean Harness/OwlDirectExamples.lean > "$report"
lake env lean Harness/OwlMappingReview.lean >> "$report"
python3 -I ../../tools/owl-scope-audit.py --log "$report"
python3 -I ../../tools/owl-scope-audit.py --log "$report" --tsv |
  diff -u ../../docs/test-results/owl-direct-scope.tsv -
python3 -I ../../tools/owl-scope-audit.py --log "$report" --grammar-tsv |
  diff -u ../../docs/test-results/owl-direct-grammars.tsv -
lake env lean --run Harness/OwlProbe.lean profile-RL.rdf
```

Both table comparisons passed. The scope audit with either `--strict`
or `--strict-grammars` still exits with status 1. The 126 RL answers
all matched, including 102 Approved. Of those Approved matches, 60
were consistency or negative results for which the closure harness
did not require a model. See the [compatibility review](20261222-owl-compatibility.md)
for the separate RDF-Based results.

The focused build completed 725 jobs. The hygiene audit checked
2,473 proof reports. The five OWL audit suites passed 93 controls.
The foundation gate passed with its existing 59 exceptions and all
17 controls. The separate repository-wide module reachability check
still lists the same 30 older files. All new modules are reachable.
The full repository build and full W3C regression script were not run.
