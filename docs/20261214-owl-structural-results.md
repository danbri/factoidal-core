# OWL 2 structural results and pattern semantics, 14 December 2026

**The 103 Direct DL tasks with normative Functional-Style Syntax in
the pinned OWL catalogue now have matching structural answers.**
The checked RDF/XML API resolves 45 of the full 411 Direct DL tasks.
Full OWL compatibility is still open. The strict compatibility check
returns 1. The branch has separate checks for these two input paths.

## What passed

The catalogue is [all.rdf](../third_party/testing/owl/all.rdf). The
selection requires DL species, Direct Semantics and normative
Functional-Style Syntax. Count each case IRI and reasoning task once.
The catalogue audit checks missing, duplicated and malformed records,
the type and polarity of each evidence constructor and every label.
All 78 approved, 5 proposed and 20 other selected tasks match.

| Task | No specific map laws | Additional answers using map laws | Total |
| --- | ---: | ---: | ---: |
| Consistency | 45 | 11 | 56/56 |
| Inconsistency | 11 | 16 | 27/27 |
| Positive entailment | 15 | 3 | 18/18 |
| Negative entailment | 2 | 0 | 2/2 |
| Total | 73 | 30 | 103/103 |

The 73 use the general soundness results for an arbitrary supplied
datatype map, subject to their hypotheses. The other 30 have explicit
requirements. The `correctByRequiredMap` field in the JSON report groups
them as follows.

| Map requirement | Tasks | Definition |
| --- | ---: | --- |
| `real-family` | 17 | [Real numbers, decimals, rationals and integers](20261214-owl-datatype-semantics.md) |
| `boolean` | 2 | Two Boolean values and their spellings |
| `string-plain` | 2 | Strings and plain literals with a supplied language-tag grammar |
| `disjoint-families` | 3 | Real, Boolean and text spaces with the required disjointness |
| `reference-floating` | 3 | [Float and double with reference rounding](20261214-owl-floating-semantics.md) |
| `time-instants` | 2 | [Time value identity and comparisons](20261214-owl-time-semantics.md) |
| `finite-pattern` | 1 | The finite XSD pattern fragment below |

Theorem `DatatypeCheck.Evidence.joint` shows these requirements can
hold simultaneously. The project witness currently includes 23 of the
33 OWL 2 datatype names. It does not supply all facets for them.
All structural results concern axiom sets presented by the parsed
documents. A W3C reading still requires correct parsing, scope,
datatype validity, imports and [DL eligibility](20261214-owl-dl-conditions.md).
The clients decline nonlocal documents. Observed matches are test
results. The Lean soundness theorems are conditional mathematical claims.

## Review the definitions without the implementation

See [OWL 2 Structural Specification §4.3](https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Strings),
[Direct Semantics Tables 3, 4 and 7](https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/),
and [XSD 1.1 Part 2 §4.3.4 and Appendix G](https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/#regexs).
Run `lake env lean` on a file containing the following from `formal/lean4`.

```lean
import L4Factoidal.OWL.Spec
open L4Factoidal.OWL.DS

#check Pattern.Language
#check Pattern.repetitions_iff
#check Pattern.star_eq
#check Pattern.bounded_succ
#check Pattern.Form.injective
#check Pattern.Form.group_iff
#check Pattern.Laws.allowed
#check Pattern.Laws.extension
#check Pattern.Laws.lift
#check Time.combined_pattern_laws
```

In [OWL](../formal/lean4/L4Factoidal/OWL/), `PatternLanguage` defines
a language as a set of full character sequences. It gives meanings
for composition, alternatives, empty words, wildcard, character classes
supplied as predicates and the XSD quantifiers. `PatternForm` defines
a limited surface grammar with normal XML characters, alternatives
and a single optional group between a literal prefix and suffix.
Empty alternatives are allowed. `PatternSemantics` gives the
`xsd:string` facet extension on these forms. `PatternMap` proves
preservation through the combined datatype map.

The separate `PatternReader` and `PatternCheck` clients enumerate this
finite language and bound the number of distinct fillers after known
exclusions. Duplicate alternatives add no values. A universal restriction
alone does not require any filler. Patterns with quantifiers, nested
groups, escapes or character classes give no bound through this reader.
Full surface syntax and Unicode character tables remain open.

## The last two structural tasks

* In `Inconsistent String Pattern with Disjoint Dataproperties`,
  `a(b|c)` denotes exactly the strings `ab` and `ac`. Both already
  occur on the first property. Disjointness excludes both on the
  second property, where a filler is required. `PatternScopeTests`
  proves scope and inconsistency for the nine structural axioms
  including declarations. `PatternReaderTests` checks the exact language.
* In `FS2RDF-literals-ar` all 34 positive data assertions use the
  same ordinary property. `SingletonWitness.all_data` relates every
  object to every data value for that property. This removes the old
  string-only restriction. The proof is independent of how any two of
  these literals compare. It does **not** establish that every literal
  belongs to the vocabulary. In particular the XML literal is well-formed
  according to the project check and changes under the project's
  canonicalisation. [OWL §4.8](https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#XML_Literals)
  cites [RDF Concepts 2004 §5.1](https://www.w3.org/TR/2004/REC-rdf-concepts-20040210/#section-XMLLiteral).
  That edition requires canonical XML. This case needs a separate
  lexical-validity judgement before being used as evidence of document
  conformance.

## Coverage outside this selection

Twelve of the 103 tasks also have checked RDF/XML answers. The other
91 are unknown through that API. Its overall score is 45 matches and
366 unknowns, including 36 matches among 350 approved. The experimental
path matches 410 of 411, but 178 approved matches lack required model
evidence. The RL closure suite passes 126 of 126. Profile classification
still has gaps at EL 403/418, QL 408/418 and RL 411/417. See the
[compatibility audit](20261213-owl-compatibility.md) for the separate
test regimes. No combined pass rate is inferred.

## Reproduction

Run from `formal/lean4` with the pinned data.

```sh
bash ../../tools/check-w3c-semantics.sh
lake env lean Harness/OwlDirectExamples.lean > /tmp/owl-structural.log
python3 ../../tools/owl-catalogue-audit.py --structural-log /tmp/owl-structural.log --json
lake build l4owl-probe
python3 ../../tools/test-owl-catalogue-audit.py -v
python3 ../../tools/check-owl-compatibility.py --output-dir /tmp/owl-coverage
```

The last command is the strict check. Adding `--regression` tests
the existing floors. The structural regression now requires all 103
results, with independent floors for the general client. Eleven
catalogue controls passed. The 1,249-job regression build passed 996
pinned RDF, SPARQL, OWL RL and SHACL checks, counting the second run
of 353 queries once. The wider module build passed 454 jobs. Lean
hygiene passed. The import guard rejected 55 deliberate violations.
The standalone reachability audit still lists the same 30 pre-existing
modules outside the build roots.
