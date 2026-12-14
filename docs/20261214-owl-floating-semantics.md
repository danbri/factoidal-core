# OWL 2 float and double, 14 December 2026

The [time extension](20261214-owl-time-semantics.md) adds two more
datatypes and proves both outstanding approved structural examples.

**The checked RDF/XML path resolves 45 of 411 Direct DL tasks.** A separate
client using normative Functional-Style Syntax now matches **99 of 103**
labels. Of these, 72 hold for arbitrary datatype maps and 27 require
specified datatype laws. Four tasks remain unknown. Neither path returned
a wrong definite answer. The strict compatibility check fails.

## Review the specification

Read [OWL 2 Structural Specification §4.2](https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Floating-Point_Numbers),
[Direct Semantics §§2.1–2.3](https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/)
and [XSD 1.1 Part 2 §§3.3.4–5 and Appendix E](https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/).
The following statements can be inspected with just the OWL specification
import. Save them in a Lean file and run `lake env lean` on it from
`formal/lean4`. The files are in [OWL](../formal/lean4/L4Factoidal/OWL/).

```lean
import L4Factoidal.OWL.Spec
open L4Factoidal.OWL.DS
open Floating

#check float_exponents
#check double_exponents
#check Form.functional
#check nearest_selection
#check nextTick_interval
#check round_fixed
#check Rule.image
#check Permitted
#check same_spaces
#check lexical_zero
#check Agrees.signed_zero_functional
#check Agrees.same_bound
#check Agrees.nan_identity
#check Agrees.nan_excludes_all
#check Agrees.outside_real
#check primitive_agreement
#check agrees
```

* **Value spaces.** `FloatingValues` represents finite magnitudes in
  integer multiples of the least positive subnormal. A representability
  predicate enforces precision at every magnitude. The finite values
  coincide with the bounded significand and exponent description in XSD,
  with exponents −149 through 104 for float and −1074 through 971 for
  double. The two formats occupy disjoint spaces, also disjoint from
  `owl:real`. `FloatingGrid` proves an interval test for representable
  magnitudes. For example, the open interval (16777216, 16777218)
  contains no float. The double 16777217 lies inside it.
* **Identity and comparisons.** Positive and negative zero are distinct
  OWL values. They compare equal for facets. NaN is one value within
  each format and fails all four bounds, even against itself. Both
  infinities are included. `FloatingLaws` gives consequences for arbitrary
  Direct interpretations satisfying the stated map agreements.
* **Lexical mapping.** `DS.Floating.Form` relates a spelling to an
  exact rational with a sign or to a special value. Its functionality
  determines the partial mapping. In the dated XSD
  [scientificMap](https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/#f-sciVal)
  formula, the call to `unsignedDecimalPtMap` on the exponent conflicts
  with the argument description. We follow productions [52]–[53] and
  the regular expressions, using a signed integer exponent. Thus
  `1e-2` denotes 1/100 before rounding.
* **Options.** `BinaryScale`, `FloatingScale` and `FloatingRounding`
  give the reference rule using exact arithmetic and ties to even.
  `DS.Floating.Rule` records closure,
  signed zero and preservation of representable values. Every such rule
  has the entire value space as its lexical image. Alternative rules
  require a separate IEEE 754-2008 judgement in `Permitted`. That
  judgement is a parameter. The shared laws alone do not establish IEEE
  conformance. Changing the rule preserves the lexical and value spaces
  and the facet tests. The three new catalogue answers use the reference
  rule.
* **Joint witness.** `DatatypeSum` proves both embeddings into a
  disjoint sum. `FloatingMap` uses these to extend the
  [earlier map](20261214-owl-datatype-semantics.md) to 21 of the 33
  OWL 2 names. The tag grammar remains a parameter. The text component
  still lacks facets. `DatatypeCheck.Evidence.joint` witnesses that the
  conditions reported by the client can hold together.

## Review the implementation separately

`FloatingReader` distinguishes invalid syntax from an exceeded exponent
budget. The default limit of 4096 on the absolute explicit exponent is
a resource choice for the client. The grammar has no such limit.
`DS.Floating.readCodeWith_unlimited` proves
agreement for every typed input in unlimited mode. Use that mode only
when the cost of large exact powers is acceptable. The bounded reader
has a soundness proof for every success and an equivalence proof within
budget.

`FloatingClashes` and `FloatingFacetCheck` prove sufficient conditions
for inconsistency. For example, an empty interval in a universal
restriction need not be a contradiction. The property must also be
required to have a filler. The checks take structural axioms as input.
The scorer separately joins the returned evidence to the catalogue by
case IRI and task. Its `reference-floating` label identifies the new
map assumption.

| Newly resolved example | Reason |
| --- | --- |
| Datatype-Float-Discrete-001 | A required filler lies strictly between zero and the smallest positive float. |
| Minus Infinity is not in owl:real | The floating alternative lies outside the reals and a negative assertion rules out the integer alternative. |
| Plus and Minus Zero are Distinct | Both zeros must fill one functional property. |

`FloatingScopeTests` also proves vocabulary scope and inconsistency for
the logical axioms of these examples, using local names and omitting
declarations. Document parsing, correspondence with the source,
imports and the other DL conditions remain separate obligations.

| Structural task | Arbitrary map | Additional conditional | Unknown |
| --- | ---: | ---: | ---: |
| Consistency | 44 | 10 | 2 |
| Inconsistency | 11 | 14 | 2 |
| Positive entailment | 15 | 3 | 0 |
| Negative entailment | 2 | 0 | 0 |

The 27 conditional answers comprise 17 real-family, 2 Boolean, 2
string/plain, 3 disjoint-family and 3 reference-floating results.
Of 78 approved tasks, 76 match. Twelve matches also have a checked
RDF/XML answer. The other 87 remain unknown through that API.
The four remaining structural tasks are `Consistent-dateTime`,
`Contradicting-dateTime-restrictions`, `Inconsistent String Pattern with Disjoint Dataproperties`
and `FS2RDF-literals-ar`.

## Reproduction

Run from `formal/lean4` using the pinned data.

```sh
bash ../../tools/check-w3c-semantics.sh
lake env lean Harness/OwlDirectExamples.lean > /tmp/owl-structural.log
python3 ../../tools/owl-catalogue-audit.py --structural-log /tmp/owl-structural.log --json
lake build l4owl-probe
python3 ../../tools/test-owl-catalogue-audit.py -v
python3 ../../tools/check-owl-compatibility.py --output-dir /tmp/owl-float
```

The regression floors pass with `--regression`. The strict evaluation
returns 1. The checked path resolves 36 of 350 approved tasks. The
experimental path matches 410 of 411 labels, including 350 of 350
approved, but lacks required model evidence in 178 approved matches. See the
[compatibility audit](20261213-owl-compatibility.md) for the distinction.

The regression build completed 1,214 jobs. All 996 pinned RDF, SPARQL,
OWL RL and SHACL checks passed, counting the repeated 353 queries once.
The separate OWL-related build completed 419 jobs. Nine catalogue
controls passed. The import guard rejected 40 deliberate violations.
Lean hygiene passed. The standalone reachability audit still reports
the same 30 legacy modules outside the build roots.
