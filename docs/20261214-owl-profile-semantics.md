# OWL 2 profiles and document conformance, 14 December 2026

**The mathematical definition of profile membership can now be reviewed
without a reader, executable checker, test catalogue or ontology editor.**
The finite checkers have equivalence proofs for their structural inputs.
The catalogue probe still relies on partial readers and a separate DL
filter. Full OWL conformance remains open.

This work targets [OWL 2 Profiles, second edition][profiles] and
[OWL 2 Conformance, second edition][conformance]. The pinned export is
from 2009. The OWL edition selected in the probe is 2012. The language
inventory includes the 2004 and 2009 Recommendations. Neither earlier
edition is selectable as an implemented checker.

## Where each claim lives

Import [L4Factoidal.OWL.Spec][spec] for the definitions. The table uses
names relative to `L4Factoidal.OWL`.

| Question | Definition or theorem | Requirements |
| --- | --- | --- |
| Which axiom forms are allowed? | `Profiles.EL.AxiomOk`, `QL.AxiomOk`, `RL.AxiomOk` | Written syntax, with the grammar's operand multiplicities |
| What does a property chain require? | `Profiles.EL.RangeRestriction` | All ranges imposed on the target must be imposed on the final property of the ordered chain |
| What about annotations? | `Profile.annotations` | Check each source, including ontology annotations, annotation assertions and nested axiom annotations |
| Is a root in the profile? | [`Profile.Conditions`][conditions] | DL conditions, profile grammar over the axiom closure, source annotations and any additional global restriction |
| Are all imported roots independently in the profile? | `Profile.everySource_iff` | For EL the range condition at each imported root needs separate evidence |
| Is a test label accurate? | [`Identification.Accurate`][identification] | At least one normative input, exactly one polarity and a matching assertion about all required documents |

`Struct.DL.Family` supplies import resolution and separation of anonymous
individuals. An axiom closure is a set given by a membership predicate.
List order and repetition do not determine membership. Property chains
retain order. In EL, the path to an imposed range consists of zero or
more simple subproperty edges. The class expression at the end of that
path is compared by structural identity. Two spellings of an unordered
intersection can therefore meet the same requirement.

An example in [ProfileELRangeTests][range-tests] exhibits the scope
problem. A chain and a range on its target each pass alone. Their union
fails when the last property lacks that range. A third ontology can
supply it. Imports can contribute axioms this way. The conclusion in a
test cannot contribute axioms to its premise. A second example in
[ProfileConditionsTests][conditions-tests] shows how merging just the
axioms can lose a disallowed annotation on an imported ontology.

[ProfileVocabulary][vocabulary] relates the profile lists to the 34
predefined datatype names, including the top datatype `rdfs:Literal`.
EL and QL admit 19 names, RL admits 32. The top datatype has no lexical
mapping. A language-tagged literal represents an OWL 2
`rdf:PlainLiteral`. A bare `rdf:langString` datatype or an RDF 1.2 base
direction cannot be introduced by that abbreviation.

Two readings of the 2012 text merit review. The QL axiom grammar in
§§3.2.5 and 6.2 omits irreflexivity despite its appearance in §3.1.
The definition follows the grammar. The EL and QL grammars also omit
the production for anonymous individuals, including in annotation
positions. [ProfileAnnotations][annotations] gives the rationale.

## Document obligations and finite checks

[ProfileIdentification][identification] separates three syntaxes.
RDF/XML requires a valid RDF/XML document and reverse mapping. OWL/XML
requires schema validity. Functional Syntax requires a valid declaration
block and the remaining grammar. In every case canonical parsing to the
designated root is an explicit premise. Theorems about an already parsed
ontology supply none of those facts about bytes. The relation
`Test.inProfile_iff` separates readability of every normative input from
membership at every required root. Multiple normative documents for
the same root each have their own readability obligation.

[PrefixSpec][prefix] states [Structural Specification §3.7][structural].
The four standard prefixes are implicit. Even an identical redeclaration
breaks that rule. The absolute IRI predicate is a parameter.
`PrefixRefinement` provides a strict diagnostic and a separate tolerant
mode accepting coherent repeats. The existing reader can accept more
than either diagnostic. Its IRI test does not implement all of RFC 3987.
A successful header check says nothing about the rest of the body.

The following clients are outside the specification import graph.

* [StructuralComparison][comparison] decides equality of class and
  data-range identities by recursive comparison. For set associations
  it checks coverage in both directions. This replaces an EL string key.
* [ProfileRefinement][refinement] proves `check_union_iff` for an exact
  finite presentation of the sources reachable from a root. The theorem
  `check_iff_conditions` additionally requires DL evidence.
* [ProfileAssessment][assessment] combines per-document evidence.
  Unknown alone cannot establish either polarity. A proved exclusion
  of one required document refutes the joint claim even if another is
  unreadable. `Assessment.accurate` requires sound evidence and exact
  input coverage. It cannot be applied to the probe merely because its
  predictions match labels.
* [StructureFromRdf][reader] checks domain and range roles against
  declarations and built-ins, following [Mapping Tables 9 and 16][mapping].
  A positive conflict differs from an unsupported pattern or absent
  declaration. The partial reader still omits annotations, bounds
  expression traversal and does not check every mapping prerequisite.

## Measurements

The [case review][review] records the 31 disagreements at `9d571916ae`.
The same 31 remain with the catalogue's convention for typing conclusions.
The probe now checks premise and conclusion profile restrictions on
separate axiom closures in both runs. The independent column additionally
removes the premise context from the conclusion's DL and mapping checks.

| Profile | Explicit labels | Independent inputs | Catalogue context | Independent, Approved |
| --- | ---: | ---: | ---: | ---: |
| EL | 418 | 401 | 403 | 343/355 |
| QL | 418 | 408 | 408 | 350/355 |
| RL | 417 | 409 | 411 | 349/355 |
| Total | 1,253 | 1,218 | 1,222 | 1,042/1,065 |

`RoleChainViolationLumen` has no RL label. It contributes no RL score.
In `New-Feature-ObjectPropertyChain-001` and
`New-Feature-ObjectPropertyChain-BJP-003`, conclusion predicates depend
on premise declarations. The separate DL filter rejects both conclusions,
changing EL and RL. `WebOnt-TransitiveProperty-002` also changes the
reason for rejection, with no change to its profile answers.

The [probe][probe] writes one `PROFILE-UNIT` per IRI. The
[catalogue audit][audit] independently reconciles labels, identities,
source selection, context changes, prefix blocks and scores.

| How a case was judged | Independent inputs | Catalogue context |
| --- | ---: | ---: |
| RDF reverse mapping | 287 | 290 |
| Functional Syntax only | 23 | 23 |
| Functional Syntax after an RDF failure | 3 | 3 |
| Conflicting declarations at a domain or range | 2 | 2 |
| Rejected by the DL filter | 103 | 100 |

Of 60 cases supplying both normative syntaxes, 55 yielded two readings
for the catalogue comparison. All 55 agreed on their three profile
answers. This measures only those three decisions. Comparing entire
translated graphs still gives 55/60 agreements for premises and 15/17
for conclusions. The five omitted profile comparisons remain visible.

* `FS2RDF-literals-ar` failed RDF/XML parsing.
* `New-Feature-Rational-002` and `-003` failed reverse mapping of a list.
* `FS2RDF-domain-range-simple-ar` and `-expression-ar` contain explicit
  class expressions where data-property ranges require data ranges.

The 83 cases with normative Functional Syntax contain 103 input strings.
Of these, 51 pass the strict prefix diagnostic, 51 more pass only the
tolerant diagnostic and one fails both. The latter is
`FS2RDF-no-builtin-prefixes-ar`. Raw profile scores retain the reader's
behaviour across all cases. These scores do not certify strict document
validity or conformance of every normative form.

## Reproduction and remaining work

Run from `formal/lean4` with the pinned toolchain.

```sh
lake build L4Factoidal.SemanticsImports l4owl-probe
bash ../../tools/check-w3c-semantics.sh
python3 ../../tools/test-owl-catalogue-audit.py -v
python3 ../../tools/check-owl-compatibility.py --output-dir /tmp/owlaudit --jobs 3
```

The last command is strict and returns 1. Adding `--regression` applies
the reviewed floors. See `profiles.json` for both contexts, `profiles.log`
for the inputs and `summary.json` for the remaining coverage gaps.

The next document-level obligations are to reconstruct complete annotated
structures from RDF, establish import coverage per root, and prove the
DL checks against `DL.Family.Conditions`. Mapping failures without evidence
of invalidity must remain unknown in a checked API. The [Direct Semantics
results][direct] concern a different question. The checked RDF/XML API
still answers 45/411 Direct DL reasoning tasks, with 366 unknown. The
structural clients match 103/103 selected Functional Syntax reasoning
tasks under their stated assumptions. These 103 tasks and the 103 FS
input strings above are different populations.

The experimental runner matches 410 of 411 Direct labels. See the
[one-object model for case 909](20261214-owl-direct-909.md) for a
kernel-checked challenge to the remaining inconsistency expectation.
The discrepancy stays in the original counts.

[profiles]: https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/
[conformance]: https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/
[structural]: https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/
[mapping]: https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/
[spec]: ../formal/lean4/L4Factoidal/OWL/Spec.lean
[conditions]: ../formal/lean4/L4Factoidal/OWL/ProfileConditions.lean
[identification]: ../formal/lean4/L4Factoidal/OWL/ProfileIdentification.lean
[annotations]: ../formal/lean4/L4Factoidal/OWL/ProfileAnnotations.lean
[vocabulary]: ../formal/lean4/L4Factoidal/OWL/ProfileVocabulary.lean
[prefix]: ../formal/lean4/L4Factoidal/OWL/PrefixSpec.lean
[refinement]: ../formal/lean4/L4Factoidal/OWL/ProfileRefinement.lean
[assessment]: ../formal/lean4/L4Factoidal/OWL/ProfileAssessment.lean
[comparison]: ../formal/lean4/L4Factoidal/OWL/StructuralComparison.lean
[range-tests]: ../formal/lean4/L4Factoidal/OWL/ProfileELRangeTests.lean
[conditions-tests]: ../formal/lean4/L4Factoidal/OWL/ProfileConditionsTests.lean
[reader]: ../formal/lean4/L4Factoidal/OWL/StructureFromRdf.lean
[probe]: ../formal/lean4/Harness/OwlProbe.lean
[audit]: ../tools/owl-catalogue-audit.py
[review]: 20261214-owl-profile-discrepancies.md
[direct]: 20261214-owl-structural-results.md
