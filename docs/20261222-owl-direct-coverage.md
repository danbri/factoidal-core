# OWL 2 Direct DL coverage and XML literal semantics

**The strict OWL checks still fail.** The [pinned OWL 2 catalogue](../third_party/testing/owl/all.rdf)
has 711 reasoning tasks. The 411 Direct DL tasks now have 398 matches
using at least one normative form. Twelve lack a usable input and one
has a proved answer opposite to its label. Requiring every normative
form gives 390 matches. The criteria below measure different things.

| Selection | Matches | Unknown | Disagreements | Approved matches |
|---|---:|---:|---:|---:|
| RDF/XML client across all Direct DL tasks | 364/411 | 46 | 1 | 317/350 |
| RDF/XML where normative | 364/385 | 20 | 1 | 317/329 |
| RDF/XML with a mapped premise and any required conclusion | 364/365 | 0 | 1 | 317/317 |
| Functional-Style Syntax where normative | 103/103 | 0 | 0 | 78/78 |
| At least one normative form per task | 398/411 | 12 | 1 | 341/350 |
| Every normative form per task | 390/411 | 20 | 1 | 338/350 |
| Individual normative task and syntax pairs | 467/488 | 20 | 1 | 395/407 |

The [logical scope report](20261222-owl-direct-scope.md) checks the
additional conditions for interpreting these answers on one joint
datatype map. Of 467 matching pairs, 462 also pass that check. Four
need external premises and one violates a necessary XML condition.
The [grammar audit](20261222-owl-grammar-scope.md) proves the four
premises under explicit XML and pattern laws, giving 466/488 pairs.

The [RDF/XML review table](test-results/owl-direct-witness-baseline.tsv)
changes exactly 42 rows from unknown to correct since the
[previous review](20261222-owl-object-models.md). The new matches cover
36 inconsistencies, five consistency results and one entailment. The
[document comparisons](test-results/owl-direct-alignment.tsv) are
unchanged. Of the 364 matches, 342 hold for arbitrary datatype maps
given the stated scope. The remaining 22 record further datatype laws.
The harness checks the consequences of the supplied structural readings.
The [§3.1.2 review](20261222-owl-reading-validity.md) separately
checks support for both consistency conditions in entailment tests.
Full validation of the inputs and a verified implementation of the byte
parser remain separate work.

## What remains open

The [input review](20261222-owl-input-conditions.md) accounts for all
20 unavailable normative RDF/XML tasks. They include seven affected
by headers or imports, twelve by the remaining graph after mapping
steps and one by a syntax error. Eight have answers in a second
normative form. The 26 tasks with only Functional-Style Syntax are
also retained in the full RDF/XML denominator.

[WebOnt-description-logic-909](20261214-owl-direct-909.md) remains an
Extracredit disagreement. On the 38 mapped axioms, the class whose
cardinality figures in the intended contradiction can be empty. Lean
proves a singleton model, and proves that each successful consistency
certificate for that axiom set must report one object. The independent
proof rules out a contradictory result from the new checkers.
The label and the strict audit retain the disagreement.

The review is a partial client for OWL 2 (2012) Direct Semantics.
The public checked API, native probes, RDF-Based Semantics and
conformance of a profile recogniser have separate obligations.
On RDF/XML the overlapping catalogue labels give 103/114 for EL,
76/81 for QL and 106/120 for RL. Those counts do not test whether a
document belongs to the labelled language. The
[compatibility review](20261222-owl-compatibility.md) distinguishes the
other routes, versions, language selections and support claims.

## Where the semantics lives

The [OWL specification imports](../formal/lean4/L4Factoidal/OWL/Spec.lean)
include the mathematical results. Interpretations range over arbitrary
object and data domains. The [implementation](../formal/lean4/L4Factoidal/OWL/FiniteVerification.lean)
selects and verifies certificates on finite presentations of the axioms.
Neither the catalogue identifier nor the expected polarity is an argument.
The [review harness](../formal/lean4/Harness/OwlMappingReview.lean)
records the chosen evidence and limits. Exhausting a search proves nothing.

* [Inverse properties](../formal/lean4/L4Factoidal/OWL/DirectInverseTransfer.lean)
  and [shared witnesses](../formal/lean4/L4Factoidal/OWL/DirectWitnessTransfer.lean)
  let consequences travel in either direction along an edge. The
  requirements at one successor form a set. Two existential constraints
  can have different witnesses. A functional common superproperty forces
  the two targets to coincide. A universal restriction on the inverse
  edge can then constrain the original individual.
* [Cardinality duals](../formal/lean4/L4Factoidal/OWL/DirectImplications.lean)
  preserve the qualifier. [Complement coverage](../formal/lean4/L4Factoidal/OWL/DirectComplementCover.lean)
  handles intersections whose alternatives are empty.
  [Disjoint fillers](../formal/lean4/L4Factoidal/OWL/DirectDisjointFillers.lean)
  require distinct successors, even when there are no individual names.
  [Domain bounds](../formal/lean4/L4Factoidal/OWL/DirectDomainBound.lean)
  follow when every object reaches the same nominal and its inverse
  successors have a finite upper bound.
* [Finite inclusion](../formal/lean4/L4Factoidal/OWL/DirectFiniteInclusion.lean)
  proves a finite subset equals a containing class when all lower
  cardinality bounds transfer back. A disjoint part of that class must
  be empty. In `Consistent-but-all-unsat` this establishes the conclusion.
  In `one=two` a required instance makes the premise inconsistent.
  No unique-name assumption enters either proof.
* [Products](../formal/lean4/L4Factoidal/OWL/DirectProductCardinality.lean)
  count disjoint fibres over a finite extension.
  [An explicit family of interpretations](../formal/lean4/L4Factoidal/OWL/DirectProductModel.lean)
  realises compatible products. This proves consistency for 905–907.
  Incompatible products refute 910. These results require no enumeration
  of all the objects. The separate [finite proposal](../formal/lean4/L4Factoidal/OWL/FiniteFillerProposal.lean)
  for 020 and 021 uses five and six objects. Every one of its proposals
  is checked against the entire original axiom set.

## XML literals and editions

[OWL 2 Structural Specification §4.8](https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#XML_Literals)
cites [RDF Concepts 2004 §5.1](https://www.w3.org/TR/2004/REC-rdf-concepts-20040210/#section-XMLLiteral).
The lexical space requires well-balanced self-contained content,
exclusive canonical XML with comments and an empty inclusive prefix
list, and namespace conformance under embedding. The lexical map is a
bijection onto a separate value space. [DirectXmlLiteral](../formal/lean4/L4Factoidal/OWL/DirectXmlLiteral.lean)
states those conditions relative to the XML syntax predicates and
constructs a map fragment satisfying them. Equality of denoted XML
values is equivalent to equality of the in-scope lexical forms.

[XmlLiteralCheck](../formal/lean4/L4Factoidal/OWL/XmlLiteralCheck.lean)
needs only injectivity and scope. A raw difference between two arbitrary
XML source strings would be insufficient. The
[verified response](../formal/lean4/L4Factoidal/OWL/VerifiedDirect.lean)
requires that map law when the XML certificate is selected. The audit
labels the two affected answers `rdf-2004-xml-injective`. A rejected
literal cannot supply the scope proof.

[OwlCatalogue](../formal/lean4/Harness/OwlCatalogue.lean) selects the
[2004 RDF/XML literal production](https://www.w3.org/TR/2004/REC-rdf-syntax-grammar-20040210/#parseTypeLiteralPropertyElt)
explicitly. The [2014 text](https://www.w3.org/TR/2014/REC-rdf-syntax-grammar-20140225/#parseTypeLiteralPropertyElt)
uses XPath serialization. The other parser entry points retain their
legacy default. Selecting a literal rule alone establishes no general
claim of RDF/XML edition conformance.

The [2004 renderer](../formal/lean4/L4Factoidal/XML/Exclusive.lean)
works on the parsed tree. It renders visibly used namespace declarations
before attributes, sorts attributes by namespace URI and local name, and
retains comments and significant whitespace. The parser's tree and
streaming walks provably agree for both modes. The XML parser and
conformance of its renderer to external canonicalisation requirements
remain trusted. The [mapping tests](../formal/lean4/L4Factoidal/OWL/XmlLiteralMappingTests.lean)
prove invariance under equivalent triple enumerations. The checked
reader uses a finite graph set. Two equivalent spellings yield one
assertion in the example, while an extra space or comment yields two.

In WebOnt-miscellaneous-202 the two XML bodies canonicalise identically.
In 203 leading and trailing whitespace differ. In 204 the text differs.
For 203 and 204 all four forms produced by the Lean parser agreed with
libxml2 exclusive canonicalisation with comments in a separate comparison.
Both parser modes accepted 132 positive RDF/XML files, rejected 41
negative files and matched all 132 reference graphs in the RDF 1.1 probe.
The graph probe uses the repository's isomorphism client. The new guards
also compare the lexical forms directly.

## Reproducing this review

Run from `formal/lean4` with the repository toolchain. The mapping and
Functional-Style harnesses read the pinned files on disk.

```sh
lake build L4Factoidal.SemanticsImports L4Factoidal.OWL.VerifiedDirectTests \
  L4Factoidal.OWL.VerifiedNominalTests L4Factoidal.OWL.XmlLiteralMappingTests \
  L4Factoidal.Syntax.RdfXmlTests Harness.OwlCatalogue Harness.OwlScopedReview \
  L4Factoidal.OWL.DirectTestInputs L4Factoidal.OWL.MappingHeaderFailureCheck \
  L4Factoidal.OWL.MappingAssignmentFailureCheck L4Factoidal.OWL.MappingSimpleBodyCheck \
  L4Factoidal.OWL.MappingListFailureCheck L4Factoidal.OWL.MappingListTypeFailureCheck \
  L4Factoidal.OWL.MappingDocument L4Factoidal.OWL.StructureFromRdf \
  L4Factoidal.OWL.ProfileRefinement L4Factoidal.OWL.ReadingComparison \
  L4Factoidal.OWL.FunctionalSyntax L4Factoidal.JSON.Serialize Harness.RdfXmlProbe
lake env lean --run Harness/RdfXmlProbe.lean
lake env lean --run Harness/RdfXmlProbe.lean --rdf2004-literals
lake env lean Harness/OwlHeaderReview.lean > /tmp/owl-inputs.log
lake env lean Harness/OwlDirectExamples.lean > /tmp/owl-fs.log
lake env lean Harness/OwlMappingReview.lean > /tmp/owl-mapping.log
python3 -I ../../tools/owl-witness-audit.py --log /tmp/owl-mapping.log \
  --input-log /tmp/owl-inputs.log \
  --preserve ../../docs/test-results/owl-direct-witness-baseline.tsv
cat /tmp/owl-fs.log /tmp/owl-mapping.log | python3 -I ../../tools/owl-syntax-audit.py --log -
```

Both audits also accept `--strict`. The regression checks and the
strict requirements are independent. The latter require agreement
on all tasks and all required forms respectively.
