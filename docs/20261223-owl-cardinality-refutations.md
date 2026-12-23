# OWL 2 cardinalities and XML literal equality, 23 December 2026

[Next checkpoint](20261223-owl-exact-cardinality.md) ·
[Previous checkpoint](20261223-owl-property-chains.md#results) ·
[Compatibility review](20261222-owl-compatibility.md) ·
[Independent imports](20261222-specification-imports.md)

The RDF-Based replay resolves 50 more inconsistency tasks. All 50
require an input graph containing literals. A refutation has to work
for every RDF 2004 graph represented by the parsed projection. The
catalogue contained one parsed inconsistency task without an
answer at this checkpoint. [The later model](20261223-owl-rational-lists.md)
settles `New-Feature-Rational-002` as a disagreement.

## What follows from the specifications

**Data values.** Under the [2009](https://www.w3.org/TR/2009/REC-owl2-direct-semantics-20091027/)
and [2012](https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/)
Direct Semantics, an exact or minimum count requires distinct values
in the intersection of the qualifier and all applicable property
ranges. [DirectRangeBounds](../formal/lean4/L4Factoidal/OWL/DirectRangeBounds.lean)
proves the following sharp criteria assuming the numeric datatype
agreement laws. Consider one individual with an unqualified exact
count on an ordinary data property and just the specified ranges.

| Range assertions | Values available | Satisfiable exactly when |
|---|---|---|
| `xsd:byte` | −128 through 127 | 0 ≤ n ≤ 256 |
| `xsd:byte` and `xsd:unsignedInt` | 0 through 127 | 0 ≤ n ≤ 128 |

The upper bounds hold with arbitrary additional axioms. For the reverse
direction the proof constructs a model for each allowed n in the stated
ontology. This includes both upper endpoints. Additional axioms could
exclude that model.

[ByteRange](../formal/lean4/L4Factoidal/OWL/RdfBased/ByteRange.lean)
derives the interval bound for RDF-Based interpretations at the joint
datatype map. At capacity every nonnegative integer in the interval
has to occur. The [004 theorem](../formal/lean4/L4Factoidal/OWL/RdfBased/ByteRangeCheckTests.lean)
applies this to the graph pair for `WebOnt-I5.8-004` under the corrected
RDF 2004 reading. All 128 values are needed, so 5 is among them.
Neither task gets credit here. A premise model and coverage of the
other reading are still required.

**Property restrictions.** [CardinalityConflict](../formal/lean4/L4Factoidal/OWL/RdfBased/CardinalityConflict.lean)
works over the [RDF-Based semantic tables](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/).
A lower bound on a subproperty conflicts with a smaller upper bound on
its superproperty. For qualified restrictions the lower qualifier must
also imply the upper qualifier. On the same property, minimum n+1 and
maximum n describe complements. A larger gap only proves disjointness.
The theorems assume the relevant restriction resources exist.

A maximum of one at x forces two relevant successors of x to coincide.
Applying this to a different subject would be unsound. A bound on
`owl:Thing` licenses the global functionality inference. The same
counting rules also give a lower bound from a family of pairwise
disjoint fillers. They count resources regardless of how many names,
labels or triples describe them.

**Three ways a finite bound can fail.**

* [InverseSingleton](../formal/lean4/L4Factoidal/OWL/RdfBased/InverseSingleton.lean)
  explains WebOnt 035. Every resource must point to one singleton
  member, so its inverse neighbours include all nonnegative integer
  values. No finite upper bound works. This argument depends on the
  common RDF resource domain.
* [ProductCardinality](../formal/lean4/L4Factoidal/OWL/RdfBased/ProductCardinality.lean)
  explains 910. Under a functional property the inverse images of
  distinct targets are disjoint. Counting from a singleton through an
  intermediate class gives 20 × 30 members of a class also required to
  have 601 members. Changing 601 to 600 removes this contradiction.
  Consistency would require a separate model.
* [FiniteGrowth](../formal/lean4/L4Factoidal/OWL/RdfBased/FiniteGrowth.lean)
  explains `one=two`. Each member of a class must have a successor
  of the requested type. Inverse functionality keeps successors of
  distinct members distinct. In this graph both B and C inherit every
  finite lower bound on A. They are disjoint and their union transfers
  its lower bounds back to A. Starting with one member, we can therefore
  exceed any finite bound on A. A nonempty enumeration bounds A by the
  length of the list, even if names coincide.

**XML literals.** [XmlFunction](../formal/lean4/L4Factoidal/OWL/RdfBased/XmlFunction.lean)
uses the [RDF 2004 XML literal conditions](https://www.w3.org/TR/2004/REC-rdf-mt-20040210/#RDFINTERP).
A datatype property must lead to a literal value. An ill-typed XML
literal would violate this requirement. For well-typed XML literals
the lexical mapping is injective. Functionality at one subject then
forces identical XML lexical forms. In `WebOnt-miscellaneous-203` the
forms differ by line breaks and in 204 they differ by text. This
argument does not apply to numeric spellings such as 1 and 01.

## What the checker does

The specification imports none of the following search procedures.
[CardinalityInput](../formal/lean4/L4Factoidal/OWL/RdfBased/CardinalityInput.lean)
joins each restriction to all its property and numeral statements.
It rechecks candidate numbers against the lexical and value spaces
of their declared datatypes. All graph consequences use one assignment
of blank nodes. Each client's `clash_congr` theorem equates its answers
on any presentations with identical triple membership. `clash_sound`
requires a projectable preimage to exist and rules out consistency for
every such preimage, either RDF 2004 reading and both tuple options.

| Executable client | New matches | Evidence |
|---|---:|---|
| CardinalityAugment | 28 | Derived complement, disjointness or functionality |
| LocalMaximumCheck | 9 | Guarded identification of successors at a single subject |
| DistinctRequirementsCheck | 4 | Too many disjoint existential requirements |
| ByteRangeCheck | 2 | Integer interval too small |
| AssertedMembershipCheck | 2 | An asserted edge witnesses minimum one or a self restriction |
| XmlFunctionCheck | 2 | Unequal XML lexical forms under a functional datatype property |
| InverseSingletonCheck | 1 | All resources are inverse neighbours |
| ProductCardinalityCheck | 1 | Two incompatible exact counts |
| FiniteGrowthCheck | 1 | Unbounded growth inside a finite enumeration |

The [harness](../formal/lean4/Harness/OwlRdfJointReview.lean)
registers all 16 projected refutation methods, including the seven
earlier methods, using a record that requires both proofs.
`firstProof_sound` and `firstProof_congr` establish that selecting
the first successful method preserves these guarantees. The methods
receive no test identifier or expected answer. Path depth, clause splitting,
the 192-resource-triple search limit for two clients, and greedy
selection of separated fillers all limit what the implementation can
find. A miss supplies no evidence of consistency. The tests include
wrong subjects, wrong properties, malformed numbers, missing premises,
overlapping fillers, reordered input and repeated triples.

The profile grammars remain separate. [ProfileMinimum](../formal/lean4/L4Factoidal/OWL/ProfileMinimum.lean)
excludes structural minimum and exact cardinalities from the EL, QL
and RL class productions. [ProfileMaximum](../formal/lean4/L4Factoidal/OWL/ProfileMaximum.lean)
gives the specific RL superclass allowance for maximum zero or one.
An RDF-Based proof neither classifies an ontology as OWL 2 DL nor
establishes profile conformance.

## The open enumeration

The published RDF/XML for `New-Feature-Rational-002` uses
`http://www.w3.org/1999/02/22-rdf-syntax-ns#` as its final
`rdf:rest` object. [RationalListTests](../formal/lean4/L4Factoidal/OWL/RdfBased/RationalListTests.lean)
distinguishes the supplied graph from a hypothetical variant ending
with `rdf:nil`. The supplied statements give no complete list reading
at that head. This is a fact about graph syntax. Different IRIs may
denote the same resource. It proves neither consistency nor
inconsistency of the original input. The [separate interpretation](20261223-owl-rational-lists.md#model-construction-and-verification)
now proves the original consistent.

With only that terminator changed, Lean proves inconsistency of the
variant. Its two list entries, decimal `0.5` and rational `1/2`, denote
one value. The universal restriction then allows at most one distinct
target while the minimum requires two. No result for this variant
enters the table.

## Results

| Scope | Matches | Disagreements | Unknown |
|---|---:|---:|---:|
| OWL 2 RDF-Based | 487 / 699 | 26 | 186 |
| Approved RDF-Based | 365 / 500 | 16 | 119 |
| RDF-Based inconsistency alone | 111 / 128 | 2 | 15 |
| Direct DL, default RDF/XML mapping | 364 / 411 | 1 | 46 |
| Approved Direct DL, default RDF/XML mapping | 317 / 350 | 0 | 33 |

The [rule evidence](test-results/owl-rdf-rule-transfer.tsv) supplies
170 matches. The [joint map](test-results/owl-rdf-joint-models.tsv)
supplies 317. Their intersection is empty. All 130 positive matches
have a premise model and all ten negative matches have a model of the
non-conclusion. The 186 unresolved tasks comprise 107 with non-resource
terms, 40 parsed resource inputs, 26 without normative RDF/XML, twelve
with import context, and one premise parse failure.

The Direct and RDF-Based populations overlap. The alternative
[Table 5 reading](20261223-owl-table5-comparison.md) remains a separate
366/411 comparison. This checkpoint adds no Direct catalogue answers.
The [909 disagreement](20261214-owl-direct-909.md) remains visible.

## Verification

Run from the repository root with the pinned Lean toolchain.

```bash
python3 -I tools/foundation-gate.py
(
  cd formal/lean4
  lake build L4Factoidal.SemanticsImports Harness.OwlRdfReplay \
    $(awk '/^  L4Factoidal.OWL.RdfBased\./ {print $1}' ../../tools/check-w3c-semantics.sh) \
    $(awk '/^import / {print $2}' Harness/OwlRdf{Rules,Joint,Model}Review.lean | sort -u)
  lake env lean Harness/OwlRdfJointReview.lean
)
python3 tools/test-owl-catalogue-audit.py
python3 tools/owl-catalogue-audit.py \
  --rdf-rule-table docs/test-results/owl-rdf-rule-transfer.tsv \
  --rdf-joint-table docs/test-results/owl-rdf-joint-models.tsv --strict-rdf
```

The catalogue replay is executable. Lean checks the soundness theorems.
Parsing and running a method on a document remain implementation
steps. On the shared worker the joint replay took about 8 min 45 s,
up from 5 min 04 s at the previous checkpoint. Both runs overlapped
other checks, so the timings give a rough cost of replaying the suite.
The strict audit still fails with 212 outstanding RDF-Based
tasks, including 135 Approved. The Direct DL strict audit also fails.
