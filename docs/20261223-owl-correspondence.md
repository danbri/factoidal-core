# OWL 2 interpretation correspondence, 23 December 2026

## What can transfer

Given an OWL 2 RDF-Based model on the common standard datatype map,
we can construct a Direct interpretation. In the two
[WebOnt examples](20261223-owl-intersection-restrictions.md) the
individual belongs to the required intersection in that interpretation.
Each corresponding singleton Direct theory has a model, including the
case where both restrictions use the same property.

This comparison uses the second editions of
[Direct Semantics](https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/)
and [RDF-Based Semantics](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/).
The proofs use the published truth conditions directly. The general
correspondence discussion in the RDF-Based Recommendation is informative.
No comprehension principle or general correspondence theorem is assumed.

The independent modules are in
[OWL](../formal/lean4/L4Factoidal/OWL/Spec.lean), under the namespace
`L4Factoidal.OWL.Correspondence`. They quantify over interpretations,
including infinite domains. No module in this group imports a parser,
task catalogue, proof search algorithm or the example models.

## Comparing two given interpretations

Let `e` inject Direct objects into the RDF resource domain IR. A second
injection `d` embeds the data domain into the RDF literal values LV when
there are data restrictions. Neither map has to cover its target.
Within one derivation the assignments stay fixed, even under nested
restrictions and in lists with repeated positions.

| What is compared | Required evidence | Result |
| --- | --- | --- |
| Property extensions | [Role](../formal/lean4/L4Factoidal/OWL/CorrespondenceRoles.lean) | Pairwise agreement and closure of outgoing edges are equivalent to exact successor images. An inverse uses the incoming edges. |
| Cardinalities | [Image.holds](../formal/lean4/L4Factoidal/OWL/CorrespondenceBounds.lean) | Injections from finite index sets transfer both ways. Minimum, maximum and exact counts include zero and do not require the entire set to be finite. |
| Unary data ranges | [RangeAligned.extension](../formal/lean4/L4Factoidal/OWL/CorrespondenceRanges.lean) | All six forms agree on embedded values. Datatype complement is relative to LV. A selected facet sequence instantiates the full Table 5.7. |
| Data property restrictions | [DataAligned.extension](../formal/lean4/L4Factoidal/OWL/CorrespondenceData.lean) | Some, all, value and both forms of each cardinality bound agree. The qualified RDF count includes the LV condition. |
| Class expressions | [Aligned.extension](../formal/lean4/L4Factoidal/OWL/CorrespondenceObjects.lean) | Membership agrees at each embedded object. Enumeration, Boolean operations, object restrictions and unary data restrictions can be nested. |

The alignment relation records atomic agreements, property conditions,
individual or literal denotations and the RDF edges and sequence readings
needed for that expression. It derives the compound extension from the
semantic tables. A different written operand order or another occurrence
of the same operand preserves structural identity for an intersection.
A property chain still retains its order and repeated steps.

### Why coverage matters

Consider one Direct object and two RDF resources. Let both relations
be universal. The image of the Direct object has two RDF successors.
On the represented pair the relations agree, yet exactly one successor
holds only on the Direct side.
[extra_successor](../formal/lean4/L4Factoidal/OWL/CorrespondenceTests.lean)
checks this relation example without claiming a two-resource OWL model.

[The vocabulary theorems](../formal/lean4/L4Factoidal/OWL/CorrespondenceVocabulary.lean)
prove the exact boundary in arbitrary interpretations satisfying the
tables. Universal object and data properties always agree on represented
pairs. Exact successor images for these properties require coverage of IR
and LV respectively. Empty properties satisfy both conditions for any
embedding. Self restrictions and assertions only inspect specified pairs.

### What else an axiom needs

* [Class relations](../formal/lean4/L4Factoidal/OWL/CorrespondenceClasses.lean)
  retain typing and the inclusion, equivalence or disjointness condition
  outside the object image. Binary disjointness requires two structurally
  distinct class operands. A repeated RDF class in a disjointness edge
  forces its extension to be empty.
* [Chains and subproperties](../formal/lean4/L4Factoidal/OWL/CorrespondenceProperties.lean)
  require exact images on each lower step. Pairwise agreement suffices
  for the upper relation. [Domains and ranges](../formal/lean4/L4Factoidal/OWL/CorrespondenceDomains.lean)
  apply the same principle with object or data targets.
* [All seven object property characteristics](../formal/lean4/L4Factoidal/OWL/CorrespondenceCharacteristics.lean)
  retain the conditions on tuples with at least one unrepresented resource.
* [Keys](../formal/lean4/L4Factoidal/OWL/CorrespondenceKeys.lean) in the
  2012 Direct Semantics constrain NAMED subjects and require shared NAMED
  object values. Shared data values do not have the NAMED requirement.
  RDF-Based keys apply to every resource. The converse isolates exactly
  the additional comparisons that must respect uniqueness.
* [Assertions](../formal/lean4/L4Factoidal/OWL/CorrespondenceAssertions.lean)
  distinguish absence of a pair from the property extension from absence
  of a written statement. A negative RDF assertion needs one resource
  witnessing the source, property and target links together. The RDF
  tables imply the required types from such a witness.

## Constructing the Direct interpretation

[reduct](../formal/lean4/L4Factoidal/OWL/CorrespondenceReduct.lean)
takes a full RDF 2004 OWL interpretation for
[DirectReference.spec](../formal/lean4/L4Factoidal/OWL/RdfBased/DirectReference.lean).
This premise includes the RDF and RDFS conditions, vocabulary,
datatype map and an explicit RDF reading and tuple mode. The construction
uses IR as the object sort and a separate copy of LV as the data sort.
Their maps into IR can have overlapping images. Numerical zero supplies
a data inhabitant. Every object belongs to NAMED in this construction.
The anonymous assignment and the Direct vocabulary remain parameters.

Classes use RDF class extensions. Object properties use RDF property
extensions. Data properties restrict the second argument to the copy
of LV. For a typed data property Table 5.1 ensures that this restriction
loses no targets. [Value and facet agreement](../formal/lean4/L4Factoidal/OWL/CorrespondenceValues.lean)
follows from the common datatype map for admitted terms and legal facet
pairs. In particular the Direct default for an undefined lexical
reading gives no claim about its RDF denotation.

[Applications to axioms](../formal/lean4/L4Factoidal/OWL/CorrespondenceReductAxioms.lean)
remove the remaining coverage conditions for subclass, property chain
and mixed key axioms with the stated alignments and types.
[ModelTests](../formal/lean4/L4Factoidal/OWL/CorrespondenceModelTests.lean)
instantiates the construction with WebOnt-miscellaneous-102 and -103.
The proofs use a graph predicate and an assignment satisfying it. The
two singleton theories use their own vocabularies and may have different
models. Both results hold for either tuple mode, subject to the joint
map parameters and XML witnesses of the source models.

## Why there is no general converse

The [909 fixture](20261214-owl-direct-909.md) supplies a concrete
obstruction. Its 38 structural axioms have a Direct model and force
every object to be the interpretation of one individual. The RDF
resource domain must include the distinct values of every nonnegative
integer, even if the document contains no such literals.

`missed_number` finds an integer value outside any finite cover of
resources. It follows that no finite Direct object domain can give
the exact RDF successor image for the top object property.
`ModelTests.separation909` uses the domain-size argument directly to
prove that no reduct constructed here can model those 38 axioms.
The proof needs no top property assertion in the fixture. The
[independent proof of RDF inconsistency](20261222-owl-reading-validity.md)
still has a separate job, since the assertion about reducts alone
does not prove that the RDF graph entails all the required conditions.
The Extracredit result remains a recorded disagreement.

## Limits and reproduction

The class and data derivations compare denotations. A given syntax tree
may have no corresponding description in an arbitrary RDF interpretation.
This work neither supplies a complete graph translation nor proves a
reverse model construction for all Direct interpretations. Whole-document
syntax, declaration coverage, global restrictions, import closure and
entailment remain separate. No new DL or RDF-Based catalogue answers
follow from this comparison. See the [compatibility review](20261222-owl-compatibility.md)
for the current denominators and policy choices.

Run from `formal/lean4/`.

```bash
lake build L4Factoidal.SemanticsImports L4Factoidal.OWL.CorrespondenceTests \
  L4Factoidal.OWL.CorrespondenceModelTests
python3 -I ../../tools/foundation-gate.py
python3 -I ../../tests/foundation/test_foundation_gate.py
```

The targeted build passed for 419 targets (1,617 jobs). The hygiene
audit checked 5,951 axiom reports and passed. The foundation gate
passed with 420 independent modules and the same 59 existing exceptions
elsewhere. All 17 foundation tests and 250 Python OWL audit tests
passed. The full tail recursion check still lists the same 102
declarations as before these proofs. Strict catalogue completeness
still fails.
