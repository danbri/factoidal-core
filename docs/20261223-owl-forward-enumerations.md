# OWL 2 data enumerations under RDF-Based Semantics

23 December 2026

The [forward mapping replay](test-results/owl-rdf-forward.tsv) now
establishes nine of the fourteen inconsistency expectations with
Functional Syntax as the sole normative input. The
[first five proofs](20261223-owl-forward-data.md) cover simpler data
restrictions. The four additions are all Approved. They use the same
OWL 2 joint datatype map as the earlier proofs.

**All nine inputs redeclare a reserved prefix.** On the original texts
the strict prefix test admits none of the nine. Tolerance is an
implementation choice. A tool can report a prefix error and still
explain the consequences of the recovered structural input.

## Four additional proofs

| Catalogue premise | Required target | Why no value works |
| --- | --- | --- |
| [Inconsistent Byte Filler](../third_party/testing/owl/all.rdf#L2893) | The only member of an integer enumeration is 6542145. | The same property must have values in `xsd:byte`, from −128 to 127. |
| [Inconsistent Data Complement with the Restrictions](../third_party/testing/owl/all.rdf#L2935) | The target must be outside the singleton {3}. | Both universal restrictions apply to that target. The intersection of {3, 4} and {2, 3} is {3}. |
| [Different types in Datatype Restrictions and Complement](../third_party/testing/owl/all.rdf#L1053) | The same exclusion applies. | The other entries are 4 as `xsd:int` and 2 as `xsd:short`. These values are distinct from each other and from 3. |
| [Minus Infinity is not in owl:real](../third_party/testing/owl/all.rdf#L3157) | An existential requires float minus infinity or integer minus zero. | The universal restriction excludes minus infinity from `owl:real`. The negative assertion excludes zero as `xsd:unsignedInt`, the same value as integer minus zero. |

The proofs use a common property edge. Two universal restrictions alone
need no witness. Once the existential supplies one, choosing one target
for each restriction independently would change the question.

## The independent definitions

[Mapping Table 1](https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/)
maps an enumeration through a sequence. Here the written operands
retain order and repetition. A list of three equal literals has three
positions. The **RDF graph is a set of statements**, so duplicating
a statement cannot create a position.

* [MappingTypedSequence](../formal/lean4/L4Factoidal/OWL/MappingTypedSequence.lean)
  uses `rdf:first` and `rdf:rest`, ending at `rdf:nil`. Under any
  satisfying assignment the emitted sequence has the corresponding
  reading, and all its typed terms are in the vocabulary. Other
  readings of a head are allowed.
* [MappingForwardLists](../formal/lean4/L4Factoidal/OWL/MappingForwardLists.lean)
  assigns fresh blank nodes to nested expressions and list positions
  across the document. It requires the whole translation, including
  the anonymous ontology header. Syntactic freshness imposes no
  inequality on the denotations. `maps_iff_basic` proves the new
  mapping admits exactly the old graphs for every document in the
  earlier fragment.
* [ForwardListConsequences](../formal/lean4/L4Factoidal/OWL/RdfBased/ForwardListConsequences.lean)
  uses [RDF-Based Semantics §§4–5](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/).
  It derives necessary conditions for every model, including the
  common value condition on the two enumerations and the exclusion
  imposed by a datatype complement. The semantic argument does not
  require extra comprehension axioms.

These are fragments of the 2012 Recommendations. The underlying
statements retain RDF 2004 typed literal terms. The mapping here is
for unannotated, anonymous, import-free inputs, named individuals,
single data properties, supported typed literals and the specified
axiom forms. It does not cover arbitrary data ranges or facets.

## Proofs about the clients

[Allocation](../formal/lean4/L4Factoidal/OWL/MappingForwardListsCheck.lean)
constructs one choice of fresh labels for every accepted finite
document. The [IRI check](../formal/lean4/L4Factoidal/OWL/MappingForwardListsValidity.lean)
includes every list entry. Validity is conditional on the external
IRI judgement accepting the checked names.
[Value comparison](../formal/lean4/L4Factoidal/OWL/RdfBased/ForwardValueCheck.lean)
requires a successful lexical reading for each compared literal.
Failure to read a literal cannot establish either equality or inequality.

[The checker](../formal/lean4/L4Factoidal/OWL/RdfBased/ForwardListCheck.lean)
has proofs of invariance under changes of axiom presentation and
soundness for every mapping. [Kernel proofs](../formal/lean4/L4Factoidal/OWL/RdfBased/ForwardListTests.lean)
apply the result to the four structural transcriptions under both
RDF 2004 readings and both settings of the optional tuple clauses.
They prove existence of a translation and inconsistency of every
translation. Negative controls include in-range bytes, an additional
common value, a change of property and a malformed numeric spelling.
A failed conflict check leaves the question open.

[The document result](../formal/lean4/L4Factoidal/OWL/RdfBased/ForwardListDocument.lean)
starts from a successful reader output. The
[replay](../formal/lean4/Harness/OwlRdfForwardReview.lean) checks the
selected rows against the [transcriptions](../formal/lean4/L4Factoidal/OWL/MappingForwardListInputs.lean)
and repeats the search after reversing and doubling the axioms.
Removing redundant declarations on a control copy must preserve the
rows and give a strict result. Catalogue extraction and correctness
of the Functional Syntax reader remain external to the semantic proof.
No original document, prefix policy or expected label has changed.

## Counts

| Cumulative RDF-Based comparison | Matches / 699 | Approved / 500 | Disagree | Unknown |
| --- | ---: | ---: | ---: | ---: |
| RDF graph projections | 509 | 383 | 34 | 156 |
| Also use exact RDF/XML evidence | 513 | 384 | 34 | 152 |
| Also use selected imports, with strict prefixes for Functional Syntax | 521 | 386 | 34 | 144 |
| Also tolerate coherent redeclarations in Functional Syntax | 530 | 395 | 34 | 135 |

In the last row 23 Approved tasks disagree and 82 are unknown.
The four new cases have no positive RL profile label. No new RL/RDF
rule result or Direct Semantics answer is counted.

## Reproduction

Use Bash from `formal/lean4`.

```bash
set -eo pipefail
lake build L4Factoidal.SemanticsImports Harness.OwlRdfReplay \
  L4Factoidal.OWL.RdfBased.ForwardListTests
lake env lean Harness/OwlRdfForwardReview.lean | grep $'^ROW\t' | cut -f2- |
  diff -u ../../docs/test-results/owl-rdf-forward.tsv -
python3 -I ../../tools/owl-forward-audit.py --prefix-mode strict
python3 -I ../../tools/owl-forward-audit.py --prefix-mode tolerant
python3 -I ../../tools/test-owl-forward-audit.py
python3 -I ../../tools/test-owl-rl-evidence-audit.py
```

## Verification and remaining work

The targeted build completed 1,585 jobs for 415 Lean targets. The
kernel checks in ForwardListTests took 120 seconds in that build.
The hygiene audit read 5,833 axiom reports and passed. All 245 Python
OWL audit tests and 17 foundation tests passed. The independent
specification inventory now contains 401 modules. No new import
exception was needed. The whole repository was not rebuilt.

The completeness checks still fail under both prefix policies and
on Direct DL. The repository tail recursion check reports the same
102 declarations as before this work.

The five remaining Functional Syntax inconsistency tasks all contain
datatype restrictions. They require further Table 1 rows for the
facet lists. The [printed Table 5.7 guard](20261222-owl-rdf-based-tables.md#review-finding-on-table-57)
has strong consequences even for a satisfiable Direct input. Its
effects should be reported separately from reasoning about the
specific numerical, date or pattern bounds.
