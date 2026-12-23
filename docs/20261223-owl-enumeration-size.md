# Counting OWL enumerations, 23 December 2026

The same list of written names can raise two different questions.
How many individuals occur in the structural operand set? How many
positions are there in a particular RDF sequence reading? A third
number, the size of the extension of the enumerated class, depends
on the interpretation.

## Shared mathematics

[EnumerationSize](../formal/lean4/L4Factoidal/OWL/EnumerationSize.lean)
uses the finite-cover results in
[FiniteCardinality](../formal/lean4/L4Factoidal/OWL/FiniteCardinality.lean).
If the values appearing in a list are exactly the members of a
predicate, the predicate has exactly as many members as the length
of the list if and only if the list contains no repeated value.
A duplicate would allow a shorter cover. In the other direction the
positions themselves supply the injection.

The predicate may describe a subset of an infinite domain. The
result needs neither a procedure for comparing values nor an
enumeration of the domain.

## OWL 2 Direct Semantics

[Tables 3, 4 and 10](https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/)
give the relevant data ranges, class expressions and individual axioms.
[DirectEnumerationSize](../formal/lean4/L4Factoidal/OWL/DirectEnumerationSize.lean)
proves two results.

* Given any duplicate-free presentation of the individual operands,
  the extension of `ObjectOneOf` has that many objects exactly when
  the interpretation satisfies `DifferentIndividuals` on those operands.
  The two presentations may have different orders and repetitions.
* Given a presentation of `DataOneOf`, its range contains one value
  per position exactly when the list of interpreted literal values
  has no repetitions. Distinct lexical forms can denote the same value.

The [tests](../formal/lean4/L4Factoidal/OWL/DirectEnumerationSizeTests.lean)
use the presentations `[a,d,a]` and `[d,a]` for the same operand set,
separate structural difference from semantic inequality, and check
the effect of equal data values. These are satisfaction theorems.
Admissibility of a document in a particular profile is separate.

## OWL 2 RDF-Based Semantics

[Tables 5.3, 5.5, 5.6 and 5.10](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/)
apply to every sequence reading.
[EnumerationCardinality](../formal/lean4/L4Factoidal/OWL/RdfBased/EnumerationCardinality.lean)
starts with a reading of a head linked by `owl:oneOf`. The extension
has one member per position if and only if a resource of type
`owl:AllDifferent` points to that head by `owl:members`. This also
holds for `owl:distinctMembers`. The two existential witnesses can
differ.

With such a witness, any other reading of this same enumeration head
is a permutation of the first one. A further result connects this law
to an exact qualified cardinality restriction on
`owl:topObjectProperty` with the enumeration as qualifier. Every
subject has exactly the enumerated members as qualifying successors.

The [tests](../formal/lean4/L4Factoidal/OWL/RdfBased/EnumerationCardinalityTests.lean)
include the empty enumeration, co-denoting entries and two orders.
An RDF graph remains a set of triples. Duplicating a triple leaves
the graph unchanged. Repeating a value at two list positions can
prevent an AllDifferent witness.

## Verification

From `formal/lean4`, run

```sh
lake build L4Factoidal.SemanticsImports \
  L4Factoidal.OWL.DirectEnumerationSizeTests \
  L4Factoidal.OWL.RdfBased.EnumerationCardinalityTests
```

These specifications import no catalogue, model search or editor.
They give consequences in arbitrary interpretations and contribute
no additional catalogue matches by themselves.
