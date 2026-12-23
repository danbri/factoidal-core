# Checking OWL 2 consistency by entailment, 23 December 2026

The [2009](https://www.w3.org/TR/2009/REC-owl2-conformance-20091027/)
and [2012](https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/)
Conformance documents allow a checker to evaluate a consistency
question by asking whether the premise entails an inconsistent target.
For a fixed semantics, any such target works. If the premise has a
model, it supplies a countermodel to the entailment. If the premise
has no model, the universal condition for entailment holds vacuously.

| Original task | Required semantic condition | Expected definite answer to the reduced entailment |
|---|---|---|
| Consistency | The premise has a model | False |
| Inconsistency | The premise has no model | True |

The introductory sentence of §4 reverses the order of the tests.
The table follows §§3.1.2.3–4 and the proved equivalence. Both
proofs use the logical content of the example ontology in §4,
`SubClassOf(owl:Thing owl:Nothing)`. Its printed serialization and
the well-formedness of input documents are separate questions.

## What is proved

* [DirectConsistencyReduction](../formal/lean4/L4Factoidal/OWL/DirectConsistencyReduction.lean)
  places the axiom in scope using the built-in classes. The object
  domain must be nonempty, so its universal class cannot be included
  in its empty class. The 2009 and 2012 proofs retain their respective
  HasKey semantics. The theorem comparing reduced answers assumes shared
  structural and datatype conditions and that the premise's individual
  names are in the vocabulary. The axiom sets represent resolved closures.
* [RdfBased.ConsistencyReduction](../formal/lean4/L4Factoidal/OWL/RdfBased/ConsistencyReduction.lean)
  independently proves that the singleton RDF graph containing
  `owl:Thing rdfs:subClassOf owl:Nothing` has no model. It uses the
  nonempty resource domain and the semantic conditions for the two
  classes and the subclass property. The reduction applies to
  collections of graphs at a fixed datatype map and tuple option under
  the 2012 RDF-Based Semantics. It needs no finite-domain assumption.
* [ConsistencyResponses](../formal/lean4/L4Factoidal/OWL/ConsistencyResponses.lean)
  supplies the shared polarity and failure rules. An Unknown answer
  can satisfy the mandatory clauses in the absence of a failure.
  It misses the recommended definite answer. A recorded failure under
  §2.2.1 requires Error even when a proposed Boolean has the expected
  polarity.

An entailment test in the catalogue additionally requires both its
premise and its conclusion or non-conclusion to be consistent.
The synthetic target fails that condition. Counting the reduction as
a second test would inflate coverage. No catalogue credit is added
by these proofs.

## Regression checks

The [Direct tests](../formal/lean4/L4Factoidal/OWL/DirectConsistencyReductionTests.lean)
use an empty premise and an anonymous individual asserted to belong
to the empty class. The [RDF-Based tests](../formal/lean4/L4Factoidal/OWL/RdfBased/OntologyModelCheckTests.lean)
use a graph with an ontology link and the impossible target itself.
These are clients of the specifications. The specifications import
no catalogue, checker, finite witness or parser.

```sh
cd formal/lean4
lake build L4Factoidal.SemanticsImports L4Factoidal.OWL.DirectConsistencyReductionTests \
  L4Factoidal.OWL.RdfBased.OntologyModelCheckTests
```
