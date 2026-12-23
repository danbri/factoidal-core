# Disjoint groups in OWL 2, 23 December 2026

In the Approved test `DisjointClasses-003`, Boy, Girl and Dog are
disjoint. Stewie is a Boy. Under each semantics, Stewie belongs to
neither Girl nor Dog. The Direct conclusion follows. The RDF/XML
conclusion also asks for resources denoting the two complements.
The model described below lacks one of them.

## Independent specifications

[DirectGroupLaws](../formal/lean4/L4Factoidal/OWL/DirectGroupLaws.lean)
proves two entailments under both the
[2009](https://www.w3.org/TR/2009/REC-owl2-direct-semantics-20091027/)
and [2012](https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/)
editions of Direct Semantics, Tables 4–7 and 10. One assignment to
anonymous individuals suffices throughout each conclusion. The proofs
allow other axioms, including keys, in the premise closure.

* Membership in one operand of a disjoint group entails membership in
  the complement of each structurally distinct operand. Two occurrences
  of the same expression do not provide distinct operands.
* With a common source, edges along distinct object property expressions
  in a disjoint group entail `DifferentIndividuals` for their targets.
  Equality of any two targets would put the same pair in disjoint
  relations. This works for inverse expressions too. A related lemma
  for disjoint data properties uses a common data value.

These statements concern the truth conditions of structural axioms.
They assume a resolved axiom closure with anonymous individuals
standardised apart. Neither edition's syntax checks nor the OWL 2 DL
global restrictions follow from them.

[ProfileGroups](../formal/lean4/L4Factoidal/OWL/ProfileGroups.lean)
compares the local [2012 profile grammars](https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/).
These productions count written operands. A group requires at least
two. Approval of a complete ontology also depends on its vocabulary,
annotations, imports and OWL 2 DL restrictions.

| Axiom | EL | QL | RL |
|---|---|---|---|
| DisjointClasses | EL class expressions | QL subclass expressions | RL subclass expressions |
| ClassAssertion of a complement | Excluded | Excluded even when the complement is a legal superclass | Operand must be an RL subclass expression |
| DisjointObjectProperties | Excluded | Object property expressions | Supported property expressions |
| DifferentIndividuals | Named individuals | Named individuals | Named or anonymous individuals |

## RDF-Based graph conditions

For [OWL 2 RDF-Based Semantics, Second Edition](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/),
[GroupGraph](../formal/lean4/L4Factoidal/OWL/RdfBased/GroupGraph.lean)
describes a group, its three cells and the ontology declaration as a
set of triples. The sequence order comes from `rdf:first` and
`rdf:rest`. A single blank-node assignment must realise every edge.
Premise and conclusion each have their own assignment, even if a
label is spelled identically in both documents.

| RDF/XML example | Premise | Conclusion | Necessary and sufficient extra condition in each premise interpretation |
|---|---:|---:|---|
| `DisjointClasses-003` | 13 triples | 9 triples | A complement resource for Girl and one for Dog |
| `New-Feature-DisjointObjectProperties-002` | 15 triples | 9 triples | A reading of the sequence Peter, Lois, StewieJr |

[DisjointConclusion.from_premise](../formal/lean4/L4Factoidal/OWL/RdfBased/DisjointConclusion.lean)
uses [TernaryDisjoint](../formal/lean4/L4Factoidal/OWL/RdfBased/TernaryDisjoint.lean)
and Tables 5.4 and 5.10. Different labels permit separate witnesses
whose denotations may coincide. Reusing a single label for both
complements requires equal extensions of the two named classes.
The theorem `shared_label_iff` also proves sufficiency when the
separate readings exist.

[DifferentConclusion.from_premise](../formal/lean4/L4Factoidal/OWL/RdfBased/DifferentConclusion.lean)
uses [PropertyGroupWitness](../formal/lean4/L4Factoidal/OWL/RdfBased/PropertyGroupWitness.lean)
and Tables 5.9–5.10. The three `owl:differentFrom` facts follow.
The `owl:AllDifferent` graph needs a complete reading of its list of
objects. The premise supplies a list of properties. These are distinct
requirements even though both lists have the same length.

The comprehension principles of the informative appendix, Tables
8.1 and 8.2, suffice for the extra conditions. They remain explicit
hypotheses. Neither conditional proof alone settles an RDF-Based test.

## Implementation and countermodel

[ClassDisjointness](../formal/lean4/L4Factoidal/OWL/ClassDisjointness.lean)
and [DisjointConsequences](../formal/lean4/L4Factoidal/OWL/DisjointConsequences.lean)
use the Direct laws to justify their narrower searches. The
RDF-Based [assignment checker](../formal/lean4/L4Factoidal/OWL/RdfBased/TernaryListCheck.lean)
tries one interpretation. It has no access to case identifiers or
expected answers. Every premise triple must hold under the same
assignment. Failure to construct a witness gives no verdict.

The [collection interpretation](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/SeparatedClasses.lean)
assigns the three class names in list order to the denotations of
`rdfs:Class`, `rdf:Property` and `owl:Nothing`. In this interpretation
the first two extensions are disjoint and the third is empty. Stewie
denotes the class `owl:Thing`. These choices are allowed because
distinct names need not denote distinct resources. Disjointness of
all classes from all properties is specific to this model.

The model includes the new sequence and its two-entry suffix.
Both intersections are empty. The suffix has the property class as
its union. The full sequence has no class with the required union
extension. The tables are checked for every reading, including the
suffix. No resource in the domain denotes a complement of the
property class. Consequently even an unrestricted assignment of
fresh blank nodes cannot satisfy the conclusion.

The previous [enumerated range countermodel](20261223-owl-singleton-models.md)
used the absence of any `rdf:first` edge to `rdfs:Class`. The new list
contains that very resource. A name constrained only to belong to
`owl:Thing` can instead denote the head of the new list. Lean checks
that no cell points to the head as its first item. The control with
the fixed name `rdfs:Class` now rejects that suggestion.

[TernaryListModel](../formal/lean4/L4Factoidal/OWL/RdfBased/TernaryListModel.lean)
proves consistency and non-entailment under the
[joint datatype assumptions](20261222-owl-rdf-expanded-model.md).
The construction uses the 33-name map with supplied datatype options
and XML witnesses, either RDF 2004 reading and either tuple option.
The fixed matrix is a component of the model construction. It imposes
no bound on the domains of the independent specifications.

## Results

These figures record the disjoint-class checkpoint. The
[property-chain follow-up](20261223-owl-property-chains.md#results)
gives the subsequent scores and checks the property group.

The [joint table](test-results/owl-rdf-joint-models.tsv) changes in
three rows. The two consistency matches are `DisjointClasses-003`
and `FS2RDF-disjoint-classes-3-ar`. The former is Approved. Its
positive entailment row is a disagreement, counted separately.
Both RDF-Based tasks for `New-Feature-DisjointObjectProperties-002`
were unresolved at this point. The default Direct DL replay matches the two
Approved examples on both consistency and positive entailment.

| Scope | Matches with required evidence | Disagreements | Unknown |
|---|---:|---:|---:|
| OWL 2 RDF-Based | 435 / 699 | 25 | 239 |
| Approved subset | 318 / 500 | 15 | 167 |
| OWL 2 Direct DL, default RDF/XML mapping | 364 / 411 | 1 | 46 |
| Approved Direct DL subset | 317 / 350 | 0 | 33 |

The RDF-Based counts combine 170 matches in the rules table and
265 in the joint table. Each positive match has a premise model and
each negative match has an independent non-conclusion model. The
[compatibility review](20261222-owl-compatibility.md) separates input
failures, other mappings, test statuses and profile checks.

## Verification

[TernaryListCheckTests](../formal/lean4/L4Factoidal/OWL/RdfBased/TernaryListCheckTests.lean)
relates both finite presentations to their set denotations and gives
a kernel-checked non-entailment proof for the displayed graphs.
A general congruence proof covers permutations and duplicate triples.
The catalogue replay also reverses and duplicates each successful
input. The parser and replay are implementation steps.

From `formal/lean4` with the pinned toolchain run

```sh
lake build L4Factoidal.SemanticsImports L4Factoidal.OWL.ClassDisjointness \
  L4Factoidal.OWL.DisjointConsequences L4Factoidal.OWL.RdfBased.PropertyGroupWitnessTests \
  L4Factoidal.OWL.RdfBased.TernaryListCheckTests L4Factoidal.OWL.RdfBased.SingletonCheckTests \
  Harness.OwlRdfReplay \
  $(awk '/^import / {print $2}' Harness/OwlRdf{Rules,Model,Joint}Review.lean | sort -u)
lake env lean Harness/OwlRdfRulesReview.lean
lake env lean Harness/OwlRdfModelReview.lean
lake env lean Harness/OwlRdfJointReview.lean
```

From the repository root run

```sh
python3 -I tools/foundation-gate.py
python3 -I tools/test-owl-catalogue-audit.py
python3 -I tools/owl-catalogue-audit.py \
  --rdf-rule-table docs/test-results/owl-rdf-rule-transfer.tsv \
  --rdf-joint-table docs/test-results/owl-rdf-joint-models.tsv --strict-rdf
```

The strict audit exited with status 1. There were 264 outstanding
RDF-Based obligations, including 182 Approved. A disagreement is an
open issue for review of the formalisation, reading and catalogue.
