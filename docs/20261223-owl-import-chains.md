# Which graphs contribute to a type assertion?

23 December 2026

An RDF/XML namespace declaration can determine the IRI of a class.
Does a document supplied for that namespace contribute its subclass
statements to the premises? The WebOnt import tests distinguish three
possible answers.

## Test results

All four roots and all four collections containing every supplied
document have consistency models. The table shows whether the
conclusion follows. The names abbreviate different IRIs in each test.

| WebOnt case | Available evidence | Root only | All supplied | Follow links | Catalogue |
| --- | --- | --- | --- | --- | --- |
| imports-001 | Man ⊑ Mortal in a linked graph | No | Yes | Yes | Yes |
| imports-002 | Man ⊑ Mortal in an unlinked graph | No | Yes | No | No |
| imports-003 | Man ⊑ Person and Person ⊑ Mortal in successive linked graphs | No | Yes | Yes | Yes |
| imports-011 | Linked graph and anonymous ontology in the conclusion | No | Yes | Yes | Yes |

In 002 the root mentions the class Man using an XML namespace binding.
It asserts no import. In 003 a countermodel still exists after including
the first linked graph. Following the second link changes the answer.
In 011 the linked collection is exactly the [pair previously proved
sufficient](20261223-owl-imports-and-complements.md). The first three
cases are Proposed, with explicit negative DL annotations. They add
nothing to the Direct DL result.

## What is specified

[OWL 2 RDF-Based Semantics, Definitions 4.4 and 4.5](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/)
define consistency and entailment for collections of graphs.
[OWL 2 Conformance, §§2.2 and 3.1.2](https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/)
distinguishes the input document from access to imported ontologies.
The semantic tables constrain the interpretation of `owl:imports`.
There is no network operation in the truth conditions.

* [SuppliedGraphs](../formal/lean4/L4Factoidal/OWL/RdfBased/SuppliedGraphs.lean)
  defines an explicit local policy for choosing premises. A store is a
  relation between document IRIs and sets of RDF 2004 statements. Start
  with the root. For each asserted import with an IRI object in any
  selected graph, include every response for that IRI. Lean proves this
  gives the least closed collection, including in the presence of cycles.
  Missing and ambiguous responses are distinct predicates. This policy
  leaves missing links unresolved and includes all ambiguous responses.
  A separate condition requires exactly one response for every request.
  The policy does not prescribe a Web retrieval algorithm.
* [TypePaths](../formal/lean4/L4Factoidal/OWL/RdfBased/TypePaths.lean)
  proves type membership along any finite path of subclass edges across
  available graphs, including after a fresh RDF merge. There is no search
  bound, document order or assumption that different IRIs denote
  different individuals. The statement holds for every datatype
  specification and either tuple option.

## Where the converse holds

[HierarchyModel](../formal/lean4/L4Factoidal/OWL/RdfBased/HierarchyModel.lean)
proves an equivalence for a restricted fragment under the joint
datatype map. The premises contain ground IRI statements. They allow
class and ontology declarations, imports, ordinary subclass edges and
ordinary type assertions about one subject. The subject and queried
class pass the IRI guards. The queried class and other ordinary classes
are outside the four protected RDF, RDFS, OWL and XSD namespaces.
The exact conditions are `Hierarchy`, `row` and `Hierarchy.entails_iff`.
The result retains the external datatype options, two distinct XML
lexical forms, language predicate, reading and tuple choice.

A path suffices by the preceding theorem. For necessity, interpret each
reachable ordinary class as the whole domain and each other ordinary
class as empty. Every subclass inclusion holds because a path extends
along any available subclass edge. All ordinary type assertions have
the designated subject. If the queried class is unreachable, that
subject cannot belong to it. A second model with all ordinary classes
universal witnesses consistency of the goal. The proof applies to
arbitrarily many graphs and permits cycles.

The [model construction](../formal/lean4/L4Factoidal/OWL/RdfBased/ImportFragmentModel.lean)
is a client. It supplies witnesses for the general interpretation
clauses. Its particular choice of empty or universal classes never
restricts the models quantified over by entailment. The construction
also discharges the [earlier 011 countermodel](../formal/lean4/L4Factoidal/OWL/RdfBased/ImportExampleModel.lean),
including coverage of every name in the conclusion.

## Evidence and reproduction

The [fixture statements](../formal/lean4/L4Factoidal/OWL/RdfBased/ImportChainInputs.lean)
are finite presentations. Their order and repetition disappear in
graph membership. [ImportChainTests](../formal/lean4/L4Factoidal/OWL/RdfBased/ImportChainTests.lean)
proves the selections and consequences. Each [Comparison](../formal/lean4/L4Factoidal/OWL/RdfBased/ImportComparison.lean)
carries proofs of consistency for all three premise choices and the
conclusion, and of each entailment result.

The [catalogue client](../formal/lean4/Harness/OwlImportChains.lean)
compares graph sets in both directions and proves that a match preserves
the document relation and all three questions. It checks wrapper identity,
syntax, polarity, status and species separately. The parser is tested.
No correctness theorem connects arbitrary XML bytes to these graphs.

From `formal/lean4`, build `L4Factoidal.SemanticsImports`,
`L4Factoidal.OWL.RdfBased.ImportComparison`,
`L4Factoidal.OWL.RdfBased.HierarchyModel` and `Harness.OwlRdfReplay`.
Run `lake env lean Harness/OwlImportExample.lean` and
`lake env lean Harness/OwlImportChains.lean`. The regression gate
compares the [first table](test-results/owl-rdf-imports.tsv) and
[the six additional rows](test-results/owl-rdf-import-chains.tsv) to
those runs. From the repository root, `python3 -I tools/owl-import-audit.py`
reconciles them with the main evidence by test IRI and task.

| RDF-Based selection | Matches | Disagreements | Unknown |
| --- | ---: | ---: | ---: |
| Main review, single documents | 499 | 30 | 170 |
| Also review the four roots alone | 504 | 33 | 162 |
| Also include all locally supplied documents in these four cases | 506 | 31 | 162 |
| Also follow only reachable links in these four cases | 507 | 30 | 162 |
| Approved, reachable links | 374 | 19 | 107 |

The four import tasks still unanswered concern `WebOnt-miscellaneous-001`,
`-002` and `-011`. The main readers still exclude all twelve import
tasks. These are conditional semantic results, with no claim of a
general import processor or conformance.
