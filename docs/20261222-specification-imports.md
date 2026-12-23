# Independent specifications and their clients, 22 December 2026

The current inventory has **420 independent modules**.
[The OWL 2 correspondence proofs](20261223-owl-correspondence.md)
relate the semantic tables for two interpretations and construct a
Direct interpretation from an RDF-Based one at a common datatype map.
The fifteen modules use the independent definitions. Concrete
models, test graphs, the two assertion witnesses and the example
of a missed successor stay in the client tests.

[IntersectionRestrictions](20261223-owl-intersection-restrictions.md)
states the conditions on a common successor under the published
RDF-Based tables. The specific interpretation with lists and
restrictions, the search for a name assignment and the test graphs
remain outside this group.

[The datatype restriction proofs](20261223-owl-forward-facets.md)
add MappingFacetSequence, RdfBased.ForwardFacetExtension and
RdfBased.ForwardFacetConsequences. The first two cover the written
facet pairs. The third also studies the full property quantifier.
The parser, finite check, input transcriptions and scoring stay outside
this group.

[The data enumeration proofs](20261223-owl-forward-enumerations.md)
add MappingTypedSequence, MappingForwardLists and
RdfBased.ForwardListConsequences. Their definitions quantify over
blank-node choices and semantic assignments. Allocation, literal
reading, conflict search and the catalogue replay remain clients.
[The profile comparison](20261223-owl-profile-overlap.md) adds
ProfileCharacteristics, ProfileOverlap and DirectUniversalProperty.
The witnesses constructed with the finite structural checker and
the agreement tests remain clients.
[The document proofs](20261223-owl-functional-inputs.md) add
StandaloneIdentity, DirectDocument and DirectRdfDocument. The occurrence and closure
conditions make no mention of a reader. Header extraction, tolerance
for identical bindings and finite RDF output belong to clients.
[The arity proofs](20261223-owl-arity-obstructions.md) add
ArityObstruction, MappingEquivalenceEdge, MappingRepeatedIntersection
and MappingArityFailure. These reason about all possible mappings.
The finite tests, checker responses and catalogue remain clients.
[The graph merge review](20261223-rdf-merge.md) adds
GraphMerge, Spec11Merge and Spec12Merge. The finite label enumeration
and SPARQL row refinements remain clients.
[The restriction and union proofs](20261223-owl-opposed-bounds.md)
use RdfBased.OpposedLaws and RdfBased.OpposedUnion. The assignment
of resources, search for a countermodel and catalogue replay are
separate clients.
[The open enumeration comparison](20261223-owl-rational-lists.md) uses
DirectEnumerationPair, MappingOpenList and RdfBased.EnumerationMinimum.
The concrete RDF interpretation, graph checker, datatype readers and
test inputs remain outside the specification.
[ChainComparison](20261223-owl-chain-conclusions.md) proves a separation
on the same RDF graph. It uses DirectChainConclusion, MappingBareAssertion
and RdfBased.ChainConclusion. The chain checker, model construction,
catalogue comparison and examples remain clients.
[MappingTaskAnswers](20261223-owl-checked-mapping.md) relates the
Boolean reply to an admissible reading without presuming test validity.
The reader, diagnostic and proof search remain clients.
[DirectTestForms](20261223-owl-checked-structure.md) relates selected
readings in each normative form to the supplied documents. The
structural checker, its source checks and the two catalogue adapters
remain clients.
[MappingForwardData](20261223-owl-forward-data.md) defines the
structural-to-RDF relation for a data fragment. ForwardConsequences,
ForwardConflict and JointValueClash give the semantic conditions
and their consequences. RLForwardData works in the separate rule
theory and PrefixLaws isolates the declaration rules. Executable
search, reader checks and the example rule model are clients.
[DirectDisjointData](20261223-owl-disjoint-data.md)
derives DifferentIndividuals from assertions with a shared value.
The analogous RL rule constraint lives in `RLConsequence`.
The three fixture interpretations and all search code are proof clients.
[DataGroupEntailment](20261223-owl-qualified-and-existential-models.md)
derives pairwise differences for subjects sharing a data value
and states the sequence needed to witness the group conclusion.
`OntologyHeader` isolates the condition for adding a fresh anonymous
ontology declaration to a graph.
[UniversalSuccessor](20261223-owl-qualified-and-existential-models.md#an-approved-negative-test)
states the extra existence condition required to derive a successor
from a universal restriction. The model assignments for qualified
maxima, existential restrictions and ontology declarations are
separate clients.
[SuppliedGraphs and TypePaths](20261223-owl-import-chains.md)
separate local document selection from ground type entailment.
The countermodel for a restricted hierarchy is a separate client.
[GraphCollections and QualifiedComplement](20261223-owl-imports-and-complements.md)
distinguish availability of a document from an import statement, and
class exclusion from the existence of a complement class. The proof
instances, interpretations and test data are separate clients.
The [RL/RDF theory](20261223-owl-rl-first-order.md) covers
first-order graph translation, all six tables of named rules,
preservation under pullback, the canonical model, a consistency model
and the checker contract. The extended closure, parser and evidence
audit remain clients.
The [applicability specification](20261223-owl-test-applicability.md)
relates signed assertions to models of the OWL test vocabulary.
Its finite checker and test catalogue are separate clients.
The [profile identification review](20261223-owl-profile-families.md)
adds `ProfileReadings`, `ProfileInputFailure`, `MappingClassFailure`
and `MappingInverseFailure`. These describe possible families for each
input and necessary conditions on RDF graph sets. The executable
diagnostics and catalogue readers are separate clients.

The [global restriction proofs](20261223-owl-global-restrictions.md)
add `GlobalOrderPaths`, `FamilyAnonymous`, `FamilyGlobal`, `Anonymous2009`,
`RootedExtension`, `AnonymousEditions` and `GlobalEditions`. They compare
the two OWL 2 editions on arbitrary axiom sets. The finite graph traversal,
checks on individual documents and executable tests are clients.

The [OWL family proofs](20261223-owl-family-syntax.md) add
`FamilySyntax` and `OntologyDocuments`. One states the requirements on
each reachable ontology and proves the decomposition of the DL conditions.
The other describes document access, version series and redirects in
both OWL 2 editions. Neither imports a parser, a retrieval algorithm,
a catalogue, or an executable check.
The [OWL checker and typing proofs](20261223-owl-checker-domain.md)
add `CheckerContract`, `MappingTaskDomain`, `MappingCheckerDomain`,
`MappingImportFailure` and `TypingExtension`. They quantify over
possible runs, retrievals and axiom sets. The decision procedures
for finite inputs and the catalogue replays are separate clients.

[IdentityBounds](20261223-owl-unit-models.md) characterises
cardinality restrictions over the identity relation.
[RestrictionComprehension](20261222-owl-comprehension-scope.md#table-84-alone)
proves that two of the informative hypotheses are incompatible.
The proofs use the normative tables over arbitrary interpretations.
Countermodel construction, checking projected inputs and replay on
RDF/XML documents remain separate clients.

[Exact cardinality](20261223-owl-exact-cardinality.md) adds
`DirectExactBounds` and `RdfBased.ExactBounds`. Neither imports a
model finder, an XML parser or the catalogue. The XML input checks
and the particular counterinterpretation remain separate clients.

The [cardinality results](20261223-owl-cardinality-refutations.md)
add `DirectRangeBounds` for both Direct editions. For RDF-Based
Semantics they add `ByteRange`, `CardinalityConflict`, `InverseSingleton`,
`ProductCardinality`, `FiniteGrowth` and `XmlFunction`.
They quantify over interpretations. Graph indexing, finite search
and the catalogue harness import those results as clients.

The [property chain proofs](20261223-owl-property-chains.md) separate
semantic consequence (`ChainTransitivity`, `DirectChainLaw`) from
the OWL 2 DL hierarchy (`GlobalChainTarget`) and profile grammar
and range conditions (`ProfileChains`). `GroupEntailment` relates
the complete RDF 2004 graphs to the existence of witnesses with and
without the additional comprehension assumptions. The executable
search for assignments, selected RDF model and catalogue replay are
outside the independent imports.

The [disjoint group proofs](20261223-owl-group-witnesses.md) separate
the Direct Semantics of complements and different individuals from
the additional resource requirements of the RDF graphs.
`DirectGroupLaws` covers both Direct editions. `ProfileGroups`
compares the local EL, QL and RL productions. `TernaryDisjoint`,
`PropertyGroupWitness`, `GroupGraph`, `DisjointConclusion` and
`DifferentConclusion` give the RDF-Based conditions. The particular
interpretation, search for assignments and test replays are clients.

The [membership proofs](20261223-owl-membership-proofs.md) add two
sets of consequences of the OWL 2 RDF-Based tables. `NominalPair`
proves when a pair in an enumeration must be distinct and
`ModalWitness` proves the conditions on unnamed successors.
The propositional search, graph indexes, choice of paths and
refutation budgets are clients outside the specification root.
[Properties of enumerated ranges](20261223-owl-singleton-models.md)
characterise inverse-functional and symmetric relations under
explicit self-edge hypotheses. The example models, proposed name
assignments and tests of missing witnesses are separate clients.
The [minimum cardinality laws](20261223-owl-minimum-cardinality.md)
distinguish profile grammar from equivalence with existential
restrictions. They also give a conditional lower bound for
subproperties with disjoint ranges. Construction of a particular
interpretation and validation of the numeric edges are clients.
The [maximum cardinality laws](20261223-owl-maximum-cardinality.md)
separate the three profile grammars from Direct and RDF-Based
satisfaction. Their clients supply models, graph checks and tests.
The [key proofs](20261223-owl-key-semantics.md) cover named
individuals under both Direct editions, one-property keys and
existential witnesses under RDF-Based Semantics, and the identity
of untagged string values. The candidate interpretations and
checks of projected graphs are clients.
The [enumeration size proofs](20261223-owl-enumeration-size.md) share
one mathematical lemma between two otherwise separate specifications.
Direct Semantics uses a presentation of the structural operand set.
RDF-Based Semantics uses positions in a reading of a sequence.
The [collection proofs](20261223-owl-rdf-enumerated-union.md) cover
disjoint class pairs, universal property paths and unions of
enumerations. Further laws concern equality
on RDF 2004 statements, plain literal vocabulary and the exact
coverage needed for string substitution. The example interpretations,
assignment search and catalogue checks remain outside these imports.

[DirectConsistencyReduction](20261223-owl-consistency-reduction.md)
relates OWL 2 consistency tests to entailment in both editions.
A separate proof covers the 2012 RDF-Based tables. Both use the
same answer rules in `ConsistencyResponses`.
[SPARQL InlineData](20261223-sparql-optional-query.md) specifies the multiset
denoted by a data block. Its implementation proof and the edition-aware
SELECT evaluator live outside the independent modules.
The [RDF renaming and SPARQL algebra proofs](20261223-sparql-graph-algebra.md)
cover scoping graphs, fresh-variable replacement, witness counts,
projection and the graph algebra fragment. They use no store, parser,
query evaluator or variable-name encoding.
The [SPARQL LeftJoin comparison](20261223-sparql-leftjoin.md)
adds independent finite Join existence and the Diff and LeftJoin
relations and laws. The implementations and their proofs use these
definitions outside the specification.
[MappingFirstTasks](../formal/lean4/L4Factoidal/OWL/MappingFirstTasks.lean)
requires the same populated ontology to meet the DL restrictions and
provide the axioms interpreted for each role. The [comparison of
Table 5 readings](20261223-owl-table5-comparison.md) exercises this
relation outside the specification.
[SequenceReadings](../formal/lean4/L4Factoidal/OWL/RdfBased/SequenceReadings.lean)
matches the sequence relation to the W3C indexed formulation and
derives constraints on readings at `rdf:nil`. The
[models testing those constraints](20261223-owl-rdf-list-edges.md) are clients.
[RepeatedClasses](../formal/lean4/L4Factoidal/OWL/RdfBased/RepeatedClasses.lean)
proves results for any sequence whose entries denote a single resource.
The [collection model and assignment checker](20261222-owl-collection-models.md)
are separate clients. In particular, no finite bound on a collection
is part of the specification.

The [DL source and closure proofs](20261222-owl-mapping-readings.md)
add `MappingFirstDL` and `DataEnumerationDL`. The former relates
a standalone mapping to the populated ontology. The latter proves
sufficient structural conditions on a fragment. Neither invokes an
XML reader or searches for a mapping. `MappingFirstDLCheck` and
`OwlScopedReview` use these results outside the specification.

The [class identity](20261222-owl-rdf-premise-models.md) and
[restriction](20261222-owl-restriction-models.md) constructions are
also outside the independent imports. They witness possibilities
permitted by the semantic conditions. A particular assignment of
names, a finite matrix of candidate relations, or a bound on proof
search cannot restrict quantification over interpretations.

The source check reports 584 registered modules, including 45 clients
and 119 legacy entries. The existing 59 import exceptions are outside
the independent group. The Lean import check reads the actual module
dependencies as a separate control.

The [joint datatype review](20261222-owl-rdf-datatype-models.md)
brought the inventory to 226 independent modules. It adds declarative
lexical relations, shared datatype meanings and their consequences.
Model construction, catalogue checks and application code remain
outside the import boundary. The 59 legacy exceptions are unchanged.

The [list existence review](20261222-owl-rdf-name-models.md)
adds the separate informative predicates of OWL 2 RDF-Based
Semantics §§8.1–8.3. That step brought the inventory to 204 independent
modules. None of the model construction, graph search, fixtures
or catalogue replay enters the specification. The previous 59
import exceptions are unchanged.

[SPARQL MINUS](20261222-sparql-minus.md) brings the independent
inventory to 156. Only the relation on solution multisets enters the
specification. The proofs about the two implementations import it.

The [OWL successor and query proofs](20261222-owl-successors-and-queries.md)
bring the independent inventory to 155. The seven additions cover
distinct successors, paths, data uniqueness, integer enumerations,
header failure, query substitution and tool conformance. The existing
59 exceptions remain outside the independent specifications.

The earlier OWL work brought the independent inventory from 142
to 148 modules. Six additions cover the logical projection of structural
axioms, the input roles of a reasoning task, n-ary equivalences,
pointwise Boolean class laws, object cardinalities and integer covers.
The client and legacy counts and the existing exceptions are unchanged.
The source gate and Lean import check both passed. Introducing a
dependency on VerifiedDirect in a scratch copy of OWL.Spec failed the
import check as intended.

Use [L4Factoidal.Spec](../formal/lean4/L4Factoidal/Spec.lean) for the
independent definitions or
[L4Factoidal.OWL.Spec](../formal/lean4/L4Factoidal/OWL/Spec.lean) for
OWL alone. For example, `RDF.GraphDen` specifies graph membership on a
shared blank node scope. `GraphSet` and `FastGraph` deal with duplicate
removal and indexing. They are clients. A finite store can refine that
specification without defining graph equality for it.

The [Foundation manifest](../foundation/manifest.toml) originally
described every listed module as a specification, including the OWL
tableau. Its source check reported 22 unrecorded dependencies. One of
them was the dependency of the tableau on the Direct specification.
Others arose from genuine dependencies on executable code, including
the use of the finite graph index, evaluator fuel and SPARQL's encoding
of pattern labels.

The manifest now separates the **role** of a module from its **level**.
Level 0 still covers the RDF model, level 1 includes OWL and SPARQL and
levels 2 and 3 cover syntaxes and mappings. Here is the scope of this
review.

| Role | Modules | Dependency rule |
|---|---:|---|
| Independent specifications | 142 | Closed under imports apart from Lean, Init and Std. All reachable from the specification entry point. |
| Clients | 35 | Representations, executable procedures and their dependants. Subject to the original restrictions on levels and unlisted dependencies. |
| Legacy | 123 | Awaiting classification. Subject to the original checks and prevented from importing clients. |

The client category includes proofs relying on a procedure, even when
their names include the word Spec. The legacy entries need individual
review. The remaining Lean tree contains other implementations and proofs
outside this inventory. The 59 pre-existing exceptions for the older
layers remain unchanged. None is available to the independent modules.
The [source gate](../tools/foundation-gate.py) checks the manifest.
[SemanticsImports](../formal/lean4/L4Factoidal/SemanticsImports.lean)
checks actual imports recorded by Lean with a separate inventory. It
also checks the one-way dependency from the atomic graph semantics
outside the specification root.

From the repository root run

```sh
python3 -I tools/foundation-gate.py
python3 -I tests/foundation/test_foundation_gate.py
```

From `formal/lean4` run

```sh
lake build L4Factoidal.SemanticsImports
```

All 17 source-gate tests passed, including a deliberately allowed import
of an implementation by a specification. The gate rejected that import.
The Lean entry point and its dependency check built successfully.
Reviewing the [meaning of the definitions](20261213-specification-boundary.md)
remains a separate task. Neither dependency check establishes that a
particular W3C clause was captured correctly.
