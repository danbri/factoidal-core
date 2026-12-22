# Reviewing the OWL definitions independently, 13 December 2026

See the [22 December import checks](20261222-specification-imports.md) for the roles in the Foundation manifest and their enforcement in Lean.

The [14 December update](20261214-owl-direct-semantics.md) adds structural
identity, arity and the broader `DS` model theory. The `Direct` examples
below still describe the smaller named object fragment.

A reader should be able to ask what an ontology means without choosing a
parser, reasoner, editor, platform, test file or resource budget. An
implementation can then make a separate claim about how it represents
objects or computes answers. A Lean theorem can establish that claim
without establishing that the specification captures the entire W3C text.

Use the following import for the independent OWL definitions.

```lean
import L4Factoidal.OWL.Spec

open L4Factoidal.OWL

#check DS.Entails
#check DS.Interpretation.rejects_iff
#check DS.FirstEdition.satisfiable_iff
#check DS.FirstEdition.entails_iff
#check Direct.Model
#check Direct.Entails
#check Direct.model_withImports_iff
#check Direct.consistent_iff_not_entails
#check Struct.Imports.Closure
#check Profiles.RL.AxiomOk
#check RdfBased.PilotTableConditions
#check Conformance.Edition.hasLanguage
#check Conformance.Checker.meetsShould
```

Use `import L4Factoidal.Spec` for the wider set of independent RDF, RDFS,
SPARQL, OWL and SHACL definitions. The umbrella `import L4Factoidal`
also loads engineering code and tests. The two narrower imports cover
selected fragments. They are project formalisations of the cited texts
and have no W3C endorsement.

## What belongs where

| Question | Independent definition | Representation or implementation | What Lean checks about the connection |
|---|---|---|---|
| What belongs to a structural ontology? | `OWL.StructuralSpec` | `OWL.Structure` | `Ontology.denote_congr` makes enumeration order and duplicate occurrences irrelevant to the sets |
| What refutes an entailment with anonymous individuals? | `OWL.DirectCountermodels` | `OWL.FiniteCountermodels`, `OWL.VerifiedDirect` | [The assignment and set laws](20261222-owl-direct-witnesses.md) cover every assignment and preserve the verdict for every enumeration of a fixed proposal |
| When do the OWL 2 key clauses agree? | `OWL.DirectEditions`, `OWL.DirectKeyEditions` | The bounded client selects 2012 | [Consistency equivalence and the limits of entailment transfer](20261222-owl-key-editions.md) |
| What is a model of a set of logical axioms? | `OWL.DirectSpec` | `OWL.Tableau`, `OWL.DirectCert` | `Interp.sem_iff_extension`, `directModel_iff` and `checkCertFuel_direct` |
| Which structural ontology can a graph yield under the 2012 reverse mapping? | `OWL.MappingSpec` | `RDF.FiniteGraph`, `OWL.MappingChecked` | [`Checked.readGraph_sound`](20261214-owl-rdf-mapping.md) for a fragment. `read_congr` rules out sensitivity to order and duplicates |
| Which declarations are in scope in each imported RDF document? | `OWL.MappingFamily` | `OWL.MappingResolveCheck` | `Index.allDecl_iff` specifies the closure. [Resolve.read](20261214-owl-imports.md) witnesses population and separation given retrieval and parsed graphs |
| Do the mapped family and the DL family describe the same imported axioms? | `OWL.MappingFamilySemantics` | `OWL.MappingResolveDirect` | `Index.Linked.identities`, `dl_iff`, `profile_iff` and `model_iff` state the connection and its premises |
| Which RDF/XML inputs fall under each checker class? | `OWL.MappingConformance` | `OWL.MappingResolveConformance` | `RdfInput.checker_iff` gives the input conditions. `Result.profile` requires a syntax judgement and the profile conditions on the mapped family |
| When does one class or property imply another? | `OWL.DirectConsequences` | `OWL.MappingInheritanceCheck` | `DS.subsumed_iff_entails`, `DS.SubProperty.iff_entails` and `DS.instance_iff_entails` give the model conditions. `Inheritance.sound` covers positive results on named links |
| What does this project's restricted RDF mapping mean? | The target is `Direct.Model` | `OWL.AtomicGraphSemantics`, `OWL.AtomicDirect`, `OWL.AtomicModel` | `AtomicGraph.model_iff_direct` and the finite bridge in `OWL.AtomicGraphRefinement` |
| Does a definite API answer have that meaning? | `Direct.Satisfiable` and `Direct.Entails` | `Wasm.Ops.ReasonDl` | `owlConsistencyJson_direct` and `owlEntailsJson_direct` cover true and false and require admission |
| Which class expressions fit a profile position? | `OWL.ProfileSpec` | `OWL.Profiles` | Checker equivalences for EL, QL and RL positions, RL axioms and `inRL_congr` |
| Which semantic conditions are relevant to an RDF graph? | `OWL.RdfBased.Conditions`, `OWL.RLCollection` | `OWL.Semantics`, `OWL.RLSemantics`, RL closure engines | `pilotEntails_iff` and a proof relating witnessed collections to semantic sequences |
| What does a conforming checker owe a caller? | `OWL.ConformanceSpec` | `OWL.Conformance`, `Standards.Core`, `Harness.OwlOptions` and `Harness.OwlProbe` | `assess_obligations` distinguishes the test obligations from a strict project score |

## Graphs and solution multiplicities

[RDF 1.1 Concepts §3](https://www.w3.org/TR/2014/REC-rdf11-concepts-20140225/#section-rdf-graph)
defines a graph as a set of triples. In `RDF.GraphDenotation`,
`GraphDen.ext` makes two graphs equal exactly when they have the same
members in a shared blank-node scope. The set can be infinite.
`GraphDen.ofList` gives a meaning to finite input. Permuting or
repeating triples leaves the set unchanged. Combining independently
scoped documents requires handling blank-node identities separately.

`RDF.Terms` supplies a common carrier. `RDF.Core` adds optimised hashing,
join keys, literal comparisons and XML canonicalisation. Structural
identity of terms in the specification is independent of those choices.
The carrier includes RDF 1.2 extensions and only minimal IRI and language
tag checks. Edition restrictions and lexical validity need separate
premises. In particular, forming a syntax tree alone does not establish
that an OWL document is well formed.

[SPARQL 1.1 Query §18.3.1](https://www.w3.org/TR/2013/REC-sparql11-query-20130321/#BGPsparql)
counts distinct instance mappings. `SPARQL.BgpSemantics` takes a set of
patterns and a set of triples. Its `BgpSpec.Semantics.Answers` relates
these to a finite multiset of partial functions from variables to terms.
This finite result need not exist for an arbitrary infinite graph.
`SPARQL.BagSpec` also states the sum of products for a join.

The older modules named `SPARQL.AlgebraSpec` and `SPARQL.BgpSpec` use
association lists and row sequences. They sit outside the independent
import. `BagRefinement.answers_iff` relates the two answer relations.
`evalGraph_spec` and `bgp_join_spec` relate evaluation of lowered patterns
and their join to the independent definitions. The `two_in_bag` test
uses two subjects with the same object. A query blank node matches
either subject, so one variable binding occurs twice. Repeating the
input triples leaves that count at two.

## An example of a reviewable OWL claim

[Direct Semantics Table 4](https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/)
counts distinct objects in an interpretation. For a qualified minimum
cardinality of n, `Direct.AtLeast` asks for an injective map from
`Fin n` into the qualifying successors. The domain can be infinite.
Two names can denote one object. Nothing in this question mentions how
a reasoner represents its search.

`Direct.model_withImports_iff` connects the structural imports closure
to this semantics. One interpretation has to satisfy every source in
the closure. In `OWL.SpecTests.incompatible_imports`, two sources
import each other. One asserts that two names coincide. The other
asserts they differ. Each set of local axioms has a model. Their
imports closure has none.

The tableau uses a list of pairwise distinct witnesses.
`OWL.TableauRefinement` proves that this representation gives exactly the
specified class extension, including under nested restrictions.
`OWL.CertificateRefinement` relates the six parts of a finite
`DlOntology` to one set of logical axioms. Acceptance of a refutation
certificate at any fuel implies that this set has no model. Rejection of
the certificate supplies no model.

The Direct fragment has named individuals, ordinary object properties,
Boolean class constructors, quantifiers and qualified and unqualified
cardinality bounds. The vocabulary is already resolved. The total
interpretation of names ensures a nonempty object domain. For data
properties, anonymous individuals and keys use `OWL.DirectSemantics`.
See https://github.com/danbri/factoidal/issues/651.

## Scope limits that matter for review

* [Structural Specification §§2–3](https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/)
  distinguishes written syntax from structural equivalence. The
  ontology's axioms, annotations and direct import document IRIs are
  sets. `Ontology.denote` takes maps from axioms and annotations
  to chosen identities. The raw-tree instance `written` uses the
  identity functions and only identifies identical trees. It does not decide all structural
  equivalences of nested operands. The new `Ontology.structural` maps
  those trees to recursive identities. Property-chain order still matters.
  Import closure is reachability including the root. Axiom closure
  requires already separated anonymous individuals. The proof about
  Direct models takes resolved import edges and sets of logical axioms
  as inputs. Neither definition
  downloads documents or proves the loader correct.
* [OWL 2 Mapping to RDF Graphs](https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/)
  is a separate specification. [Mapping §3](20261214-owl-rdf-mapping.md)
  now has its own set-based relation in `OWL.Spec`. The older mapping used
  by the public atomic API admits restrictions
  without a restriction type triple or an object-property declaration.
  It is quarantined from `OWL.Spec`. The API theorems start with loaded
  graphs and end at JSON fields. They do not certify the parser or all
  mapping tables. See https://github.com/danbri/factoidal/issues/761.
* [RDF-Based Semantics §5](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/)
  contains equivalences. The selected five table conditions imply the
  older implications. `pilot_tables_strict` supplies a counterexample
  to the converse. The legacy module named `OWL.RdfBased.Spec` also
  uses concrete lexical tests and RL helpers. It remains outside the
  independent import. See https://github.com/danbri/factoidal/issues/731.
* [Profiles §§2–4](https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/)
  impose typing and global restrictions beyond the extracted grammars.
  In particular, the local grammar proof does not establish that all
  imports belong to a profile. The 2012 named datatype lists exclude
  `rdf:langString` and `rdf:dirLangString`. In literal positions only,
  `LiteralAllowed` interprets a nondirectional tagged string through
  `rdf:PlainLiteral`. See
  https://github.com/danbri/factoidal-core/issues/523.
* [Conformance §§2–3](https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/)
  distinguishes MUST from SHOULD. `OWL.ConsistencyReduction` proves
  that an ontology is consistent exactly when it does not entail a
  fixed inconsistent target, for the Direct fragment. This determines
  the response polarity under §§3.1.2.3–4. The original test keeps
  its validity conditions. An inconclusive answer can be sound
  while contributing zero to the strict compatibility score. A tool's
  selected edition, options and limitations belong to its capability
  report. See the [OWL measurement record](20261213-owl-compatibility.md).

## Review checks

Run these from `formal/lean4`.

```sh
lake build L4Factoidal.OWL.Spec L4Factoidal.OWL.SpecTests L4Factoidal.SemanticsImports
lake build L4Factoidal.SPARQL.BgpSpecTests L4Factoidal.SPARQL.BagTests
lake build L4Factoidal.OWL.TableauRefinement L4Factoidal.OWL.CertificateRefinement \
  L4Factoidal.OWL.AtomicGraphRefinement L4Factoidal.OWL.ProfilesTests Wasm.Ops.ReasonDl
bash ../../tools/check-w3c-semantics.sh
```

`SemanticsImports` checks the actual import edges of every listed
module. An unexpected edge fails the build, including an indirect
dependency on a non-library namespace. The graph adapter may import
the specification. The reverse edge is rejected. RDF terms, Direct
definitions and conformance definitions each stand alone. This check enforces dependency
direction. It cannot decide whether a mathematical clause is correct.

When adding a feature, state its edition, clause, domain, assumptions
and judgement first. Give a model or counterexample that can be checked
using only the specification. Keep parsing, bounds, user-interface
state and scoring in their respective modules. State the exact
direction of the implementation theorem and test the public result.

## Verification on 13 December 2026

The build in `check-w3c-semantics.sh` completed 1,095 jobs. The 996
pinned checks passed, comprising 77 RDF semantics checks, 353 SPARQL
queries, 157 updates, 126 OWL RL checks and 283 SHACL checks. The
shipped selector also passed the same 353 queries. The OWL RL row
does not measure DL coverage. See the [separate OWL report](20261213-owl-compatibility.md).

As a negative control, each of ten extra imports was added separately
to a temporary copy of `OWL.Spec`. The dependency check rejected every
one, identifying the new edge. The controls were `RDF.Core`,
`RDF.XmlCanon`, `SPARQL.AlgebraSpec`, `SPARQL.BgpSpec`, `OWL.Tableau`,
`OWL.Profiles`, `OWL.AtomicGraphSemantics`, `OWL.Conformance`,
`Standards.Core` and `Harness.OwlChecked`. The hygiene audit checked
2,102 axiom reports. All new modules are reachable from Lake targets.
The repository reachability check still reports the same 30 older
modules outside the build.
