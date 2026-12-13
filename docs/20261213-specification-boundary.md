# Reviewing the OWL definitions independently, 13 December 2026

A reader should be able to ask what an ontology means without choosing a
parser, reasoner, editor, platform, test file or resource budget. An
implementation can then make a separate claim about how it represents
objects or computes answers. A Lean theorem can establish that claim
without establishing that the specification captures the entire W3C text.

Use the following import for the independent OWL definitions.

```lean
import L4Factoidal.OWL.Spec

open L4Factoidal.OWL

#check Direct.Model
#check Direct.Entails
#check Struct.Imports.Closure
#check Profiles.RL.AxiomOk
#check RdfBased.PilotTableConditions
#check Conformance.Checker.meetsShould
```

Use `import L4Factoidal.Spec` for the wider set of independent RDF, RDFS,
SPARQL, OWL and SHACL definitions. The umbrella `import L4Factoidal`
also loads engineering code and tests. The two narrower imports cover
selected fragments. They are project formalizations of the cited texts
and have no W3C endorsement.

## What belongs where

| Question | Independent definition | Representation or implementation | What Lean checks about the connection |
|---|---|---|---|
| What belongs to a structural ontology? | `OWL.StructuralSpec` | `OWL.Structure` | `Ontology.denote_congr` makes enumeration order and duplicate occurrences irrelevant to the sets |
| What is a model of a set of logical axioms? | `OWL.DirectSpec` | `OWL.Tableau`, `OWL.DirectCert` | `Interp.sem_iff_extension`, `directModel_iff` and `checkCertFuel_direct` |
| What does this project's restricted RDF mapping mean? | The target is `Direct.Model` | `OWL.AtomicGraphSemantics`, `OWL.AtomicDirect`, `OWL.AtomicModel` | `AtomicGraph.model_iff_direct` and the finite bridge in `OWL.AtomicGraphRefinement` |
| Does a definite API answer have that meaning? | `Direct.Satisfiable` and `Direct.Entails` | `Wasm.Ops.ReasonDl` | `owlConsistencyJson_direct` and `owlEntailsJson_direct` cover true and false and require admission |
| Which class expressions fit a profile position? | `OWL.ProfileSpec` | `OWL.Profiles` | Checker equivalences for EL, QL and RL positions, RL axioms and `inRL_congr` |
| Which semantic conditions are relevant to an RDF graph? | `OWL.RdfBased.Conditions`, `OWL.RLCollection` | `OWL.Semantics`, `OWL.RLSemantics`, RL closure engines | `pilotEntails_iff` and a proof relating witnessed collections to semantic sequences |
| What does a conforming checker owe a caller? | `OWL.ConformanceSpec` | `OWL.Conformance`, `Standards.Core`, `Harness.OwlOptions` and `Harness.OwlProbe` | `assess_obligations` distinguishes the test obligations from a strict project score |

## An example of a reviewable claim

[Direct Semantics Table 4](https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/)
counts distinct objects in an interpretation. For a qualified minimum
cardinality of n, `Direct.AtLeast` asks for an injective map from
`Fin n` into the qualifying successors. The domain can be infinite.
Two names can denote one object. Nothing in this question mentions how
a reasoner represents its search.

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
interpretation of names ensures a nonempty object domain. This account
does not yet include data properties, anonymous individuals or keys.
See https://github.com/danbri/factoidal/issues/651.

## Scope limits that matter for review

* [Structural Specification §§2–3](https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/)
  distinguishes written syntax from structural equivalence. The
  ontology's axioms, annotations and direct import document IRIs are
  sets. `Ontology.denote` takes the identity functions for axioms and
  annotations as parameters. The raw-tree instance `written` only
  identifies identical trees. It does not decide all structural
  equivalences of nested operands. Property-chain order still matters.
  Import closure is reachability including the root. Axiom closure
  requires already separated anonymous individuals. Neither definition
  downloads documents or proves the loader correct.
* [OWL 2 Mapping to RDF Graphs](https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/)
  is a separate specification. The project mapping admits restrictions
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
  imports belong to a profile. See
  https://github.com/danbri/factoidal-core/issues/523.
* [Conformance §§2–3](https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/)
  distinguishes MUST from SHOULD. An inconclusive answer can be sound
  while contributing zero to the strict compatibility score. A tool's
  selected edition, options and limitations belong to its capability
  report. See the [OWL measurement record](20261213-owl-compatibility.md).

## Review checks

Run these from `formal/lean4`.

```sh
lake build L4Factoidal.OWL.Spec L4Factoidal.OWL.SpecTests L4Factoidal.SemanticsImports
lake build L4Factoidal.OWL.TableauRefinement L4Factoidal.OWL.CertificateRefinement \
  L4Factoidal.OWL.AtomicGraphRefinement L4Factoidal.OWL.ProfilesTests Wasm.Ops.ReasonDl
bash ../../tools/check-w3c-semantics.sh
```

`SemanticsImports` checks the actual import edges of every listed
module. An unexpected edge fails the build, including an indirect
dependency on a non-library namespace. The graph adapter may import
the specification. The reverse edge is rejected. The Direct and
conformance definitions stand alone. This check enforces dependency
direction. It cannot decide whether a mathematical clause is correct.

When adding a feature, state its edition, clause, domain, assumptions
and judgement first. Give a model or counterexample that can be checked
using only the specification. Keep parsing, bounds, user-interface
state and scoring in their respective modules. State the exact
direction of the implementation theorem and test the public result.
