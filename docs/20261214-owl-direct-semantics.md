# OWL 2 Direct Semantics in Lean, 14 December 2026

For current scores see the [structural results](20261214-owl-structural-results.md)
and [mapped RDF families](20261214-owl-imports.md). The latter includes
the conditions for expressing subsumption and instance checking as
entailment. The earlier counts below record the initial scope.

The [datatype update](20261214-owl-datatype-semantics.md) supersedes
the earlier structural results. Of 103 Functional-Style DL tasks,
72 now match for arbitrary maps, 24 more match under stated datatype
laws and seven remain unknown. The checked RDF/XML API is unchanged.

The [structural conditions guide](20261214-owl-dl-conditions.md)
covers the subsequent work on datatype names, entity typing, import
resolution and all five groups of OWL 2 DL global restrictions.

**The checked RDF/XML API answers 45 of 411 Direct DL reasoning units.
A separate structural client answers 59 of the 103 units with normative
Functional-Style Syntax.** Both runs had zero wrong answers. The remaining
366 and 44 answers respectively are unknown. Full compatibility is open.

## Reading the specification

Start with the [2012 Direct Semantics](https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/)
and [Structural Specification](https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/).
This is a project formalisation of the Recommendations. The source text
remains authoritative. To inspect the independent definitions, put the
following in a Lean file under `formal/lean4` and run `lake env lean` on it.

```lean
import L4Factoidal.OWL.Spec
open L4Factoidal.OWL

#check Struct.Structural.axiomId
#check Struct.Arity.axiom
#check DS.Scope.axiom
#check DS.Interpretation.holds
#check DS.Interpretation.Model
#check DS.Interpretation.modelIds_axiomClosure_iff
#check DS.Context.Consistent
#check DS.Context.Consequence
#check DS.Context.Answer
#check DS.subsumed_iff_entails
#check DS.instance_iff_entails
#check DS.SubProperty.iff_entails
#check DS.anonymous_nominal
#check DS.FirstEdition.Entails
#check DS.FirstEdition.keyFree_entails
```

[OWL.Spec](../formal/lean4/L4Factoidal/OWL/Spec.lean) imports the independent
definitions. [OWL.DirectSemantics](../formal/lean4/L4Factoidal/OWL/DirectSemantics.lean)
is the narrower model theory entry point. Neither depends on an editor,
parser, finite document store, proof search, test catalogue or public API.
`SemanticsImports` checks actual import edges transitively. In a separate
control run, adding each of 16 forbidden imports independently caused the
guard to reject the modified module.

| Question | Source under [L4Factoidal/OWL](../formal/lean4/L4Factoidal/OWL) | Meaning |
| --- | --- | --- |
| When are two objects the same, §2.1 of Structural Specification? | `StructuralSpec`, `StructuralEquivalence` | Nested structural identities compare unordered operands as sets. Property chains retain every position. |
| Are there enough operands, §§7–10? | `StructuralArity` | Check multiplicities recursively, including distinct structural members, unary data ranges and nonempty 2012 keys. |
| What vocabulary is available, Direct Semantics §2.1? | `DirectData`, `DirectScope` | A datatype map fixes values, lexical forms and facets. Vocabulary membership is separate from arity and DL validity. |
| What does an expression denote, §2.2? | `DirectExpressions` | Two nonempty sorts, built-in interpretations, inverse properties, data ranges and class expressions. Cardinalities count distinct values. |
| When is an axiom true, §2.3? | `DirectAxioms` | Tables 5–10 cover the logical constructors. Declarations and annotations add no truth conditions. |
| What is a model, §§2.3.7–2.4? | `DirectModels`, `DirectLocality`, `DirectImportsModel` | One anonymous assignment must satisfy the entire axiom closure. Named denotations stay fixed. |
| What follows, §2.5? | `DirectModels`, `DirectQueries` | Consistency, entailment, equivalence, equisatisfiability, class satisfiability, subsumption, instance checking and Boolean conjunctive query answering. |

A written expression retains the operands needed to represent syntax.
A semantic ontology is a set of axioms. `Interpretation.holds_congr`,
`model_congr` and `DS.entails_congr` prove invariance under recursive
structural equivalence. `modelIds_image` permits working directly over
the set of structural identities. A list containing two copies of the
same class cannot meet the two-member requirement of `DisjointClasses`.
By contrast, a chain containing the same property twice takes two steps.
`holds_transitive_iff` proves the connection with transitivity.

A shared anonymous individual cannot be assigned once to satisfy
`C(_:x)` and again to satisfy its negation. Imports may use the same
local label in different sources. `modelIds_axiomClosure_iff` relates
a separate assignment for each source to a global assignment after
standardisation apart. The theorem requires resolved import edges,
separation and occurrence evidence. It allows cycles and infinite
families. A Boolean conjunctive query similarly uses one valuation of
its variables for all its atoms in each model.

### A change between editions

The [2009 Recommendation, §2.3](https://www.w3.org/TR/2009/REC-owl2-direct-semantics-20091027/)
computes ISNAMED from the names occurring in each ontology's axiom
closure. `DS.FirstEdition` counts named-individual declarations and
logical occurrences, excluding bare IRIs used as annotations. In 2012,
NAMED is part of the interpretation and must include the values of all
named individuals in the vocabulary. It can include other objects too.

For example, take the single premise `HasKey(owl:Thing (owl:topObjectProperty) ())`.
Does it entail `SameIndividual(:a :b)` for two names in the vocabulary?
In 2012 both subjects share a named value via the top property. In 2009
neither name occurs in the premise, so the key allows a model in which
they differ. `DirectKeyTests.universal_key_2012` proves the consequence
and `universal_key_2009` supplies the countermodel. The comparison fixes
the other clauses and the datatype map. `FirstEdition.keyFree_entails`
proves agreement when neither ontology has keys.

### Preconditions and remaining gaps

* `DS.Context` takes a reference map and evidence of agreement on shared
  datatype names. An empty reference makes this condition vacuous.
  `Context.Theory` requires vocabulary scope. Use `Struct.Arity.axiom`
  independently for the operand counts. An application must also
  establish grammar, declarations, IRI and language-tag validity,
  global DL restrictions and any claimed profile conditions.
* There is no complete formal OWL datatype map yet. The tests cover
  the four Boolean spellings and a small example of distinct signed
  zeros. An out-of-scope literal cannot justify an OWL result using
  the total interpretation's fallback value. Shared facets are tested
  within the base value space of the particular restriction.
* `ConformanceSpec` distinguishes the 2004, 2009 and 2012 languages and
  profiles. The comparison above isolates one edition difference.
  Full OWL 1 semantics, full profile validation, the remaining RDF-Based
  conditions and the W3C mapping between RDF and OWL remain open.
  No termination or completeness claim follows from a truth definition.

## Implementations and their proof obligations

`StructureEquivalenceRefinement` maps finite parsed documents to
structural identities. `StructureModelRefinement` proves that equal
structural axiom sets give equivalent local theories. `DirectFragment`
proves preservation and reflection of consistency and consequence for
a faithful encoding of the older named object fragment, including
infinite theories. `Wasm.Ops.ReasonDlStructural` connects both Boolean
values of the two Lean JSON operations to the structural semantics of
the restricted graph reader's admitted logical ontology. It uses a
logical renaming of identifiers. It does not validate a general RDF
mapping, source parsing, extracted Wasm or a browser runtime.

The Functional-Style Syntax and OWL/XML readers now expand a bare string
to `rdf:PlainLiteral` with a final `@` and a tagged string with `@tag`.
An explicit `xsd:string` keeps its structural identity even where the RDF
images agree. The XML reader handles inherited and reset `xml:lang` and
local `xml:base`. When a literal has both a datatype IRI and language,
the reader gives the explicit datatype priority. This is a reader policy.
The catalogue contains no normative OWL/XML cases. Local tests exercise
that reader.

`StructuralCheck` consumes parsed documents without imports and may
return unknown. The proof obligations `consistency_context` and
`entailment_context` require scoped inputs. They establish both answer
polarities for the resulting axiom sets. `transport` and
`transport_entailment` transfer definite results across structurally
equal axiom sets. They say nothing about whether two different
presentations trigger the same search. The test run measures the
parser and checker together. It does not prove parsing, discharge every
scope premise or certify the input as OWL 2 DL.

| Direct DL units with normative Functional-Style Syntax | Correct | Unknown | Wrong |
| --- | ---: | ---: | ---: |
| Consistency | 35 | 21 | 0 |
| Inconsistency | 10 | 17 | 0 |
| Positive entailment | 12 | 6 | 0 |
| Negative entailment | 2 | 0 | 0 |
| Total | 59 | 44 | 0 |

There are 39 matches in 78 approved units here. Of all 59 matches, 12
also have a definite checked RDF/XML answer and 47 are unknown on that
path. Combining them would mix input paths. The experimental Direct
probe matches 410/411 including 350/350 approved labels. It did not
require a model for 178 approved consistency or negative matches.
See the [compatibility report](20261213-owl-compatibility.md) for the
other profile, syntax and RDF-Based shortfalls.

## Reproduction

Run from `formal/lean4` with the pinned test data present.

```sh
bash ../../tools/check-w3c-semantics.sh
lake env lean Harness/OwlDirectExamples.lean > /tmp/owl-structural.log
python3 ../../tools/owl-catalogue-audit.py --structural-log /tmp/owl-structural.log --json
lake build l4owl-probe
python3 ../../tools/test-owl-catalogue-audit.py -v
python3 ../../tools/check-owl-compatibility.py --output-dir /tmp/owl-direct-report
```

The first command requires the structural regression floors, zero wrong
answers and exact catalogue membership. It also requires full scores on
996 pinned RDF, SPARQL, OWL RL and SHACL units, counting the repeated run
of 353 SPARQL queries once. The last command checks strict OWL coverage
and currently fails. Adding `--regression` checks the existing floors.
The separate build reachability audit still lists 30 pre-existing
modules outside the Lake roots. None of the new library modules appear
in that list.
