# OWL 2 imports and entailment, 14 December 2026

**A mapping witness preserves the separate source ontologies.** For
example, in [WebOnt-imports-011][cases] the root asserts that Socrates
is a Man. Another document declares that every Man is Mortal. Their
shared interpretation must make Socrates Mortal. The new checks prove
this consequence and establish consistency on the mapped axioms.
Reading only the root loses the subclass axiom.

## Specification

These definitions concern the 11 December 2012 Recommendations. They
are a project formalisation. The cited W3C text is authoritative.

```lean
import L4Factoidal.OWL.Spec
open L4Factoidal.OWL.Mapping L4Factoidal.OWL.DS

#check Index.allDecl_iff
#check Index.Linked.identities
#check Index.Linked.model_iff
#check RdfInput.restrictions_iff
#check RdfInput.profile_iff
#check RdfInput.checker_iff
#check RdfInput.rl_rdf_iff
#check RdfInput.rl_direct_iff
#check subsumed_iff_entails
#check instance_iff_entails
#check SubProperty.iff_entails
#check anonymous_nominal
```

* [MappingFamily][family] specifies [canonical parsing][syntax], CP 1–5,
  for an all-RDF closure. Membership in a graph is a predicate on
  triples. The relation keeps the retrieval IRI, the identity of a
  document and the ontology IRI distinct. An ontology imports another
  via one or more steps. Its imports closure also includes itself.
  Only its own closure supplies declarations, along with the built-ins.
* [MappingFamilySemantics][link] relates the mapped objects to a
  structural family whose anonymous individuals are standardised apart.
  One interpretation must model the whole axiom closure. A local model
  per source with unrelated meanings for names would be insufficient.
* [MappingConformance][conformance] connects those relations to
  [Conformance §§2.1–2.2.1][conf]. `RdfInput` fixes retrieval, document
  identity and the RDF/XML syntax judgement. Language membership is
  independent of any one reader's success. `admits` quantifies over
  matching derivations. A single family must satisfy the requested
  conditions. CP 6 requires the source and closure checks at every
  reachable ontology. Each profile adds its own syntax, annotation and
  global conditions. The EL range condition is on the axiom closure.
* [DirectConsequences][consequences] derives consequences of
  [Direct Semantics Tables 5, 6 and 10][ds] for arbitrary sets of axioms.
  Class subsumption and instance checking agree with entailment of
  the corresponding axiom for expressions in scope without anonymous
  individuals. A model of a conclusion can reassign those individuals.
  Consider the singleton class containing an anonymous individual.
  It can always be made to contain a given named individual by choosing
  that assignment. The current assignment can place it elsewhere.
  `anonymous_nominal` proves this distinction, independently of DL
  grammar restrictions. `SubProperty.iff_entails` applies to a single
  object property expression on the left, including an inverse.

Under the RDF/XML judgement, the input conditions of the five
entailment checker classes are as follows.

| Checker | RDF-Based Semantics | Direct Semantics |
|---|---|---|
| Full | Full | DL |
| DL | DL | DL |
| EL | EL | EL |
| QL | QL | QL |
| RL | Full | DL |

The RL input class does not certify RL membership. Tool support
and resource limits are separate questions. [ConformanceSpec][versions] distinguishes 2004,
2009 and 2012, including the separate 2004 Lite language. Its checker
clauses and this mapping concern 2012. Uniform coverage of all editions,
profiles, datatype maps, syntaxes and implementation options remains open.

## What the finite client proves

[Resolve.read][reader] accepts a start IRI, lookup and loader, a bound
on distinct documents and a bound on include pairs per document.
The lookup can specify aliases. Fetching, parsing RDF/XML bytes, the
initial blank-node scopes and the provenance of the retrieval results
are caller obligations. A successful result contains Lean proofs.

1. [Inspect][inspect] enumerates each finite graph in a fixed order.
   [Include.expand][includes] processes each subject and target IRI
   pair once, including requests introduced by earlier merges. Under
   [Mapping §3.1.1][mapping] a headerless target contributes a fresh
   copy of its triples. The triggering triple is removed. A target with
   an ontology header stays separate. A failed lookup cannot stand
   for an empty graph.
2. [Fresh copies][fresh] use an injective renaming disjoint from the
   local base. The document key distinguishes copies in different
   parents. [Apartness][apart] is checked over the returned family,
   including nested occurrences. If caller-supplied scopes clash the
   reader refuses the family. It does not infer an inconsistency.
3. [Reach.closure_iff][reach] specifies the exact traversal bound.
   All reachable keys have to pass inspection, even in a cycle.
   [Declaration enumeration][declarations] covers ordinary and reified
   declarations. `Table.scope` proves equality with each document's
   imported declarations. A child cannot borrow a declaration from a
   parent solely because the parent requested it.
4. Each source is populated separately by [Checked.populate][populate].
   `Result.linked` connects that family to the specification.
   [Result.dl and Result.profile][membership] require the RDF/XML fact
   and the relevant structural conditions. Population supplies neither.
   A failed finite search cannot exclude another mapping derivation.
5. Only the logical client [projects][direct] the family to an
   enumeration of the written axioms. `logical_eq` proves set equality
   with the axiom closure. `logical_ids` proves equality after applying
   structural identities. `Direct.family_consistency` and
   `Direct.family_entailment` give the model-theoretic reading of
   definite answers subject to the vocabulary and datatype premises.
6. [Inheritance.check][inheritance] is a sufficient positive test for
   named class and object property links. Equivalence supplies both
   directions. The two relations stay separate even with the same IRI.
   An assertion can use a path from its class or property. The object
   and subject positions stay fixed. A missing path leaves the result
   open. This test does not infer from chains or inverse properties.

The specification imports none of these clients. The [family tests][tests]
include cycles, aliasing, reversed declaration dependencies, missing
lookups and loads, resource limits, shared headerless documents,
colliding anonymous individuals and unreachable bad documents.

## Catalogue observations

[OwlMappingReview][harness] retains the [standalone results][previous].
The family stream uses the same checked graph result when no import
predicate occurs. Otherwise it supplies the root under the case IRI
and only the RDF/XML wrappers linked to that test. Auxiliary retrieval
keys are the exact imported ontology IRIs supplied in [all.rdf][cases].
The adapter guesses no aliases from ontology names, file extensions or
XML base IRIs. It scopes blank labels separately, limits include
processing to 256 pairs per document and uses one key per available
document. The reasoner receives the written axioms. Expected answers
are used only for scoring.

The [independent XML audit][audit] checks 14 distinct linked wrappers
with two identical repeated descriptions. It checks normative syntax,
document roles, counts, retrieval targets, evidence kinds and answer
polarity. A wrapper alone does not initiate an import, as in
`WebOnt-imports-002`. The 14 input roles containing imports have five
successful mappings. The axiom counts below are measured on the logical projection. Repeated written
occurrences count in the measurement. Logical membership is set-based.

| WebOnt input | Documents in closure including root | Written axioms |
|---|---:|---:|
| imports-005 | 2 | 3 |
| imports-006 | 2 | 2 |
| imports-007 | 2 | 4 |
| imports-011 premise | 2 | 4 |
| imports-013 | 1 | 1 |

In `013` the headerless target contributes the only axiom. Nine inputs
remain outside the reader. Seven stop at header analysis, including
three Wine and Food inputs. The Wine example has another explicitly
typed ontology under `owl:priorVersion`. The adapter also lacks an
explicit alias for some back references in these fixtures. The reader
leaves a residual after including the graph in `004`. In `014` the
request ends in `imports014.rdf` and the supplied location ends in
`imports014`. These are client diagnostics. They do not determine
whether a document belongs to a W3C language.

## Results and limits

The new stream mapped **392 of 692** normative RDF/XML case-role
inputs. These are 387 standalone inputs and five with imports or
includes. Exactly one input failed RDF/XML parsing. The standalone
audit is unchanged from `06d0fdd3`, including the same 160 answers.
Scores count one task per case IRI and task kind. Do not sum the rows.

| Direct DL input path | Correct | Unknown | Wrong | Approved correct |
|---|---:|---:|---:|---:|
| Public atomic API | 45 | 366 | 0 | 36/350 |
| Standalone checked mapping | 160 | 251 | 0 | 140/350 |
| Family mapping with named inheritance | 169 | 242 | 0 | 149/350 |

All nine gains are Approved. Two are the consistency and entailment
tasks in `WebOnt-imports-011`. Seven positive entailments use equivalent
classes or properties in `WebOnt-Ontology-001` and cases 001–003 of
each of `WebOnt-equivalentClass` and `WebOnt-equivalentProperty`.
All previous definite answers kept their evidence. The new total
contains 126 consistency, 12 inconsistency, 29 positive entailment
and two negative entailment results. Of these, 161 hold for arbitrary
datatype maps under the stated scope assumptions. Eight require the
[additional datatype laws][previous].

The required inputs mapped for 365 of 411 tasks. Of the **242 unknown**
tasks, 196 already have mapped inputs. Another 26 lack normative
RDF/XML, 17 lack a mapped premise and three lack a mapped goal.
The main gap on this path is now reasoning on mapped inputs. The
[Functional-Style selection](20261214-owl-structural-results.md)
covers 103 overlapping tasks and returned 103 matches under its own
assumptions.

The **strict compatibility check still fails**. The experimental Direct
runner matches 410/411 labels, including 350/350 Approved. Of the
Approved matches, 178 lack a required model. The [909 disagreement](20261214-owl-direct-909.md)
remains. The native RDF-Based results are 203/699, or 266/699 in
balanced mode. The separate RL selection matches 126/126. Profile
identification, RDF-Based coverage and complete model evidence remain
open. Fixture agreement cannot establish completeness of a decision
procedure.

All 996 cases in the selected RDF, SPARQL, OWL RL and SHACL suites
passed. The 353 SPARQL Query cases ran through both evaluators and
count once. This selection overlaps the OWL results above. The
catalogue audit suites passed all 29 tests.

The 2012 CLI controls, checked API, species, capability and profile
probes were repeated. The four probe logs and exit codes match the
previous run byte for byte. The strict and regression scores reuse the
previous native logs after verifying the probe hash, inputs and scorer.
The structural and family reviews were run afresh. The final additional
checker membership theorems were built separately. The dependency
guard rejected 153 deliberate imports of clients or tests. All new
modules are reachable. The repository check for unreachable modules
still reports the same 30 earlier files.

## Reproduction

From `formal/lean4`, with the pinned test submodules available, run

```sh
bash ../../tools/check-w3c-semantics.sh > /tmp/w3c.log 2>&1
python3 ../../tools/owl-family-audit.py --log /tmp/w3c.log --json
python3 ../../tools/test-owl-family-audit.py -v
python3 ../../tools/test-owl-catalogue-audit.py -v
```

The native compatibility check has a different scope and takes longer.
It returns 1 while the full compatibility target remains unmet.

```sh
lake build l4owl-probe
python3 ../../tools/check-owl-compatibility.py --jobs 1 --output-dir /tmp/owl-full
```

[syntax]: https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Canonical_Parsing_of_OWL_2_Ontologies
[mapping]: https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/
[conf]: https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/
[ds]: https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/
[cases]: ../third_party/testing/owl/all.rdf
[previous]: 20261214-owl-rdf-mapping.md
[audit]: ../tools/owl-family-audit.py
[harness]: ../formal/lean4/Harness/OwlMappingReview.lean
[family]: ../formal/lean4/L4Factoidal/OWL/MappingFamily.lean
[link]: ../formal/lean4/L4Factoidal/OWL/MappingFamilySemantics.lean
[conformance]: ../formal/lean4/L4Factoidal/OWL/MappingConformance.lean
[consequences]: ../formal/lean4/L4Factoidal/OWL/DirectConsequences.lean
[versions]: ../formal/lean4/L4Factoidal/OWL/ConformanceSpec.lean
[reader]: ../formal/lean4/L4Factoidal/OWL/MappingResolveCheck.lean
[inspect]: ../formal/lean4/L4Factoidal/OWL/MappingResolve.lean
[includes]: ../formal/lean4/L4Factoidal/OWL/MappingIncludeCheck.lean
[fresh]: ../formal/lean4/L4Factoidal/OWL/MappingFreshCheck.lean
[apart]: ../formal/lean4/L4Factoidal/OWL/MappingApartCheck.lean
[reach]: ../formal/lean4/L4Factoidal/OWL/MappingReach.lean
[declarations]: ../formal/lean4/L4Factoidal/OWL/MappingDeclEnumeration.lean
[populate]: ../formal/lean4/L4Factoidal/OWL/MappingChecked.lean
[membership]: ../formal/lean4/L4Factoidal/OWL/MappingResolveConformance.lean
[direct]: ../formal/lean4/L4Factoidal/OWL/MappingResolveDirect.lean
[inheritance]: ../formal/lean4/L4Factoidal/OWL/MappingInheritanceCheck.lean
[tests]: ../formal/lean4/L4Factoidal/OWL/MappingResolveTests.lean
