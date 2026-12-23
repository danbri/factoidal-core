# From an RDF graph to an OWL 2 ontology, 14 December 2026

**The reverse mapping now has its own mathematical definition.** It is
possible to ask whether a given graph can produce a given structural
ontology without importing a reader, reasoner, editor, byte parser or
fixture. This is a formal reading of the [2012 Recommendation, §3][rec].
No W3C endorsement or complete conformance is implied.

The [family measurement](20261214-owl-imports.md) adds import and
include processing and additional entailment checks. This page records
the standalone measurements for comparison.

## Reviewing the definition

```lean
import L4Factoidal.OWL.Spec
open L4Factoidal.OWL.Mapping
#check Maps
#check Parses.fixedHeader
#check Index.allDecl_iff
#check Index.Populated.requires
#check Index.Linked.dl_iff
#check Index.Linked.profile_iff
#check Index.Linked.model_iff
#check Expressions.Run.extendsMap
#check Expressions.Run.accounted
#check Axioms.Next.priority
#check Derivation.accounted
```

[MappingSpec][spec] separates a document's graph before includes
(`Maps`) from the graph after includes (`Parses`). The graph is a
predicate on triples. A duplicate has no effect and no ordering is
available. The result uses sets of structural identities for axioms
and annotations. An ordered property chain still has positions, and
the same property can occur twice. Source blank-node identity is
relative to the graph's scope.

### Imports and declaration scope

For a single graph, `Maps` takes augmented retrieval and the imported
declarations as arguments. [MappingFamily][family] specifies the
relationships among those arguments for a finite family of RDF
documents under [canonical parsing][cp], CP 1–5. Multiple IRIs may
resolve to one document. All requested IRIs must resolve consistently
with retrieval. Headerless includes are processed before extracting
imports. A failed retrieval leaves the import in the graph and prevents
successful population of a family that requires it.

`Index.allDecl_iff` proves that the declarations available to a document
are exactly those extracted from its own imports closure, plus the
built-ins. The document itself always contributes. A cycle can lead
back to its starting document. Sibling documents and unrelated documents
contribute nothing merely by being retrieved. `Index.Populated.closure`
proves that the resulting structural documents have the same imports
closure. [Controls][familytests] exercise a cycle, one unreachable
document and a missing resolution. The family relation leaves CP 6,
structural validity, DL restrictions and profile membership to separate
judgements. It does not cover mixed-syntax import closures.

### From structural identities to semantics

[MappingFamilySemantics][link] relates the mapped results to a
`Struct.DL.Family` of written axioms. `Index.Linked` requires the same
structural identities, the same resolutions on reachable imports and
a family with anonymous individuals standardised apart. The client
theorem `DirectCheck.linked` constructs that relation from successful
family population and the proof of separation.

* `Linked.identities` equates the axiom identities in the two closures.
* `Linked.dl_iff` discharges import resolution. The reference datatype
  names, source restrictions and closure restrictions still have to hold.
* `Linked.profile_iff` adds the local grammar and annotation restrictions
  for each reachable source. EL also constrains property-chain ranges
  over the whole closure.
* `Linked.model_iff` requires one shared Direct interpretation of all
  imported axioms, given the scope of the vocabulary. Separate models
  may disagree on the same name.

### Mapping clauses

| Clause | Definition | What to review |
|---|---|---|
| §3.1.1 | [Includes][includes] | A headerless include is merged with fresh blank nodes. A visited pair consists of an ontology node and a document IRI. |
| Table 3 | [ListPattern][lists], [Sequence][sequence] | A match reaches `rdf:nil` through distinct cells. Exact list triples are consumed. `SeparateLists` rules out intersecting alternative matches. |
| Tables 4–9 | [Header][header], [Declarations][declarations] | A unique maximal header precedes compatibility rewrites. Table 6 reaches a fixed point. Declarations remain available as axioms. Class and datatype assignments are exclusive, as are the three property roles. |
| Table 10 | [ANN.Run][ann] | Nested annotations are collected before their parent. An ordinary annotation cannot pre-empt a matching frame. Each step removes its triples. |
| Tables 11–15 | [Expressions.Run][expr], [data][data], [classes][classes] | Extend only the specified map at a blank node. Every step preserves existing bindings and checks exclusions. Stop at exhaustion. Cardinalities use numeric values. `hasSelf` has a specified literal. |
| Tables 16–18 | [Axioms.Run][axioms], [Binary][binary], [Compound and Legacy][compound] | Annotated productions have global priority. Four productions use the carrier itself. Other annotated axioms consume an `owl:Axiom` frame. Table 18 comes last and must leave an empty graph. |

`Expressions.Run.accounted` gives a production and a surviving binding
for every triple consumed by an expression. `Derivation.accounted`
relates every triple left after
expression parsing, including side triples, to a matched axiom present
in the result. A derivation witnesses one permitted sequence of
choices. There is no proof here of confluence, completeness of any
reader, or uniqueness of the final ontology. The header is unique
for a fixed graph after includes.

### Where the text needs care

* The graph carrier uses RDF 1.1 literals, excluding directional
  literals and triple terms. Historical syntax and datatype extensions
  require separate treatment. `NNInt` uses the standard numeric family.
  A syntactically matched restriction need not satisfy the structural
  arity or facet requirements. In particular Table 12 does not state
  the lower bound on facets that Structural §7.5 requires.
* A facet node may be repeated in an `owl:withRestrictions` list.
  With two positions for the same node and two available literal
  edges, selecting just the minimum twice would leave a larger
  match possible. `MaximalFacets` compares whole sets of triples
  on the remaining graph. [The counterexample][dataTests] proves
  that the smaller selection is forbidden.
* The input to Table 8 is retained. Recomputing the set of reification
  nodes after consumption would incorrectly promote annotations on the
  deleted nodes to assertions. §3.2.3 also asks for the header node's
  annotations. The literal §3.2.5 assertion rule includes that same
  node when outside RIND. `ANN.header_assertion` makes this consequence
  visible.
* In §2.3.1 an annotated annotation assertion may generate an
  `owl:Axiom` frame. In the reverse order Table 10 already consumes
  the property triple, and Table 16 lacks a general annotation assertion
  row. An orphaned frame cannot simply disappear. The tests distinguish
  this encoding from nested `owl:Annotation`. See the
  [inventory and example IRIs][inventory]. We have not stipulated a
  forward and reverse round-trip law.
* Table 3 concerns possible complete list matches. The separate
  graph-wide client also asks that all reserved list roots be readable,
  that every cell slot be accounted for and that a nonempty list have
  one use. Those stronger checks are sufficient conditions. The pure
  mapping still requires the actual consumption of all triples.

## Executable clients and proof obligations

1. [Checked.readGraph][checked] maps a standalone [finite set of
   triples][finite]. `Checked.read` adapts a parser's enumeration.
   `read_congr` proves exactly the same return value for **any** two
   enumerations of the same graph, even on failure. The [chosen
   order][order] is an implementation detail. It preserves blank
   labels within one scope. It does not canonicalise modulo blank-node
   renaming. The client now sorts cached keys before removing adjacent
   duplicates. `canonical_eq` proves equality to the previous result
   on every enumeration.
2. [NamedCheck][named] supplies a proved shortcut for a residual
   containing only IRI subjects and [single-triple matches][bincheck].
   Otherwise the [expression client][echeck] and [axiom client][acheck]
   run after checking the list conditions. Steps consume their entire
   patterns, including list cells and annotation frames, and decrease
   the number of remaining triples. No arbitrary depth bound is needed.
   `Checked.readGraph_sound` proves `Maps` for each success. [Controls][tests]
   include nested restrictions, repeated presentations, overlapping
   lists, annotations, legacy forms and unresolved triples.
3. `Checked.populate` accepts a graph after includes and an enumeration
   of imported declarations. `Checked.populated` connects successful
   reads across a family to the relation above. Its hypotheses require
   an analyzed family, the right graph and exact declaration set for
   each reachable document. [Resolve.read](20261214-owl-imports.md)
   now constructs these witnesses from a supplied lookup and graph loader.
4. [Document][candidate] retains the older bounded [expression reader][old]
   and returns candidates without a complete mapping derivation.
   The candidate and checked selections overlap. Neither contains the
   other. The verified reader also makes local choices. For example,
   it can decline competing annotations or a facet node with more
   literal edges than available positions. A refusal has no DL polarity.
5. [DirectCheck][direct] applies partial structural checkers to documents.
   `checked_consistency_sound` and `checked_entailment_sound` combine
   the standalone graph derivations with the answer for the written
   axioms. They require the stated vocabulary scope and any datatype
   laws named by the evidence. A separate [preservation result][decorate]
   shows that adding annotations and annotation assertions to fixed
   logical bodies preserves Direct satisfaction and entailment. It gives
   no licence to drop annotations before checking DL syntax or profiles.

The specification import graph contains none of these clients.
`L4Factoidal.SemanticsImports` checks every direct dependency on its
allowlist. The finite list representation in the clients is an
enumeration at the graph boundary. All full mapping claims here start
from the graph, after RDF/XML parsing. A semantic claim about one
returned document does not establish that every possible parse would
give the same answer.

## What the catalogue measures

[OwlMappingReview][harness] sends the same parsed inputs to the old
reader, the candidate reader and the proved fragment. It uses the
pinned 18 November 2009 test export as data for a 2012 target. That
does not establish 2009 compatibility. The [conformance definitions][versions]
distinguish editions and regimes. The reader makes no OWL 1, OWL 2
first edition, RDF-Based Semantics or RDF 1.2 conformance claim.

The inventory covers **692 normative RDF/XML inputs** across 466 of
the 489 cases. These are 459 premises, 203 conclusions, 23
non-conclusions and seven input ontologies. Each document is read
independently. The probe never copies declarations from a premise into a
goal, adds a header or switches syntax to rescue a failed mapping.

| Reader | Documents returned | Documents without a result | Meaning of a result |
|---|---:|---:|---|
| Existing `FromRdf.ontologyOfGraph` | 595 | 97 | Candidate logical bodies, omitting header and annotations |
| `Document.read` | 388 | 304 | Candidate with header, annotation and list checks |
| `Checked.read` | 387 | 305 | Complete derivation of `Maps` for the parsed graph |

The earlier named-subject reader at `cd3e212f` mapped 132 documents.
All 132 still map. The extended client maps 284 premises, 86 conclusions and 17
non-conclusions. It has 385 documents in common with the diagnostic
reader. It also maps the two premises `WebOnt-description-logic-501`
and `502` using the compatibility rules for named enumerations.
Three cases have only a candidate among these two readers.

| Premise | Why the checked reader declines |
|---|---|
| `owl2-rl-anonymous-individual` | A blank node is typed as `owl:NamedIndividual`. Table 16 requires an IRI for this declaration. |
| `RoleChainViolationLumen` | There is a separate `owl:ObjectProperty` type triple on an anonymous inverse property. Table 11 consumes the inverse edge. It does not consume that type triple. |
| `WebOnt-oneOf-004` | Seven list cells with literal first members have explicit `rdf:List` types. The original reading of the last row of Table 5 restricts `y` to IRIs or blank nodes. The literal cells keep their type triples. |

Section 1 defines `x` and `xlt` but leaves the sort of `y` implicit.
The [comparison of Table 5 readings](20261222-owl-mapping-readings.md)
also checks the broader interpretation against the OWL 1 translation
of a sequence of literals.

The diagnostic reader’s 304 refusals include one RDF/XML parse failure, 277 absent or ambiguous
headers, 14 documents needing import or include resolution and
12 other mapping refusals. For example, the [three-way equivalence][trio]
has two reified main triples but no class declarations for its three
names. The candidate reader fails on the missing class assignments.
A refusal says what the client could establish, without assigning a
DL species to that input.

The 387 checked results contain two ontology annotations, 53 annotation
assertion axioms, 17 annotations directly attached to axioms and four
nested children. The 388 candidates have corresponding counts of
three, 67, 17 and four. These count structural positions. Some header annotations
also yield assertion axioms. The [separate inventory][inventory] counts
source triples instead. The old reader returned zero in these positions.
All three annotation-only EL and QL disagreements identified in that
inventory reproduce on the diagnostic candidates. The proved fragment
also maps [WebOnt-backwardCompatibleWith-002][compat] and preserves
its anonymous subject. That subject conflicts with two Approved
profile labels. No label was edited. The reported profile vectors
test annotation positions alone. They do not replace the
[full profile measurements][profiles].

### Direct DL reasoning

The comparison retains all 411 tasks selected by Direct semantics and
DL species, including missing or unsupported inputs. It joins on the
original case IRI and task kind. In these standalone runs the readers
and reasoners receive no test identifier or expected label. The separate
family fixture adapter uses the case IRI as the root document key.

| Path | Correct | Unknown | Wrong | Correct on 350 Approved tasks |
|---|---:|---:|---:|---:|
| Existing checked atomic API | 45 | 366 | 0 | 36 |
| Mapped structural documents | 160 | 251 | 0 | 140 |

The second row has all required mappings for 363 tasks, including
315 Approved. The earlier named-subject reader mapped the inputs for
78 tasks and supported 60 answers. All 60 remain correct. The new results break down as follows.

| Outcome | Tasks |
|---|---:|
| Consistency established | 125 |
| Inconsistency established | 12 |
| Positive entailment established | 21 |
| Negative entailment established | 2 |
| Mapped but undecided | 203 |
| No normative RDF/XML | 26 |
| Requires imports | 6 |
| Unmapped premise | 13 |
| Unmapped goal | 3 |
| Total | 411 |

Of the 160 answers, 152 have general structural evidence. Eight require
additional datatype assumptions, covering the real family (3),
string and plain literal values (2), disjoint families (1), reference
floating-point semantics (1) and time instants (1). The scope premises
on the structural results still apply. There are 34 tasks answered by
both paths, 126 only through the mapping and 11 only by the atomic API.
Their starting assumptions differ. The counts do not constitute one
decision procedure.

The [103 Functional-Style results][fs] have a different input selection.
The experimental DL runner matches 410/411 labels, including 350/350
Approved. Among those Approved matches, 178 lack a required model.
The [909 analysis][dispute] concerns the single remaining disagreement.
The dedicated model replay now checks both readers, including all 38
structural axioms returned by the checked mapping. That separate model
does not change the original label or enter the score.
The experimental scores, profile agreement and regression floors do
not certify 100% compatibility.

## Reproduction

Run Lean and the following scripts with `formal/lean4` as the working
directory. A complete regression run includes the mapping measurement.

```sh
lake build L4Factoidal.SemanticsImports L4Factoidal.OWL.MappingDirectTests \
  L4Factoidal.OWL.MappingCheckedTests L4Factoidal.OWL.MappingFamilyTests \
  L4Factoidal.OWL.MappingDocumentTests L4Factoidal.OWL.NominalWitnessTests Harness.OwlProbe
lake env lean Harness/OwlDirectModelReview.lean
lake env lean Harness/OwlMappingReview.lean > /tmp/owl-mapping.log
python3 ../../tools/owl-catalogue-audit.py --mapping-log /tmp/owl-mapping.log --json
python3 ../../tools/test-owl-catalogue-audit.py -v
bash ../../tools/check-w3c-semantics.sh
lake build l4owl-probe
python3 ../../tools/check-owl-compatibility.py --output-dir /tmp/owl-compatibility --jobs 1
```

The [independent audit][audit] enumerates the XML roles and task keys,
checks for omissions, duplications and altered polarities, checks the
kind of evidence and recomputes the scores. The native compatibility
check is strict by default and still exits 1. We re-scored the previous
native logs after verifying an identical probe SHA-256, unchanged
fixtures and identical audit code. The standalone mapping and structural
measurements were run afresh. In the original native run, two RDF-based tasks
reached the closure time limit in a parallel run. Repeating that job
with the same probe and options produced zero limit hits. Its complete
results meet the regression floors and still leave gaps.

The standard regression run passed 996 selected cases, counting the
353 SPARQL queries once across two evaluators. The OWL RL selection
accounts for 126 of those matches. Its diagnostics still identify 60
consistency or negative matches without a required model. The additional
mapping audit checked 692 document records and 411 task records. The 22
Python catalogue tests include deliberately malformed records. The import boundary
rejected 135 attempts to import clients or tests. Lean hygiene and the
registry audit passed. The separate reachability check still reports the
same 30 previously unbuilt modules. All new mapping modules are reached.

## Remaining obligations

The [family client](20261214-owl-imports.md) now verifies include
processing, fresh copies, traversal and imported declarations against
the supplied retrieval results. Agreement with external document
locations and augmented retrieval is still a caller obligation. The graph-to-ontology theorem is separate from DL eligibility,
profile conditions and reasoning. A parser refinement is also needed
between RDF/XML bytes and the input graph. The inverse direction in [§2][rec] also
needs an independent relation and a precise treatment of permitted
round trips. The finite forward builder is an implementation.

[rec]: https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/
[cp]: https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Canonical_Parsing_of_OWL_2_Ontologies
[spec]: ../formal/lean4/L4Factoidal/OWL/MappingSpec.lean
[includes]: ../formal/lean4/L4Factoidal/OWL/MappingIncludes.lean
[lists]: ../formal/lean4/L4Factoidal/OWL/MappingList.lean
[sequence]: ../formal/lean4/L4Factoidal/OWL/MappingSequence.lean
[header]: ../formal/lean4/L4Factoidal/OWL/MappingHeader.lean
[declarations]: ../formal/lean4/L4Factoidal/OWL/MappingDeclarations.lean
[ann]: ../formal/lean4/L4Factoidal/OWL/MappingAnnotations.lean
[expr]: ../formal/lean4/L4Factoidal/OWL/MappingExpressions.lean
[data]: ../formal/lean4/L4Factoidal/OWL/MappingDataExpressions.lean
[classes]: ../formal/lean4/L4Factoidal/OWL/MappingClassExpressions.lean
[axioms]: ../formal/lean4/L4Factoidal/OWL/MappingAxioms.lean
[binary]: ../formal/lean4/L4Factoidal/OWL/MappingBinaryAxioms.lean
[compound]: ../formal/lean4/L4Factoidal/OWL/MappingCompoundAxioms.lean
[link]: ../formal/lean4/L4Factoidal/OWL/MappingFamilySemantics.lean
[family]: ../formal/lean4/L4Factoidal/OWL/MappingFamily.lean
[familytests]: ../formal/lean4/L4Factoidal/OWL/MappingFamilyTests.lean
[dataTests]: ../formal/lean4/L4Factoidal/OWL/MappingDataTests.lean
[finite]: ../formal/lean4/L4Factoidal/RDF/FiniteGraph.lean
[order]: ../formal/lean4/L4Factoidal/OWL/MappingPresentation.lean
[checked]: ../formal/lean4/L4Factoidal/OWL/MappingChecked.lean
[named]: ../formal/lean4/L4Factoidal/OWL/MappingNamedCheck.lean
[echeck]: ../formal/lean4/L4Factoidal/OWL/MappingExpressionCheck.lean
[acheck]: ../formal/lean4/L4Factoidal/OWL/MappingAxiomRunCheck.lean
[bincheck]: ../formal/lean4/L4Factoidal/OWL/MappingBinaryCheck.lean
[tests]: ../formal/lean4/L4Factoidal/OWL/MappingCheckedTests.lean
[candidate]: ../formal/lean4/L4Factoidal/OWL/MappingDocument.lean
[old]: ../formal/lean4/L4Factoidal/OWL/StructureFromRdf.lean
[direct]: ../formal/lean4/L4Factoidal/OWL/MappingDirectCheck.lean
[decorate]: ../formal/lean4/L4Factoidal/OWL/MappingDecoration.lean
[harness]: ../formal/lean4/Harness/OwlMappingReview.lean
[audit]: ../tools/owl-catalogue-audit.py
[versions]: ../formal/lean4/L4Factoidal/OWL/ConformanceSpec.lean
[trio]: ../third_party/testing/owl/all.rdf#L1976
[compat]: ../third_party/testing/owl/all.rdf#L17953
[inventory]: 20261214-owl-rdf-annotation-inventory.md
[profiles]: 20261214-owl-profile-semantics.md
[fs]: 20261214-owl-structural-results.md
[dispute]: 20261214-owl-direct-909.md
