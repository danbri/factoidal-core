# From an RDF graph to an OWL 2 ontology, 14 December 2026

**The reverse mapping now has its own mathematical definition.** It is
possible to ask whether a given graph can produce a given structural
ontology without importing a reader, reasoner, editor, byte parser or
fixture. This is a formal reading of the [2012 Recommendation, §3][rec].
No W3C endorsement or complete conformance is implied.

## Reviewing the definition

```lean
import L4Factoidal.OWL.Spec
open L4Factoidal.OWL.Mapping
#check Maps
#check Parses.fixedHeader
#check Expressions.Run.extendsMap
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

The arguments include the result of augmented retrieval and the union
of declarations from the imported documents. They are independent
obligations of [canonical parsing][cp]. An implementation must justify
those arguments. A failed retrieval retains the import. It does not
supply a model of an empty ontology.

| Clause | Definition | What to review |
|---|---|---|
| §3.1.1 | [Includes][includes] | A headerless include is merged with fresh blank nodes. A visited pair consists of an ontology node and a document IRI. |
| Table 3 | [ListPattern][lists], [Sequence][sequence] | A match reaches `rdf:nil` through distinct cells. Exact list triples are consumed. `SeparateLists` rules out intersecting alternative matches. |
| Tables 4–9 | [Header][header], [Declarations][declarations] | A unique maximal header precedes compatibility rewrites. Table 6 reaches a fixed point. Declarations remain available as axioms. Class and datatype assignments are exclusive, as are the three property roles. |
| Table 10 | [ANN.Run][ann] | Nested annotations are collected before their parent. An ordinary annotation cannot pre-empt a matching frame. Each step removes its triples. |
| Tables 11–15 | [Expressions.Run][expr], [data][data], [classes][classes] | Extend only the specified map at a blank node. Every step preserves existing bindings and checks exclusions. Stop at exhaustion. Cardinalities use numeric values. `hasSelf` has a specified literal. |
| Tables 16–18 | [Axioms.Run][axioms], [Binary][binary], [Compound and Legacy][compound] | Annotated productions have global priority. Four productions use the carrier itself. Other annotated axioms consume an `owl:Axiom` frame. Table 18 comes last and must leave an empty graph. |

In particular, `Derivation.accounted` relates every triple left after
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

## Three separate clients

1. [NamedCheck][checked] verifies a standalone fragment. It admits no
   imports. After header and annotation processing, the residual graph
   must have IRI subjects and each remaining triple must have a
   [single-triple Table 16 witness][bincheck]. Blank-node headers,
   annotation values, subjects of collected annotations and nested
   annotations can occur before this restriction applies. Blank-node
   objects can occur in the residual. `read_sound` proves that every
   returned document denotes a result of `Maps`. See the kernel proof
   [class_membership][tests] on two enumerations of the same graph.
2. [Document][candidate] retains a larger set of candidate ontologies.
   It reuses the older, bounded [expression reader][old]. There are
   proofs for preparation, list checks, coverage of selected frames,
   annotation attachment and assertion extraction. Repeated or
   conflicting frame bindings and unresolved annotation triples can
   make the read fail. A successful candidate lacks a proof of all
   expression and axiom matches and final consumption. In particular,
   refusing a candidate does not establish a negative DL judgement.
3. [DirectCheck][direct] applies existing sound, partial structural
   checkers to documents. `consistency_sound` and `entailment_sound`
   combine the first client's graph derivations with the answer for
   their written axioms. They require the stated vocabulary scope and
   any datatype laws named by the evidence. The imported document set
   is empty. A separate [preservation result][decorate] shows that
   adding annotations and annotation assertions to fixed logical
   bodies preserves Direct satisfaction and entailment. It gives no
   licence to drop annotations before checking DL syntax or profiles.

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
| `NamedCheck.read` | 132 | 560 | Complete derivation of `Maps` for the parsed graph |

The 304 include one RDF/XML parse failure, 277 absent or ambiguous
headers, 14 documents needing import or include resolution and
12 other mapping refusals. For example, the [three-way equivalence][trio]
has two reified main triples but no class declarations for its three
names. The candidate reader fails on the missing class assignments.
A refusal says what the client could establish, without assigning a
DL species to that input.

The 388 candidates contain three ontology annotations, 67 assertion
axioms, 17 annotations directly attached to axioms and four nested
children. These count structural positions. Some header annotations
also yield assertion axioms. The [separate inventory][inventory] counts
source triples instead. The old reader returned zero in these positions.
All three annotation-only EL and QL disagreements identified in that
inventory reproduce on the broader candidates. The proved fragment
also maps [WebOnt-backwardCompatibleWith-002][compat] and preserves
its anonymous subject. That subject conflicts with two Approved
profile labels. No label was edited. The reported profile vectors
test annotation positions alone. They do not replace the
[full profile measurements][profiles].

### Direct DL reasoning

The comparison retains all 411 tasks selected by Direct semantics and
DL species, including missing or unsupported inputs. It joins on the
original case IRI and task kind. No label or test identifier is passed
to the mapping or reasoning clients.

| Path | Correct | Unknown | Wrong | Correct on 350 Approved tasks |
|---|---:|---:|---:|---:|
| Existing checked atomic API | 45 | 366 | 0 | 36 |
| Mapped structural documents | 60 | 351 | 0 | 53 |

The second row has all required mappings for 78 tasks. Of those, 18
are undecided by the reasoner. Among the other 333 tasks, 26 lack
normative RDF/XML, six need imports, 286 have a premise outside the
mapping fragment and 15 lack a mapped goal. The 60 answers comprise 49 consistency
results, four inconsistency results and seven positive entailments.
All use general structural evidence. No negative entailment in this
selection has been established. There are 27 tasks answered by both
paths, 33 answered only through the mapping and 18 answered only by
the atomic API. Their starting assumptions differ. The counts do not
constitute one decision procedure.

The [103 Functional-Style results][fs] have a different input selection.
The experimental DL runner matches 410/411 labels, including 350/350
Approved. Among those Approved matches, 178 lack a required model.
The [909 analysis][dispute] concerns the single remaining disagreement.
The experimental scores, profile agreement and regression floors do
not certify 100% compatibility.

## Reproduction

Run Lean and the following scripts with `formal/lean4` as the working
directory. A complete regression run includes the mapping measurement.

```sh
lake build L4Factoidal.SemanticsImports L4Factoidal.OWL.MappingDirectTests \
  L4Factoidal.OWL.MappingDocumentTests Harness.OwlProbe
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
check is strict by default and still exits 1. Two RDF-based tasks
reached the closure time limit in a parallel run. Repeating that job
with the same probe and options produced zero limit hits. Its complete
results meet the regression floors and still leave gaps.

The standard regression run passed 996 selected cases, counting the
353 SPARQL queries once across two evaluators. The OWL RL selection
accounts for 126 of those matches. Its diagnostics still identify 60
consistency or negative matches without a required model. The additional
mapping audit checked 692 document records and 411 task records. The 22
Python catalogue tests include deliberately malformed records. The import boundary
rejected 110 attempts to import clients or tests. Lean hygiene and the
registry audit passed. The separate reachability check still reports the
same 30 previously unbuilt modules. All new mapping modules are reached.

## Remaining obligations

The next mapping proofs need blank-node expression and axiom
productions, consumption of reification and list structures, and
closure-wide typing from a justified import resolution. They must keep
the graph-to-ontology theorem separate from DL eligibility, profile
conditions and reasoning. The inverse direction in [§2][rec] also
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
[checked]: ../formal/lean4/L4Factoidal/OWL/MappingNamedCheck.lean
[bincheck]: ../formal/lean4/L4Factoidal/OWL/MappingBinaryCheck.lean
[tests]: ../formal/lean4/L4Factoidal/OWL/MappingNamedTests.lean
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
