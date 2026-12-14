# OWL 2 RDF annotation inventory, 14 December 2026

The supplied RDF/XML contains **100 recognised annotation property triples
across 43 inputs from 35 cases**, counting each triple once per input.
Four have an unambiguous ontology header as their subject.
Ten carry annotations on `owl:Axiom`
nodes and eight on the special axiom nodes listed below. No supplied
case exercises an annotated `AnnotationAssertion` axiom. The similar
looking cases exercise annotations on an ontology, a negative assertion
or another kind of axiom.

The clearest profile consequence is
[WebOnt-backwardCompatibleWith-002](../third_party/testing/owl/all.rdf#L17953).
EL and QL exclude its anonymous annotation subject. Preserving this
assertion exposes two additional disagreements with the Approved labels.
The inventory gives no justification for making an exception.

## Input and counting method

I used the same [all.rdf](../third_party/testing/owl/all.rdf) export as
the [profile audit](20261214-owl-profile-discrepancies.md), with 489
cases. A temporary Lean client called [OwlProbe.readCatalog and
parseDoc][probe] per normative case input, using the case IRI as the base.
It also called [FS.parseOntology][fs] and [Ontology.toGraph][forward]
separately. The tallies below come from those graphs, independently of
the annotation decisions of the reverse mapper. No fallback graph
replaced missing RDF/XML. The case metadata and the outer catalogue's
negative property assertions stay outside the input graphs.

| Normative sources per case | Cases |
|---|---:|
| RDF/XML alone | 406 |
| Functional Syntax alone | 23 |
| Both | 60 |

| Case input role | RDF/XML supplied | RDF/XML parsed | Functional Syntax supplied and parsed |
|---|---:|---:|---:|
| Premise | 459 | 458 | 83 |
| Conclusion | 203 | 203 | 18 |
| Non-conclusion | 23 | 23 | 2 |
| Unqualified input on the test | 7 | 7 | 0 |
| Total | 692 | 691 | 103 |

[FS2RDF-literals-ar](../third_party/testing/owl/all.rdf#L2056) fails the
RDF/XML reader. Its [property element](../third_party/testing/owl/all.rdf#L2117)
has an `rdf:datatype` and element content. Its source text also contains
an `owl:Axiom` on a datatype property declaration and its Functional Syntax
has an annotated declaration. Neither fact supplies a parsed RDF/XML graph.

For each parsed graph I formed a set of triples retaining the term kind,
complete IRI, document-local blank node, literal lexical form, datatype,
language and direction. The 25,597 RDF/XML triple occurrences give 22,839
triples summed across the separate sets. There are repetitions in 147
inputs. **No** recognised annotation property triple, reification field
or reified main triple is repeated within its graph. Equal triples in
different documents count separately.

The 16 import-wrapper occurrences give 14 distinct wrappers, all parsed
using their document IRIs. I checked repeated copies for set equality.
Only the two wine and food wrappers contribute annotation property
triples, seven and one respectively. Both occur twice. This is eight
triples per distinct-wrapper inventory, separate from the case input
counts. Including available imported declarations added no new annotation
property uses in the case graphs. I kept the roots and their blank nodes
separate throughout. See [Mapping §3.1][headers] and [Structural §3.6][cp].

## What the graph shapes establish

The recognition set consists of the nine built-in properties in
[Structural §5.5][builtins] plus declarations in the input and its
available imports, following [Mapping Tables 6–9][decl]. I found 26
explicit `owl:AnnotationProperty` declarations, nine of built-ins and 17
of nine distinct custom properties. No property in this set also had an
explicit object or data property declaration in the same case graph.
There were no explicit `owl:OntologyProperty`, `owl:DeprecatedClass` or
`owl:DeprecatedProperty` typings in those graphs. `owl:imports` and
`owl:versionIRI` have header roles. Neither belongs to those nine
built-ins.

I grouped each recognised triple by subject. Document counts overlap.
The last column counts triples. This is a classification of candidate
positions before checking the entire DL mapping.

| Subject in supplied RDF/XML | Inputs | Triples |
|---|---:|---:|
| Outside the reification set and outside ontology nodes | 28 | 69 |
| Unambiguous ontology header | 4 | 4 |
| Ontology node with two possible headers | 2 | 5 |
| `owl:Axiom` | 8 | 10 |
| `owl:Annotation` | 2 | 4 |
| `owl:NegativePropertyAssertion` | 1 | 6 |
| `owl:AllDifferent` | 1 | 1 |
| `owl:AllDisjointClasses` | 1 | 1 |
| `owl:AllDisjointProperties` | 0 | 0 |
| Total after grouping within each input | 43 | 100 |

There are 85 built-in and 15 custom property uses. The objects are 91
strings represented by the RDF reader as `xsd:string`, two tagged strings
(`en`, `fr`), six IRIs and one blank node. This count uses the reader's
RDF terms. It does not recover whether an untagged source literal had an
explicit datatype. [WebOnt-miscellaneous-001](../third_party/testing/owl/all.rdf#L50724)
has two different comments on one subject and two labels, `wine` and
`vin`, on another. All four survive set conversion. Selecting the first
object per subject and property loses data.

The profile identification subset accounts for 97 triples in 40 inputs
from 32 cases. The three others are the two headerless inputs and
`WebOnt-backwardCompatibleWith-001` described below. A property
declaration or range can also occur without an annotation property
triple. For instance, `WebOnt-AnnotationProperty-004` sets a range on
an annotation property. Its predicate there is `rdfs:range`.

### Ontology annotations and assertion candidates

[Table 4][headers] requires a unique header match. Four recognised
triples on unique headers occur in `New-Feature-AnnotationAnnotations-001`,
`RoleChainViolationLumen`, `WebOnt-description-logic-035` and
`WebOnt-miscellaneous-002`. Each header is an IRI.
[§3.2.3][ontology] assigns its annotations to the ontology.
[§3.2.5 after Table 17][axioms] also adds an annotation assertion for
each annotation on an IRI or blank node outside the reification set
`RIND`. [Table 8][headers] omits ontology headers from `RIND`.
A literal application therefore adds four assertions for these headers
as well. Treating ontology annotations exclusively as ontology metadata
is a distinct reading. The 100 triples above count the graph once either
way.

Of the 69 ordinary assertion candidates, 64 occur in graphs with a unique
header. There are 39 such annotation-bearing graphs and 90 recognised
triples in them. The unqualified reading of §3.2.5 would give 68 assertion
candidates there, counting the four on ontology IRIs. These counts alone
do not establish that all other triples map successfully.

- [WebOnt-I5.2-010](../third_party/testing/owl/all.rdf#L13901) and
  [WebOnt-I5.2-011](../third_party/testing/owl/all.rdf#L13938) each
  contain a comment and lack a header.
- [WebOnt-backwardCompatibleWith-001](../third_party/testing/owl/all.rdf#L17920)
  contains two ontology nodes linked by `owl:backwardCompatibleWith`.
  The wine example `WebOnt-miscellaneous-001` links two by
  `owl:priorVersion`. Neither graph contains the explicit
  `w rdf:type owl:OntologyProperty` triple in Table 4's exclusion pattern.
  With explicit matching there are two candidate headers in each graph.
  The five header triples in the table above consist of one backward
  compatibility assertion and the wine example's two comments, label and
  prior-version link. The remaining three wine triples have ordinary
  subjects. [SyntaxDL.docHeaderViolations][syntax] excludes prior-version
  targets by predicate, so it treats the wine case differently.

### Reification and direct axiom annotations

[Mapping Table 8][headers], [Table 10][table10] and [Tables 16–17][axioms]
distinguish annotations attached to an
axiom from annotations attached to an annotation. The 44 blank nodes of
the six Table 8 types comprise the following groups.

- Ten `owl:Axiom` nodes each refer to a present, distinct main triple.
  Its predicate is `owl:equivalentClass` three times, `owl:sameAs` three
  times and `owl:differentFrom`, `owl:disjointWith`,
  `owl:propertyChainAxiom` and `rdfs:subClassOf` once each. Each node
  carries one `rdfs:comment`. The three-member
  [equivalence](../third_party/testing/owl/all.rdf#L1963) and
  [equality](../third_party/testing/owl/all.rdf#L2746) axioms each
  contribute two distinct main triples. [§2.3.2][many] repeats the
  annotation on each pair.
- Five `owl:Annotation` nodes point at present triples. Three decorate
  comments on [negative property assertions](../third_party/testing/owl/all.rdf#L2232)
  with labels. One decorates the ontology label in
  [New-Feature-AnnotationAnnotations-001](../third_party/testing/owl/all.rdf#L3202)
  with a declared `:author`. The fifth has undeclared predicates as
  described below. No node decorates another `owl:Annotation` node.
- The remaining 29 directly represented axiom nodes comprise 11 negative
  property assertions, 13 `AllDifferent`, three `AllDisjointClasses` and
  two `AllDisjointProperties`. Of these, six, one, one and zero respectively
  have direct annotations. In the negative property case three of the
  six comments have their own annotations. The three-member
  [different-individuals](../third_party/testing/owl/all.rdf#L1411) and
  [disjoint-classes](../third_party/testing/owl/all.rdf#L1570) cases
  put the comment on the collection axiom node itself.

All 15 reifications have exactly one each of `owl:annotatedSource`,
`owl:annotatedProperty` and `owl:annotatedTarget`. No two reify the same
triple in one document. None has multiple reification types or an incoming
edge to the reification node. Four further named resources of types
`AllDifferent` (two), `AllDisjointClasses` and `AllDisjointProperties`
in the `rdfbased-sem-ndis-*` cases fall outside Table 8's blank-node
patterns. No annotated direct carrier also uses an `owl:Axiom` wrapper.

## Functional Syntax cross-check and gaps

All 103 normative Functional Syntax documents parsed through the
permissive reader. Fourteen premises contain annotations. Counting
written occurrences, two ontology annotations have four child annotations
between them, and 17 axiom annotations have three children between them.
All 26 occurrences pass the profile annotation value checks. This is
independent of the [prefix checks](20261214-owl-profile-semantics.md).
On the 12 paired premises with recognised annotation triples on both
sides, the multisets of carrier kind, annotation predicate and RDF value
agree for 23 uses. This small comparison does not check full graph
isomorphism or prove a round trip. Two further annotated premises need
separate treatment.

- `FS2RDF-literals-ar` is the failed RDF/XML input discussed above.
- [FS2RDF-ontology-annotation-annotation-ar](../third_party/testing/owl/all.rdf#L2436)
  encodes an ontology annotation `:for :eqc` with three `:member`
  children. Neither property is declared in either source. Both IRIs
  are outside the built-in set. The graph therefore has four additional
  intended uses outside the recognised 100. [Table 9][decl] does not
  initialise their annotation property mappings. The matching
  `owl:Annotation` shape alone cannot satisfy [Table 10][table10] or
  empty the graph as required at the end of §3.2.5. The RDF/XML source
  merits a mapping diagnostic despite its three positive profile labels.
  The FS source is a different question. [Structural §5.8.1][typing]
  refers to property occurrences in **axioms**. Annotations on an
  ontology are a [separate set][oa]. That clause alone does not establish
  an FS violation here.

### No supplied annotated annotation assertion

There is no `AnnotationAssertion` production instance in the supplied FS
documents. No RDF/XML `owl:Axiom` reifies a recognised annotation property
triple and no `owl:Annotation` reifies an ordinary annotation assertion.
The [annotated subclass](../third_party/testing/owl/all.rdf#L3314) and
nested ontology label cases cannot test those paths.

There is a specification tension worth exposing in the model.
[Mapping §2.3.1][one] explicitly includes `AnnotationAssertion` among
axioms reified with `owl:Axiom`. In the reverse direction [Table 10][table10]
consumes annotation triples before [Table 17][axioms] looks for a main
triple in Table 16. Table 16 has no general annotation-property assertion
row. A reader preserving a forward-mapped `owl:Axiom` in this situation
needs an explicit account of its handling of the consumed triple.
Conversely, `owl:Annotation` with an ordinary source can lead to an
annotated assertion through the post-Table 17 rule. Test both encodings
with an annotation that itself has a child. Include competing wrappers
for one main triple, missing fields, cycles, undeclared properties and
an extra reference to a nested node. The inventory supplies no positive
evidence about such cases.

## Effect on profile identification

At the [profile baseline](20261214-owl-profile-semantics.md) the
[reverse reader][reverse] omits annotation assertions. I tested the
effect of supplying the missing subjects and values separately with
[ProfileAnnotationCheck][check]. For each of the 39 annotation-bearing
inputs with a unique header, a temporary Lean check supplied the 64
ordinary assertions across these inputs and checked the other 26
predicate/value pairs as annotation values. The check visits every
value and tests anonymity of assertion subjects. The flattened input
does not certify attachment, scope or complete DL validity. The three
inputs with a failing annotation check all give EL out, QL out, RL in
for that check alone.

| Case | Affected position | Effect against the earlier probe |
|---|---|---|
| [WebOnt-AnnotationProperty-002](../third_party/testing/owl/all.rdf#L12099) | Blank-node annotation value in the conclusion | Already outside EL and QL |
| [WebOnt-I5.3-011](../third_party/testing/owl/all.rdf#L15110) | Blank-node assertion subject in the premise | Already outside EL and QL |
| [WebOnt-backwardCompatibleWith-002](../third_party/testing/owl/all.rdf#L17953) | Blank-node assertion subject in the premise | EL and QL change from in to out |

The last case has a single **named** ontology node as the object of
`owl:backwardCompatibleWith`. Its anonymous subject is distinct from that
header. The case description explicitly calls this an annotation
assertion. [EL §2.2.1][el] and [QL §3.2.1][ql] exclude anonymous
individuals. [ProfileAnnotations][rules] explains how the grammar applies
in annotation positions. The two changed answers would each reduce raw
label agreement by one, assuming only this change. They are a projection
from an isolated check. A full mapping pass may expose additional DL
failures, including in sources whose annotation values pass.

[probe]: ../formal/lean4/Harness/OwlProbe.lean
[fs]: ../formal/lean4/L4Factoidal/OWL/FunctionalSyntax.lean
[forward]: ../formal/lean4/L4Factoidal/OWL/StructureRdf.lean
[reverse]: ../formal/lean4/L4Factoidal/OWL/StructureFromRdf.lean
[syntax]: ../formal/lean4/L4Factoidal/OWL/SyntaxDL.lean
[check]: ../formal/lean4/L4Factoidal/OWL/ProfileAnnotationCheck.lean
[rules]: ../formal/lean4/L4Factoidal/OWL/ProfileAnnotations.lean
[cp]: https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Canonical_Parsing_of_OWL_2_Ontologies
[builtins]: https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Annotation_Properties
[typing]: https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Typing_Constraints_of_OWL_2_DL
[oa]: https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Ontology_Annotations
[one]: https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/#Axioms_that_Generate_a_Main_Triple
[many]: https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/#Axioms_that_are_Translated_to_Multiple_Triples
[headers]: https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/#Parsing_of_the_Ontology_Header_and_Declarations
[decl]: https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/#Analyzing_Declarations
[table10]: https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/#Parsing_of_Annotations
[ontology]: https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/#Parsing_of_Ontology_Annotations
[axioms]: https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/#Parsing_of_Axioms
[el]: https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/#Entities
[ql]: https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/#Entities_2
