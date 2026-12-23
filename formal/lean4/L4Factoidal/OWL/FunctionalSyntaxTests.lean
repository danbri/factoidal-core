/-
L4Factoidal.OWL.FunctionalSyntaxTests — build-time checks for the
functional-style syntax reader and the mapping to RDF graphs.

Each check shows one construct and the triples OWL 2 Mapping to RDF
Graphs section 2 (Table 1, Table 2, section 2.3) turns it into. Every
positive check has a negative twin: an input the reader must reject, or
a perturbed input whose graph must differ.

History. Until 2026-10-10 the reader was a subset parser and four of
these checks stated its limits: `DataPropertyRange` with a
`DatatypeRestriction` was "outside the subset", `ObjectPropertyDomain`
was "outside the subset", a literal without a datatype was "declined",
and every triple count excluded the ontology header. The positive
examples below exercise the additional productions. The
triple counts include the header triple `_:x rdf:type owl:Ontology`
(Table 1, first rows), which the subset parser omitted.
-/
import L4Factoidal.OWL.FunctionalGraph
import L4Factoidal.OWL.MappingPresentation
import L4Factoidal.RDF.FiniteGraphEquality
import L4Factoidal.Syntax.RdfXml
import L4Factoidal.RDF.Isomorphism

namespace L4Factoidal.OWL.FS

open L4Factoidal.RDF

private def mk (s : String) : WfIri := (mkIri s).getD ⟨"http://invalid.example/x", rfl⟩

private def nsOwlT  : String := "http://www.w3.org/2002/07/owl#"
private def nsRdfT  : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
private def nsRdfsT : String := "http://www.w3.org/2000/01/rdf-schema#"
private def nsXsdT  : String := "http://www.w3.org/2001/XMLSchema#"

private def rdfTypeI : WfIri := mk (nsRdfT ++ "type")
private def rdfFirstI : WfIri := mk (nsRdfT ++ "first")

private def bnRestriction (n : Nat) : Subject := .bnode ("owlfs_restr" ++ toString n)
private def bnChain (n : Nat) : Subject := .bnode ("owlfs_chain" ++ toString n)
private def headerAnon : Subject := .bnode "owlfs_ontology"

/-- Canonical enumeration for these checks only. Every triple of the
finite graph is counted once. A missing graph has no cardinality. -/
private def gOf (doc : String) : Option (List Triple) :=
  (parseFiniteGraph doc).map
    (FiniteGraph.lift Mapping.Presentation.canonical Mapping.Presentation.congr)

private def countOf (doc : String) : Option Nat := (gOf doc).map List.length

private def readable (doc : String) : Bool := (parseFiniteGraph doc).isSome

private def anyT (doc : String) (test : Triple → Bool) : Bool :=
  (gOf doc).any fun xs => xs.any test

private def hasT (doc : String) (t : Triple) : Bool := anyT doc (· == t)

/-- An all-IRI triple from full IRIs. -/
private def tr (s p o : String) : Triple := ⟨.iri (mk s), mk p, .iri (mk o)⟩

/-- The number of triples of the document with predicate `p`. -/
private def countP (doc : String) (p : String) : Option Nat :=
  (gOf doc).map fun xs => (xs.filter (fun t => t.p.val == p)).length

private def pre : String :=
  "Prefix( : = <http://e/> )\nPrefix( xsd: = <http://www.w3.org/2001/XMLSchema#> )\n"

private def ont (body : String) : String := pre ++ "Ontology(\n" ++ body ++ "\n)"

private def exA : WfIri := mk "http://e/a"
private def exC : WfIri := mk "http://e/C"
private def exP : WfIri := mk "http://e/p"

/-! ## The ontology header — Table 1, first two rows -/

-- An anonymous ontology: `_:x rdf:type owl:Ontology`.
#guard hasT (ont "") ⟨headerAnon, rdfTypeI, .iri (mk (nsOwlT ++ "Ontology"))⟩
#guard countOf (ont "") == some 1
-- A named one: the IRI is the header node; the version IRI and imports follow.
private def docNamed : String :=
  pre ++ "Ontology( <http://e/o> <http://e/o/1> Import(<http://e/i1>) Import(:i2) )"
#guard hasT docNamed (tr "http://e/o" (nsRdfT ++ "type") (nsOwlT ++ "Ontology"))
#guard hasT docNamed (tr "http://e/o" (nsOwlT ++ "versionIRI") "http://e/o/1")
#guard hasT docNamed (tr "http://e/o" (nsOwlT ++ "imports") "http://e/i1")
#guard hasT docNamed (tr "http://e/o" (nsOwlT ++ "imports") "http://e/i2")
#guard countOf docNamed == some 4
-- Failure cannot pass a check for zero occurrences.
#guard countOf "Ontology( " == none
#guard countP "Ontology( " (nsOwlT ++ "imports") != some 0

-- Repeating a declaration emits the same type triple twice.
private def twice := ont "Declaration(Class(:C)) Declaration(Class(:C))"
#guard countOf twice == some 2
#guard parseFiniteGraph twice == parseFiniteGraph (ont "Declaration(Class(:C))")
#guard parseFiniteGraph (ont "Declaration(Class(:C)) Declaration(Class(:D))") ==
  parseFiniteGraph (ont "Declaration(Class(:D)) Declaration(Class(:C))")

/-! ## Prefixes: implicit, explicit, shadowing -/

-- owl:, rdf:, rdfs:, xsd: need no declaration
#guard hasT "Ontology( SubClassOf(<http://e/a> owl:Thing) )"
  (tr "http://e/a" (nsRdfsT ++ "subClassOf") (nsOwlT ++ "Thing"))
-- an explicit declaration replaces the implicit one
#guard hasT "Prefix(owl:=<http://x/>)\nOntology( SubClassOf(<http://e/a> owl:Thing) )"
  (tr "http://e/a" (nsRdfsT ++ "subClassOf") "http://x/Thing")
-- negative: an undeclared prefix is a failure, not a guess
#guard !(readable "Ontology( SubClassOf(<http://e/a> zzz:Thing) )")
-- the empty prefix needs a declaration too
#guard !(readable "Ontology( SubClassOf(<http://e/a> :Thing) )")

/-! ## Declarations — Table 1 -/

private def docDecl : String := ont "Declaration(Class(:C))"
#guard hasT docDecl ⟨.iri exC, rdfTypeI, .iri (mk (nsOwlT ++ "Class"))⟩
#guard countOf docDecl == some 2

private def docFull : String :=
  "Ontology( Declaration(NamedIndividual(<http://e/a>)) )"
#guard hasT docFull ⟨.iri exA, rdfTypeI, .iri (mk (nsOwlT ++ "NamedIndividual"))⟩

#guard hasT (ont "Declaration(Datatype(:C))") (tr "http://e/C" (nsRdfT ++ "type") (nsRdfsT ++ "Datatype"))
#guard hasT (ont "Declaration(ObjectProperty(:p))")
  (tr "http://e/p" (nsRdfT ++ "type") (nsOwlT ++ "ObjectProperty"))
#guard hasT (ont "Declaration(DataProperty(:p))")
  (tr "http://e/p" (nsRdfT ++ "type") (nsOwlT ++ "DatatypeProperty"))
#guard hasT (ont "Declaration(AnnotationProperty(:p))")
  (tr "http://e/p" (nsRdfT ++ "type") (nsOwlT ++ "AnnotationProperty"))
-- negative: an unknown entity kind
#guard !(readable (ont "Declaration(Individual(:a))"))
-- negative: a declaration needs both closing parentheses
#guard !(readable (ont "Declaration(Class(:C)"))

/-! ## `ClassAssertion(DataHasValue(p "v"^^xsd:string) a)`

The restriction gets its own blank node carrying the three triples the
mapping table names, and the individual is typed with it. -/

private def docHasValue : String :=
  ont "ClassAssertion(DataHasValue(:p \"v\"^^xsd:string) :a)"

#guard countOf docHasValue == some 5
#guard hasT docHasValue ⟨bnRestriction 0, rdfTypeI, .iri (mk (nsOwlT ++ "Restriction"))⟩
#guard hasT docHasValue ⟨bnRestriction 0, mk (nsOwlT ++ "onProperty"), .iri exP⟩
#guard hasT docHasValue ⟨.iri exA, rdfTypeI, .bnode "owlfs_restr0"⟩
-- negative: a literal as the individual is not an individual
#guard !(readable (ont "ClassAssertion(DataHasValue(:p \"v\"^^xsd:string) \"x\")"))

/-! ## Object property characteristics and `DataPropertyRange` -/

private def docTrans : String := ont "TransitiveObjectProperty(:p)"
#guard hasT docTrans ⟨.iri exP, rdfTypeI, .iri (mk (nsOwlT ++ "TransitiveProperty"))⟩
#guard hasT (ont "FunctionalObjectProperty(:p)")
  (tr "http://e/p" (nsRdfT ++ "type") (nsOwlT ++ "FunctionalProperty"))
#guard hasT (ont "InverseFunctionalObjectProperty(:p)")
  (tr "http://e/p" (nsRdfT ++ "type") (nsOwlT ++ "InverseFunctionalProperty"))
#guard hasT (ont "ReflexiveObjectProperty(:p)")
  (tr "http://e/p" (nsRdfT ++ "type") (nsOwlT ++ "ReflexiveProperty"))
#guard hasT (ont "IrreflexiveObjectProperty(:p)")
  (tr "http://e/p" (nsRdfT ++ "type") (nsOwlT ++ "IrreflexiveProperty"))
#guard hasT (ont "SymmetricObjectProperty(:p)")
  (tr "http://e/p" (nsRdfT ++ "type") (nsOwlT ++ "SymmetricProperty"))
#guard hasT (ont "AsymmetricObjectProperty(:p)")
  (tr "http://e/p" (nsRdfT ++ "type") (nsOwlT ++ "AsymmetricProperty"))
#guard hasT (ont "FunctionalDataProperty(:p)")
  (tr "http://e/p" (nsRdfT ++ "type") (nsOwlT ++ "FunctionalProperty"))

private def docRange : String := ont "DataPropertyRange(:p xsd:integer)"
#guard hasT docRange (tr "http://e/p" (nsRdfsT ++ "range") (nsXsdT ++ "integer"))
#guard countOf docRange == some 2

/-! ## `SubObjectPropertyOf(ObjectPropertyChain(p q) r)`

The chain becomes an `rdf:first`/`rdf:rest` list bound to the
super-property: two cells (four triples) and one `owl:propertyChainAxiom`,
plus the header. -/

private def docChain : String := ont "SubObjectPropertyOf(ObjectPropertyChain(:p :q) :r)"
#guard countOf docChain == some 6
#guard hasT docChain ⟨bnChain 0, rdfFirstI, .iri exP⟩
#guard countP docChain (nsOwlT ++ "propertyChainAxiom") == some 1
-- negative: a chain of one property is not a chain
#guard !(readable (ont "SubObjectPropertyOf(ObjectPropertyChain(:p) :r)"))
-- the plain form is a single rdfs:subPropertyOf triple
#guard hasT (ont "SubObjectPropertyOf(:p :r)") (tr "http://e/p" (nsRdfsT ++ "subPropertyOf") "http://e/r")

/-! ## `DatatypeRestriction` — each facet pair is its OWN blank node

The mapping specification says a facet-restriction node carries exactly
one triple, so a two-facet restriction needs two facet nodes and two
list cells. -/

-- `DataPropertyRange` takes a data range, so a restriction is readable
-- there: header, one facet triple, two list-cell triples, three
-- datatype triples, the range triple.
private def docFacet : String :=
  ont "DataPropertyRange(:p DatatypeRestriction(xsd:integer xsd:minInclusive \"1\"^^xsd:integer))"
#guard readable docFacet
#guard countOf docFacet == some 8

private def docFacetSome : String :=
  ont ("ClassAssertion(DataSomeValuesFrom(:p " ++
    "DatatypeRestriction(xsd:integer xsd:minInclusive \"1\"^^xsd:integer)) :a)")
#guard readable docFacetSome
-- 1 header + 1 facet + 2 list cell + 3 datatype + 3 restriction + 1 assertion
#guard countOf docFacetSome == some 11

private def docTwoFacets : String :=
  ont ("DataPropertyRange(:p DatatypeRestriction(xsd:integer " ++
    "xsd:minInclusive \"1\"^^xsd:integer xsd:maxInclusive \"9\"^^xsd:integer))")
-- two facet nodes, two list cells (four triples)
#guard countP docTwoFacets (nsXsdT ++ "minInclusive") == some 1
#guard countP docTwoFacets (nsXsdT ++ "maxInclusive") == some 1
#guard countP docTwoFacets (nsRdfT ++ "first") == some 2
-- negative: a restriction with no facet
#guard !(readable (ont "DataPropertyRange(:p DatatypeRestriction(xsd:integer))"))

/-! ## Data ranges: the other constructors -/

#guard countP (ont "DataPropertyRange(:p DataComplementOf(xsd:integer))")
  (nsOwlT ++ "datatypeComplementOf") == some 1
#guard countP (ont "DataPropertyRange(:p DataIntersectionOf(xsd:integer xsd:short))")
  (nsOwlT ++ "intersectionOf") == some 1
#guard countP (ont "DataPropertyRange(:p DataUnionOf(xsd:integer xsd:short))")
  (nsOwlT ++ "unionOf") == some 1
#guard countP (ont "DataPropertyRange(:p DataOneOf(\"1\"^^xsd:integer \"2\"^^xsd:integer))")
  (nsOwlT ++ "oneOf") == some 1
-- negative: a one-operand intersection / an empty enumeration
#guard !(readable (ont "DataPropertyRange(:p DataIntersectionOf(xsd:integer))"))
#guard !(readable (ont "DataPropertyRange(:p DataUnionOf(xsd:integer))"))
#guard !(readable (ont "DataPropertyRange(:p DataOneOf())"))

/-! ## Class expressions -/

private def clsT (body : String) : String := ont ("ClassAssertion(" ++ body ++ " :a)")

#guard countP (clsT "ObjectIntersectionOf(:A :B)") (nsOwlT ++ "intersectionOf") == some 1
#guard countP (clsT "ObjectUnionOf(:A :B :C)") (nsOwlT ++ "unionOf") == some 1
#guard countP (clsT "ObjectComplementOf(:A)") (nsOwlT ++ "complementOf") == some 1
#guard countP (clsT "ObjectOneOf(:x :y)") (nsOwlT ++ "oneOf") == some 1
#guard countP (clsT "ObjectSomeValuesFrom(:p :A)") (nsOwlT ++ "someValuesFrom") == some 1
#guard countP (clsT "ObjectAllValuesFrom(:p :A)") (nsOwlT ++ "allValuesFrom") == some 1
#guard countP (clsT "ObjectHasValue(:p :b)") (nsOwlT ++ "hasValue") == some 1
-- `ObjectHasSelf` carries "true"^^xsd:boolean
#guard anyT (clsT "ObjectHasSelf(:p)") (fun t =>
  t.p.val == nsOwlT ++ "hasSelf" &&
  (match t.o with | .literal l => l.val.lexicalForm == "true" | _ => false))
-- the inverse of a property is a node `_:x owl:inverseOf p`
#guard countP (clsT "ObjectSomeValuesFrom(ObjectInverseOf(:p) :A)") (nsOwlT ++ "inverseOf") == some 1
-- negative: one-operand intersections and unions, empty enumerations
#guard !(readable (clsT "ObjectIntersectionOf(:A)"))
#guard !(readable (clsT "ObjectUnionOf(:A)"))
#guard !(readable (clsT "ObjectOneOf()"))
-- negative: an unknown class expression keyword
#guard !(readable (clsT "ObjectFrobnicate(:p :A)"))

/-! ### Cardinalities: unqualified and qualified rows differ -/

#guard countP (clsT "ObjectMinCardinality(2 :p)") (nsOwlT ++ "minCardinality") == some 1
#guard countP (clsT "ObjectMinCardinality(2 :p)") (nsOwlT ++ "minQualifiedCardinality") == some 0
#guard countP (clsT "ObjectMinCardinality(2 :p :A)") (nsOwlT ++ "minQualifiedCardinality") == some 1
#guard countP (clsT "ObjectMinCardinality(2 :p :A)") (nsOwlT ++ "onClass") == some 1
#guard countP (clsT "ObjectMaxCardinality(1 :p)") (nsOwlT ++ "maxCardinality") == some 1
#guard countP (clsT "ObjectMaxCardinality(1 :p :A)") (nsOwlT ++ "maxQualifiedCardinality") == some 1
#guard countP (clsT "ObjectExactCardinality(1 :p)") (nsOwlT ++ "cardinality") == some 1
#guard countP (clsT "ObjectExactCardinality(1 :p :A)") (nsOwlT ++ "qualifiedCardinality") == some 1
-- the cardinality literal is "n"^^xsd:nonNegativeInteger
#guard anyT (clsT "ObjectMinCardinality(12 :p)") (fun t =>
  t.p.val == nsOwlT ++ "minCardinality" &&
  (match t.o with
   | .literal l => l.val.lexicalForm == "12" && l.val.datatype.val == nsXsdT ++ "nonNegativeInteger"
   | _ => false))
#guard countP (clsT "DataMinCardinality(2 :p)") (nsOwlT ++ "minCardinality") == some 1
#guard countP (clsT "DataMinCardinality(2 :p xsd:integer)") (nsOwlT ++ "onDataRange") == some 1
#guard countP (clsT "DataMaxCardinality(2 :p xsd:integer)") (nsOwlT ++ "maxQualifiedCardinality") == some 1
#guard countP (clsT "DataExactCardinality(2 :p xsd:integer)") (nsOwlT ++ "qualifiedCardinality") == some 1
-- negative: the cardinality is a natural number
#guard !(readable (clsT "ObjectMinCardinality(two :p)"))
#guard !(readable (clsT "ObjectMinCardinality(-1 :p)"))

/-! ### `DataSomeValuesFrom` with several properties uses `owl:onProperties` -/

#guard countP (clsT "DataSomeValuesFrom(:p xsd:integer)") (nsOwlT ++ "onProperty") == some 1
#guard countP (clsT "DataSomeValuesFrom(:p xsd:integer)") (nsOwlT ++ "onProperties") == some 0
#guard countP (clsT "DataSomeValuesFrom(:p :q xsd:integer)") (nsOwlT ++ "onProperties") == some 1
#guard countP (clsT "DataSomeValuesFrom(:p :q xsd:integer)") (nsOwlT ++ "onProperty") == some 0
#guard countP (clsT "DataAllValuesFrom(:p :q xsd:integer)") (nsOwlT ++ "allValuesFrom") == some 1
-- negative: no data range after the properties / a compound among the properties
#guard !(readable (clsT "DataSomeValuesFrom(:p)"))
#guard !(readable (clsT "DataSomeValuesFrom(DataComplementOf(xsd:integer) :p xsd:integer)"))

/-! ## Class axioms -/

#guard hasT (ont "SubClassOf(:A :B)") (tr "http://e/A" (nsRdfsT ++ "subClassOf") "http://e/B")
-- `EquivalentClasses` of n classes gives n-1 adjacent pairs
#guard countP (ont "EquivalentClasses(:A :B :C)") (nsOwlT ++ "equivalentClass") == some 2
-- `DisjointClasses` of two is a triple; of three an `AllDisjointClasses` node
#guard hasT (ont "DisjointClasses(:A :B)") (tr "http://e/A" (nsOwlT ++ "disjointWith") "http://e/B")
#guard countP (ont "DisjointClasses(:A :B :C)") (nsOwlT ++ "members") == some 1
#guard countP (ont "DisjointClasses(:A :B :C)") (nsOwlT ++ "disjointWith") == some 0
#guard countP (ont "DisjointClasses(:A :B)") (nsOwlT ++ "members") == some 0
#guard countP (ont "DisjointUnion(:A :B :C)") (nsOwlT ++ "disjointUnionOf") == some 1
-- negative: arity
#guard !(readable (ont "EquivalentClasses(:A)"))
#guard !(readable (ont "DisjointClasses(:A)"))
#guard !(readable (ont "DisjointUnion(:A :B)"))

/-! ## Object property axioms -/

#guard countP (ont "EquivalentObjectProperties(:p :q :r)") (nsOwlT ++ "equivalentProperty") == some 2
#guard hasT (ont "DisjointObjectProperties(:p :q)")
  (tr "http://e/p" (nsOwlT ++ "propertyDisjointWith") "http://e/q")
#guard countP (ont "DisjointObjectProperties(:p :q :r)") (nsOwlT ++ "members") == some 1
#guard hasT (ont "InverseObjectProperties(:p :q)") (tr "http://e/p" (nsOwlT ++ "inverseOf") "http://e/q")
#guard hasT (ont "ObjectPropertyDomain(:p :C)") (tr "http://e/p" (nsRdfsT ++ "domain") "http://e/C")
#guard hasT (ont "ObjectPropertyRange(:p :C)") (tr "http://e/p" (nsRdfsT ++ "range") "http://e/C")
#guard !(readable (ont "EquivalentObjectProperties(:p)"))
#guard !(readable (ont "InverseObjectProperties(:p)"))

/-! ## Data property axioms and datatype definitions -/

#guard hasT (ont "SubDataPropertyOf(:p :q)") (tr "http://e/p" (nsRdfsT ++ "subPropertyOf") "http://e/q")
#guard countP (ont "EquivalentDataProperties(:p :q :r)") (nsOwlT ++ "equivalentProperty") == some 2
#guard hasT (ont "DisjointDataProperties(:p :q)")
  (tr "http://e/p" (nsOwlT ++ "propertyDisjointWith") "http://e/q")
#guard countP (ont "DisjointDataProperties(:p :q :r)") (nsOwlT ++ "members") == some 1
#guard hasT (ont "DataPropertyDomain(:p :C)") (tr "http://e/p" (nsRdfsT ++ "domain") "http://e/C")
#guard hasT (ont "DatatypeDefinition(:D xsd:integer)")
  (tr "http://e/D" (nsOwlT ++ "equivalentClass") (nsXsdT ++ "integer"))
#guard !(readable (ont "DisjointDataProperties(:p)"))

/-! ## `HasKey` — a sequence of the object then the data properties -/

private def docKey : String := ont "HasKey(:C (:p :q) (:d))"
#guard countP docKey (nsOwlT ++ "hasKey") == some 1
#guard countP docKey (nsRdfT ++ "first") == some 3
#guard countOf docKey == some 8
-- negative: both property lists are required
#guard !(readable (ont "HasKey(:C (:p))"))
#guard countP (ont "HasKey(:C () ())") (nsOwlT ++ "hasKey") == some 1

/-! ## Assertions -/

#guard countP (ont "SameIndividual(:a :b :c)") (nsOwlT ++ "sameAs") == some 2
#guard hasT (ont "DifferentIndividuals(:a :b)") (tr "http://e/a" (nsOwlT ++ "differentFrom") "http://e/b")
-- three individuals: an `AllDifferent` node with `owl:members`
#guard countP (ont "DifferentIndividuals(:a :b :c)") (nsOwlT ++ "members") == some 1
#guard countP (ont "DifferentIndividuals(:a :b :c)") (nsOwlT ++ "differentFrom") == some 0
#guard hasT (ont "ObjectPropertyAssertion(:p :a :b)") (tr "http://e/a" "http://e/p" "http://e/b")
-- the inverse form swaps the individuals and creates no node
#guard hasT (ont "ObjectPropertyAssertion(ObjectInverseOf(:p) :a :b)")
  (tr "http://e/b" "http://e/p" "http://e/a")
#guard countP (ont "ObjectPropertyAssertion(ObjectInverseOf(:p) :a :b)") (nsOwlT ++ "inverseOf") == some 0
#guard countP (ont "NegativeObjectPropertyAssertion(:p :a :b)") (nsOwlT ++ "targetIndividual") == some 1
#guard countP (ont "NegativeDataPropertyAssertion(:p :a \"1\"^^xsd:integer)")
  (nsOwlT ++ "targetValue") == some 1
-- `ClassAssertion` reads (class, individual): the order matters
#guard hasT (ont "ClassAssertion(:C :a)") (tr "http://e/a" (nsRdfT ++ "type") "http://e/C")
#guard !(hasT (ont "ClassAssertion(:C :a)") (tr "http://e/C" (nsRdfT ++ "type") "http://e/a"))
-- an anonymous individual keeps its node ID
#guard hasT (ont "ClassAssertion(:C _:n1)") ⟨.bnode "owlfs_anon_n1", rdfTypeI, .iri exC⟩
#guard !(readable (ont "SameIndividual(:a)"))
#guard !(readable (ont "ObjectPropertyAssertion(:p :a)"))

/-! ## Literals -/

private def litDoc (lit : String) : String := ont ("DataPropertyAssertion(:p :a " ++ lit ++ ")")

private def litOf (doc : String) : Option Literal :=
  ((gOf doc).bind fun xs => xs.find? (fun t => t.p.val == "http://e/p")).bind (fun t =>
    match t.o with | .literal l => some l.val | _ => none)

/-- Observe the syntax before translation to an RDF graph. -/
private def literalSyntax (s : String) : Option (WfIri × String) := do
  let o ← parseOntology (litDoc s)
  let [.dataPropertyAssertion _ _ _ l] := o.axioms | none
  return DS.literalTerm l

-- OWL 2 Structural Specification §5.7, both examples and controls.
#guard literalSyntax "\"Family Guy\"" == some (DS.rdfPlainLiteral, "Family Guy@")
#guard literalSyntax "\"Family Guy\"" == literalSyntax "\"Family Guy@\"^^rdf:PlainLiteral"
#guard literalSyntax "\"Family Guy\"^^xsd:string" == some (xsdString, "Family Guy")
#guard literalSyntax "\"Family Guy\"" != literalSyntax "\"Family Guy\"^^xsd:string"
#guard literalSyntax "\"Padre de familia\"@es" == some (DS.rdfPlainLiteral, "Padre de familia@es")
#guard literalSyntax "\"a@b\"@EN" == literalSyntax "\"a@b@EN\"^^rdf:PlainLiteral"
#guard literalSyntax "\"a@b\"@EN" != literalSyntax "\"a@b\"@en"
#guard literalSyntax "\"\"" == some (DS.rdfPlainLiteral, "@")
#guard literalSyntax "\"a@b@\"" == some (DS.rdfPlainLiteral, "a@b@@")

/-- §4.3 and §5.7. Whenever the two datatype mappings give the same
string value, the abbreviated plain literal and the explicitly typed
string still have distinct structural identities. -/
theorem same_string_distinct_terms {V : Type} (D : DS.DatatypeMap V)
    (s : String) (v : V) (plain : D.lexical DS.rdfPlainLiteral (s ++ "@") = some v)
    (typed : D.lexical xsdString s = some v) :
    D.value (plainLiteral s "") = some v ∧ D.value (Literal.string s) = some v ∧
    DS.literalTerm (plainLiteral s "") ≠ DS.literalTerm (Literal.string s) := by
  refine ⟨?_, typed, ?_⟩
  · simpa [DS.DatatypeMap.value, DS.literalTerm, plainLiteral] using plain
  · intro eq
    exact (by decide : DS.rdfPlainLiteral ≠ xsdString) (congrArg Prod.fst eq)

/-- Concrete counterexample. The RDF graph alone cannot recover the
distinction between these two OWL terms. -/
theorem same_rdf_distinct_terms :
    Struct.mapLiteral (plainLiteral "@" "") = Struct.mapLiteral (Literal.string "@") ∧
    DS.literalTerm (plainLiteral "@" "") ≠ DS.literalTerm (Literal.string "@") := by
  have parts : "@@".splitOn "@" = ["", "", ""] := by
    change String.splitOnAux "@@" "@" 0 0 0 [] = _
    rw [String.splitOnAux]
    change String.splitOnAux "@@" "@" ⟨1⟩ ⟨1⟩ 0 [""] = _
    rw [String.splitOnAux]
    change String.splitOnAux "@@" "@" ⟨2⟩ ⟨2⟩ 0 ["", ""] = _
    rw [String.splitOnAux]
    rfl
  refine ⟨?_, by decide⟩
  have split : Struct.splitPlainLiteral (plainLiteral "@" "").val.lexicalForm = some ("@", "") := by
    change Struct.splitPlainLiteral "@@" = _
    rw [Struct.splitPlainLiteral, parts]
    rfl
  rw [Struct.mapLiteral, split]
  rfl

#print axioms same_string_distinct_terms
#print axioms same_rdf_distinct_terms

-- Mapping to RDF, Table 1. Only the last @ separates text from tag.
#guard Struct.splitPlainLiteral "a@b@@" == some ("a@b@", "")
#guard Struct.splitPlainLiteral "a@b@@es" == some ("a@b@", "es")
#guard litOf (litDoc "\"a@b@\"") == some (Literal.string "a@b@").val
#guard litOf (litDoc "\"a@b@\"@ES") == some (Literal.langString "a@b@" "es").val
#guard litOf (litDoc "\"a@b@\"") == litOf (litDoc "\"a@b@@\"^^rdf:PlainLiteral")
#guard litOf (litDoc "\"a@b@\"") == litOf (litDoc "\"a@b@\"^^xsd:string")
#guard litOf (litDoc "\"\"") == some (Literal.string "").val

-- The RDF 1.1 image of a bare literal uses xsd:string.
#guard (litOf (litDoc "\"v\"")).map (·.datatype.val) == some (nsXsdT ++ "string")
-- a tagged literal is rdf:langString
#guard (litOf (litDoc "\"v\"@en")).map (fun l => (l.datatype.val, l.langTag)) ==
  some (nsRdfT ++ "langString", some "en")
-- §2.3 uses the ordinary production, independently of registry validity.
#guard readable (litDoc "\"v\"@zh-cmn-Hans-CN")
#guard readable (litDoc "\"v\"@en-x-private")
#guard readable (litDoc "\"v\"@en-a-xx-A-zz")
#guard !(readable (litDoc "\"v\"@x-private"))
#guard !(readable (litDoc "\"v\"@i-Klingon"))
#guard !(readable (litDoc "\"v\"@en--GB"))
#guard !(readable (litDoc "\"v\"@a"))
#guard !(readable (litDoc "\"v\"@en-a"))
#guard !(readable (litDoc "\"v\"@en-123456789"))
-- an explicit typed literal keeps its datatype
#guard (litOf (litDoc "\"1\"^^xsd:integer")).map (·.datatype.val) == some (nsXsdT ++ "integer")
-- escapes
#guard (litOf (litDoc "\"a\\\"b\\\\c\"")).map (·.lexicalForm) == some "a\"b\\c"
-- rdf:PlainLiteral: "abc@en" is "abc"@en; "abc@" is "abc"
#guard (litOf (litDoc "\"abc@en\"^^rdf:PlainLiteral")).map (fun l => (l.lexicalForm, l.langTag)) ==
  some ("abc", some "en")
#guard (litOf (litDoc "\"abc@\"^^rdf:PlainLiteral")).map (fun l => (l.lexicalForm, l.langTag)) ==
  some ("abc", none)
-- negative: an unterminated string, a bad escape, a datatype that is not an IRI
#guard !(readable (litDoc "\"v"))
#guard !(readable (litDoc "\"a\\nb\""))
#guard !(readable (litDoc "\"v\"^^nonsense"))

/-! ## Annotations — Table 2 and section 2.3 -/

private def comment : String := "Annotation(<http://www.w3.org/2000/01/rdf-schema#comment> \"c\")"

-- 2.3.1: an annotated single-triple axiom is followed by an owl:Axiom node
private def docAnnSub : String := ont ("SubClassOf(" ++ comment ++ " :A :B)")
#guard countP docAnnSub (nsOwlT ++ "annotatedSource") == some 1
#guard countP docAnnSub (nsOwlT ++ "annotatedProperty") == some 1
#guard countP docAnnSub (nsOwlT ++ "annotatedTarget") == some 1
#guard hasT docAnnSub (tr "http://e/A" (nsRdfsT ++ "subClassOf") "http://e/B")
#guard countP docAnnSub (nsRdfsT ++ "comment") == some 1
-- the unannotated twin has no reification
#guard countP (ont "SubClassOf(:A :B)") (nsOwlT ++ "annotatedSource") == some 0
-- 2.3.2: EquivalentClasses of three: two pairs, two nodes, annotation repeated
private def docAnnEq : String := ont ("EquivalentClasses(" ++ comment ++ " :A :B :C)")
#guard countP docAnnEq (nsOwlT ++ "annotatedSource") == some 2
#guard countP docAnnEq (nsRdfsT ++ "comment") == some 2
-- 2.3.3: DisjointClasses of three is a node; the annotation sits ON it
private def docAnnDisj : String := ont ("DisjointClasses(" ++ comment ++ " :A :B :C)")
#guard countP docAnnDisj (nsOwlT ++ "annotatedSource") == some 0
#guard countP docAnnDisj (nsRdfsT ++ "comment") == some 1
-- 2.3.3 again: a negative property assertion carries its annotation
#guard countP (ont ("NegativeObjectPropertyAssertion(" ++ comment ++ " :p :a :b)"))
  (nsRdfsT ++ "comment") == some 1
-- a declaration is annotated through the rdf:type triple
private def docAnnDecl : String := ont ("Declaration(" ++ comment ++ " Class(:C))")
#guard anyT docAnnDecl (fun t =>
  t.p.val == nsOwlT ++ "annotatedProperty" && t.o == .iri (mk (nsRdfT ++ "type")))
-- a chain: the annotation reifies `owl:propertyChainAxiom`, the list is unchanged
private def docAnnChain : String :=
  ont ("SubObjectPropertyOf(" ++ comment ++ " ObjectPropertyChain(:p :q) :r)")
#guard anyT docAnnChain (fun t =>
  t.p.val == nsOwlT ++ "annotatedProperty" && t.o == .iri (mk (nsOwlT ++ "propertyChainAxiom")))
#guard countP docAnnChain (nsRdfT ++ "first") == some 2
-- an annotation OF an annotation: an owl:Annotation node (Table 2)
private def docAnnAnn : String :=
  ont ("AnnotationAssertion(Annotation(Annotation(:src :s) <http://www.w3.org/2000/01/rdf-schema#label> \"l\")" ++
       " <http://www.w3.org/2000/01/rdf-schema#comment> :a \"c\")")
#guard anyT docAnnAnn (fun t =>
  t.p.val == rdfTypeI.val && t.o == .iri (mk (nsOwlT ++ "Annotation")))
#guard anyT docAnnAnn (fun t =>
  t.p.val == rdfTypeI.val && t.o == .iri (mk (nsOwlT ++ "Axiom")))
-- ontology annotations hang on the header node
#guard hasT (pre ++ "Ontology(<http://e/o> Annotation(:src :s))")
  (tr "http://e/o" "http://e/src" "http://e/s")
-- negative: an annotation needs a property and a value
#guard !(readable (ont "SubClassOf(Annotation(:src) :A :B)"))
-- negative: annotations come before the operands, not after
#guard !(readable (ont ("SubClassOf(:A :B " ++ comment ++ ")")))

/-! ## Annotation axioms -/

#guard hasT (ont "AnnotationAssertion(:ap :a :b)") (tr "http://e/a" "http://e/ap" "http://e/b")
#guard hasT (ont "SubAnnotationPropertyOf(:p :q)") (tr "http://e/p" (nsRdfsT ++ "subPropertyOf") "http://e/q")
#guard hasT (ont "AnnotationPropertyDomain(:p :C)") (tr "http://e/p" (nsRdfsT ++ "domain") "http://e/C")
#guard hasT (ont "AnnotationPropertyRange(:p :C)") (tr "http://e/p" (nsRdfsT ++ "range") "http://e/C")
-- a literal is not an annotation subject
#guard !(readable (ont "AnnotationAssertion(:ap \"s\" :b)"))

/-! ## What the reader declines

A construct outside the grammar is a CLEAN failure, never a graph with
the axiom silently missing — a missing axiom makes an inconsistent
ontology look consistent. -/

-- `ObjectPropertyDomain` is part of the grammar and is read
#guard readable "Ontology( ObjectPropertyDomain(<http://e/p> <http://e/C>) )"
-- an unknown axiom keyword
#guard !(readable "Ontology( Frobnicate(<http://e/p> <http://e/C>) )")
-- unbalanced parentheses
#guard !(readable "Prefix( : = <http://e/> )\nOntology( Declaration(Class(:C))")
#guard !(readable "Prefix( : = <http://e/> )\nOntology( Declaration(Class(:C))))")
-- no Ontology
#guard !(readable "Declaration(Class(<http://e/C>))")
-- trailing tokens after the document
#guard !(readable "Ontology( ) Ontology( )")
-- a malformed Prefix
#guard !(readable "Prefix( : <http://e/> )\nOntology( )")
-- a bare name where an IRI is required
#guard !(readable "Ontology( SubClassOf(Thing Nothing) )")
-- the empty document
#guard !(readable "")

/-! ## Cross-syntax: a functional-style document and its RDF/XML twin

OWL 2 Conformance section 2 requires the syntaxes of one test case to
express the same ontology. The mapped graph of the first document is
isomorphic (RDF 1.1 Concepts section 3.6) to the graph of the second. The
pair is `DisjointClasses-001` from the OWL 2 test catalog, shortened. -/

private def twinFs : String :=
  "Prefix( : = <http://example.org/> )\n" ++
  "Ontology( Declaration( Class( :Boy ) ) Declaration( Class( :Girl ) )\n" ++
  "  DisjointClasses( :Boy :Girl ) ClassAssertion( :Boy :Stewie ) )"

private def twinXml (disjoint : String) : String :=
  "<rdf:RDF xml:base=\"http://example.org/\" xmlns=\"http://example.org/\"\n" ++
  "  xmlns:owl=\"http://www.w3.org/2002/07/owl#\"\n" ++
  "  xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\">\n" ++
  "<owl:Ontology/>\n<owl:Class rdf:about=\"Boy\"/>\n<owl:Class rdf:about=\"Girl\"/>\n" ++
  "<rdf:Description rdf:about=\"Boy\"><owl:disjointWith rdf:resource=\"" ++ disjoint ++ "\"/>\n" ++
  "</rdf:Description>\n<Boy rdf:about=\"Stewie\"/>\n</rdf:RDF>"

private def twinIso (xml : String) : Bool :=
  match gOf twinFs,
        L4Factoidal.Syntax.RdfXml.parseRdfXml xml (some "http://example.org/") with
  | some a, .ok b => Graph.isomorphic? a (Mapping.Presentation.canonical b)
  | _, _ => false

#guard twinIso (twinXml "Girl")
-- negative: the same document with a different disjoint class is not isomorphic
#guard !(twinIso (twinXml "Boy"))
#guard !(twinIso (twinXml "Dog"))

end L4Factoidal.OWL.FS
