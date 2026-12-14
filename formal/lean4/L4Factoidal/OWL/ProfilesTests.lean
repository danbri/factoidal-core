/-
L4Factoidal.OWL.ProfilesTests — the profile checkers and the reverse
mapping on small ontologies.

The round-trip examples are written in the functional-style syntax and read twice:
as parsed (`FS.parseOntology`), and through its RDF graph
(`FS.parseFunctionalSyntax`, then `Struct.FromRdf.ontologyOfGraph`). The
guards state the three verdicts (EL, QL, RL) and that the two readings
give the same verdicts and the same axiom kinds. The final section
exercises the structural grammar directly, including malformed trees
that a parser could refuse to construct.
-/
import L4Factoidal.OWL.Profiles
import L4Factoidal.OWL.StructureFromRdf
import L4Factoidal.OWL.FunctionalSyntax

namespace L4Factoidal.OWL.ProfilesTests

open L4Factoidal.OWL.Struct
open L4Factoidal.OWL.Profiles

def verdicts (o : Ontology) : List Bool := [inEL o, inQL o, inRL o]

def wrap (body : String) : String :=
  "Prefix(:=<http://example.org/>)\n\
   Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
   Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\
   Ontology(<http://example.org/o>\n\
   Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))\n\
   Declaration(ObjectProperty(:p)) Declaration(ObjectProperty(:q)) Declaration(ObjectProperty(:r))\n\
   Declaration(DataProperty(:d)) Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\n"
    ++ body ++ "\n)"

/-- The verdicts of the functional-style document as parsed. -/
def direct (body : String) : Option (List Bool) :=
  (FS.parseOntology (wrap body)).map verdicts

/-- The verdicts through the RDF graph and the reverse mapping. -/
def viaRdf (body : String) : Option (List Bool) :=
  match FS.parseFunctionalSyntax (wrap body) with
  | none => none
  | some g =>
      match FromRdf.ontologyOfGraph g with
      | .ok o => some (verdicts o)
      | .error _ => none

def sortedNames (o : Ontology) : List String :=
  ((o.axioms.map axiomName).filter (· != "AnnotationAssertion")).mergeSort (fun a b => !decide (b < a))

/-- Both readings give the same axiom kinds. -/
def sameKinds (body : String) : Bool :=
  match FS.parseOntology (wrap body), FS.parseFunctionalSyntax (wrap body) with
  | some o, some g =>
      match FromRdf.ontologyOfGraph g with
      | .ok o2 => sortedNames o == sortedNames o2
      | .error _ => false
  | _, _ => false

/-- The verdicts, required to agree between the two readings. -/
def both (body : String) : Option (List Bool) :=
  if direct body == viaRdf body && sameKinds body then direct body else none

-- In all three profiles.
#guard both "SubClassOf(:A :B)" == some [true, true, true]
#guard both "ClassAssertion(:A :a) ObjectPropertyAssertion(:p :a :b)" == some [true, true, true]
-- An existential on the right: EL and QL (class filler), not RL.
#guard both "SubClassOf(:A ObjectSomeValuesFrom(:p :B))" == some [true, true, false]
-- An existential on the left with a class other than owl:Thing: EL and RL, not QL.
#guard both "SubClassOf(ObjectSomeValuesFrom(:p :B) :A)" == some [true, false, true]
#guard both "SubClassOf(ObjectSomeValuesFrom(:p owl:Thing) :A)" == some [true, true, true]
-- Universal quantification on the right: RL only.
#guard both "SubClassOf(:A ObjectAllValuesFrom(:p :B))" == some [false, false, true]
-- ... and on the left: no profile.
#guard both "SubClassOf(ObjectAllValuesFrom(:p :B) :A)" == some [false, false, false]
-- Union on the left: RL only. Union on the right: none.
#guard both "SubClassOf(ObjectUnionOf(:A :B) :C)" == some [false, false, true]
#guard both "SubClassOf(:C ObjectUnionOf(:A :B))" == some [false, false, false]
-- Max cardinality 1 on the right is RL; 2 is not.
#guard both "SubClassOf(:A ObjectMaxCardinality(1 :p))" == some [false, false, true]
#guard both "SubClassOf(:A ObjectMaxCardinality(2 :p))" == some [false, false, false]
#guard both "SubClassOf(:A ObjectMinCardinality(1 :p))" == some [false, false, false]
-- Complement of a subclass expression on the right: QL and RL.
#guard both "SubClassOf(:A ObjectComplementOf(:B))" == some [false, true, true]
-- Inverse properties: QL and RL, not EL.
#guard both "SubObjectPropertyOf(ObjectInverseOf(:p) :q)" == some [false, true, true]
#guard both "InverseObjectProperties(:p :q)" == some [false, true, true]
-- Property chains: EL and RL, not QL.
#guard both "SubObjectPropertyOf(ObjectPropertyChain(:p :q) :r)" == some [true, false, true]
-- Characteristics.
#guard both "TransitiveObjectProperty(:p)" == some [true, false, true]
#guard both "ReflexiveObjectProperty(:p)" == some [true, true, false]
#guard both "SymmetricObjectProperty(:p)" == some [false, true, true]
-- Irreflexive: the QL production has no such alternative (section 3.2.5).
#guard both "IrreflexiveObjectProperty(:p)" == some [false, false, true]
#guard both "FunctionalObjectProperty(:p)" == some [false, false, true]
#guard both "FunctionalDataProperty(:d)" == some [true, false, true]
-- Equality of individuals: not QL.
#guard both "SameIndividual(:a :b)" == some [true, false, true]
#guard both "DifferentIndividuals(:a :b)" == some [true, true, true]
-- DisjointUnion: no profile.
#guard both "DisjointUnion(:A :B :C)" == some [false, false, false]
-- Datatypes: xsd:int is RL only; owl:real is EL and QL only.
#guard both "DataPropertyRange(:d xsd:int)" == some [false, false, true]
#guard both "DataPropertyRange(:d owl:real)" == some [true, true, false]
#guard both "DataPropertyAssertion(:d :a \"1\"^^xsd:integer)" == some [true, true, true]
#guard both "DataPropertyAssertion(:d :a \"1\"^^xsd:boolean)" == some [false, false, true]
-- A tagged literal survives the functional syntax ↔ RDF round trip.
#guard both "DataPropertyAssertion(:d :a \"hello\"@en)" == some [true, true, true]
#guard both "DataPropertyRange(:d <http://www.w3.org/1999/02/22-rdf-syntax-ns#PlainLiteral>)"
  == some [true, true, true]
-- rdf:langString is absent from OWL 2 Structural Specification §4 and
-- therefore has no implicit declaration (Table 5). The FS grammar can
-- represent this IRI. The graph has no DR assignment (Mapping Table 9).
#guard direct "DataPropertyRange(:d <http://www.w3.org/1999/02/22-rdf-syntax-ns#langString>)"
  == some [false, false, false]
#guard viaRdf "DataPropertyRange(:d <http://www.w3.org/1999/02/22-rdf-syntax-ns#langString>)"
  == none
-- owl:Thing as a superclass is outside RL.
#guard both "SubClassOf(:A owl:Thing)" == some [true, true, false]
-- Equivalent classes: RL wants equivClassExpression, QL subClassExpression.
#guard both "EquivalentClasses(:A ObjectIntersectionOf(:B :C))" == some [true, false, true]
#guard both "EquivalentClasses(:A ObjectSomeValuesFrom(:p owl:Thing))" == some [true, true, false]
-- Keys: EL and RL.
#guard both "HasKey(:A (:p) (:d))" == some [true, false, true]
-- Nominals: one individual is EL; several on the left are RL.
#guard both "SubClassOf(ObjectOneOf(:a) :A)" == some [true, false, true]
#guard both "SubClassOf(ObjectOneOf(:a :b) :A)" == some [false, false, true]
-- Negative assertions: not QL.
#guard both "NegativeObjectPropertyAssertion(:p :a :b)" == some [true, false, true]
-- Disjoint properties: not EL.
#guard both "DisjointObjectProperties(:p :q)" == some [false, true, true]
-- Self restriction: EL only.
#guard both "SubClassOf(:A ObjectHasSelf(:p))" == some [true, false, false]

/-! ### The EL restriction on ranges and chains (section 2.2.6) -/

-- A range on the super-property of a chain must also be imposed on the
-- last property of the chain.
#guard direct "SubObjectPropertyOf(ObjectPropertyChain(:p :q) :r) ObjectPropertyRange(:r :A)"
  == some [false, false, true]
#guard direct "SubObjectPropertyOf(ObjectPropertyChain(:p :q) :r) ObjectPropertyRange(:r :A) \
               ObjectPropertyRange(:q :A)" == some [true, false, true]
-- ... also through a super-property of the last property.
#guard direct "SubObjectPropertyOf(ObjectPropertyChain(:p :q) :r) ObjectPropertyRange(:r :A) \
               SubObjectPropertyOf(:q :p) ObjectPropertyRange(:p :A)" == some [true, false, true]

-- Reordering an intersection at the chain tail leaves the range unchanged.
#guard direct "SubObjectPropertyOf(ObjectPropertyChain(:p :q) :r) \
               ObjectPropertyRange(:r ObjectIntersectionOf(:A :B)) \
               ObjectPropertyRange(:q ObjectIntersectionOf(:B :A))" == some [true, false, true]
#guard direct "SubObjectPropertyOf(ObjectPropertyChain(:p :q) :r) \
               ObjectPropertyRange(:r ObjectIntersectionOf(:A :B)) \
               ObjectPropertyRange(:q ObjectIntersectionOf(:B :C))" == some [false, false, true]

/-! ### Complete grammars, OWL 2 Profiles §6

The structural data types carry lists, so the checker must enforce
the operand count even when called independently of the parser. -/

namespace Grammar

open L4Factoidal.RDF


private def a : WfIri := ⟨"urn:a", rfl⟩
private def b : WfIri := ⟨"urn:b", rfl⟩
private def x : ClassExpr := .cls a
private def d : DataRange := .datatype xsdString

#guard !elCE (.intersection [])
#guard !elCE (.intersection [x])
#guard !qlSuper (.intersection [x])
#guard !rlSub (.intersection [x])
#guard !rlSub (.union [x])
#guard !rlSuper (.intersection [])
#guard !rlEquiv (.intersection [x])
#guard !rlSub (.oneOf [])
#guard !elCE (.dataSomeValuesFrom [] d)
#guard !qlSub (.dataSomeValuesFrom [a,b] d)
#guard !qlSuper (.dataSomeValuesFrom [] d)
#guard !rlSub (.dataSomeValuesFrom [] d)
#guard !rlSuper (.dataAllValuesFrom [] d)
#guard !rlDR (.intersection [d])
#guard !elAxiom (.subObjectPropertyOf [] (.chain []) (.prop a))
#guard !rlAxiom (.subObjectPropertyOf [] (.chain [.prop b]) (.prop a))
#guard !rlAxiom (.equivalentClasses [] [x])
#guard !qlAxiom (.differentIndividuals [] [.named a])
#guard !elAxiom (.disjointClasses [] [x])
#guard !rlAxiom (.sameIndividual [] [])
#guard !qlAxiom (.equivalentObjectProperties [] [.prop a])
#guard !elAxiom (.equivalentDataProperties [] [a])
#guard !rlAxiom (.disjointDataProperties [] [a])
#guard !elAxiom (.declaration [] .datatype xsdBoolean)
#guard !qlAxiom (.declaration [] .datatype ⟨"http://www.w3.org/2001/XMLSchema#int",rfl⟩)
#guard !rlAxiom (.declaration [] .objectProperty
  ⟨"http://www.w3.org/2002/07/owl#topObjectProperty", rfl⟩)

-- The minimum valid lengths. Repeated operands count at the syntax level.
#guard elCE (.intersection [x,x])
#guard qlSuper (.intersection [x,x])
#guard rlSub (.union [x,x])
#guard rlSub (.oneOf [.named a])
#guard drOk elDatatypes true (.intersection [d,d])
#guard !drOk qlDatatypes false (.intersection [d,.intersection [d]])
#guard qlSuper (.dataSomeValuesFrom [a] d)
#guard qlSub (.dataSomeValuesFrom [a] d)
#guard elCE (.dataSomeValuesFrom [a,b] d)
#guard rlSuper (.dataAllValuesFrom [a,b] d)
#guard rlSub (.dataSomeValuesFrom [a,b] d)
#guard elAxiom (.subObjectPropertyOf [] (.chain [.prop a,.prop b]) (.prop a))
#guard qlAxiom (.differentIndividuals [] [.named a,.named b])
#guard rlAxiom (.sameIndividual [] [.named a,.named b])
#guard rlAxiom (.equivalentClasses [] [x,.cls b])
#guard elAxiom (.equivalentDataProperties [] [a,b])
#guard qlAxiom (.equivalentObjectProperties [] [.prop a,.prop b])
#guard rlAxiom (.disjointDataProperties [] [a,b])
#guard elAxiom (.declaration [] .datatype xsdString)
#guard qlAxiom (.declaration [] .datatype a)
#guard rlAxiom (.declaration [] .datatype xsdBoolean)
#guard rlAxiom (.declaration [] .objectProperty b)

-- Data intersections are unordered. The arguments to DataSomeValuesFrom
-- form a tuple, so swapping the properties changes the expression.
private def e : DataRange := .datatype ⟨"http://www.w3.org/2001/XMLSchema#integer",rfl⟩
#guard Structural.sameRange (.intersection [d,e]) (.intersection [e,d])
#guard !Structural.sameClass (.dataSomeValuesFrom [a,b] d) (.dataSomeValuesFrom [b,a] d)

-- OWL 2 Profiles §§2.2.1, 3.2.1, 4.2.1. The literal bridge does
-- not introduce later RDF names into the datatype vocabulary.
private def tagged : WfLiteral := ⟨⟨"hello", rdfLangString, some "en", none⟩, rfl⟩
private def directed : WfLiteral := ⟨⟨"hello", rdfDirLangString, some "en", some .ltr⟩, rfl⟩
private def allAccept (ax : Axiom) : Bool := elAxiom ax && qlAxiom ax && rlAxiom ax
private def allReject (ax : Axiom) : Bool := !elAxiom ax && !qlAxiom ax && !rlAxiom ax
#guard allReject (.declaration [] .datatype rdfLangString)
#guard allReject (.declaration [] .datatype rdfDirLangString)
#guard allReject (.datatypeDefinition [] rdfLangString d)
#guard allReject (.datatypeDefinition [] rdfDirLangString d)
#guard allReject (.dataPropertyRange [] a (.datatype rdfLangString))
#guard allReject (.dataPropertyRange [] a (.datatype rdfDirLangString))
#guard allAccept (.dataPropertyAssertion [] a (.named a) tagged)
#guard allReject (.dataPropertyAssertion [] a (.named a) directed)
#guard litOk [nsRdf ++ "PlainLiteral"] tagged
#guard !litOk [rdfLangString.val] tagged
#guard !litOk [rdfDirLangString.val] directed
#guard drOk elDatatypes true (.oneOf [tagged])
#guard !drOk elDatatypes true (.oneOf [directed])
#guard elCE (.dataHasValue a tagged)
#guard !rlSuper (.dataHasValue a directed)

end Grammar

end L4Factoidal.OWL.ProfilesTests
