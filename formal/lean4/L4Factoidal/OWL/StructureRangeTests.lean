/-
Domain/range reverse mapping tests. The inputs are presentations of RDF
graphs. These checks inspect the structural result directly, without a
functional-syntax fallback or an OWL 2 DL classification.
-/
import L4Factoidal.OWL.StructureFromRdf
import L4Factoidal.OWL.Profiles

namespace L4Factoidal.OWL.Struct.FromRdf.RangeTests
open L4Factoidal.RDF

private def p : WfIri := ⟨"urn:probe:p", rfl⟩
private def q : WfIri := ⟨"urn:probe:q", rfl⟩
private def a : WfIri := ⟨"urn:probe:a", rfl⟩
private def ty : WfIri := ⟨rdfTypeS, rfl⟩
private def domain : WfIri := ⟨nsRdfs ++ "domain", rfl⟩
private def range : WfIri := ⟨nsRdfs ++ "range", rfl⟩
private def cls : WfIri := ⟨nsOwl ++ "Class", rfl⟩
private def dt : WfIri := ⟨nsRdfs ++ "Datatype", rfl⟩
private def obj : WfIri := ⟨nsOwl ++ "ObjectProperty", rfl⟩
private def dp : WfIri := ⟨nsOwl ++ "DatatypeProperty", rfl⟩
private def ann : WfIri := ⟨nsOwl ++ "AnnotationProperty", rfl⟩
private def inv : WfIri := ⟨nsOwl ++ "inverseOf", rfl⟩
private def trans : WfIri := ⟨nsOwl ++ "TransitiveProperty", rfl⟩
private def complement : WfIri := ⟨nsOwl ++ "datatypeComplementOf", rfl⟩
private def label : WfIri := ⟨nsRdfs ++ "label", rfl⟩

private def edge (s r t : WfIri) : Triple := ⟨.iri s, r, .iri t⟩

private def reads (g : Graph) (test : Axiom → Bool) : Bool :=
  match ontologyOfGraph g with
  | .ok o => o.axioms.any test
  | .error _ => false

private def rejects (g : Graph) (reason : String) : Bool :=
  match ontologyOfGraph g with
  | .ok _ => false
  | .error msg => msg.startsWith reason

-- The six alternatives in Mapping Table 16. Declarations may come last.
#guard reads [edge p range a, edge a ty cls, edge p ty obj] fun
  | .objectPropertyRange [] (.prop x) (.cls y) => x == p && y == a
  | _ => false
#guard reads [edge p ty trans, edge p domain DS.thing] fun
  | .objectPropertyDomain [] (.prop x) (.cls y) => x == p && y == DS.thing
  | _ => false
#guard reads [edge p ty dp, edge p domain a, edge a ty cls] fun
  | .dataPropertyDomain [] x (.cls y) => x == p && y == a
  | _ => false
#guard reads [edge p ty dp, edge p range a, edge a ty dt] fun
  | .dataPropertyRange [] x (.datatype y) => x == p && y == a
  | _ => false
#guard reads [edge p ty ann, edge p domain a] fun
  | .annotationPropertyDomain [] x y => x == p && y == a
  | _ => false
#guard reads [edge label range a] fun
  | .annotationPropertyRange [] x y => x == label && y == a
  | _ => false
#guard rejects [edge p ty ann, ⟨.iri p, range, .bnode "x"⟩] "annotation domain/range"

-- A declared class is not a data range, even when the catalogue's other
-- serialization uses an object property. Triple order and repeats cannot
-- select a different property kind.
private def wrongRange := [edge p ty dp, edge a ty cls, edge p range a]
#guard rejects wrongRange "expected a data range"
#guard rejects (wrongRange.reverse ++ wrongRange) "expected a data range"
#guard rejects [edge p ty obj, edge p domain xsdString] "expected a class expression"
#guard rejects [edge p ty dp, edge p domain DS.rdfsLiteral] "expected a class expression"
#guard rejects [edge p ty obj, edge p range a] "undefined domain/range expression"
#guard rejects [edge p ty dp, edge p range a, edge a ty dt, edge a ty cls] "ambiguous class"
#guard rejects [edge p domain DS.thing] "undeclared domain/range property"
#guard [obj, dp, ann].all fun x => [obj, dp, ann].all fun y =>
  x == y || rejects [edge p ty x, edge p range a, edge p ty y] "ambiguous domain/range property"
-- Punning between a property and a class is legal.
#guard reads [edge p ty dp, edge p ty cls, edge p domain p] fun
  | .dataPropertyDomain [] x (.cls y) => x == p && y == p
  | _ => false

-- Table 11 requires a unique, declared object property for the inverse.
private def inverseDomain : Triple := ⟨.bnode "inv", domain, .iri DS.thing⟩
private def inverse (x : WfIri) : Triple := ⟨.bnode "inv", inv, .iri x⟩
#guard reads [inverseDomain, inverse p, inverse p, edge p ty obj] fun
  | .objectPropertyDomain [] (.inverse x) (.cls y) => x == p && y == DS.thing
  | _ => false
#guard rejects [inverseDomain, inverse p, edge p ty dp] "expected a declared object property"
#guard rejects [inverseDomain, inverse p, inverse q, edge p ty obj, edge q ty obj]
  "expected a declared object property"

-- A contradiction needs positive declaration evidence. A missing
-- declaration or an unread expression cannot supply that evidence.
#guard domainRangeConflict wrongRange
#guard domainRangeConflict (wrongRange.reverse ++ wrongRange)
#guard domainRangeConflict [edge p ty dp, edge p domain DS.rdfsLiteral]
#guard domainRangeConflict [edge p ty obj, edge p range xsdString]
#guard domainRangeConflict [edge p ty ann, edge p ty obj, edge p domain a]
#guard domainRangeConflict [edge p ty dp, edge p range a, edge a ty dt, edge a ty cls]
#guard domainRangeConflict [inverseDomain, inverse p, edge p ty dp]
#guard !domainRangeConflict [inverseDomain, inverse p]
#guard !domainRangeConflict [edge p ty dp, edge p range a]
#guard !domainRangeConflict [edge p range a, edge a ty cls]
#guard !domainRangeConflict [edge p ty ann, edge p range DS.thing]
#guard !domainRangeConflict [edge p ty dp, edge p ty cls, edge p domain p]
#guard !domainRangeConflict [edge p ty dp, edge p range xsdString]
#guard !domainRangeConflict [edge p ty dp, edge p q a, edge a ty cls]
#guard [cls, ⟨nsOwl ++ "Restriction", rfl⟩].all fun marker =>
  domainRangeConflict [edge p ty dp, ⟨.iri p, range, .bnode "y"⟩,
    ⟨.bnode "y", ty, .iri marker⟩]

-- Nested operands must also have the right sort.
private def nested (target : WfIri) : Graph :=
  [edge p ty dp, ⟨.iri p, range, .bnode "r"⟩, ⟨.bnode "r", ty, .iri dt⟩,
   ⟨.bnode "r", complement, .iri target⟩]
#guard reads (nested DS.rdfPlainLiteral) fun
  | .dataPropertyRange [] x (.complement (.datatype y)) => x == p && y == DS.rdfPlainLiteral
  | _ => false
#guard rejects (nested DS.nothing) "expected a data range"
#guard rejects (edge a ty cls :: nested a) "expected a data range"
private def twoComplements : Graph :=
  ⟨.bnode "r", complement, .iri xsdString⟩ :: nested DS.rdfPlainLiteral
#guard rejects twoComplements "expected a data range"
#guard rejects twoComplements.reverse "expected a data range"
#guard !domainRangeConflict twoComplements
#guard reads (nested xsdString ++ nested xsdString) fun
  | .dataPropertyRange [] _ (.complement (.datatype y)) => y == xsdString
  | _ => false
-- Table 14's OWL 1 enumeration of no values denotes the empty data range.
#guard reads [edge p ty dp, ⟨.iri p, range, .bnode "r"⟩,
    ⟨.bnode "r", ty, .iri ⟨nsOwl ++ "DataRange", rfl⟩⟩,
    ⟨.bnode "r", ⟨nsOwl ++ "oneOf", rfl⟩, .iri ⟨nsRdf ++ "nil", rfl⟩⟩] fun
  | .dataPropertyRange [] _ (.complement (.datatype y)) => y == DS.rdfsLiteral
  | _ => false

-- Classifying a valid mixed graph does not drop its annotation axiom.
#guard match ontologyOfGraph [edge p ty dp, edge p range DS.rdfPlainLiteral,
    edge q ty obj, edge q range a, edge a ty cls, edge label domain a] with
  | .ok o => o.axioms.length == 6 && Profiles.inEL o && Profiles.inQL o && Profiles.inRL o
  | .error _ => false

end L4Factoidal.OWL.Struct.FromRdf.RangeTests
