import L4Factoidal.OWL.MappingBinaryCheck
import L4Factoidal.OWL.MappingDeclarationCheck

/-! Positive witnesses and side-condition failures for the Table 16 matcher. -/
namespace L4Factoidal.OWL.Mapping.Axioms.BinaryCheckTests
open L4Factoidal.RDF Struct

private def x : WfIri := ⟨"urn:test:x", rfl⟩
private def y : WfIri := ⟨"urn:test:y", rfl⟩
private def p : WfIri := ⟨"urn:test:p", rfl⟩
private def q : WfIri := ⟨"urn:test:q", rfl⟩
private def c : WfIri := ⟨"urn:test:c", rfl⟩
private def d : WfIri := ⟨"urn:test:d", rfl⟩

private def a := initialMaps [] [(.cls, c), (.cls, d), (.objectProperty, p),
  (.objectProperty, q), (.dataProperty, x), (.dataProperty, y)]
private def row (s pred o : WfIri) := binary a ⟨.iri s, pred, .iri o⟩
private def lit := Literal.string "v"
private def directional : WfLiteral := ⟨⟨"v", rdfDirLangString, some "en", some .ltr⟩, rfl⟩

#guard [EntityKind.cls, .datatype, .namedIndividual, .objectProperty, .dataProperty,
    .annotationProperty].all fun k =>
  match row x rdfType (declarationType k) with
  | some (.declaration [] k' i) => k == k' && i == x
  | _ => false
#guard [ObjPropChar.functional, .inverseFunctional, .reflexive, .irreflexive,
    .symmetric, .asymmetric, .transitive].all fun k =>
  match row p rdfType (characteristicType k) with
  | some (.objectPropertyCharacteristic [] k' (.prop i)) => k == k' && i == p
  | _ => false
#guard (row x rdfType owlFunctionalProperty).isSome
#guard [rdfsSubClassOf, owlEquivalentClass, owlDisjointWith].all fun pred => (row c pred d).isSome
#guard [rdfsSubPropertyOf, owlEquivalentProperty, owlPropertyDisjointWith].all fun pred =>
  (row p pred q).isSome && (row x pred y).isSome
#guard (row p owlInverseOf q).isSome
#guard (row p rdfsDomain c).isSome && (row x rdfsDomain c).isSome
#guard (row p rdfsRange c).isSome && (row x rdfsRange xsdInteger).isSome
#guard (row xsdInteger owlEquivalentClass xsdDecimal).isSome
#guard (row c owlSameAs d).isSome && (row c owlDifferentFrom d).isSome
#guard (row x rdfType c).isSome
#guard (row x p y).isSome
#guard (binary a ⟨.iri c, x, .literal lit⟩).isSome
#guard (row c rdfType owlDeprecatedClass).isSome && (row p rdfType owlDeprecatedProperty).isSome
#guard [rdfsSubPropertyOf, rdfsDomain, rdfsRange].all fun pred =>
  (row rdfsLabel pred rdfsComment).isSome
#guard match binary a ⟨.iri x, p, .bnode "z"⟩ with
  | some (.objectPropertyAssertion [] (.prop i) (.named u) (.anon "z")) => i == p && u == x
  | _ => false

-- Missing assignments, category mistakes and unsupported RDF terms.
#guard (row x rdfsRange c).isNone && (row p rdfsRange xsdInteger).isNone
#guard (row x rdfsSubPropertyOf p).isNone && (row c rdfsSubClassOf p).isNone
#guard (row c rdfType owlSymmetricProperty).isNone
#guard (row c x d).isNone && (binary a ⟨.iri c, p, .literal lit⟩).isNone
#guard (binary a ⟨.iri c, x, .literal directional⟩).isNone
#guard (binary a ⟨.iri c, p, .tripleTerm (.iri x) p (.iri y)⟩).isNone

-- Table 16 accepts anonymous individuals without a declaration.
#guard match binary a ⟨.bnode "s", owlSameAs, .iri y⟩ with
  | some (.sameIndividual [] [.anon "s", .named i]) => i == y
  | _ => false
#guard match binary a ⟨.bnode "s", owlDifferentFrom, .bnode "t"⟩ with
  | some (.differentIndividuals [] [.anon "s", .anon "t"]) => true
  | _ => false
#guard match binary a ⟨.bnode "s", p, .bnode "t"⟩ with
  | some (.objectPropertyAssertion [] (.prop i) (.anon "s") (.anon "t")) => i == p
  | _ => false
#guard match binary a ⟨.bnode "s", x, .literal lit⟩ with
  | some (.dataPropertyAssertion [] i (.anon "s") v) => i == x && v == lit
  | _ => false
#guard (binary a ⟨.bnode "s", x, .literal directional⟩).isNone

-- Anonymous expressions have been assigned by Tables 11–15. They must
-- be looked up at each operand, including the subject.
private def extended : Assignments :=
  { a with
    CE := fun u => match u with
      | .bnode "C" => some (.complement (.cls c))
      | .bnode "D" => some (.someValuesFrom (.prop q) (.cls d))
      | _ => a.CE u
    OPE := fun u => if u == .bnode "P" then some (.inverse p) else a.OPE u
    DR := fun u => if u == .bnode "R" then some (.oneOf [lit]) else a.DR u }

#guard match binary extended ⟨.bnode "s", rdfType, .bnode "C"⟩ with
  | some (.classAssertion [] (.complement (.cls i)) (.anon "s")) => i == c
  | _ => false
#guard match binary extended ⟨.bnode "C", rdfsSubClassOf, .bnode "D"⟩ with
  | some (.subClassOf [] (.complement (.cls i)) (.someValuesFrom (.prop j) (.cls k))) =>
    i == c && j == q && k == d
  | _ => false
#guard [owlEquivalentClass, owlDisjointWith].all fun pred =>
  (binary extended ⟨.bnode "C", pred, .iri d⟩).isSome
#guard [rdfsSubPropertyOf, owlEquivalentProperty, owlPropertyDisjointWith, owlInverseOf].all
    fun pred => (binary extended ⟨.bnode "P", pred, .iri q⟩).isSome
#guard [rdfsDomain, rdfsRange].all fun pred =>
  (binary extended ⟨.bnode "P", pred, .bnode "C"⟩).isSome
#guard [ObjPropChar.functional, .inverseFunctional, .reflexive, .irreflexive,
    .symmetric, .asymmetric, .transitive].all fun k =>
  match binary extended (typeTriple (.bnode "P") (characteristicType k)) with
  | some (.objectPropertyCharacteristic [] k' (.inverse i)) => k == k' && i == p
  | _ => false
#guard (binary extended ⟨.iri x, rdfsRange, .bnode "R"⟩).isSome
#guard (binary extended ⟨.iri xsdInteger, owlEquivalentClass, .bnode "R"⟩).isSome

-- A blank-node label cannot introduce a declaration, datatype definition
-- or deprecated entity. A missing assignment cannot be guessed.
#guard [EntityKind.cls, .datatype, .namedIndividual, .objectProperty, .dataProperty,
    .annotationProperty].all fun k =>
  (binary extended (typeTriple (.bnode "s") (declarationType k))).isNone
#guard (binary extended ⟨.bnode "s", rdfType, .iri owlDeprecatedClass⟩).isNone
#guard (binary {extended with DR := fun _ => some (.datatype xsdInteger)}
  ⟨.bnode "R", owlEquivalentClass, .iri xsdInteger⟩).isNone
#guard (binary a ⟨.bnode "C", rdfsSubClassOf, .iri d⟩).isNone
#guard (binary a ⟨.bnode "P", rdfsSubPropertyOf, .iri q⟩).isNone

theorem anonymous_derivation : Binary extended
    ⟨⟨.bnode "s", rdfType, .bnode "C"⟩, .classAssertion [] (.complement (.cls c)) (.anon "s")⟩ :=
  binary_sound rfl

#print axioms anonymous_derivation

end L4Factoidal.OWL.Mapping.Axioms.BinaryCheckTests
