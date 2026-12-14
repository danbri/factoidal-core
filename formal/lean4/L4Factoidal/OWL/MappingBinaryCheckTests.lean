import L4Factoidal.OWL.MappingBinaryCheck
import L4Factoidal.OWL.MappingDeclarationCheck

/-! Positive witnesses and side-condition failures for the named-subject matcher. -/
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
#guard (binary a ⟨.bnode "s", owlSameAs, .iri y⟩).isNone

end L4Factoidal.OWL.Mapping.Axioms.BinaryCheckTests
