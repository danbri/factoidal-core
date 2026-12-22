import L4Factoidal.OWL.RdfBased.DisjointModelCheck

/-! Positive model certificates and refusals. Failure of this
particular assignment does not establish inconsistency. -/
namespace L4Factoidal.OWL.RdfBased.DisjointModelCheck.Tests
open L4Factoidal.RDF Spec2004 RL SharedRestrictionCheck

private def a : WfIri := ⟨"urn:a",rfl⟩
private def b : WfIri := ⟨"urn:b",rfl⟩
private def p : WfIri := ⟨"urn:p",rfl⟩
private def q : WfIri := ⟨"urn:q",rfl⟩
private def x : WfIri := ⟨"urn:x",rfl⟩
private def y : WfIri := ⟨"urn:y",rfl⟩
private def z : WfIri := ⟨"urn:z",rfl⟩
private def edge (s pred o : WfIri) : Triple := ⟨.iri s,pred,.iri o⟩
private def header : Triple := ⟨.bnode "ontology",rdfType,.iri VocabularyTables.owlOntology⟩
private def apart := edge a owlDisjointWith b
private def classes := [apart,edge x rdfType a,edge y rdfType b]
private def declared := [header,edge a rdfType owlClass,edge b rdfType owlClass,
  edge x rdfType owlThing,edge y rdfType owlThing] ++ classes

-- Two nonempty, disjoint classes. Their members must differ.
#guard check classes
#guard check declared
#guard check (edge b owlDisjointWith a :: declared)
#guard check (declared.reverse ++ declared)
#guard check (edge x owlDifferentFrom y :: declared)
#guard !check (edge x owlSameAs y :: declared)
#guard !check (edge x rdfType b :: classes)
#guard !check (edge b owlDisjointWith b :: declared)
#guard !check [edge owlThing owlDisjointWith b,edge x rdfType b]

private def disjoint := edge p owlPropertyDisjointWith q
private def edges := [disjoint,edge z p x,edge z q y]
private def roles := [header,edge p rdfType owlObjectProperty,edge q rdfType owlObjectProperty] ++ edges

-- The same subject, two properties and distinct targets.
#guard check edges
#guard check roles
#guard check (edge q owlPropertyDisjointWith p :: roles)
#guard check (roles.reverse ++ roles)
#guard check (roles ++ classes)
#guard !check (edge z p y :: roles)
#guard !check (edge z q x :: roles)
#guard !check (edge x owlSameAs y :: roles)
#guard !check (edge p owlSameAs q :: roles)
#guard !check (⟨.iri z,q,.literal (Literal.string "data")⟩ :: edges)
#guard !check (⟨.iri z,q,.iri rdfFirst⟩ :: edges)

-- Blank nodes share their assignment. An IRI with the same spelling
-- remains an independent key. The class can also be anonymous.
private def anon : List Triple :=
  [⟨.bnode "A",owlDisjointWith,.iri b⟩,⟨.iri x,rdfType,.bnode "A"⟩,
   ⟨.bnode "urn:x",rdfType,.iri b⟩]
#guard check anon
#guard !check (⟨.bnode "urn:x",rdfType,.bnode "A"⟩ :: anon)
#guard !check (⟨.iri x,rdfType,.iri b⟩ :: anon)

theorem same_graph (xs : List Triple) : check (xs ++ xs.reverse) = check xs :=
  check_congr (fun _ => by simp)

variable {o : JointDatatypes.Options} (pair : Model.Expanded.XmlPair o)
  (tag : String → Prop) (r : Reading) (multiple : Bool)
include pair

theorem inhabited_classes :
    Rdf2004.Consistent (JointDatatypes.rdf o AliasJoint.admitted tag r) multiple
      (· = graph2004 classes (by decide)) :=
  consistent pair tag r multiple (xs := classes) (by decide) (by decide +kernel)

theorem inhabited_properties :
    Rdf2004.Consistent (JointDatatypes.rdf o AliasJoint.admitted tag r) multiple
      (· = graph2004 edges (by decide)) :=
  consistent pair tag r multiple (xs := edges) (by decide) (by decide +kernel)

#print axioms same_graph
#print axioms inhabited_classes
#print axioms inhabited_properties
end L4Factoidal.OWL.RdfBased.DisjointModelCheck.Tests
