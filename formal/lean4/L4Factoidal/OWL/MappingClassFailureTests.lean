import L4Factoidal.OWL.MappingClassFailureCheck

/-! Passing a failure check excludes every compatible population.
A negative result of the check gives no evidence for a successful parse. -/

namespace L4Factoidal.OWL.Mapping.ClassFailureCheck.Tests
open L4Factoidal.RDF

private def person : WfIri := ⟨"urn:test:Person",rfl⟩
private def a : WfIri := ⟨"urn:test:a",rfl⟩
private def b : WfIri := ⟨"urn:test:b",rfl⟩
private def head := typeTriple (.bnode "ontology") owlOntology
private def cls := typeTriple (.iri person) owlClass
private def usage := typeTriple (.iri a) person

/-- A list can mention both individuals and consume each list cell.
Neither effect consumes a type assertion on the individual. -/
private def listing : List Triple := [
  head, typeTriple (.bnode "set") owlAllDifferent,
  ⟨.bnode "set",owlDistinctMembers,.bnode "1"⟩,
  ⟨.bnode "1",rdfFirst,.iri a⟩, ⟨.bnode "1",rdfRest,.bnode "2"⟩,
  ⟨.bnode "2",rdfFirst,.iri b⟩, ⟨.bnode "2",rdfRest,.iri rdfNil⟩,
  usage, typeTriple (.iri b) person]

#guard check [head,usage]
#guard check listing
#guard check (listing.reverse ++ listing)
#guard !check (cls :: listing)
#guard check (typeTriple (.iri a) owlNamedIndividual :: listing)
#guard check (typeTriple (.iri person) rdfsDatatype :: listing)
#guard !check (⟨.bnode "ontology",owlImports,.iri b⟩ :: listing)
#guard !check [head,typeTriple (.iri a) owlThing]
#guard !check [head,typeTriple (.iri a) owlNothing]
#guard !check [head,typeTriple (.iri a) owlDeprecatedClass]
#guard !check [head,typeTriple (.iri a) owlTransitiveProperty]
#guard !check [head,typeTriple (.iri a) rdfList]
#guard !check [head,typeTriple (.bnode "a") person]

-- Table 7 can recover a declaration from an axiom frame alone.
#guard !check (listing ++ [
  typeTriple (.bnode "f") owlAxiom,
  ⟨.bnode "f",owlAnnotatedSource,.iri person⟩,
  ⟨.bnode "f",owlAnnotatedProperty,.iri rdfType⟩,
  ⟨.bnode "f",owlAnnotatedTarget,.iri owlClass⟩])

-- CP 6 can reject these reserved predicate declarations, but CP 1–5
-- must allow for their assignments. A data property needs a literal.
#guard !check (typeTriple (.iri rdfType) owlObjectProperty :: listing)
#guard !check (typeTriple (.iri rdfType) owlAnnotationProperty :: listing)
#guard !check (typeTriple (.iri rdfType) owlOntologyProperty :: listing)
#guard !check (typeTriple (.iri rdfType) owlSymmetricProperty :: listing)
#guard check (typeTriple (.iri rdfType) owlDatatypeProperty :: listing)

theorem presentation (xs : List Triple) : check (xs.reverse ++ xs) = check xs :=
  check_congr (GraphDen.ofList_eq_iff.mpr (by simp))

theorem excludes {Id : Type} {d : RdfInput Id} {xs : List Triple}
    (same : GraphDen.ofList xs = GraphDen.ofList listing)
    (read : d.fetch d.start = some (GraphDen.ofList xs)) : d.PopulationFailure :=
  sound read ((check_congr same).trans (by decide +kernel))

#print axioms presentation
#print axioms excludes
end L4Factoidal.OWL.Mapping.ClassFailureCheck.Tests
