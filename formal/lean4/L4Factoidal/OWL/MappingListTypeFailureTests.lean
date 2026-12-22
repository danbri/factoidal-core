import L4Factoidal.OWL.MappingListTypeFailureCheck
import L4Factoidal.OWL.MappingListReadings

/-! The test is sufficient for non-mappability. A refusal alone
leaves the existence of a mapping open. -/

namespace L4Factoidal.OWL.Mapping.ListTypeFailureCheck.Tests
open L4Factoidal.RDF

private def head := typeTriple (.bnode "ontology") owlOntology
private def cell := Subject.bnode "cell"
private def mark := typeTriple cell rdfList
private def item : WfIri := ⟨"urn:example:item",rfl⟩
private def literal : Triple := ⟨cell,rdfFirst,.literal (Literal.string "item")⟩
private def named : Triple := ⟨cell,rdfFirst,.iri item⟩
private def anon : Triple := ⟨cell,rdfFirst,.bnode "item"⟩
private def stop : Triple := ⟨cell,rdfRest,.iri rdfNil⟩
private def more : Triple := ⟨cell,rdfRest,.bnode "more"⟩
private def wrong : Triple := ⟨cell,rdfRest,.iri item⟩
private def imp : Triple := ⟨.bnode "ontology",owlImports,.iri item⟩
private def declared (p k : WfIri) := typeTriple (.iri p) k
private def typed := [head,mark,literal,stop]

-- Table 5 is evaluated after header extraction. A literal first
-- value with a resource-valued rest separates the two readings.
theorem literal_cell :
    mark ∈ FirstReading.remainder .iriOrBlank (.ofList [mark,literal,stop]) ∧
    mark ∉ FirstReading.remainder .anyObject (.ofList [mark,literal,stop]) := by
  rw [FirstReading.extra_removal]
  refine ⟨⟨by simp [GraphDen.mem_ofList],?_⟩,rfl,rfl,
    ⟨Literal.string "item", by rw [GraphDen.mem_ofList]; exact .tail _ (.head _)⟩,
    ⟨.iri rdfNil, by rw [GraphDen.mem_ofList]; exact .tail _ (.tail _ (.head _))⟩⟩
  have no : ¬ NodeEdge (.ofList [mark,literal,stop]) cell rdfFirst := by
    rintro ⟨t,mem,_,hp,ok⟩
    rw [GraphDen.mem_ofList] at mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (by decide : mark.p ≠ rdfFirst) hp
    rcases List.mem_cons.mp mem with rfl | mem
    · contradiction
    · rw [List.mem_singleton] at mem
      exact (by decide : stop.p ≠ rdfFirst) (mem ▸ hp)
  rintro ⟨_,e | ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩ | ⟨_,f,_⟩⟩
  · exact (by decide : mark.o ≠ .iri owlOntology) e
  · exact (by decide : mark.o ≠ .iri rdfsClass) e
  · exact (by decide : mark.o ≠ .iri owlClass) e
  · exact (by decide : mark.o ≠ .iri rdfProperty) e
  · exact no f

#print axioms literal_cell

-- This reading requires an IRI or blank object for each predicate
-- at this cell. The same predicate at a different cell cannot help.
#guard check typed
#guard check (typed.reverse ++ typed)
#guard check [head,mark,literal,more]
#guard check [head,mark,named]
#guard check [head,mark,stop]
#guard check [head,mark,stop,⟨.bnode "other",rdfFirst,.iri item⟩]
#guard !check (named :: typed)
#guard !check (anon :: typed)
#guard !check [head,mark,named,more]
#guard !check [head,literal,stop]

-- A non-nil IRI cannot be a sequence tail. A separate valid reading
-- of the list does not account for the additional triple.
private def broken := [head,literal,wrong]
#guard check broken
#guard check (stop :: broken)
#guard check [head,named,more,⟨.bnode "more",rdfRest,.iri item⟩]
#guard check [head,named,mark,wrong]
#guard !check [head,named,stop]
#guard !check [head,named,more]

-- Class and property declarations can allow other readings before
-- DL vocabulary checks. An IRI cannot be the object of a data assertion.
#guard !check (declared rdfList owlClass :: typed)
#guard !check (declared rdfType owlObjectProperty :: typed)
#guard !check (declared rdfType owlAnnotationProperty :: typed)
#guard !check (declared rdfRest owlAnnotationProperty :: broken)
#guard !check (declared rdfRest owlSymmetricProperty :: broken)
#guard !check (declared rdfRest owlObjectProperty :: broken)
#guard check (declared rdfRest owlDatatypeProperty :: broken)
#guard check (declared rdfType owlDatatypeProperty :: typed)
#guard !check (imp :: typed)
#guard !check (imp :: broken)
#guard !check []
#guard !check [head,typeTriple (.iri item) rdfList]
#guard !check [head,typeTriple cell owlNamedIndividual]

example {fetch : WfIri → Option GraphDen} {o : StructuralOntology} :
    ¬ Maps fetch (.ofList typed) (fun _ _ => False) o :=
  sound (by decide)

example {fetch : WfIri → Option GraphDen} {o : StructuralOntology} :
    ¬ Maps fetch (.ofList broken) (fun _ _ => False) o :=
  sound (by decide)

end L4Factoidal.OWL.Mapping.ListTypeFailureCheck.Tests
