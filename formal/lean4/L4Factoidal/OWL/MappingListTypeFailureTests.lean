import L4Factoidal.OWL.MappingListTypeFailureCheck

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

-- Table 5 needs at least one node-valued edge for each predicate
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
