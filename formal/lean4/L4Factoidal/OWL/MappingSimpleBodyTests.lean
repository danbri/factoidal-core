import L4Factoidal.OWL.MappingSimpleBodyCheck

/-! Distinguish a stranded blank node from a permitted use of the
same syntax inside a larger expression or annotation. -/
namespace L4Factoidal.OWL.Mapping.SimpleBodyCheck.Tests
open L4Factoidal.RDF

private def a : WfIri := ⟨"urn:a",rfl⟩
private def p : WfIri := ⟨"urn:p",rfl⟩
private def head := typeTriple (.bnode "doc") owlOntology
private def named := typeTriple (.iri a) owlNamedIndividual
private def anon := typeTriple (.bnode "x") owlNamedIndividual
private def op := typeTriple (.iri p) owlObjectProperty
private def assertion : Triple := ⟨.bnode "x",p,.iri a⟩
private def bare : List Triple := [head,op,named,assertion]
private def withType := anon :: bare

#guard !check bare
#guard check withType
#guard check (withType.reverse ++ withType)
#guard !check (typeTriple (.iri owlNamedIndividual) owlClass :: withType)
#guard !check (typeTriple (.iri rdfType) owlObjectProperty :: withType)
#guard !check (typeTriple (.iri rdfType) owlAnnotationProperty :: withType)
#guard !check (⟨.bnode "doc",owlImports,.iri a⟩ :: withType)
#guard !check [anon]
#guard !check [head,typeTriple (.iri a) owlOntology,anon]

private def cls := typeTriple (.bnode "x") owlClass
private def enum : List Triple := [head, named, typeTriple (.iri p) owlClass,
  ⟨.bnode "x", rdfsSubClassOf, .iri p⟩, ⟨.bnode "x", owlOneOf, .bnode "xs"⟩,
  ⟨.bnode "xs", rdfFirst, .iri a⟩, ⟨.bnode "xs", rdfRest, .iri rdfNil⟩]

#guard check enum
#guard !check (cls :: enum)
#guard !check (typeTriple (.bnode "x") rdfsDatatype :: enum)
#guard !check (typeTriple (.iri owlOneOf) owlObjectProperty :: enum)
#guard !check (typeTriple (.bnode "x") owlAxiom :: enum)
#guard !check (⟨.iri p,owlIntersectionOf,.bnode "xs"⟩ :: enum)

private def frame : List Triple := [head, typeTriple (.bnode "y") owlAnnotation,
  ⟨.bnode "doc", p, .iri a⟩, ⟨.bnode "y", owlAnnotatedSource, .bnode "doc"⟩,
  ⟨.bnode "y", owlAnnotatedProperty, .iri p⟩, ⟨.bnode "y", owlAnnotatedTarget, .iri a⟩]

#guard check frame
#guard !check (typeTriple (.iri p) owlAnnotationProperty :: frame)
#guard !check (typeTriple (.iri owlAnnotation) owlClass :: frame)

example {fetch : WfIri → Option GraphDen} {o : StructuralOntology} :
    ¬ Maps fetch (GraphDen.ofList withType) (ofDeclarations []) o :=
  sound (by decide)

end L4Factoidal.OWL.Mapping.SimpleBodyCheck.Tests
