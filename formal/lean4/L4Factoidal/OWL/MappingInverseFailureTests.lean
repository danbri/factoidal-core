/-
Controls for the OWL 2 (2012) inverse property mapping obstruction.
A false result leaves open both success and unrelated obstructions.
-/
import L4Factoidal.OWL.MappingInverseFailureCheck

namespace L4Factoidal.OWL.Mapping.InverseFailureCheck.Tests
open L4Factoidal.RDF

private def p : WfIri := ⟨"urn:example:property",rfl⟩
private def head := typeTriple (.bnode "ontology") owlOntology
private def decl := typeTriple (.iri p) owlObjectProperty
private def inverse : Triple := ⟨.bnode "inv",owlInverseOf,.iri p⟩
private def mark := typeTriple (.bnode "inv") owlObjectProperty
private def chain : List Triple := [head,decl,inverse,
  ⟨.iri p,owlPropertyChainAxiom,.bnode "a"⟩,
  ⟨.bnode "a",rdfFirst,.iri p⟩,⟨.bnode "a",rdfRest,.bnode "b"⟩,
  ⟨.bnode "b",rdfFirst,.bnode "inv"⟩,⟨.bnode "b",rdfRest,.iri rdfNil⟩]

#guard !check chain
#guard check (mark :: chain)
#guard check (chain.reverse ++ mark :: mark :: chain)
#guard check [head,mark]
#guard !check [head,decl]
#guard !check [head,mark,⟨.bnode "ontology",owlImports,.iri p⟩]

-- Each possible alternative interpretation disables this particular
-- test. Reified declarations count even without direct type triples.
#guard !check [head,mark,typeTriple (.iri rdfType) owlAnnotationProperty]
#guard !check [head,mark,typeTriple (.iri rdfType) owlObjectProperty]
#guard !check [head,mark,typeTriple (.iri owlObjectProperty) owlClass]
#guard !check [head,mark,typeTriple (.iri rdfType) owlTransitiveProperty]
#guard !check [head,mark,typeTriple (.bnode "ann") owlAxiom,
  ⟨.bnode "ann",owlAnnotatedSource,.iri owlObjectProperty⟩,
  ⟨.bnode "ann",owlAnnotatedProperty,.iri rdfType⟩,
  ⟨.bnode "ann",owlAnnotatedTarget,.iri owlClass⟩]

theorem blocked_chain {Id : Type} {d : RdfInput Id}
    (read : d.fetch d.start = some (GraphDen.ofList (mark :: chain))) :
    d.PopulationFailure :=
  sound read (by decide)

#print axioms blocked_chain
end L4Factoidal.OWL.Mapping.InverseFailureCheck.Tests
