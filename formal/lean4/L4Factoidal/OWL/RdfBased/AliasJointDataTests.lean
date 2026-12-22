/-
Model evidence for mixed RDF 2004 graphs. Rejecting a certificate
does not assert the inconsistency of any graph.
-/
import L4Factoidal.OWL.RdfBased.AliasJointData

namespace L4Factoidal.OWL.RdfBased.AliasJointData.Tests
open L4Factoidal.RDF Spec2004 RL VocabularyTables

private def p : WfIri := ⟨"urn:ex:name",rfl⟩
private def q : WfIri := ⟨"urn:ex:description",rfl⟩
private def a : Subject := .bnode "a"
private def decl : Triple := ⟨.iri p,rdfType,.iri owlDatatypeProperty⟩
private def datum : Triple := ⟨a,p,.literal (Literal.string "A")⟩
private def number (s : String) : Triple :=
  ⟨a,p,.literal ⟨⟨s,xsdInteger,none,none⟩,by change literalWf ⟨"",xsdInteger,none,none⟩ = true; decide⟩⟩
private def annotation : List Triple :=
  [⟨a,rdfType,.iri owlAnnotation⟩,⟨a,owlAnnotatedSource,.iri q⟩,
   ⟨a,owlAnnotatedTarget,datum.o⟩,⟨a,owlAnnotatedProperty,.iri p⟩,
   ⟨.iri p,rdfType,.iri owlAnnotationProperty⟩,⟨.iri q,p,datum.o⟩,⟨a,RDFS.rdfsComment,datum.o⟩]

private def siblings : List Triple :=
  [⟨.iri p,rdfType,.iri owlObjectProperty⟩,⟨a,p,.bnode "b"⟩,⟨a,p,.bnode "c"⟩,
   ⟨.bnode "b",owlDifferentFrom,.bnode "c"⟩]

#guard check siblings
#guard check (siblings.reverse ++ siblings)
#guard !check (⟨.bnode "b",owlSameAs,.bnode "c"⟩ :: siblings)
#guard check [datum]
#guard check [decl,datum,number "+123"]
#guard check [number "+123",decl,datum,datum]
#guard check annotation
#guard check (annotation ++ annotation.reverse)
#guard check [⟨a,RDFS.rdfsLabel,datum.o⟩,⟨a,rdfType,.iri owlAxiom⟩]
#guard check [⟨a,owlTopDataProperty,datum.o⟩]
#guard !check [decl,number "12.5"]
#guard !check [⟨a,owlBottomDataProperty,datum.o⟩]
#guard !check [⟨a,rdfFirst,datum.o⟩]
#guard !check [⟨a,p,.literal (Literal.string "\x00")⟩]
#guard !check [⟨a,p,.literal ⟨⟨"1",q,none,none⟩,by decide⟩⟩]
private def restriction : List Triple := [⟨.bnode "r",owlOnProperty,.iri p⟩]
#guard counter [decl,datum] restriction
#guard counter [decl,datum,decl] (restriction ++ restriction)
#guard !counter [decl,datum] [decl,datum]
#guard !counter [decl,datum] []
#guard !counter restriction restriction
#guard !counter [decl,number "0.1"] restriction
-- A data predicate also constrained elsewhere must retain its denotation.
#guard !check [datum,⟨.iri p,rdfType,.iri owlFunctionalProperty⟩]
#guard !check [datum,⟨a,p,.iri owlThing⟩]
#guard !check [datum,⟨.iri p,owlSameAs,.iri owlNothing⟩]

/-- The conclusion holds even for a set containing both preimages. -/
theorem readings {o : JointDatatypes.Options} (pair : Model.Expanded.XmlPair o)
    (r : Reading) (multiple : Bool) {g : Graph2004} {pg : g.Projectable}
    (eq : g.project pg = .ofList [datum]) :
    Rdf2004.Consistent (JointDatatypes.rdf o AliasJoint.admitted
      (fun t => AliasProjection.language t = true) r) multiple (· = g) :=
  ((sound pair r multiple (xs := [datum]) (by decide +kernel)).2 _ _ eq).2

#print axioms readings
end L4Factoidal.OWL.RdfBased.AliasJointData.Tests
