import L4Factoidal.OWL.VocabularyCheck

namespace L4Factoidal.OWL.VocabularyCheck.Tests
open Struct Struct.Structural Struct.DL L4Factoidal.RDF Profiles

private def own : WfIri := ⟨"urn:example:ontology",rfl⟩
private def version : WfIri := ⟨"urn:example:ontology:2026",rfl⟩
private def label : WfIri := ⟨nsRdfs ++ "label",rfl⟩
private def unknown : WfIri := ⟨nsOwl ++ "NewTerm",rfl⟩

-- The namespace includes the # and the suffix can be empty.
#guard reserved ⟨nsOwl,rfl⟩
#guard reserved unknown
#guard reserved ⟨nsRdfs ++ "Other",rfl⟩
#guard reserved ⟨nsRdf ++ "Other",rfl⟩
#guard reserved ⟨nsXsd ++ "Other",rfl⟩
#guard !reserved ⟨"http://www.w3.org/2002/07/owl",rfl⟩
#guard !reserved ⟨"http://www.w3.org/2002/07/owl2#Thing",rfl⟩
#guard !reserved ⟨"https://www.w3.org/2002/07/owl#Thing",rfl⟩

#guard header {}
#guard header { iri := some own }
#guard header { iri := some own, versionIri := some version }
#guard !header { versionIri := some version }
#guard !header { iri := some DS.thing }
#guard !header { iri := some own, versionIri := some unknown }
-- A direct import IRI is neither the ontology IRI nor the version IRI.
#guard header { imports := [unknown] }

private def punned (i : WfIri) : Ontology := { axioms := [
  .declaration [] .cls i, .declaration [] .namedIndividual i] }

-- These two entity kinds are compatible under §5.8. Only the class
-- position admits owl:Thing under the reserved vocabulary rules.
#guard check (punned own)
#guard (TypingCheck.check (punned DS.thing)).typed
#guard !check (punned DS.thing)
#guard !check { axioms := [.declaration [] .cls unknown] }
#guard check { axioms := [.subClassOf [] (.cls DS.nothing) (.cls DS.thing),
  .objectPropertyRange [] (.inverse DS.topObject) (.cls DS.thing),
  .dataPropertyRange [] DS.bottomData (.datatype DS.rdfsLiteral)] }
#guard !check { axioms := [.objectPropertyRange [] (.inverse DS.topData) (.cls DS.thing)] }

-- Annotation subjects and IRI values do not occupy entity positions.
-- A literal contributes its expanded datatype, even inside annotations.
private def assertion (v : AnnValue) : Ontology :=
  { axioms := [.annotationAssertion [] label (.named unknown) v] }
private def bad : WfLiteral := ⟨⟨"x",unknown,none,none⟩,rfl⟩
private def language : WfLiteral := ⟨⟨"bonjour",rdfLangString,some "fr",none⟩,rfl⟩
#guard check (assertion (.iri unknown))
#guard !check (assertion (.lit bad))
#guard !permitted .datatype rdfLangString
#guard check (assertion (.lit language))
#guard !check { axioms := [.declaration [.mk [.mk [] label (.lit bad)] label (.iri own)] .cls own] }

private def nested (p : WfIri) : Annotation :=
  .mk [.mk [.mk [] p (.iri unknown)] own (.iri unknown)] label (.iri own)
private def invalid : Ontology := { annotations := [nested DS.thing] }

-- Ontology annotations are outside the axiom signature. Their
-- properties are still constrained, including annotations on annotations.
#guard check invalid
#guard annotationProperties { annotations := [nested label] }
#guard !annotationProperties invalid
#guard !check { axioms := [.declaration [nested DS.thing] .cls own] }
#guard annotationProperties { annotations := [.mk [] label (.lit bad)] }

theorem imported {Id V : Type} {F : Family Id} {root doc : Id} {standard : DS.DatatypeMap V}
    (reach : Imports.Closure F.edge root doc) (source : F.doc doc = invalid.written) :
    ¬ F.Conditions standard root := by
  intro ok
  have all := (annotationProperties_iff invalid).mp (required ok reach source).2.2
  obtain ⟨S,rootOk,closed⟩ := all _ ⟨nested DS.thing,by simp [invalid,Ontology.written],rfl⟩
  have child := (closed _ rootOk).2 _ ⟨.mk [.mk [] DS.thing (.iri unknown)] own (.iri unknown),
    List.mem_cons_self,rfl⟩
  have leaf := (closed _ child).2 _ ⟨.mk [] DS.thing (.iri unknown),List.mem_cons_self,rfl⟩
  have allowed : Permitted .annotationProperty DS.thing := (closed _ leaf).1
  exact (by decide : ¬ Builtin .annotationProperty DS.thing)
    (allowed ⟨nsOwl,by simp,"Thing",rfl⟩)

theorem presentation (o : Ontology) :
    check { o with axioms := o.axioms.reverse ++ o.axioms } = check o := by
  apply check_congr
  simp [ontologyId,Ontology.written]

#print axioms imported
#print axioms presentation
end L4Factoidal.OWL.VocabularyCheck.Tests
