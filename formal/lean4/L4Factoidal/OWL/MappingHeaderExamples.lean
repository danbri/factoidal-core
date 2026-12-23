/-
OWL 2 Mapping to RDF Graphs (2012), §§3.1.1–3.1.2, Table 4.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/#Parsing_of_the_Ontology_Header_and_Declarations

Transcriptions of three RDF/XML inputs in the WebOnt catalogue.
The proofs start at the retrieved graphs. They do not assume that
a failure of a particular RDF/XML reader rules out a mapping.
-/
import L4Factoidal.OWL.MappingInputFailure
import L4Factoidal.OWL.MappingFirstReading
import L4Factoidal.OWL.MappingHeaderFailureCheck

namespace L4Factoidal.OWL.Mapping.HeaderExamples
open L4Factoidal.RDF HeaderFailureCheck

private def a : WfIri := ⟨"http://www.w3.org/2002/03owlt/I5.5/premises005#a",rfl⟩
private def declaration := typeTriple (.iri a) owlClass

/-- WebOnt-I5.5-005. The relative reference in the conclusion
resolves to the same IRI as the rdf:ID in the premise. -/
def premise005 : FiniteGraph := .ofList [declaration]

def conclusion005 : FiniteGraph := .ofList
  [typeTriple (.bnode "b0") owlClass,
   ⟨.bnode "b0",owlUnionOf,.bnode "b1"⟩,
   typeTriple (.bnode "b1") rdfList,
   ⟨.bnode "b1",rdfFirst,.iri a⟩,
   ⟨.bnode "b1",rdfRest,.iri rdfNil⟩,
   declaration]

private def v : WfIri := ⟨"http://oiled.man.example.net/test#V5475",rfl⟩
private def c140 : WfIri := ⟨"http://oiled.man.example.net/test#C140",rfl⟩
private def c116 : WfIri := ⟨"http://oiled.man.example.net/test#C116",rfl⟩
private def c138 : WfIri := ⟨"http://oiled.man.example.net/test#C138",rfl⟩

/-- WebOnt-description-logic-663. The three occurrences of
V5475 rdf:type owl:Thing contribute a single triple to the graph. -/
def conclusion663 : FiniteGraph := .ofList
  [typeTriple (.iri v) owlThing,
   typeTriple (.iri v) c140, typeTriple (.iri c140) owlClass,
   typeTriple (.iri v) c116, typeTriple (.iri c116) owlClass,
   typeTriple (.iri v) c138, typeTriple (.iri c138) owlClass]

variable {Id : Type} {d : RdfInput Id}

/-- The default relation and both readings of Table 5 require a
successful CP 2 analysis. All other retrievals are unrestricted. -/
def NoPopulation (d : RdfInput Id) : Prop :=
  d.PopulationFailure ∧
  ∀ (reading : FirstReading) (F : Index Id) (root : Id) (doc : Id → StructuralOntology),
    ¬ reading.Populated F d.fetch d.start root doc

private theorem no_population {g : FiniteGraph} (read : d.fetch d.start = some g.denote)
    (absent : headerless g = true) : NoPopulation d := by
  have missing := (headerless_iff g).mp absent
  refine ⟨RdfInput.PopulationFailure.of_headerless read missing,?_⟩
  intro _ F root _ ok
  obtain ⟨_,run,_,header⟩ := ok.1.document root .self
  rw [← Option.some.inj (ok.1.root_graph.symm.trans read)] at missing
  exact missing _ ((run.headers _).mp header.1.1.1)

theorem premise005_failure (read : d.fetch d.start = some premise005.denote) :
    NoPopulation d := no_population read (by decide +kernel)

theorem conclusion005_failure (read : d.fetch d.start = some conclusion005.denote) :
    NoPopulation d := no_population read (by decide +kernel)

theorem conclusion663_failure (read : d.fetch d.start = some conclusion663.denote) :
    NoPopulation d := no_population read (by decide +kernel)

-- Changed input controls for Table 4 alone. Two copies of one
-- anonymous header give one match. Two distinct nodes do not.
private def header := typeTriple (.bnode "ontology") owlOntology
#guard (extractHeader [declaration]).isNone
#guard (extractHeader [header,declaration,header]).any fun h => h.rest == [declaration]
#guard (extractHeader [header,declaration,typeTriple (.bnode "other") owlOntology]).isNone

#print axioms premise005_failure
#print axioms conclusion005_failure
#print axioms conclusion663_failure
end L4Factoidal.OWL.Mapping.HeaderExamples
