/-
OWL 2 RDF-Based Semantics (2012), Tables 5.1–5.4 and 5.8–5.9.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Additional ground facts for simultaneous aliases in one model. The
annotation property choices use IOAP = IP in Model.Expanded. This
equality is stronger than the containment required by Table 5.1.
-/
import L4Factoidal.OWL.RdfBased.AliasFacts
import L4Factoidal.OWL.RdfBased.Model.Expanded.Interpretation

namespace L4Factoidal.OWL.RdfBased.AdditionalFacts
open L4Factoidal.RDF RL
open VocabularyTables (owlTopObjectProperty)

private def edge (s q o : WfIri) : Triple := ⟨.iri s,q,.iri o⟩

private def additions : List Triple :=
  [edge owlThing owlDifferentFrom owlNothing,
   edge owlNothing owlDifferentFrom owlThing,
   edge owlThing owlComplementOf owlNothing,
   edge owlNothing owlComplementOf owlThing,
   edge owlNothing owlSameAs owlNothing,
   edge owlNothing rdfType owlThing,
   edge rdfType rdfsDomain owlThing,
   edge RDFS.rdfsClass rdfType owlClass,
   edge RDFS.rdfsClass owlTopObjectProperty owlThing,
   edge owlThing owlTopObjectProperty owlThing,
   edge owlTopObjectProperty rdfType owlObjectProperty,
   edge owlSameAs rdfType owlAnnotationProperty,
   edge owlTopObjectProperty rdfType owlAnnotationProperty,
   edge owlBottomDataProperty rdfType owlAnnotationProperty,
   edge owlBottomDataProperty rdfsRange xsdString]

def facts : List Triple := AliasFacts.extended ++ additions

/-- Two premises beyond the OWL tables are explicit. RDF interprets
rdf:type as a property, and this model assigns the same resource to
owl:AnnotationProperty and rdf:Property. -/
theorem sound_of_choices {i : RDF.Interp} {p : Parameters i} (h : SemanticTables i p)
    (typeProp : icext i (i.iIri rdfType) (i.iIri RDFS.rdfProperty))
    (annotations : i.iIri owlAnnotationProperty = i.iIri RDFS.rdfProperty)
    (α : BnodeAssignment i.idom) : GraphDen.HoldsAll i α (.ofList facts) := by
  intro t hit
  rcases List.mem_append.mp ((GraphDen.mem_ofList t facts).mp hit) with prior | mem
  · exact AliasFacts.soundExtended h α t prior
  have full := h.vocabulary.classes.thing
  have empty := h.vocabulary.classes.nothing
  have ne : i.iIri owlThing ≠ i.iIri owlNothing := by
    intro eq
    have mem := full.2 i.idomWit
    rw [eq] at mem
    exact empty.2 _ mem
  have complement := (h.boolean.complementOf (i.iIri owlThing) (i.iIri owlNothing)).mpr
    ⟨full.1,empty.1,fun x => ⟨fun _ => empty.2 x,fun _ => full.2 x⟩⟩
  have top := h.vocabulary.properties.topObjectProperty
  have bottom := h.vocabulary.properties.bottomDataProperty
  have data := (h.vocabulary.parts.dataProperty _ bottom.1).1
  have annotation (q : WfIri) (prop : icext i (i.iIri q) (i.iIri RDFS.rdfProperty)) :
      icext i (i.iIri q) (i.iIri owlAnnotationProperty) := by rwa [annotations]
  simp only [additions,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (h.relations.differentFrom _ _).mpr ne
  · exact (h.relations.differentFrom _ _).mpr ne.symm
  · exact complement
  · exact h.boolean.condComplementOfSymmetric _ _ complement
  · exact h.relations.sameAsReflexive _
  · exact full.2 _
  · exact (h.relations.domain _ _).mpr ⟨typeProp,full.1,fun x _ _ => full.2 x⟩
  · exact (h.vocabulary.classes.cls.2 _).mpr h.vocabulary.classes.rdfsClassMember
  · exact top.2 _ _
  · exact top.2 _ _
  · exact (h.vocabulary.classes.objectProperty.2 _).mpr top.1
  · exact annotation _ h.vocabulary.properties.sameAs.1
  · exact annotation _ top.1
  · exact annotation _ data
  · have str := h.vocabulary.datatypes xsdString (by decide +kernel)
    exact (h.relations.range _ _).mpr ⟨data,(h.vocabulary.parts.datatype _ str).1,
      fun x y xy => (bottom.2 x y xy).elim⟩

open Model.Expanded

theorem sound {M : Family} (lit : WfLiteral → U M) {p : Parameters (model M lit)}
    (h : SemanticTables (model M lit) p) (α : BnodeAssignment (U M)) :
    GraphDen.HoldsAll (model M lit) α (.ofList facts) :=
  sound_of_choices h ((ip lit _).mpr ⟨.inl 0,rfl⟩) name_annotationProperty α

#print axioms sound_of_choices
#print axioms sound
end L4Factoidal.OWL.RdfBased.AdditionalFacts
