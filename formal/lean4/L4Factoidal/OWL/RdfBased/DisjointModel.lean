/-
OWL 2 RDF-Based Semantics (2012), Tables 5.2, 5.3, 5.9 and 5.13.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Two inhabited disjoint classes are already present in every model.
Their representatives are themselves disjoint properties with edges
from a common subject. No assumption of distinct names is required.
-/
import L4Factoidal.OWL.RdfBased.SemanticTables
import L4Factoidal.RDF.Interpretation

namespace L4Factoidal.OWL.RdfBased.DisjointModel
open L4Factoidal.RDF RL

variable {i : RDF.Interp} {p : Parameters i} (h : SemanticTables i p)

private def edge (x q y : WfIri) : Triple := ⟨.iri x,q,.iri y⟩

/-- A finite presentation of the portion of the model used below.
Both orientations of disjointness express the same condition. -/
def facts : List Triple :=
  [edge owlReflexiveProperty rdfType owlClass,
   edge owlIrreflexiveProperty rdfType owlClass,
   edge owlReflexiveProperty owlDisjointWith owlIrreflexiveProperty,
   edge owlIrreflexiveProperty owlDisjointWith owlReflexiveProperty,
   edge owlSameAs rdfType owlReflexiveProperty,
   edge owlDifferentFrom rdfType owlIrreflexiveProperty,
   edge owlSameAs rdfType owlObjectProperty,
   edge owlDifferentFrom rdfType owlObjectProperty,
   edge owlSameAs owlPropertyDisjointWith owlDifferentFrom,
   edge owlDifferentFrom owlPropertyDisjointWith owlSameAs,
   edge owlSameAs owlSameAs owlSameAs,
   edge owlDifferentFrom owlSameAs owlDifferentFrom,
   edge owlSameAs owlDifferentFrom owlDifferentFrom,
   edge owlDifferentFrom owlDifferentFrom owlSameAs]

include h

theorem apart : i.iIri owlSameAs ≠ i.iIri owlDifferentFrom := by
  intro eq
  have self := h.relations.sameAsReflexive i.idomWit
  rw [eq] at self
  exact (h.relations.differentFrom _ _).mp self rfl

/-- Reflexivity and irreflexivity conflict at any resource. In
particular the witness for nonemptiness of the domain is sufficient. -/
theorem disjoint (q : i.idom) (pos : icext i q (i.iIri owlReflexiveProperty))
    (neg : icext i q (i.iIri owlIrreflexiveProperty)) : False :=
  ((h.properties.irreflexive q).mp neg).2 i.idomWit
    (((h.properties.reflexive q).mp pos).2 i.idomWit)

theorem sound (α : BnodeAssignment i.idom) :
    GraphDen.HoldsAll i α (.ofList facts) := by
  have pos := h.vocabulary.classes.reflexiveProperty.1
  have neg := h.vocabulary.classes.irreflexiveProperty.1
  have eq := h.vocabulary.properties.sameAs.1
  have ne := h.vocabulary.properties.differentFrom.1
  intro t ht
  simp only [GraphDen.mem_ofList,facts,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · exact (h.vocabulary.classes.cls.2 _).mpr pos
  · exact (h.vocabulary.classes.cls.2 _).mpr neg
  · exact (h.relations.disjointWith _ _).mpr ⟨pos,neg,disjoint h⟩
  · exact (h.relations.disjointWith _ _).mpr ⟨neg,pos,fun q n y => disjoint h q y n⟩
  · exact (h.properties.reflexive _).mpr ⟨eq,h.relations.sameAsReflexive⟩
  · exact (h.properties.irreflexive _).mpr ⟨ne,fun x hit =>
      (h.relations.differentFrom x x).mp hit rfl⟩
  · exact (h.vocabulary.classes.objectProperty.2 _).mpr eq
  · exact (h.vocabulary.classes.objectProperty.2 _).mpr ne
  · exact (h.relations.propertyDisjointWith _ _).mpr ⟨eq,ne,fun x y yes no =>
      (h.relations.differentFrom x y).mp no ((h.relations.sameAs x y).mp yes)⟩
  · exact (h.relations.propertyDisjointWith _ _).mpr ⟨ne,eq,fun x y no yes =>
      (h.relations.differentFrom x y).mp no ((h.relations.sameAs x y).mp yes)⟩
  · exact h.relations.sameAsReflexive _
  · exact h.relations.sameAsReflexive _
  · exact (h.relations.differentFrom _ _).mpr (apart h)
  · exact (h.relations.differentFrom _ _).mpr (apart h).symm

#print axioms apart
#print axioms disjoint
#print axioms sound
end L4Factoidal.OWL.RdfBased.DisjointModel
