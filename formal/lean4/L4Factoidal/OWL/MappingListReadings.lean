/-
OWL 2 Mapping to RDF Graphs (2012), §1 and §3.1.2, Table 5.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

§1 defines x (blank node or IRI) and xlt (any RDF object). It does
not explicitly define y. Compare the two readings of the list row.
This is an interpretive distinction, not a W3C conformance switch.
Both keep the restriction on the rest edge and leave Table 3 alone.
-/
import L4Factoidal.OWL.MappingDeclarations
import L4Factoidal.OWL.RedundantListTypes

namespace L4Factoidal.OWL.Mapping
open L4Factoidal.RDF

inductive FirstReading
  | iriOrBlank
  | anyObject

/-- All row tests use the same input graph. The second disjunct
adds exactly the literal case of the first edge on the same cell. -/
def FirstReading.remainder : FirstReading → GraphDen → GraphDen
  | .iriOrBlank, g => table5 g
  | .anyObject, g => ⟨fun t => t ∈ g ∧ ¬ (Redundant g t ∨ RedundantListTypes.Redundant g t)⟩

namespace FirstReading

variable {g : GraphDen} {t : Triple}

theorem extra_removal :
    t ∈ remainder .iriOrBlank g ∧ t ∉ remainder .anyObject g ↔
    t ∈ table5 g ∧ RedundantListTypes.Redundant g t := by
  change (t ∈ g ∧ ¬ Redundant g t) ∧ ¬ (t ∈ g ∧ ¬ (Redundant g t ∨ _)) ↔
    (t ∈ g ∧ ¬ Redundant g t) ∧ _
  constructor
  · rintro ⟨h,out⟩
    exact ⟨h, Classical.byContradiction fun no => out ⟨h.1,fun r => r.elim h.2 no⟩⟩
  · exact fun ⟨h,e⟩ => ⟨h,fun a => a.2 (.inr e)⟩

private theorem other_type (s : Subject) {k : WfIri} (ne : k ≠ rdfList) :
    typeTriple s k ∈ RedundantListTypes.clean g ↔ typeTriple s k ∈ g :=
  ⟨fun h => RedundantListTypes.subset g h,
   fun h => RedundantListTypes.mem_clean.mpr ⟨h,fun r => ne (Term.iri.inj r.2.1)⟩⟩

private theorem edge (s : Subject) {p : WfIri} (ne : p ≠ rdfType) :
    NodeEdge (RedundantListTypes.clean g) s p ↔ NodeEdge g s p := by
  constructor
  · rintro ⟨u,h,b⟩
    exact ⟨u,RedundantListTypes.subset g h,b⟩
  · rintro ⟨u,h,hs,hp,b⟩
    exact ⟨u,(RedundantListTypes.kept (hp ▸ ne)).mpr h,hs,hp,b⟩

/-- List types never supply a required type premise of another row. -/
private theorem stable :
    Redundant (RedundantListTypes.clean g) t ↔ Redundant g t := by
  have others (ks : List WfIri) (ne : rdfList ∉ ks) :
      (∃ k ∈ ks, typeTriple t.s k ∈ RedundantListTypes.clean g) ↔
      (∃ k ∈ ks, typeTriple t.s k ∈ g) := by
    apply exists_congr
    intro k
    exact and_congr_right fun mem => other_type t.s (fun eq => ne (eq ▸ mem))
  unfold Redundant
  rw [others [owlClass,rdfsDatatype,owlDataRange,owlRestriction] (by decide),
      other_type _ (show owlRestriction ≠ rdfList by decide),
      others [owlObjectProperty,owlFunctionalProperty,owlInverseFunctionalProperty,
        owlTransitiveProperty,owlDatatypeProperty,owlAnnotationProperty,owlOntologyProperty] (by decide),
      edge _ (show rdfFirst ≠ rdfType by decide),edge _ (show rdfRest ≠ rdfType by decide)]

/-- At this stage, and only for this change to Table 5, cleaning the
input first computes exactly the alternative remainder. -/
theorem anyObject_eq (g : GraphDen) :
    remainder .anyObject g = table5 (RedundantListTypes.clean g) := by
  apply GraphDen.ext
  intro t
  change t ∈ g ∧ ¬ (Redundant g t ∨ RedundantListTypes.Redundant g t) ↔
    t ∈ RedundantListTypes.clean g ∧ ¬ Redundant (RedundantListTypes.clean g) t
  rw [stable,RedundantListTypes.mem_clean,not_or]
  exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2,h.1.2⟩⟩

#print axioms extra_removal
#print axioms anyObject_eq
end FirstReading
end L4Factoidal.OWL.Mapping
