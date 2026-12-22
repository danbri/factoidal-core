/-
OWL 2 Mapping to RDF Graphs §3.1.2, Tables 4 and 5.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/#Parsing_of_the_Ontology_Header_and_Declarations

For a fixed header, removing the list types of literal cells commutes
with removing the header triples. Choosing a header on the smaller
graph requires an additional argument about the Table 4 exclusion.
-/
import L4Factoidal.OWL.MappingSpec
import L4Factoidal.OWL.MappingListReadings

namespace L4Factoidal.OWL.Mapping.FirstReading
open L4Factoidal.RDF
open RedundantListTypes (clean mem_clean)

theorem input_clean (g : GraphDen) : Input (clean g) ↔ Input g :=
  RedundantListTypes.preserves g (fun t => Spec11.Term11 t.o)
    (fun _ _ _ _ _ => True.intro)

private theorem list_edge (h : Header) (g : GraphDen) (s : Subject) {p : WfIri}
    (edge : p = rdfFirst ∨ p = rdfRest) (o : Term) :
    (⟨s,p,o⟩ : Triple) ∈ h.residual g ↔ (⟨s,p,o⟩ : Triple) ∈ g := by
  rw [Header.mem_residual]
  apply and_iff_left_of_imp
  intro _ hit
  have other : p ≠ rdfType ∧ p ≠ owlImports ∧ p ≠ owlVersionIRI := by
    rcases edge with rfl | rfl <;> decide
  rcases hit.2 with ⟨ht,_⟩ | tail
  · exact other.1 ht
  cases o with
  | iri _ => exact tail.elim (fun a => other.2.1 a.1) (fun a => other.2.2 a.1)
  | _ => contradiction

theorem clean_residual (h : Header) (g : GraphDen) :
    h.residual (clean g) = clean (h.residual g) := by
  apply GraphDen.ext
  intro t
  have same : RedundantListTypes.Redundant (h.residual g) t ↔
      RedundantListTypes.Redundant g t := by
    unfold RedundantListTypes.Redundant
    exact and_congr_right fun _ => and_congr_right fun _ =>
      and_congr (exists_congr fun _ => list_edge h g _ (.inl rfl) _)
        (exists_congr fun _ => list_edge h g _ (.inr rfl) _)
  rw [Header.mem_residual,mem_clean,mem_clean,Header.mem_residual,same]
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

variable {g : GraphDen}

private theorem type_iff (s : Subject) {k : WfIri} (ne : k ≠ rdfList) :
    (⟨s,rdfType,.iri k⟩ : Triple) ∈ clean g ↔ (⟨s,rdfType,.iri k⟩ : Triple) ∈ g :=
  ⟨fun h => RedundantListTypes.subset g h,
   fun h => mem_clean.mpr ⟨h,fun r => ne (Term.iri.inj r.2.1)⟩⟩

/-- The removed triple could be the arc u w x in a forbidden
configuration of Table 4 only if w = rdf:type. -/
theorem candidate_clean
    (safe : (⟨.iri rdfType,rdfType,.iri owlOntologyProperty⟩ : Triple) ∉ g) (s : Subject) :
    Header.Candidate (clean g) s ↔ Header.Candidate g s := by
  have ht := type_iff (g := g) s (show owlOntology ≠ rdfList by decide)
  constructor
  · rintro ⟨typ,ok⟩
    refine ⟨ht.mp typ,?_⟩
    rintro ⟨t,mem,obj,src,prop⟩
    have other : t.p ≠ rdfType := by
      intro eq
      rw [eq] at prop
      exact safe prop
    exact ok ⟨t,(RedundantListTypes.kept other).mpr mem,obj,
      (type_iff _ (by decide)).mpr src,(type_iff _ (by decide)).mpr prop⟩
  · rintro ⟨typ,ok⟩
    refine ⟨ht.mpr typ,?_⟩
    rintro ⟨t,mem,obj,src,prop⟩
    exact ok ⟨t,RedundantListTypes.subset _ mem,obj,RedundantListTypes.subset _ src,
      RedundantListTypes.subset _ prop⟩

theorem unique_clean
    (safe : (⟨.iri rdfType,rdfType,.iri owlOntologyProperty⟩ : Triple) ∉ g) (h : Header) :
    Header.Unique (clean g) h ↔ Header.Unique g h := by
  have version (i : WfIri) : Header.Version (clean g) h.node i ↔ Header.Version g h.node i := by
    cases h.node with
    | bnode _ => exact Iff.rfl
    | iri _ => exact RedundantListTypes.kept (show owlVersionIRI ≠ rdfType by decide)
  have imp (i : WfIri) : (⟨h.node,owlImports,.iri i⟩ : Triple) ∈ clean g ↔
      (⟨h.node,owlImports,.iri i⟩ : Triple) ∈ g :=
    RedundantListTypes.kept (show owlImports ≠ rdfType by decide)
  simp only [Header.unique_iff,candidate_clean safe,version,imp]

#print axioms input_clean
#print axioms clean_residual
#print axioms candidate_clean
#print axioms unique_clean
end L4Factoidal.OWL.Mapping.FirstReading
