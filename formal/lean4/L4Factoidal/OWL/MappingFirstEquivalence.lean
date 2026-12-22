/-
OWL 2 Mapping to RDF Graphs (2012), §3.1, Tables 4–6.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

A guarded reduction for the broader interpretation of Table 5.
The comparison is at the level of the whole mapping relation, including
all possible results of the later nondeterministic stages.
-/
import L4Factoidal.OWL.MappingFirstReading
import L4Factoidal.OWL.MappingListHeader

namespace L4Factoidal.OWL.Mapping.FirstReading
open L4Factoidal.RDF Struct Struct.Imports

variable {g : GraphDen} {imp : Declarations} {o : StructuralOntology}
  {fetch : WfIri → Option GraphDen}

/-- Table 4 can see a list type as an ontology-property edge. Excluding
the declaration of rdf:type in that role suffices for early removal. -/
theorem parses_anyObject
    (safe : (⟨.iri rdfType,rdfType,.iri owlOntologyProperty⟩ : Triple) ∉ g) :
    Parses .anyObject g imp o ↔ Mapping.Parses (RedundantListTypes.clean g) imp o := by
  rw [← parses_iriOrBlank]
  have eq (h : Header) : body .anyObject (h.residual g) =
      body .iriOrBlank (h.residual (RedundantListTypes.clean g)) := by
    rw [body,anyObject_eq,clean_residual]
    rfl
  simp only [Parses,input_clean,unique_clean safe,eq]

/-- A standalone document requires no include processing. The guard is
checked on the original graph, before any triples are removed. -/
theorem maps_anyObject
    (safe : (⟨.iri rdfType,rdfType,.iri owlOntologyProperty⟩ : Triple) ∉ g)
    (none : ∀ x i, (⟨x,owlImports,.iri i⟩ : Triple) ∉ g) :
    Maps .anyObject fetch g imp o ↔ Mapping.Maps fetch (RedundantListTypes.clean g) imp o := by
  have cleanNone : ∀ x i, (⟨x,owlImports,.iri i⟩ : Triple) ∉ RedundantListTypes.clean g :=
    fun x i t => none x i (RedundantListTypes.subset _ t)
  rw [no_imports _ none,parses_anyObject safe,← maps_iriOrBlank,no_imports _ cleanNone,
      parses_iriOrBlank]

#print axioms parses_anyObject
#print axioms maps_anyObject
end L4Factoidal.OWL.Mapping.FirstReading
