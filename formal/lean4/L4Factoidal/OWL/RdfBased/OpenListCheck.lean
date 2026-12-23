/-
A sufficient assignment check for RDF collections without a complete
nonempty sequence reading. When rdf:first and rdf:rest both denote
rdf:type, a rest edge to rdf:nil would make rdf:nil a class. It is
outside the class extension in the model used by this client.
-/
import L4Factoidal.OWL.RdfBased.AliasInput
import L4Factoidal.OWL.RdfBased.AliasModel

namespace L4Factoidal.OWL.RdfBased.OpenListCheck
open L4Factoidal.RDF RL SharedRestrictionCheck AliasSearch

def facts : List Triple :=
  [⟨.iri owlThing,rdfType,.iri owlClass⟩,
   ⟨.iri owlThing,rdfType,.iri owlThing⟩,
   ⟨.iri owlThing,rdfType,.iri RDFS.rdfList⟩,
   ⟨.iri owlThing,rdfType,.iri VocabularyTables.owlOntology⟩,
   ⟨.iri owlThing,rdfFirst,.iri owlThing⟩,
   ⟨.iri owlThing,rdfRest,.iri owlThing⟩,
   ⟨.iri rdfNil,rdfType,.iri RDFS.rdfList⟩,
   ⟨.iri rdfNil,rdfFirst,.iri owlThing⟩,
   ⟨.iri rdfNil,rdfRest,.iri owlThing⟩]

def plan : Plan := ⟨fun _ => owlThing,fun _ => owlThing⟩

/-- Applicable also to the empty premise of a countermodel. -/
def check (xs : List Triple) : Bool :=
  resourceOnly xs && xs.all AliasInput.names &&
    xs.all fun t => decide (ground plan t ∈ facts)

/-- Only select this model for a collection edge when looking for
premise consistency. A first edge alone need not induce a sequence. -/
def collection (xs : List Triple) : Bool :=
  (xs.any fun t => t.p == rdfFirst || t.p == rdfRest) && check xs

variable {xs ys : List Triple}

theorem check_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : check xs = check ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,Legacy.resource_congr same,Bool.and_eq_true,List.all_eq_true,same]

theorem collection_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) :
    collection xs = collection ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [collection,check_congr same,Bool.and_eq_true,List.any_eq_true,same]

theorem resource (ok : check xs = true) : resourceOnly xs = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1

theorem names (ok : check xs = true) : xs.all AliasInput.names = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2

theorem holds {i : RDF.Interp}
    (sound : GraphDen.HoldsAll i (blanks i plan) (.ofList facts))
    (ok : check xs = true) :
    GraphDen.HoldsAll (Rename.rename i plan.change) (blanks i plan) (.ofList xs) :=
  AliasSearch.holdsOfFacts (resource ok) sound (Bool.and_eq_true_iff.mp ok).2

#print axioms check_congr
#print axioms collection_congr
#print axioms holds
end L4Factoidal.OWL.RdfBased.OpenListCheck
