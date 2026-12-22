/-
Resource-only assignments for OWL 2 RDF-Based Semantics (2012),
Tables 5.2, 5.3, 5.6, 5.8 and 5.9.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

A successful check reduces a premise to ground facts in a supplied
interpretation. This module does not assert existence of that model.
In particular the chosen witnesses are not required by the tables.
-/
import L4Factoidal.OWL.RdfBased.AliasModel
import L4Factoidal.OWL.RdfBased.AliasInput
import L4Factoidal.OWL.RdfBased.FirstOmissionCheck

namespace L4Factoidal.OWL.RdfBased.RestrictionModelCheck
open L4Factoidal.RDF RL
open VocabularyTables (owlTopObjectProperty owlOntology owlNamedIndividual)
open AliasSearch (Plan ground blanks)
open SharedRestrictionCheck (resourceOnly)

/-- The finite presentation of the required model facts. Declarations
of ontologies and named individuals are checked explicitly at each of
the two possible aliases. -/
def facts : List Triple :=
  [⟨.iri owlThing,rdfType,.iri owlClass⟩,
   ⟨.iri owlThing,rdfType,.iri owlRestriction⟩,
   ⟨.iri owlThing,rdfType,.iri owlThing⟩,
   ⟨.iri owlThing,rdfType,.iri owlOntology⟩,
   ⟨.iri owlThing,rdfType,.iri owlNamedIndividual⟩,
   ⟨.iri owlTopObjectProperty,rdfType,.iri owlObjectProperty⟩,
   ⟨.iri owlTopObjectProperty,rdfType,.iri owlThing⟩,
   ⟨.iri owlTopObjectProperty,rdfType,.iri owlOntology⟩,
   ⟨.iri owlTopObjectProperty,rdfType,.iri owlNamedIndividual⟩,
   ⟨.iri owlThing,owlOnProperty,.iri owlTopObjectProperty⟩,
   ⟨.iri owlThing,owlAllValuesFrom,.iri owlThing⟩,
   ⟨.iri owlThing,owlSomeValuesFrom,.iri owlThing⟩,
   ⟨.iri owlThing,owlHasValue,.iri owlThing⟩,
   ⟨.iri owlThing,owlEquivalentClass,.iri owlThing⟩,
   ⟨.iri owlThing,rdfsSubClassOf,.iri owlThing⟩,
   ⟨.iri owlTopObjectProperty,rdfsSubPropertyOf,.iri owlTopObjectProperty⟩,
   ⟨.iri owlThing,owlTopObjectProperty,.iri owlThing⟩]

private def alias (xs : List Triple) (x : Term) : WfIri :=
  if xs.any fun t => t.p == owlOnProperty && t.o == x then owlTopObjectProperty
  else owlThing

/-- Each fresh name has one denotation across every syntactic role.
The renaming used by ground preserves protected names. The separate
blank node map can use the same witnesses as the name map. -/
def plan (xs : List Triple) : Plan :=
  ⟨fun u => alias xs (.iri u),fun b => alias xs (.bnode b)⟩

def check (xs : List Triple) : Bool :=
  (xs.any fun t => t.p == owlOnProperty) && resourceOnly xs &&
    xs.all AliasInput.names && xs.all FirstOmission.absent &&
    xs.all fun t => decide (ground (plan xs) t ∈ facts)

variable {xs ys : List Triple}

theorem plan_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : plan xs = plan ys := by
  have eq : alias xs = alias ys := by
    funext x
    simp only [alias,List.any_eq_true,same]
  rw [plan,plan,eq]

theorem check_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : check xs = check ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,List.any_eq_true,List.all_eq_true,Bool.and_eq_true,
    Legacy.resource_congr same,plan_congr same,same]

variable (ok : check xs = true)
include ok

theorem resource : resourceOnly xs = true := by
  simp only [check,Bool.and_eq_true] at ok
  exact ok.1.1.1.2

theorem names : xs.all AliasInput.names = true := by
  simp only [check,Bool.and_eq_true] at ok
  exact ok.1.1.2

theorem absent : xs.all FirstOmission.absent = true := by
  simp only [check,Bool.and_eq_true] at ok
  exact ok.1.2

theorem accepted : (xs.all fun t => decide (ground (plan xs) t ∈ facts)) = true :=
  (Bool.and_eq_true_iff.mp ok).2

omit ok in
theorem holds {i : RDF.Interp}
    (sound : GraphDen.HoldsAll i (blanks i (plan xs)) (.ofList facts))
    (ok : check xs = true) :
    GraphDen.HoldsAll (Rename.rename i (plan xs).change) (blanks i (plan xs)) (.ofList xs) :=
  AliasSearch.holdsOfFacts (resource ok) sound (accepted ok)

#print axioms plan_congr
#print axioms check_congr
#print axioms accepted
#print axioms holds
end L4Factoidal.OWL.RdfBased.RestrictionModelCheck
