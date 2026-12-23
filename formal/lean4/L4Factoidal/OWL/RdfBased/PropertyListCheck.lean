/-
A consistency check for OWL 2 RDF-Based Semantics, Table 5.11.
A property chain is an ordered sequence even though its graph is a
set. This candidate assigns the same universal relation to ordinary
property names, with one cell for each of two positions. These are
choices for an example model. The semantics has no length bound.
-/
import L4Factoidal.OWL.RdfBased.AliasInput
import L4Factoidal.OWL.RdfBased.AliasModel

namespace L4Factoidal.OWL.RdfBased.PropertyListCheck
open L4Factoidal.RDF RL
open VocabularyTables (owlOntology owlTopObjectProperty owlNamedIndividual)
open SharedRestrictionCheck (resourceOnly)
open AliasSearch (Plan ground blanks)

/-- The ground facts refer to representatives in the collection model.
Their use as cells asserts no relation between the corresponding
vocabulary terms in arbitrary interpretations. -/
def facts : List Triple :=
  [⟨.iri owlDatatypeProperty,rdfFirst,.iri owlTopObjectProperty⟩,
   ⟨.iri owlDatatypeProperty,rdfRest,.iri RDFS.rdfsContainerMembershipProperty⟩,
   ⟨.iri RDFS.rdfsContainerMembershipProperty,rdfFirst,.iri owlTopObjectProperty⟩,
   ⟨.iri RDFS.rdfsContainerMembershipProperty,rdfRest,.iri rdfNil⟩,
   ⟨.iri owlTopObjectProperty,owlPropertyChainAxiom,.iri owlDatatypeProperty⟩,
   ⟨.iri owlTopObjectProperty,owlPropertyChainAxiom,.iri RDFS.rdfsContainerMembershipProperty⟩,
   ⟨.iri owlTopObjectProperty,owlTopObjectProperty,.iri owlTopObjectProperty⟩,
   ⟨.iri owlTopObjectProperty,rdfType,.iri owlObjectProperty⟩,
   ⟨.iri owlTopObjectProperty,rdfType,.iri RDFS.rdfProperty⟩,
   ⟨.iri owlTopObjectProperty,rdfType,.iri owlOntology⟩,
   ⟨.iri owlTopObjectProperty,rdfType,.iri owlNamedIndividual⟩,
   ⟨.iri owlTopObjectProperty,rdfType,.iri owlThing⟩,
   ⟨.iri owlTopObjectProperty,rdfType,.iri RDFS.rdfsResource⟩,
   ⟨.iri owlDatatypeProperty,rdfType,.iri RDFS.rdfList⟩,
   ⟨.iri RDFS.rdfsContainerMembershipProperty,rdfType,.iri RDFS.rdfList⟩]

private def alias (xs : List Triple) (x : Term) : WfIri :=
  if xs.any fun t => t.s.toTerm == x && t.p == rdfRest && t.o == .iri rdfNil then
    RDFS.rdfsContainerMembershipProperty
  else if xs.any fun t => (t.p == owlPropertyChainAxiom && t.o == x) ||
      (t.s.toTerm == x && (t.p == rdfFirst || t.p == rdfRest)) then
    owlDatatypeProperty
  else owlTopObjectProperty

def plan (xs : List Triple) : Plan :=
  ⟨fun u => alias xs (.iri u),fun b => alias xs (.bnode b)⟩

/-- Validate every triple under a single assignment, using protected
names in all positions. An unsuccessful search gives no verdict. -/
def check (xs : List Triple) : Bool :=
  (xs.any fun t => t.p == owlPropertyChainAxiom) &&
    (xs.any fun t => t.p == rdfFirst) && resourceOnly xs && xs.all AliasInput.names &&
    xs.all fun t => decide (ground (plan xs) t ∈ facts)

variable {xs ys : List Triple}

/-- Extensionality.
Says: changing the enumeration of the same graph preserves the assignment.
Does not say: permuting an RDF sequence preserves its meaning. -/
theorem plan_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : plan xs = plan ys := by
  have eq : alias xs = alias ys := by
    funext x
    simp only [alias,List.any_eq_true,same]
  rw [plan,plan,eq]

/-- Extensionality.
Says: duplicate triples and graph enumeration order cannot affect acceptance.
Does not say: the search accepts every consistent input. -/
theorem check_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : check xs = check ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,
    Legacy.resource_congr same,plan_congr same,same]

/-- Assignment soundness.
Says: the checked ground facts suffice to satisfy every triple of the input.
Does not say: the selected assignment is unique. -/
theorem holds {i : RDF.Interp} (hx : resourceOnly xs = true)
    (sound : GraphDen.HoldsAll i (blanks i (plan xs)) (.ofList facts))
    (ok : check xs = true) :
    GraphDen.HoldsAll (Rename.rename i (plan xs).change) (blanks i (plan xs)) (.ofList xs) :=
  AliasSearch.holdsOfFacts hx sound (Bool.and_eq_true_iff.mp ok).2

#print axioms plan_congr
#print axioms check_congr
#print axioms holds
end L4Factoidal.OWL.RdfBased.PropertyListCheck
