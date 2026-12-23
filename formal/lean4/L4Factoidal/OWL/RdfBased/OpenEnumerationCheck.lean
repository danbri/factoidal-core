/-
Search for an OWL 2 RDF-Based model of a graph with an open collection
and a minimum cardinality. Give every name and blank node one role
throughout the graph. In this model rdf:first is universal, so only the
other predicates need checking against the ground facts and numbers.
The syntax and literal checks still cover every triple.
-/
import L4Factoidal.OWL.RdfBased.MinimumModelCheck
import L4Factoidal.RDF.FiniteGraph

namespace L4Factoidal.OWL.RdfBased.OpenEnumeration
open L4Factoidal.RDF RL
open AliasSearch (Plan)
open VocabularyTables (owlOntology owlTopObjectProperty)

/-- The RDF namespace is protected by the renaming operation. Here it
denotes the same resource as owl:Thing, as do ordinary fresh tails. -/
def facts : List Triple :=
  [⟨.iri owlThing,rdfType,.iri owlThing⟩,
   ⟨.iri owlThing,rdfType,.iri owlClass⟩,
   ⟨.iri owlThing,rdfType,.iri owlRestriction⟩,
   ⟨.iri owlThing,rdfType,.iri owlOntology⟩,
   ⟨.iri owlThing,rdfType,.iri RDFS.rdfsDatatype⟩,
   ⟨.iri owlThing,owlOnProperty,.iri owlTopObjectProperty⟩,
   ⟨.iri owlTopObjectProperty,rdfType,.iri owlDatatypeProperty⟩,
   ⟨.iri owlTopObjectProperty,rdfType,.iri owlObjectProperty⟩,
   ⟨.iri owlThing,owlAllValuesFrom,.iri owlThing⟩,
   ⟨.iri owlThing,owlOneOf,.iri owlIrreflexiveProperty⟩,
   ⟨.iri owlIrreflexiveProperty,rdfRest,.iri owlThing⟩,
   ⟨.iri owlIrreflexiveProperty,rdfRest,.iri ⟨rdfNamespace,rfl⟩⟩,
   ⟨.iri owlThing,rdfRest,.iri owlThing⟩,
   ⟨.iri owlThing,rdfRest,.iri ⟨rdfNamespace,rfl⟩⟩]

private def alias (xs : List Triple) (x : Term) : WfIri :=
  if xs.any fun t => t.p == owlOnProperty && t.o == x then owlTopObjectProperty
  else if xs.any fun t => t.p == owlOneOf && t.o == x then owlIrreflexiveProperty
  else owlThing

def plan (xs : List Triple) : Plan :=
  ⟨fun u => alias xs (.iri u),fun b => alias xs (.bnode b)⟩

def remaining (xs : List Triple) : List Triple := xs.filter (fun t => t.p != rdfFirst)

private def openEnd : Term → Bool
  | .iri u => u != rdfNil
  | _ => false

/-- A sufficient test only. In particular, failure to find a suitable
assignment is not evidence of inconsistency. -/
def check (xs : List Triple) : Bool :=
  (xs.any fun t => t.p == owlOneOf) &&
    (xs.any fun t => t.p == owlMinCardinality) &&
    (xs.any fun t => t.p == rdfRest && openEnd t.o) &&
    AliasProjection.compatible xs && ProjectedLiterals.check xs &&
    CardinalityModelCheck.verify facts MinimumModelCheck.numeric (plan xs) (remaining xs)

variable {xs ys : List Triple}

/-- Invariance.
Says: the assignment uses only membership of triples.
Does not say: every satisfying assignment is found. -/
theorem plan_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : plan xs = plan ys := by
  have eq : alias xs = alias ys := by
    funext x
    simp only [alias,List.any_eq_true,same]
  rw [plan,plan,eq]

/-- Invariance.
Says: reordering and repetition leave the result unchanged.
Does not say: changing the graph preserves the result. -/
theorem check_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : check xs = check ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,remaining,CardinalityModelCheck.verify,CardinalityModelCheck.verifyAt,
    Bool.and_eq_true,List.any_eq_true,List.all_eq_true,List.mem_filter,
    AliasProjection.compatible_congr same,ProjectedLiterals.check_congr same,plan_congr same,same]

/-- The public decision takes a finite set. Its representation stays
private to the implementation of the search. -/
def checkGraph : FiniteGraph → Bool :=
  FiniteGraph.lift check (fun eq => check_congr (GraphDen.ofList_eq_iff.mp eq))

#print axioms plan_congr
#print axioms check_congr
end L4Factoidal.OWL.RdfBased.OpenEnumeration
