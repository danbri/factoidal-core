/-
Finite consistency search with the empty property. The chosen names
refer to one particular interpretation. A successful comparison still
requires proofs of the ground facts, numeric edges and semantic tables.
-/
import L4Factoidal.OWL.RdfBased.CardinalityModelCheck
import L4Factoidal.RDF.FiniteGraph

namespace L4Factoidal.OWL.RdfBased.OpposedCheck
open L4Factoidal.RDF RL
open AliasSearch (Plan)
open VocabularyTables (owlOntology)

def facts : List Triple :=
  [⟨.iri owlThing,rdfType,.iri owlClass⟩,
   ⟨.iri owlThing,rdfType,.iri owlRestriction⟩,
   ⟨.iri owlThing,rdfType,.iri owlOntology⟩,
   ⟨.iri owlNothing,rdfType,.iri owlClass⟩,
   ⟨.iri owlNothing,rdfType,.iri owlRestriction⟩,
   ⟨.iri owlBottomObjectProperty,rdfType,.iri owlObjectProperty⟩,
   ⟨.iri owlNothing,owlOnProperty,.iri owlBottomObjectProperty⟩,
   ⟨.iri owlThing,owlOnProperty,.iri owlBottomObjectProperty⟩,
   ⟨.iri owlNothing,rdfsSubClassOf,.iri owlNothing⟩,
   ⟨.iri owlNothing,rdfsSubClassOf,.iri owlThing⟩,
   ⟨.iri owlNothing,owlEquivalentClass,.iri owlNothing⟩,
   ⟨.iri owlThing,owlEquivalentClass,.iri owlThing⟩,
   ⟨.iri owlNothing,owlSomeValuesFrom,.iri owlThing⟩,
   ⟨.iri owlThing,owlAllValuesFrom,.iri owlNothing⟩,
   ⟨.iri owlThing,owlIntersectionOf,.iri owlReflexiveProperty⟩,
   ⟨.iri owlReflexiveProperty,rdfFirst,.iri owlThing⟩,
   ⟨.iri owlReflexiveProperty,rdfRest,.iri owlIrreflexiveProperty⟩,
   ⟨.iri owlIrreflexiveProperty,rdfFirst,.iri owlThing⟩,
   ⟨.iri owlIrreflexiveProperty,rdfRest,.iri rdfNil⟩]

private def requiresValue (xs : List Triple) (x : Term) : Bool :=
  xs.any fun t => (t.p == owlMinCardinality || t.p == owlSomeValuesFrom) && t.s.toTerm == x

private def alias (xs : List Triple) (x : Term) : WfIri :=
  if xs.any fun t => t.p == owlOnProperty && t.o == x then owlBottomObjectProperty
  else if xs.any fun t => t.p == rdfRest && t.s.toTerm == x && t.o == .iri rdfNil then
    owlIrreflexiveProperty
  else if xs.any fun t => t.p == rdfRest && t.s.toTerm == x then owlReflexiveProperty
  else if requiresValue xs x || xs.any (fun t =>
      t.s.toTerm == x && (t.p == rdfsSubClassOf ||
        t.p == owlEquivalentClass && requiresValue xs t.o) ||
      t.p == owlAllValuesFrom && t.o == x) then owlNothing
  else owlThing

def plan (xs : List Triple) : Plan :=
  ⟨fun u => alias xs (.iri u),fun b => alias xs (.bnode b)⟩

def subject (p : WfIri) : WfIri := if p == owlMinCardinality then owlNothing else owlThing

abbrev candidate := MaximumNumerals.candidate

def numeric (p : WfIri) (u : Term) : Bool :=
  (p == owlMinCardinality && 0 < candidate u || p == owlMaxCardinality) &&
    MaximumNumerals.checkTerm u (candidate u)

def verify := CardinalityModelCheck.verifyBy subject facts numeric

def check (xs : List Triple) : Bool :=
  ((xs.any fun t => t.p == owlMinCardinality) && (xs.any fun t => t.p == owlMaxCardinality)) &&
    AliasProjection.compatible xs && ProjectedLiterals.check xs && verify (plan xs) xs

variable {xs ys : List Triple}

/-- Invariance.
Says: the alias proposal uses membership only.
Does not say: every consistent graph admits this proposal. -/
theorem plan_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : plan xs = plan ys := by
  have need : requiresValue xs = requiresValue ys := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [requiresValue,List.any_eq_true,same]
  have eq : alias xs = alias ys := by
    funext x
    simp only [alias,need,Bool.or_eq_true,List.any_eq_true,same]
  rw [plan,plan,eq]

/-- Invariance.
Says: reordering triples and repeating them leave acceptance unchanged.
Does not say: merging different blank nodes preserves the result. -/
theorem check_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : check xs = check ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,verify,CardinalityModelCheck.verifyBy,Bool.and_eq_true,List.any_eq_true,
    List.all_eq_true,AliasProjection.compatible_congr same,ProjectedLiterals.check_congr same,
    plan_congr same,same]

def checkGraph : FiniteGraph → Bool :=
  FiniteGraph.lift check (fun eq => check_congr (GraphDen.ofList_eq_iff.mp eq))

#print axioms plan_congr
#print axioms check_congr
end L4Factoidal.OWL.RdfBased.OpposedCheck
