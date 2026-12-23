/-
A sufficient test for a model with all nonnegative minimum bounds
on the universal property. Two concrete list cells suffice to
interpret binary intersections. The cells and the assignment are
implementation choices, independent of the OWL semantic conditions.
-/
import L4Factoidal.OWL.RdfBased.CardinalityModelCheck

namespace L4Factoidal.OWL.RdfBased.MinimumModelCheck
open L4Factoidal.RDF Spec2004 RL
open AliasSearch (Plan ground blanks)
open CardinalityModelCheck (literal)
open VocabularyTables (owlOntology owlTopObjectProperty)

def facts : List Triple :=
  [⟨.iri owlThing,rdfType,.iri owlThing⟩,
   ⟨.iri owlThing,rdfType,.iri owlClass⟩,
   ⟨.iri owlThing,rdfType,.iri owlRestriction⟩,
   ⟨.iri owlThing,rdfType,.iri owlOntology⟩,
   ⟨.iri owlThing,owlOnProperty,.iri owlTopObjectProperty⟩,
   ⟨.iri owlThing,rdfsSubClassOf,.iri owlThing⟩,
   ⟨.iri owlTopObjectProperty,rdfType,.iri owlObjectProperty⟩,
   ⟨.iri owlThing,owlIntersectionOf,.iri owlReflexiveProperty⟩,
   ⟨.iri owlReflexiveProperty,rdfFirst,.iri owlThing⟩,
   ⟨.iri owlReflexiveProperty,rdfRest,.iri owlIrreflexiveProperty⟩,
   ⟨.iri owlIrreflexiveProperty,rdfFirst,.iri owlThing⟩,
   ⟨.iri owlIrreflexiveProperty,rdfRest,.iri rdfNil⟩]

private def alias (xs : List Triple) (x : Term) : WfIri :=
  if xs.any fun t => t.p == owlOnProperty && t.o == x then owlTopObjectProperty
  else if xs.any fun t => t.p == rdfRest && t.s.toTerm == x && t.o == .iri rdfNil then
    owlIrreflexiveProperty
  else if xs.any fun t => t.p == rdfRest && t.s.toTerm == x then owlReflexiveProperty
  else owlThing

def plan (xs : List Triple) : Plan :=
  ⟨fun u => alias xs (.iri u),fun b => alias xs (.bnode b)⟩

abbrev candidate := MaximumNumerals.candidate

def numeric (p : WfIri) (u : Term) : Bool :=
  p == owlMinCardinality && MaximumNumerals.checkTerm u (candidate u)

def verify := CardinalityModelCheck.verify facts numeric

def check (xs : List Triple) : Bool :=
  (xs.any fun t => t.p == owlMinCardinality && literal t.o) &&
    AliasProjection.compatible xs && ProjectedLiterals.check xs && verify (plan xs) xs

variable {xs ys : List Triple}

theorem plan_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : plan xs = plan ys := by
  have eq : alias xs = alias ys := by
    funext x
    simp only [alias,List.any_eq_true,same]
  rw [plan,plan,eq]

theorem check_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : check xs = check ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,verify,CardinalityModelCheck.verify,CardinalityModelCheck.verifyAt,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,
    AliasProjection.compatible_congr same,ProjectedLiterals.check_congr same,plan_congr same,same]

#print axioms plan_congr
#print axioms check_congr
end L4Factoidal.OWL.RdfBased.MinimumModelCheck
