/-
A sufficient test for an exact-cardinality model. The role is
universal, the restriction has empty extension, and neither
one-sided bound predicate has any edges. The model need not
satisfy optional comprehension conditions.
-/
import L4Factoidal.OWL.RdfBased.CardinalityModelCheck

namespace L4Factoidal.OWL.RdfBased.ExactModelCheck
open L4Factoidal.RDF Spec2004 RL
open AliasSearch (Plan ground blanks)
open CardinalityModelCheck (literal)
open VocabularyTables (owlOntology owlTopObjectProperty)

def facts : List Triple :=
  [⟨.iri owlNothing,rdfType,.iri owlThing⟩,
   ⟨.iri owlNothing,rdfType,.iri owlClass⟩,
   ⟨.iri owlNothing,rdfType,.iri owlRestriction⟩,
   ⟨.iri owlNothing,rdfType,.iri owlOntology⟩,
   ⟨.iri owlNothing,owlOnProperty,.iri owlTopObjectProperty⟩,
   ⟨.iri owlNothing,rdfsSubClassOf,.iri owlNothing⟩,
   ⟨.iri owlTopObjectProperty,rdfType,.iri owlObjectProperty⟩]

private def alias (xs : List Triple) (x : Term) : WfIri :=
  if xs.any fun t => t.p == owlOnProperty && t.o == x then owlTopObjectProperty
  else owlNothing

def plan (xs : List Triple) : Plan :=
  ⟨fun u => alias xs (.iri u),fun b => alias xs (.bnode b)⟩

abbrev candidate := MaximumNumerals.candidate

def numeric (p : WfIri) (u : Term) : Bool :=
  p == owlCardinality && MaximumNumerals.checkTerm u (candidate u)

def verify := CardinalityModelCheck.verifyAt owlNothing facts numeric

def check (xs : List Triple) : Bool :=
  (xs.any fun t => t.p == owlCardinality && literal t.o) &&
    AliasProjection.compatible xs && ProjectedLiterals.check xs && verify (plan xs) xs

def counter (xs ys : List Triple) : Bool :=
  check xs && AliasProjection.compatible ys &&
    ys.any fun t => t.p == owlMinCardinality || t.p == owlMaxCardinality

variable {xs ys : List Triple}

theorem plan_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : plan xs = plan ys := by
  have eq : alias xs = alias ys := by
    funext x
    simp only [alias,List.any_eq_true,same]
  rw [plan,plan,eq]

theorem check_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : check xs = check ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,verify,CardinalityModelCheck.verifyAt,Bool.and_eq_true,List.any_eq_true,
    List.all_eq_true,
    AliasProjection.compatible_congr same,ProjectedLiterals.check_congr same,plan_congr same,same]

theorem counter_congr {us vs : List Triple} (src : ∀ t, t ∈ xs ↔ t ∈ us)
    (tgt : ∀ t, t ∈ ys ↔ t ∈ vs) : counter xs ys = counter us vs := by
  apply Bool.eq_iff_iff.mpr
  simp only [counter,Bool.and_eq_true,List.any_eq_true,check_congr src,
    AliasProjection.compatible_congr tgt,tgt]

#print axioms counter_congr
#print axioms plan_congr
#print axioms check_congr
end L4Factoidal.OWL.RdfBased.ExactModelCheck
