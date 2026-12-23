/-
One sufficient consistency test for OWL 2 RDF-Based qualified maxima.
Choose a universal role, a singleton qualifier and two resources.
The assignment is shared by the entire graph. Failed proposals give
no evidence. The interpretation and verification are in QualifiedModel.
-/
import L4Factoidal.OWL.RdfBased.CardinalityModelCheck
import L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumVocabulary

namespace L4Factoidal.OWL.RdfBased.QualifiedModelCheck
open L4Factoidal.RDF RL CardinalityModelCheck
open AliasSearch (Plan)
open Model.Expanded.MaximumRole (singletonName)
open VocabularyTables (owlOntology owlTopObjectProperty)

/-- Facts used to check the assignment, including the ontology header
and a possible pair of different successors. -/
def facts : List Triple :=
  [⟨.iri owlThing,rdfType,.iri owlOntology⟩,
   ⟨.iri owlTopObjectProperty,rdfType,.iri owlObjectProperty⟩,
   ⟨.iri singletonName,rdfType,.iri owlClass⟩,
   ⟨.iri owlThing,owlTopObjectProperty,.iri owlThing⟩,
   ⟨.iri owlThing,owlTopObjectProperty,.iri rdfNil⟩,
   ⟨.iri rdfNil,rdfType,.iri singletonName⟩,
   ⟨.iri owlThing,rdfType,.iri owlThing⟩,
   ⟨.iri owlThing,rdfType,.iri owlRestriction⟩,
   ⟨.iri owlThing,owlOnProperty,.iri owlTopObjectProperty⟩,
   ⟨.iri owlThing,owlOnClass,.iri singletonName⟩,
   ⟨.iri owlThing,owlDifferentFrom,.iri rdfNil⟩,
   ⟨.iri rdfNil,owlDifferentFrom,.iri owlThing⟩]

private def selects (xs : List Triple) (p : WfIri) (x : Term) : Bool :=
  xs.any fun t => t.p == p && t.o == x

private def alias (xs : List Triple) (s : Subject) (x : Term) : WfIri :=
  if selects xs owlOnClass x then singletonName else
  if selects xs owlOnProperty x then owlTopObjectProperty else
  if xs.any fun t => t.s == s && t.p == rdfType && selects xs owlOnClass t.o then rdfNil
  else owlThing

def plan (xs : List Triple) : Plan :=
  ⟨fun u => alias xs (.iri u) (.iri u),fun b => alias xs (.bnode b) (.bnode b)⟩

def numeric (p : WfIri) (o : Term) : Bool :=
  p == owlMaxQualifiedCardinality && (MaximumNumerals.checkTerm o 1 || MaximumNumerals.checkTerm o 2)

def check (xs : List Triple) : Bool :=
  (xs.any fun t => t.p == owlMaxQualifiedCardinality && literal t.o) &&
    AliasProjection.compatible xs && ProjectedLiterals.check xs &&
    verify facts numeric (plan xs) xs

def blocked (f : Rename.Change) (t : Triple) : Bool :=
  t.p == owlComplementOf && match t.o with
    | .iri u => Rename.target f u == singletonName
    | _ => false

/-- A single missing edge suffices, even when the conclusion has
existential blanks with a fresh scope. -/
def counter (xs ys : List Triple) : Bool :=
  check xs && SharedRestrictionCheck.resourceOnly ys && ys.all AliasInput.names &&
    ys.any (blocked (plan xs).change)

variable {xs ys xs' ys' : List Triple}

/-- Invariant.
Says: the chosen name assignment depends only on triple membership.
Does not say: renaming the input preserves the assignment pointwise. -/
theorem plan_congr (same : ∀ t, t ∈ xs ↔ t ∈ xs') : plan xs = plan xs' := by
  have eq : selects xs = selects xs' := by
    funext p x
    apply Bool.eq_iff_iff.mpr
    simp only [selects,List.any_eq_true,same]
  have aliases : alias xs = alias xs' := by
    funext s x
    simp only [alias,eq,List.any_eq_true,same]
  rw [plan,plan,aliases]

/-- Invariant.
Says: reordering or duplicating triples preserves acceptance.
Does not say: rejection proves inconsistency. -/
theorem check_congr (same : ∀ t, t ∈ xs ↔ t ∈ xs') : check xs = check xs' := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,verify,verifyAt,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,
    AliasProjection.compatible_congr same,ProjectedLiterals.check_congr same,plan_congr same,same]

/-- Invariant.
Says: the countermodel check depends only on the two graph sets.
Does not say: every non-entailment is detected. -/
theorem counter_congr (left : ∀ t, t ∈ xs ↔ t ∈ xs') (right : ∀ t, t ∈ ys ↔ t ∈ ys') :
    counter xs ys = counter xs' ys' := by
  apply Bool.eq_iff_iff.mpr
  simp only [counter,check_congr left,plan_congr left,SharedRestrictionCheck.resourceOnly,
    List.any_eq_true,List.all_eq_true,Bool.and_eq_true,right]

#print axioms plan_congr
#print axioms check_congr
#print axioms counter_congr
end L4Factoidal.OWL.RdfBased.QualifiedModelCheck
