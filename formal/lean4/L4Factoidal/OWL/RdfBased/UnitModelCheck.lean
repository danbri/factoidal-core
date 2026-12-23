/-
Search for a model in which a restriction counts identity successors.
The two candidates use different cardinality predicates. A failed
candidate gives no semantic verdict. The interpretation and proofs
that it supports the facts below belong to the model layer.
-/
import L4Factoidal.OWL.RdfBased.CardinalityModelCheck
import L4Factoidal.OWL.RdfBased.AliasUniversal
import L4Factoidal.OWL.RdfBased.FirstOmissionCheck

namespace L4Factoidal.OWL.RdfBased.UnitModelCheck
open L4Factoidal.RDF Spec2004 RL SharedRestrictionCheck
open AliasSearch (Plan)
open VocabularyTables (owlOntology)

def facts : List Triple :=
  [⟨.iri owlThing,rdfType,.iri owlThing⟩,
   ⟨.iri owlThing,rdfType,.iri owlClass⟩,
   ⟨.iri owlThing,rdfType,.iri owlRestriction⟩,
   ⟨.iri owlThing,rdfType,.iri owlOntology⟩,
   ⟨.iri owlThing,owlOnProperty,.iri owlSameAs⟩,
   ⟨.iri owlThing,rdfsSubClassOf,.iri owlThing⟩,
   ⟨.iri owlSameAs,rdfType,.iri owlObjectProperty⟩,
   ⟨.iri owlThing,owlIntersectionOf,.iri owlReflexiveProperty⟩,
   ⟨.iri owlReflexiveProperty,rdfFirst,.iri owlThing⟩,
   ⟨.iri owlReflexiveProperty,rdfRest,.iri owlIrreflexiveProperty⟩,
   ⟨.iri owlIrreflexiveProperty,rdfFirst,.iri owlThing⟩,
   ⟨.iri owlIrreflexiveProperty,rdfRest,.iri rdfNil⟩,
   ⟨.iri owlNothing,rdfType,.iri owlClass⟩,
   ⟨.iri owlNothing,rdfsSubClassOf,.iri owlThing⟩]

private def alias (xs : List Triple) (emptyClass : Option WfIri) (x : Term) : WfIri :=
  if xs.any fun t => t.p == owlOnProperty && t.o == x then owlSameAs
  else if xs.any fun t => t.p == rdfRest && t.s.toTerm == x && t.o == .iri rdfNil then
    owlIrreflexiveProperty
  else if xs.any fun t => t.p == rdfRest && t.s.toTerm == x then owlReflexiveProperty
  else if emptyClass.any fun c => x == .iri c then owlNothing
  else owlThing

def plan (xs : List Triple) (emptyClass : Option WfIri := none) : Plan :=
  ⟨fun u => alias xs emptyClass (.iri u),fun b => alias xs emptyClass (.bnode b)⟩

/-- The bounds candidate leaves owl:cardinality empty. The exact
candidate leaves the two one-sided predicates empty. -/
def numeric (bounds : Bool) (p : WfIri) (u : Term) : Bool :=
  (if bounds then p == owlMinCardinality || p == owlMaxCardinality else p == owlCardinality) &&
    MaximumNumerals.checkTerm u 1

def verify (bounds : Bool) := CardinalityModelCheck.verify facts (numeric bounds)

def checkAs (bounds : Bool) (chosen : Plan) (xs : List Triple) : Bool :=
  AliasProjection.compatible xs && ProjectedLiterals.check xs && verify bounds chosen xs

private def candidate (bounds : Bool) (xs : List Triple) : Bool :=
  (xs.any fun t => numeric bounds t.p t.o) && checkAs bounds (plan xs) xs

def check (xs : List Triple) : Bool := candidate true xs || candidate false xs

def counter (xs ys : List Triple) : Bool :=
  candidate true xs && AliasProjection.compatible ys && ys.any fun t => t.p == owlCardinality

/-- Check the actual targets after protection of vocabulary names. -/
private def separate (xs : List Triple) (a b : WfIri) : Bool :=
  let chosen := plan xs (some b)
  Rename.target chosen.change a == owlThing && Rename.target chosen.change b == owlNothing &&
    checkAs false chosen xs

private def gap (xs : List Triple) : Triple → Bool
  | ⟨.iri a,p,.iri b⟩ => p == owlEquivalentClass && (separate xs a b || separate xs b a)
  | _ => false

/-- Try the goal's own assignment, with no class selected to be empty.
The first-omission condition belongs to this particular alias model. -/
def checkGoal (ys : List Triple) : Bool :=
  AliasProjection.supported ys && ys.all FirstOmission.absent &&
    AliasSearch.acceptsExtended (plan ys) (AliasUniversal.residual ys)

/-- A named pair in the goal suggests one empty class. The premise
must admit that assignment, and the goal needs its own model. -/
def nonconclusion (xs ys : List Triple) : Bool :=
  (xs.any fun t => numeric false t.p t.o) && resourceOnly ys && checkGoal ys && ys.any (gap xs)

variable {xs ys us vs : List Triple}

theorem check_spec (ok : check xs = true) :
    ∃ bounds : Bool, checkAs bounds (plan xs) xs = true := by
  simp only [check,candidate,Bool.or_eq_true,Bool.and_eq_true] at ok
  exact ok.elim (fun h => ⟨true,h.2⟩) (fun h => ⟨false,h.2⟩)

theorem counter_spec (ok : counter xs ys = true) :
    checkAs true (plan xs) xs = true ∧ AliasProjection.compatible ys = true ∧
      ∃ t ∈ ys, t.p = owlCardinality := by
  simp only [counter,candidate,Bool.and_eq_true,List.any_eq_true,beq_iff_eq] at ok
  exact ⟨ok.1.1.2,ok.1.2,ok.2⟩

theorem nonconclusion_spec (ok : nonconclusion xs ys = true) :
    resourceOnly ys = true ∧ checkGoal ys = true ∧
    ∃ (chosen : Plan) (a b : WfIri), checkAs false chosen xs = true ∧
      ⟨.iri a,owlEquivalentClass,.iri b⟩ ∈ ys ∧
      ((Rename.target chosen.change a = owlThing ∧ Rename.target chosen.change b = owlNothing) ∨
       (Rename.target chosen.change a = owlNothing ∧ Rename.target chosen.change b = owlThing)) := by
  simp only [nonconclusion,Bool.and_eq_true,List.any_eq_true] at ok
  obtain ⟨⟨⟨_,res⟩,sat⟩,⟨s,p,o⟩,mem,hit⟩ := ok
  refine ⟨res,sat,?_⟩
  cases s with
  | bnode => contradiction
  | iri a =>
    cases o with
    | iri b =>
      simp only [gap,separate,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hit
      obtain ⟨rfl,⟨⟨ha,hb⟩,h⟩ | ⟨⟨hb,ha⟩,h⟩⟩ := hit
      · exact ⟨plan xs (some b),a,b,h,mem,.inl ⟨ha,hb⟩⟩
      · exact ⟨plan xs (some a),a,b,h,mem,.inr ⟨ha,hb⟩⟩
    | _ => contradiction

theorem plan_congr (same : ∀ t, t ∈ xs ↔ t ∈ us) (emptyClass : Option WfIri) :
    plan xs emptyClass = plan us emptyClass := by
  have eq : alias xs = alias us := by
    funext c x
    simp only [alias,List.any_eq_true,same]
  rw [plan,plan,eq]

theorem checkAs_congr (same : ∀ t, t ∈ xs ↔ t ∈ us) (bounds : Bool) (chosen : Plan) :
    checkAs bounds chosen xs = checkAs bounds chosen us := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkAs,verify,CardinalityModelCheck.verify,CardinalityModelCheck.verifyAt,
    Bool.and_eq_true,List.all_eq_true,AliasProjection.compatible_congr same,
    ProjectedLiterals.check_congr same,same]

private theorem candidate_congr (same : ∀ t, t ∈ xs ↔ t ∈ us) (bounds : Bool) :
    candidate bounds xs = candidate bounds us := by
  apply Bool.eq_iff_iff.mpr
  simp only [candidate,Bool.and_eq_true,List.any_eq_true,plan_congr same,checkAs_congr same,same]

theorem check_congr (same : ∀ t, t ∈ xs ↔ t ∈ us) : check xs = check us := by
  simp only [check,candidate_congr same]

theorem counter_congr (src : ∀ t, t ∈ xs ↔ t ∈ us) (tgt : ∀ t, t ∈ ys ↔ t ∈ vs) :
    counter xs ys = counter us vs := by
  apply Bool.eq_iff_iff.mpr
  simp only [counter,Bool.and_eq_true,List.any_eq_true,candidate_congr src,
    AliasProjection.compatible_congr tgt,tgt]

theorem checkGoal_congr (same : ∀ t, t ∈ ys ↔ t ∈ vs) : checkGoal ys = checkGoal vs := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkGoal,Bool.and_eq_true,List.all_eq_true,AliasProjection.supported_congr same,
    plan_congr same,AliasSearch.acceptsExtended_congr _ (AliasUniversal.residual_congr same),same]

theorem nonconclusion_congr (src : ∀ t, t ∈ xs ↔ t ∈ us) (tgt : ∀ t, t ∈ ys ↔ t ∈ vs) :
    nonconclusion xs ys = nonconclusion us vs := by
  have eq : gap xs = gap us := by
    funext ⟨s,p,o⟩
    cases s <;> cases o <;> simp only [gap,separate,plan_congr src,checkAs_congr src]
  apply Bool.eq_iff_iff.mpr
  simp only [nonconclusion,Bool.and_eq_true,List.any_eq_true,eq,Legacy.resource_congr tgt,
    checkGoal_congr tgt,src,tgt]

#print axioms check_spec
#print axioms counter_spec
#print axioms nonconclusion_spec
#print axioms check_congr
#print axioms counter_congr
#print axioms nonconclusion_congr
end L4Factoidal.OWL.RdfBased.UnitModelCheck
