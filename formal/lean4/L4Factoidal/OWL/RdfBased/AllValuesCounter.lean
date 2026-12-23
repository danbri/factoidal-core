/-
OWL 2 RDF-Based Semantics (2012), Definitions 4.4–4.5 and Table 5.6.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

A universal restriction can hold even if no filler exists. A proposed
assignment sends the restricted property to the empty property. Every
premise statement must still hold, and the full non-conclusion must
have a separate model. The proposal does not inspect test metadata.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.EmptyRoleExistence
import L4Factoidal.OWL.RdfBased.RestrictionModel
import L4Factoidal.OWL.RdfBased.BasisAssignment

namespace L4Factoidal.OWL.RdfBased.AllValuesCounter
open L4Factoidal.RDF Spec2004 RL SharedRestrictionCheck Model.Expanded
open AliasSearch (Plan ground)
open VocabularyTables (owlOntology)
open JointDatatypes (rdf)

private def facts : List Triple :=
  [⟨.iri owlThing,rdfType,.iri owlClass⟩,
   ⟨.iri owlThing,rdfType,.iri owlRestriction⟩,
   ⟨.iri owlThing,rdfType,.iri owlThing⟩,
   ⟨.iri owlThing,rdfType,.iri owlOntology⟩,
   ⟨.iri owlBottomObjectProperty,rdfType,.iri owlObjectProperty⟩,
   ⟨.iri owlThing,owlOnProperty,.iri owlBottomObjectProperty⟩,
   ⟨.iri owlThing,owlAllValuesFrom,.iri owlThing⟩,
   ⟨.iri owlThing,rdfsSubClassOf,.iri owlThing⟩]

private def alias (xs : List Triple) (x : Term) : WfIri :=
  if xs.any fun t => t.p == owlOnProperty && t.o == x then owlBottomObjectProperty
  else owlThing

private def plan (xs : List Triple) : Plan :=
  ⟨fun u => alias xs (.iri u),fun b => alias xs (.bnode b)⟩

private def forbidden (p : Plan) (t : Triple) : Bool :=
  Rename.target p.change t.p == owlBottomObjectProperty

/-- A separate assignment interprets the restricted role as universal.
The premise proposes a name map only. Check each statement in the goal. -/
private def goalModel (xs ys : List Triple) : Bool :=
  ys.all AliasInput.names && ys.all FirstOmission.absent &&
    ys.all fun t => decide (ground (RestrictionModelCheck.plan xs) t ∈ RestrictionModelCheck.facts)

def check (xs ys : List Triple) : Bool :=
  (xs.any fun t => t.p == owlAllValuesFrom) &&
    resourceOnly xs && xs.all AliasInput.names &&
    (xs.all fun t => decide (ground (plan xs) t ∈ facts)) &&
    ys.any (forbidden (plan xs)) && resourceOnly ys && goalModel xs ys

variable {xs ys : List Triple}

/-- Invariant.
Says: the name proposal depends only on triple membership.
Does not say: different names denote different resources. -/
private theorem plan_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : plan xs = plan ys := by
  have eq : alias xs = alias ys := by
    funext x
    simp only [alias,List.any_eq_true,same]
  rw [plan,plan,eq]

/-- Invariant.
Says: both presentations can be permuted and repeated independently.
Does not say: merging blank nodes preserves acceptance. -/
theorem check_congr {xs' ys' : List Triple}
    (left : ∀ t, t ∈ xs ↔ t ∈ xs') (right : ∀ t, t ∈ ys ↔ t ∈ ys') :
    check xs ys = check xs' ys' := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,resourceOnly,plan_congr left,goalModel,RestrictionModelCheck.plan_congr left,
    Bool.and_eq_true,List.all_eq_true,List.any_eq_true,left,right]

section
variable {M : Family} (lit : WfLiteral → U M)
local notation "J" => EmptyRole.interp EmptyRole.Mode.universal lit

/-- Invariant.
Says: the empty property and the universal class realise the ground facts together.
Does not say: the property is empty in all models of an accepted graph. -/
private theorem sound (a : BnodeAssignment (U M)) :
    GraphDen.HoldsAll J a (.ofList facts) := by
  have h := EmptyRole.vocabulary .universal lit false
  have r := EmptyRole.relations .universal lit
  have c := h.classes.thing.1
  intro t mem
  simp only [GraphDen.mem_ofList,facts,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact c
  · exact c
  · exact h.classes.thing.2 _
  · exact h.classes.thing.2 _
  · exact (h.classes.objectProperty.2 _).mpr h.properties.bottomObjectProperty.1
  · exact (EmptyRole.link .universal (cls 4) (prop 24)).mpr ⟨rfl,rfl⟩
  · exact (r.equivalentClass _ _).mpr ⟨c,c,fun _ => Iff.rfl⟩
  · exact (r.subClassOf _ _).mpr ⟨c,c,fun _ h => h⟩

/-- Invariant.
Says: a goal edge of the empty property fails for every blank assignment.
Does not say: it fails in other interpretations. -/
private theorem omitted (ok : ys.any (forbidden (plan xs)) = true) :
    ¬ GraphDen.Satisfies (Rename.rename J (plan xs).change) (.ofList ys) := by
  obtain ⟨t,mem,hit⟩ := List.any_eq_true.mp ok
  have eq : Rename.target (plan xs).change t.p = owlBottomObjectProperty := beq_iff_eq.mp hit
  rintro ⟨a,holds⟩
  have edge := holds _ mem
  let i := Rename.rename J (plan xs).change
  change (J).iext ((J).iIri (Rename.target (plan xs).change t.p))
    (denotSubject i a t.s) (denotTerm i a t.o) at edge
  rw [eq] at edge
  exact (EmptyRole.vocabulary .universal lit false).properties.bottomObjectProperty.2 _ _ edge
end

variable {o : JointDatatypes.Options}

/-- Conformance, OWL 2 RDF-Based Semantics §4.5.
Says: the accepted universal restriction premise admits a countermodel.
Does not say: every failure of entailment has an empty property witness. -/
theorem nonentailment_valid {iri : WfIri → Prop} {tag : String → Prop} {r : Reading}
    {multiple : Bool} (pair : XmlPair o) (accept : IncludesVocabulary iri)
    (hx : resourceOnly xs = true) (well : (graph2004 xs hx).Valid (rdf o iri tag r).syntaxRules)
    (hy : resourceOnly ys = true) (ok : check xs ys = true) :
    ¬ Rdf2004.Entails (rdf o iri tag r) multiple (· = graph2004 xs hx) (· = graph2004 ys hy) := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨_,factsOk⟩,miss⟩,_⟩,_⟩ := ok
  let b := EmptyRole.basis .universal o pair iri tag r accept (fun _ => Model.Expanded.nil)
    (fun _ => False) (fun _ h => h.elim)
  have base := (b.carrier (EmptyRole.laws .universal o pair iri tag r _ _ b multiple)).complete
  obtain ⟨_,model,sat⟩ := BasisAssignment.witness b (plan xs) base
    (fun _ _ h => ((JointDatatypes.entry o iri tag r).mp h).1) hx well
    (AliasSearch.holdsOfFacts hx (sound _ _) factsOk)
  intro entails
  have result := entails _ _ _ _ _ model (by rintro _ rfl; exact sat) _ rfl
  have sol := ((model.rdf.toRdfs.toRdf.satisfies_project (compatible_resource hy _)).mp result).2
  rw [project_resource] at sol
  exact omitted _ miss sol

/-- Conformance, OWL 2 Conformance §3.1.2.2.
Says: the negative answer and the goal model use the same semantic parameters.
Does not say: the premise and goal have to be satisfied together. -/
theorem negative (pair : XmlPair o) (tag : String → Prop) (r : Reading) (multiple : Bool)
    (hx : resourceOnly xs = true) (hy : resourceOnly ys = true) (ok : check xs ys = true) :
    let d := rdf o AliasJoint.admitted tag r
    (¬ Rdf2004.Entails d multiple (· = graph2004 xs hx) (· = graph2004 ys hy)) ∧
      Rdf2004.Consistent d multiple (· = graph2004 ys hy) := by
  have verified := ok
  simp only [check,Bool.and_eq_true] at verified
  have well := AliasInput.valid (σ := (rdf o AliasJoint.admitted tag r).syntaxRules)
    (fun _ h => .inr h) hx verified.1.1.1.1.2
  refine ⟨nonentailment_valid pair AliasJoint.vocabulary hx well hy ok,?_⟩
  have accepted := verified.2
  simp only [goalModel,Bool.and_eq_true] at accepted
  let iri := AliasJoint.admitted
  have valid := AliasInput.valid (σ := (rdf o iri tag r).syntaxRules)
    (fun _ h => .inr h) hy accepted.1.1
  obtain ⟨p,base⟩ := Linked.interpretation o pair iri tag r AliasJoint.vocabulary
    (fun _ => Model.Expanded.nil) (fun _ => False) (fun _ h => h.elim) multiple
  exact AliasReduction.of_assignment (plan := RestrictionModelCheck.plan xs) base
    (fun _ _ h => ((JointDatatypes.entry o iri tag r).mp h).1) hy valid accepted.1.2
    (AliasSearch.holdsOfFacts hy (RestrictionModelCheck.sound _ _) accepted.2)

#print axioms plan_congr
#print axioms check_congr
#print axioms sound
#print axioms omitted
#print axioms nonentailment_valid
#print axioms negative
end L4Factoidal.OWL.RdfBased.AllValuesCounter
