/-
A sufficient countermodel search for OWL 2 RDF-Based Semantics
(2012), Definitions 4.4–4.5 and Table 5.6.

An existential restriction provides a witness. An unrelated IRI
need not denote that witness. We use a class containing only rdf:nil
and a property whose sole pair is (rdf:nil, rdf:nil). The name of
a queried individual outside the premise can denote owl:Thing.
The same IRI always has the same denotation in each interpretation.
-/
import L4Factoidal.OWL.RdfBased.SingletonModel

namespace L4Factoidal.OWL.RdfBased.SomeValuesCounter
open L4Factoidal.RDF Spec2004 RL SharedRestrictionCheck Model.Expanded
open Model.Expanded.ClassList (enumerated singletonRole)
open AliasSearch (Plan ground)
open JointDatatypes (rdf)

private def facts : List Triple :=
  ⟨.iri enumerated,rdfsSubClassOf,.iri enumerated⟩ ::
    (SingletonCheck.basic ++ SingletonCheck.roles)

/-- Assign each resource once for the whole graph. A name absent in
every position can be chosen independently of the positive facts. -/
private def alias (xs : List Triple) (x : Term) : WfIri :=
  if xs.any fun t => t.p == owlOnProperty && t.o == x then singletonRole
  else if xs.any fun t => (t.p == rdfType && t.o == x) ||
      (t.p == owlSomeValuesFrom && t.o == x) ||
      (t.p == owlOnProperty && t.s.toTerm == x) ||
      (t.p == rdfsSubClassOf && (t.s.toTerm == x || t.o == x)) ||
      (t.p == rdfType && t.o == .iri owlClass && t.s.toTerm == x) then enumerated
  else if xs.any fun t => t.s.toTerm == x || t.o == x || Term.iri t.p == x then rdfNil
  else owlThing

private def plan (xs : List Triple) : Plan :=
  ⟨fun u => alias xs (.iri u),fun b => alias xs (.bnode b)⟩

private def accepts (xs : List Triple) : Bool :=
  resourceOnly xs && xs.all AliasInput.names &&
    xs.all fun t => decide (ground (plan xs) t ∈ facts)

/-- Only a ground omission can refute the goal this way. -/
private def missing (p : Plan) : Triple → Bool
  | ⟨.iri x,q,.iri c⟩ => q == rdfType &&
      Rename.target p.change x == owlThing && Rename.target p.change c == enumerated
  | _ => false

def check (xs ys : List Triple) : Bool :=
  (xs.any fun t => t.p == owlSomeValuesFrom) && accepts xs && accepts ys &&
    ys.any (missing (plan xs))

variable {xs ys : List Triple}

/-- Invariance.
Says: assignment depends only on membership in the premise graph.
Does not say: blank names must be shared between graphs. -/
private theorem plan_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : plan xs = plan ys := by
  have eq : alias xs = alias ys := by
    funext x
    simp only [alias,List.any_eq_true,same]
  rw [plan,plan,eq]

/-- Invariance.
Says: reordering or repeating either graph's statements preserves the test.
Does not say: a failed search establishes entailment. -/
theorem check_congr {xs' ys' : List Triple} (source : ∀ t, t ∈ xs ↔ t ∈ xs')
    (goal : ∀ t, t ∈ ys ↔ t ∈ ys') : check xs ys = check xs' ys' := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,accepts,resourceOnly,plan_congr source,plan_congr goal,
    Bool.and_eq_true,List.all_eq_true,List.any_eq_true,source,goal]

section
variable {M : Family} (lit : WfLiteral → U M)
local notation "J" => SingletonRole.interp lit

/-- Model construction.
Says: the allowed ground facts hold together in the singleton interpretation.
Does not say: every interpretation satisfies them. -/
private theorem sound (a : BnodeAssignment (U M)) :
    GraphDen.HoldsAll J a (.ofList facts) := by
  intro t h
  rw [GraphDen.mem_ofList,facts,List.mem_cons] at h
  rcases h with rfl | h
  · have c := ClassList.isClass lit 8
    exact ((SingletonRole.relations lit).subClassOf (cls 8) (cls 8)).mpr ⟨c,c,fun _ h => h⟩
  · exact SingletonCheck.sound lit a t (List.mem_append_left _ h)

/-- Countermodel property.
Says: the offending type triple fails for every goal assignment.
Does not say: asserted successors can never be existential witnesses. -/
private theorem omitted (ok : ys.any (missing (plan xs)) = true) :
    ¬ GraphDen.Satisfies (Rename.rename J (plan xs).change) (.ofList ys) := by
  obtain ⟨⟨s,q,o⟩,mem,hit⟩ := List.any_eq_true.mp ok
  rintro ⟨a,holds⟩
  have edge := holds _ mem
  cases s <;> cases o <;> try contradiction
  rename_i x c
  simp only [missing,Bool.and_eq_true,beq_iff_eq] at hit
  obtain ⟨⟨rfl,hx⟩,hc⟩ := hit
  change (J).iext ((J).iIri rdfType) ((J).iIri (Rename.target (plan xs).change x))
    ((J).iIri (Rename.target (plan xs).change c)) at edge
  rw [hx,hc] at edge
  have eq := (ClassList.exactlyNil lit (cls 4)).mp edge
  exact ClassList.clsNotNil 4 eq
end

variable {o : JointDatatypes.Options}

/-- Non-entailment.
Says: for any supported syntax admitting the premise, success gives a countermodel.
Does not say: the syntax is a verified implementation of the external standards. -/
theorem nonentailment_valid {iri : WfIri → Prop} {tag : String → Prop} {r : Reading}
    {multiple : Bool} (pair : XmlPair o) (accept : IncludesVocabulary iri)
    (hx : resourceOnly xs = true) (well : (graph2004 xs hx).Valid (rdf o iri tag r).syntaxRules)
    (hy : resourceOnly ys = true) (ok : check xs ys = true) :
    ¬ Rdf2004.Entails (rdf o iri tag r) multiple (· = graph2004 xs hx) (· = graph2004 ys hy) := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨_,source⟩,_⟩,miss⟩ := ok
  let b := SingletonRole.basis o pair iri tag r accept (fun _ => Model.Expanded.nil)
    (fun _ => False) (fun _ h => h.elim)
  have base := SingletonRole.interpretation _ b multiple
  obtain ⟨_,model,sat⟩ := BasisAssignment.witness b (plan xs) base
    (fun _ _ h => ((JointDatatypes.entry o iri tag r).mp h).1) hx well
    (AliasSearch.holdsOfFacts hx (sound _ _) (Bool.and_eq_true_iff.mp source).2)
  intro entails
  have result := entails _ _ _ _ _ model (by rintro _ rfl; exact sat) _ rfl
  have sol := ((model.rdf.toRdfs.toRdf.satisfies_project (compatible_resource hy _)).mp result).2
  rw [project_resource] at sol
  exact omitted _ miss sol

/-- Non-entailment on the joint datatype map.
Says: success refutes entailment for both RDF readings and either tuple setting.
Does not say: every non-entailment has this form. -/
theorem nonentailment (pair : XmlPair o) (tag : String → Prop) (r : Reading) (multiple : Bool)
    (hx : resourceOnly xs = true) (hy : resourceOnly ys = true) (ok : check xs ys = true) :
    ¬ Rdf2004.Entails (rdf o AliasJoint.admitted tag r) multiple
      (· = graph2004 xs hx) (· = graph2004 ys hy) := by
  have safe : xs.all AliasInput.names = true := by
    simp only [check,accepts,Bool.and_eq_true] at ok
    exact ok.1.1.2.1.2
  exact nonentailment_valid pair AliasJoint.vocabulary hx
    (AliasInput.valid (σ := (rdf o AliasJoint.admitted tag r).syntaxRules)
      (fun _ h => .inr h) hx safe) hy ok

/-- Independent consistency witness.
Says: the entire goal has a model on the same datatype map.
Does not say: that model is the countermodel to entailment. -/
theorem goal_consistent (pair : XmlPair o) (tag : String → Prop) (r : Reading) (multiple : Bool)
    (hy : resourceOnly ys = true) (ok : check xs ys = true) :
    Rdf2004.Consistent (rdf o AliasJoint.admitted tag r) multiple (· = graph2004 ys hy) := by
  simp only [check,accepts,Bool.and_eq_true] at ok
  have well := AliasInput.valid (σ := (rdf o AliasJoint.admitted tag r).syntaxRules)
    (fun _ h => .inr h) hy ok.1.2.1.2
  let b := SingletonRole.basis o pair AliasJoint.admitted tag r AliasJoint.vocabulary
    (fun _ => Model.Expanded.nil) (fun _ => False) (fun _ h => h.elim)
  have base := SingletonRole.interpretation _ b multiple
  obtain ⟨_,sat⟩ := BasisAssignment.witness b (plan ys) base
    (fun _ _ h => ((JointDatatypes.entry o AliasJoint.admitted tag r).mp h).1) hy well
    (AliasSearch.holdsOfFacts hy (sound _ _) ok.1.2.2)
  exact Rdf2004.consistent_singleton.mpr ⟨_,_,_,_,_,sat⟩

#print axioms plan_congr
#print axioms check_congr
#print axioms sound
#print axioms omitted
#print axioms nonentailment_valid
#print axioms nonentailment
#print axioms goal_consistent
end L4Factoidal.OWL.RdfBased.SomeValuesCounter
