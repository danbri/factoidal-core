/-
OWL 2 RDF-Based Semantics §§4.2–4.5, Tables 5.4 and 5.6.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

A successful qualified-maximum assignment witnesses consistency of
each valid preimage of the input. It also witnesses non-entailment of
a graph asking for a complement of the qualifying singleton.
-/
import L4Factoidal.OWL.RdfBased.QualifiedModelCheck
import L4Factoidal.OWL.RdfBased.Model.Expanded.QualifiedRole
import L4Factoidal.OWL.RdfBased.AliasJoint
import L4Factoidal.OWL.RdfBased.BasisAssignment

namespace L4Factoidal.OWL.RdfBased.QualifiedModelCheck
open L4Factoidal.RDF Spec2004 RL JointDatatypes Model.Expanded
open MaximumRole (singletonName)
open SharedRestrictionCheck (resourceOnly graph2004 compatible_resource project_resource)

variable {o : Options} (pair : XmlPair o) (lit : WfLiteral → U (family o pair))
local notation "N" => QualifiedRole.numbers o pair
local notation "J" => MaximumRole.interp N lit

/-- Invariant.
Says: all the proposed resource facts hold in the qualified model.
Does not say: they hold in every interpretation. -/
theorem facts_hold (a : BnodeAssignment (U (family o pair))) :
    GraphDen.HoldsAll J a (.ofList facts) := by
  have top := (Model.Expanded.vocabulary lit false).properties.topObjectProperty
  have ne : cls (M := family o pair) 4 ≠ Model.Expanded.nil := by
    intro bad
    exact (by decide : Model.cc 4 ≠ (45 : Model.Point)) (U.base.inj bad)
  intro t hit
  simp only [GraphDen.mem_ofList,facts,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (classOf lit 4 (cls 4)).mpr (all_members _)
  · exact top.1
  · exact (classOf lit 0 (cls 8)).mpr ((member_ic _).mpr (.inl ⟨_,rfl⟩))
  · exact top.2 (cls 4) (cls 4)
  · exact top.2 (cls 4) Model.Expanded.nil
  · exact (ClassList.exactlyNil lit _).mpr rfl
  · exact (classOf lit 4 (cls 4)).mpr (all_members _)
  · exact (classOf lit 0 (cls 4)).mpr ((member_ic _).mpr (.inl ⟨_,rfl⟩))
  · exact (MaximumRole.link N (cls 4) (prop 13)).mpr ⟨rfl,rfl⟩
  · exact (MaximumRole.qualifier N (cls 4) (cls 8)).mpr ⟨rfl,rfl⟩
  · exact (prop_edge lit 12 _ _).mpr ((different _ _).mpr ne)
  · exact (prop_edge lit 12 _ _).mpr ((different _ _).mpr (Ne.symm ne))

/-- Invariant.
Says: a blocked complement edge fails for every goal blank assignment.
Does not say: all other edges of that goal must fail. -/
private theorem refutes {f : Rename.Change} {t : Triple} (bad : blocked f t = true)
    (a : BnodeAssignment (U (family o pair))) : ¬ TripleHolds (Rename.rename J f) a t := by
  obtain ⟨s,p,obj⟩ := t
  obtain ⟨pred,cond⟩ := Bool.and_eq_true_iff.mp bad
  have eq : p = owlComplementOf := beq_iff_eq.mp pred
  subst p
  cases obj with
  | iri u =>
    have name : Rename.target f u = singletonName := beq_iff_eq.mp cond
    change ¬ (J).iext ((J).iIri owlComplementOf) (denotSubject (Rename.rename J f) a s)
      ((J).iIri (Rename.target f u))
    rw [name]
    exact QualifiedRole.missing o pair lit _
  | _ => contradiction

variable {iri : WfIri → Prop} {tag : String → Prop} {r : Reading} {multiple : Bool}
    {xs ys : List Triple} {g : Graph2004} {pg : g.Projectable}
local notation "Spec" => rdf o iri tag r

/-- Invariant.
Says: one interpretation realises the resource and numeral edges together.
Does not say: numerals outside this assignment are inconsistent. -/
private theorem witness (accept : IncludesVocabulary iri)
    (eq : g.project pg = .ofList xs) (valid : g.Valid (Spec).syntaxRules)
    (ok : check xs = true) :
    let v := Rename.vocab Spec (Model.scope Spec g.vocabulary.plain)
    let l := Rename.assign (Model.assignment (i := J) Spec (realise o pair)) (plan xs).change
    ∃ p, Rdf2004.Satisfies Spec multiple v l p (realise o pair) g := by
  obtain ⟨safe,verified⟩ := Bool.and_eq_true_iff.mp ok
  have read := ProjectedLiterals.readable o iri tag r (Bool.and_eq_true_iff.mp safe).2 eq
  let b := MaximumRole.basis o pair iri tag r accept lit g.vocabulary.plain valid.2.1 N
  have base := (b.carrier (QualifiedRole.laws o pair iri tag r lit b multiple)).complete
  obtain ⟨fix,fac⟩ := AliasReduction.protected_names (D := Spec)
    (fun _ _ h => ((entry o iri tag r).mp h).1) (plan xs).change
  have model := Rename.interpretation base fix (BasisAssignment.stable b fac) fac
  let a := AliasSearch.blanks J (plan xs)
  refine ⟨_,model,ProjectedLiterals.covers valid read,a,?_⟩
  intro t ht
  have edge := CardinalityModelCheck.edges (chosen := plan xs) (numeric := numeric)
    (subject := owlThing) (facts_hold pair lit a) verified eq
    (Model.assignment (i := J) Spec (realise o pair)) ?bound t ht
  · exact ⟨model.rdf.properties _ _ _ edge,edge⟩
  case bound =>
    intro p obj po test
    simp only [numeric,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at test
    obtain ⟨rfl,test⟩ := test
    have selected : ∃ k, (k = 1 ∨ k = 2) ∧ MaximumNumerals.checkTerm (obj.project po) k = true := by
      rcases test with h|h
      · exact ⟨1,.inl rfl,h⟩
      · exact ⟨2,.inr rfl,h⟩
    obtain ⟨k,bounds,good⟩ := selected
    let j := Rename.rename J (plan xs).change
    have value := MaximumRole.assigned_term o iri tag r (i := j) (realise o pair)
      (a := a) (x := obj) (px := po) rfl good
    change (J).iext (prop 17) (cls 4)
      ((Model.assignment (i := j) Spec (realise o pair)).object a obj)
    rw [value]
    exact (QualifiedRole.upper_iff o pair iri tag r (cls 4) k).mpr ⟨rfl,bounds⟩

include pair in
/-- Conformance, OWL 2 RDF-Based Semantics §§4.4–4.5.
Says: every valid premise with this accepted projection has a model.
Does not say: the projection identifies a unique premise. -/
theorem consistent_valid (accept : IncludesVocabulary iri)
    (eq : g.project pg = .ofList xs) (valid : g.Valid (Spec).syntaxRules)
    (ok : check xs = true) : Rdf2004.Consistent Spec multiple (· = g) := by
  obtain ⟨p,sat⟩ := witness pair (fun _ => Model.Expanded.nil) (multiple := multiple) accept eq valid ok
  exact Rdf2004.consistent_singleton.mpr ⟨_,_,_,p,_,sat⟩

include pair in
/-- Conformance, OWL 2 RDF-Based Semantics §§4.4–4.5.
Says: one premise model covers the goal vocabulary and falsifies the goal.
Does not say: the goal is inconsistent. -/
theorem countermodel_valid (accept : IncludesVocabulary iri)
    (eq : g.project pg = .ofList xs) (valid : g.Valid (Spec).syntaxRules)
    (hy : resourceOnly ys = true) (goal : (graph2004 ys hy).Valid (Spec).syntaxRules)
    (ok : counter xs ys = true) :
    ∃ v, ∃ i : RDF.Interp, ∃ l : Assignment i, ∃ p e,
      Rdf2004.Satisfies Spec multiple v l p e g ∧ v.Covers (graph2004 ys hy) ∧
      ¬ Spec2004.Satisfies v l (graph2004 ys hy) := by
  simp only [counter,Bool.and_eq_true,List.any_eq_true] at ok
  let chosen := fun _ : WfLiteral => Model.Expanded.nil (M := family o pair)
  obtain ⟨p,sat⟩ := witness pair chosen (multiple := multiple) accept eq valid ok.1.1.1
  refine ⟨_,_,_,p,_,sat,AliasSearch.covered _ _ hy goal,?_⟩
  intro holds
  have sol := ((sat.1.rdf.toRdfs.toRdf.satisfies_project
    (compatible_resource hy _)).mp holds).2
  rw [project_resource] at sol
  obtain ⟨a,truth⟩ := sol
  obtain ⟨t,mem,bad⟩ := ok.2
  exact refutes pair chosen bad a (truth t mem)

local notation "Accepted" x => rdf o AliasJoint.admitted (fun s => AliasProjection.language s = true) x

include pair in
/-- Conformance, OWL 2 RDF-Based Semantics §§4.4–4.5.
Says: success gives a preimage and consistency for all preimages at the stated map.
Does not say: failure decides the OWL consistency question. -/
theorem sound (r : Reading) (multiple : Bool) (ok : check xs = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
      g.Valid (Accepted r).syntaxRules ∧ Rdf2004.Consistent (Accepted r) multiple (· = g) := by
  have safe := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have compatible := (Bool.and_eq_true_iff.mp safe).2
  refine ⟨AliasProjection.exists_compatible compatible,?_⟩
  intro g pg eq
  have valid : g.Valid (Accepted r).syntaxRules := AliasProjection.valid_compatible
    (fun _ h => .inr h) (fun _ h => h) compatible eq
  exact ⟨valid,consistent_valid pair AliasJoint.vocabulary eq valid ok⟩

include pair in
/-- Conformance, OWL 2 RDF-Based Semantics §§4.4–4.5.
Says: the same parameters give consistency and non-entailment without added comprehension.
Does not say: the conclusion also has an independent consistency model. -/
theorem counter_sound (r : Reading) (multiple : Bool)
    (hy : resourceOnly ys = true) (ok : counter xs ys = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
      Rdf2004.Consistent (Accepted r) multiple (· = g) ∧
      ¬ Rdf2004.Entails (Accepted r) multiple (· = g) (· = graph2004 ys hy) := by
  have checked := ok
  simp only [counter,Bool.and_eq_true] at checked
  obtain ⟨preimage,all⟩ := sound pair r multiple checked.1.1.1
  refine ⟨preimage,?_⟩
  intro g pg eq
  obtain ⟨valid,sat⟩ := all g pg eq
  have goal : (graph2004 ys hy).Valid (Accepted r).syntaxRules :=
    AliasInput.valid (σ := (Accepted r).syntaxRules) (fun _ h => .inr h) hy checked.1.2
  obtain ⟨v,i,l,p,e,⟨model,holds⟩,_,no⟩ :=
    countermodel_valid (multiple := multiple) pair AliasJoint.vocabulary eq valid hy goal ok
  exact ⟨sat,fun ent => no (ent v i l p e model (by rintro _ rfl; exact holds) _ rfl)⟩

#print axioms sound
#print axioms counter_sound
#print axioms facts_hold
#print axioms refutes
#print axioms witness
#print axioms consistent_valid
#print axioms countermodel_valid
end L4Factoidal.OWL.RdfBased.QualifiedModelCheck
