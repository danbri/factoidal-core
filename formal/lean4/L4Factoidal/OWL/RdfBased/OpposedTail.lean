/-
OWL 2 RDF-Based Semantics (2012), Definitions 4.4 and 4.5.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The premise graph can contain lists. In this particular model, two
consecutive cells cannot both have the empty class as their entry.
The missing pattern alone excludes satisfaction of the whole goal.
-/
import L4Factoidal.OWL.RdfBased.OpposedModel
import L4Factoidal.OWL.RdfBased.OpposedTailCheck
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpposedClassTail

namespace L4Factoidal.OWL.RdfBased.OpposedTailCheck
open L4Factoidal.RDF Spec2004 RL Model.Expanded SharedRestrictionCheck
open OpposedModel (base proposed)
open JointDatatypes (rdf)
open OpposedCheck (plan)

variable {xs ys : List Triple} {o : JointDatatypes.Options} (pair : XmlPair o)
local notation "J" => proposed pair xs

/-- Countermodel.
Says: no assignment of the goal's blank nodes supplies this pair of
neighbouring cells in the interpretation proposed for the premise.
Does not say: the goal is itself inconsistent. -/
theorem omitted (ok : check xs ys = true) : ¬ GraphDen.Satisfies J (.ofList ys) := by
  obtain ⟨t,mem,hit⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp ok).2
  simp only [impossible,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at hit
  obtain ⟨first,v,mem',second,rest⟩ := hit
  rintro ⟨a,holds⟩
  let i := base pair
  have read (u : Triple) (hu : u ∈ ys) (test : entry (plan xs) u = true) :
      i.iext (i.iIri rdfFirst) (denotSubject J a u.s) (cls 5) := by
    obtain ⟨s,p,w⟩ := u
    cases w <;> try contradiction
    rename_i w
    simp only [entry,Bool.and_eq_true,beq_iff_eq] at test
    obtain ⟨rfl,eq⟩ := test
    have edge := holds ⟨s,rdfFirst,.iri w⟩ hu
    change i.iext (i.iIri rdfFirst) (denotSubject J a s)
      (i.iIri (Rename.target (plan xs).change w)) at edge
    rw [eq] at edge
    exact edge
  have link := holds ⟨t.s,rdfRest,v.s.toTerm⟩ rest
  change i.iext (i.iIri rdfRest) (denotSubject J a t.s) (denotTerm J a v.s.toTerm) at link
  rw [show denotTerm J a v.s.toTerm = denotSubject J a v.s by cases v.s <;> rfl] at link
  exact Opposed.noTail (Opposed.numbers o pair) (fun _ => Model.Expanded.nil) _ _
    (read t mem first) link (read v mem' second)

include pair in
/-- Soundness.
Says: both projections have preimages and no pair of preimages gives
an entailment. There is a model of the premise at this very map.
Does not say: the informative sequence comprehension conditions hold. -/
theorem sound (r : Reading) (multiple : Bool) (ok : check xs ys = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
    (∃ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList ys) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
    ∀ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList ys →
      let D := rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r
      Rdf2004.Consistent D multiple (· = g) ∧ ¬ Rdf2004.Entails D multiple (· = g) (· = h) := by
  have acceptedAll := ok
  simp only [check,Bool.and_eq_true] at acceptedAll
  obtain ⟨⟨⟨accepted,resource⟩,goal⟩,_⟩ := acceptedAll
  obtain ⟨src,models⟩ := OpposedModel.sound pair r multiple accepted
  refine ⟨src,AliasProjection.exists_compatible goal,?_⟩
  intro g pg eg h ph eh D
  obtain ⟨valid,consistent⟩ := models g pg eg
  refine ⟨consistent,fun entails => ?_⟩
  obtain ⟨v,l,p,e,model,sat⟩ := OpposedModel.witness (multiple := multiple) pair
    AliasJoint.vocabulary eg valid accepted
  have result := entails v _ l p e model (by rintro _ rfl; exact sat) h rfl
  have sol := ((model.rdf.toRdfs.toRdf.satisfies_project
    (compatible_of_resource resource l eh)).mp result).2
  rw [eh] at sol
  exact omitted pair ok sol

include pair in
/-- Soundness for finite graph sets.
Says: non-entailment and premise consistency hold irrespective of
the order and multiplicities used to present the two graphs.
Does not say: every non-entailment has this kind of witness. -/
theorem checkGraphs_sound (r : Reading) (multiple : Bool)
    {src dst : FiniteGraph} (ok : checkGraphs src dst = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = src.denote) ∧
    (∃ (h : Graph2004) (ph : h.Projectable), h.project ph = dst.denote) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = src.denote →
    ∀ (h : Graph2004) (ph : h.Projectable), h.project ph = dst.denote →
      let D := rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r
      Rdf2004.Consistent D multiple (· = g) ∧ ¬ Rdf2004.Entails D multiple (· = g) (· = h) := by
  induction src using FiniteGraph.induction with
  | each xs =>
    induction dst using FiniteGraph.induction with
    | each ys => exact sound pair r multiple (xs := xs) (ys := ys) ok

#print axioms omitted
#print axioms sound
#print axioms checkGraphs_sound
end L4Factoidal.OWL.RdfBased.OpposedTailCheck
