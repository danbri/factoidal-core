/-
A consistency witness for mixed-object keys in OWL 2 RDF-Based
Semantics (2012), Definitions 4.4–4.5 and Table 5.14. Its property
list and the singleton class come from the same interpretation.
The entailment proof uses the key condition in every interpretation.
-/
import L4Factoidal.OWL.RdfBased.KeyListCheck
import L4Factoidal.OWL.RdfBased.PropertyListModel
import L4Factoidal.OWL.RdfBased.EnumerationListModel
import L4Factoidal.OWL.RdfBased.SharedValueCheck
import L4Factoidal.OWL.RdfBased.TestInputs

namespace L4Factoidal.OWL.RdfBased.KeyListCheck
open L4Factoidal.RDF Spec2004 RL JointDatatypes Model.Expanded

section
variable {M : Family} (lit : WfLiteral → U M)
local notation "J" => ClassList.interp lit

/-- Model witness.
Says: the class, property list and key links hold simultaneously.
Does not say: all keys have length at most two or singleton classes. -/
theorem facts_hold (a : BnodeAssignment (U M)) : GraphDen.HoldsAll J a (.ofList facts) := by
  intro t hit
  rw [GraphDen.mem_ofList,facts,List.mem_append,List.mem_append] at hit
  rcases hit with (keys | chain) | one
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at keys
    rcases keys with rfl | rfl
    · exact (prop_edge lit 19 (cls 8) (cls 6)).mpr
        ((key_link _ _).mpr (.inl ⟨.inr (.inr rfl),.inr (.inl rfl)⟩))
    · exact (prop_edge lit 19 (cls 8) (cls 7)).mpr
        ((key_link _ _).mpr (.inl ⟨.inr (.inr rfl),.inr (.inr rfl)⟩))
  · exact PropertyListCheck.sound lit a t chain
  · exact EnumerationListCheck.sound lit a t (List.mem_append_left _ one)
end

variable {o : Options} {r : Reading} {multiple : Bool} {xs ys : List Triple}

/-- Consistency under an explicit syntax judgement.
Says: every valid RDF 2004 graph projecting to an accepted graph
has a model at the joint datatype map with the given options.
Does not say: an unsuccessful search proves inconsistency. -/
theorem consistent_valid (pair : XmlPair o) {iri : WfIri → Prop} {tag : String → Prop}
    (accept : IncludesVocabulary iri)
    {g : Graph2004} {pg : g.Projectable} (eq : g.project pg = .ofList xs)
    (valid : g.Valid (rdf o iri tag r).syntaxRules) (ok : check xs = true) :
    Rdf2004.Consistent (rdf o iri tag r) multiple (· = g) := by
  obtain ⟨safe,verified⟩ := Bool.and_eq_true_iff.mp ok
  have read := ProjectedLiterals.readable o iri tag r (Bool.and_eq_true_iff.mp safe).2 eq
  let b := ClassList.basis o pair iri tag r accept (fun _ => Model.Expanded.nil)
    g.vocabulary.plain valid.2.1
  have base := ClassList.interpretation _ b multiple
  obtain ⟨fix,fac⟩ := AliasReduction.protected_names (D := rdf o iri tag r)
    (fun _ _ h => ((entry o iri tag r).mp h).1) (plan xs).change
  have model := Rename.interpretation base fix (BasisAssignment.stable b fac) fac
  let i := ClassList.interp (M := family o pair) (fun _ => Model.Expanded.nil)
  let a := AliasSearch.blanks i (plan xs)
  refine Rdf2004.consistent_singleton.mpr
    ⟨_,_,_,_,_,model,ProjectedLiterals.covers valid read,a,?_⟩
  intro t ht
  have edge := edges base.tables.vocabulary.properties.topObjectProperty.2 (facts_hold _ a)
    verified eq (Model.assignment (i := i) (rdf o iri tag r) (realise o pair)) t ht
  exact ⟨model.rdf.properties _ _ _ edge,edge⟩

/-- Consistency for projected inputs.
Says: at least one RDF 2004 preimage exists, and all preimages
are valid and consistent for these syntax and datatype parameters.
Does not say: the projection has a unique inverse. -/
theorem sound (pair : XmlPair o) (r : Reading) (multiple : Bool)
    (ok : check xs = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
      let D := rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r
      g.Valid D.syntaxRules ∧ Rdf2004.Consistent D multiple (· = g) := by
  have safe := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have compatible := (Bool.and_eq_true_iff.mp safe).2
  refine ⟨AliasProjection.exists_compatible compatible,?_⟩
  intro g pg eq D
  have valid : g.Valid D.syntaxRules := AliasProjection.valid_compatible
    (fun _ h => .inr h) (fun _ h => h) compatible eq
  exact ⟨valid,consistent_valid pair AliasJoint.vocabulary eq valid ok⟩

/-- Non-vacuous consequence.
Says: both graphs have preimages and every pair has a consistent
premise entailing the conclusion under the same interpretation options.
Does not say: a model of the premise by itself proves entailment. -/
theorem paired (pair : XmlPair o) (r : Reading) (multiple : Bool)
    (ok : check xs = true) (ent : SharedValueCheck.consequence xs ys = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
    (∃ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList ys) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
    ∀ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList ys →
      let D := rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r
      Rdf2004.ValidReading D multiple .positive (· = g) (· = h) := by
  obtain ⟨premise,all⟩ := sound pair r multiple ok
  obtain ⟨_,conclusion,follows⟩ := SharedValueCheck.consequence_sound o AliasJoint.admitted
    (fun t => AliasProjection.language t = true) r multiple ent
  exact ⟨premise,conclusion,fun g pg eg h ph eh =>
    Rdf2004.valid_positive_iff.mpr ⟨follows g pg eg h ph eh,(all g pg eg).2⟩⟩

#print axioms facts_hold
#print axioms consistent_valid
#print axioms sound
#print axioms paired
end L4Factoidal.OWL.RdfBased.KeyListCheck
