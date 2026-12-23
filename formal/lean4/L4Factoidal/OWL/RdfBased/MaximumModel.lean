/-
OWL 2 RDF-Based Semantics (2012), Definitions 4.4–4.5 and Table 5.6.
The consistency witness for maximum one is useful in addition to
the equality consequence for all models. Check both with a single
choice of datatype parameters, RDF reading and tuple option.
-/
import L4Factoidal.OWL.RdfBased.MaximumModelCheck
import L4Factoidal.OWL.RdfBased.Model.Expanded.MaximumExistence
import L4Factoidal.OWL.RdfBased.MaximumCheck
import L4Factoidal.OWL.RdfBased.AliasJoint
import L4Factoidal.OWL.RdfBased.BasisAssignment
import L4Factoidal.OWL.RdfBased.TestInputs

namespace L4Factoidal.OWL.RdfBased.MaximumModelCheck
open L4Factoidal.RDF Spec2004 RL JointDatatypes Model.Expanded

section
variable {M : Family} (n : MaximumRole.Numbers M) (lit : WfLiteral → U M)
local notation "J" => MaximumRole.interp n lit

/-- The aliases are checked in the actual interpretation. Identifying
the two filler names is legal even when the RDF terms are distinct. -/
theorem facts_hold (identity : n.layout = .maximum) (a : BnodeAssignment (U M)) : GraphDen.HoldsAll J a (.ofList facts) := by
  have hc : member (M := M) 0 (cls 4) := (member_ic _).mpr (.inl ⟨_,rfl⟩)
  have eq := (prop_edge lit 6 (cls 4) (cls 4)).mpr
    ((eqC_edge _ _).mpr ⟨hc,hc,fun _ => Iff.rfl⟩)
  intro t hit
  simp only [GraphDen.mem_ofList,facts,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (classOf lit 4 (cls 4)).mpr (all_members _)
  · exact (classOf lit 0 (cls 4)).mpr hc
  · exact (classOf lit 0 (cls 4)).mpr hc
  · exact (classOf lit 4 (cls 4)).mpr (all_members _)
  · exact (classOf lit 4 (cls 4)).mpr (all_members _)
  · exact (prop_edge lit 11 (cls 4) (cls 4)).mpr ((same _ _).mpr rfl)
  · exact (MaximumRole.link n (cls 4) (prop 11)).mpr ⟨by rw [identity]; rfl,by rw [identity]; rfl⟩
  · change (J).iext (MaximumRole.denote owlOnClass n.layout) (cls 4) (cls 4)
    rw [identity]
    exact eq
  · exact (prop_edge lit 4 (cls 4) (cls 4)).mpr
      ((subC_edge _ _).mpr ⟨hc,hc,fun _ => id⟩)
  · exact eq
  · exact (classOf lit 1 (prop 11)).mpr ((member_ip _).mpr ⟨.inl 11,rfl⟩)
  · exact (classOf lit 9 (prop 11)).mpr (by change (Model.ext 9).testBit 11 = true; decide +kernel)
end

variable {o : Options} {r : Reading} {multiple : Bool} {xs ys : List Triple}

/-- Every projecting graph satisfying the selected syntax rules has
a model. Untyped strings and numbers in unrecognised datatypes cannot
supply cardinality evidence via this checker. -/
theorem consistent_valid (pair : XmlPair o) {iri : WfIri → Prop} {tag : String → Prop}
    (accept : IncludesVocabulary iri)
    {g : Graph2004} {pg : g.Projectable} (eq : g.project pg = .ofList xs)
    (valid : g.Valid (rdf o iri tag r).syntaxRules) (ok : check xs = true) :
    Rdf2004.Consistent (rdf o iri tag r) multiple (· = g) := by
  obtain ⟨safe,verified⟩ := Bool.and_eq_true_iff.mp ok
  have read := ProjectedLiterals.readable o iri tag r (Bool.and_eq_true_iff.mp safe).2 eq
  let lit := fun _ : WfLiteral => Model.Expanded.nil (M := family o pair)
  let b := MaximumRole.basis o pair iri tag r accept lit g.vocabulary.plain valid.2.1
  have base := (b.carrier (MaximumRole.laws o pair iri tag r lit _ b multiple)).complete
  obtain ⟨fix,fac⟩ := AliasReduction.protected_names (D := rdf o iri tag r)
    (fun _ _ h => ((entry o iri tag r).mp h).1) (plan xs).change
  have model := Rename.interpretation base fix (BasisAssignment.stable b fac) fac
  let i := MaximumRole.interp (MaximumRole.numbers o pair) lit
  let a := AliasSearch.blanks i (plan xs)
  have cover := ProjectedLiterals.covers valid read
  refine Rdf2004.consistent_singleton.mpr ⟨_,_,_,_,_,model,cover,a,?_⟩
  intro t ht
  have edge := edges (facts_hold (MaximumRole.numbers o pair) lit rfl a) verified eq
    (Model.assignment (i := i) (rdf o iri tag r) (realise o pair)) ?bound t ht
  · exact ⟨model.rdf.properties _ _ _ edge,edge⟩
  case bound =>
    intro p kind obj po k selected check
    let j := Rename.rename i (plan xs).change
    have value := MaximumRole.assigned_term o iri tag r (i := j) (realise o pair)
      (a := a) (x := obj) (px := po) rfl check
    change i.iext (i.iIri p) (i.iIri owlThing)
      ((Model.assignment (i := j) (rdf o iri tag r) (realise o pair)).object a obj)
    rw [value]
    rcases kind with rfl | rfl <;>
      exact (MaximumRole.maximum_iff o pair iri tag r (cls 4) k).mpr ⟨rfl,selected⟩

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
    (ok : check xs = true) (ent : MaximumCheck.consequence xs ys = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
    (∃ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList ys) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
    ∀ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList ys →
      let D := rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r
      Rdf2004.ValidReading D multiple .positive (· = g) (· = h) := by
  obtain ⟨premise,all⟩ := sound pair r multiple ok
  obtain ⟨_,conclusion,follows⟩ := MaximumCheck.consequence_sound o AliasJoint.admitted
    (fun t => AliasProjection.language t = true) r multiple ent
  exact ⟨premise,conclusion,fun g pg eg h ph eh =>
    Rdf2004.valid_positive_iff.mpr ⟨follows g pg eg h ph eh,(all g pg eg).2⟩⟩

#print axioms facts_hold
#print axioms consistent_valid
#print axioms sound
#print axioms paired
end L4Factoidal.OWL.RdfBased.MaximumModelCheck
