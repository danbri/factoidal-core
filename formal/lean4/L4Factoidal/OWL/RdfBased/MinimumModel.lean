/-
A model of the proposed non-conclusion is an additional obligation
for negative entailment tests under OWL 2 Conformance §3.1.2.2.
Use the same datatype map and interpretation options as the premise
countermodel. The two interpretations need not coincide.
-/
import L4Factoidal.OWL.RdfBased.MinimumModelCheck
import L4Factoidal.OWL.RdfBased.Model.Expanded.MinimumExistence
import L4Factoidal.OWL.RdfBased.AliasJoint
import L4Factoidal.OWL.RdfBased.BasisAssignment
import L4Factoidal.OWL.RdfBased.TestInputs

namespace L4Factoidal.OWL.RdfBased.MinimumModelCheck
open L4Factoidal.RDF Spec2004 RL JointDatatypes Model.Expanded

section
variable {M : Family} (n : MaximumRole.Numbers M) (lit : WfLiteral → U M)
local notation "J" => MinimumRole.interp n lit

theorem facts_hold (mode : n.layout = .minimum) (a : BnodeAssignment (U M)) :
    GraphDen.HoldsAll J a (.ofList facts) := by
  have hc : member (M := M) 0 (cls 4) := (member_ic _).mpr (.inl ⟨_,rfl⟩)
  have head : ClassList.Cell (M := M) (cls 13) := ⟨by change 34 ≤ 38; decide,by change 38 ≤ 39; decide⟩
  have tail : ClassList.Cell (M := M) (cls 14) := ⟨by change 34 ≤ 39; decide,by change 39 ≤ 39; decide⟩
  intro t hit
  simp only [GraphDen.mem_ofList,facts,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (classOf lit 4 (cls 4)).mpr (all_members _)
  · exact (classOf lit 0 (cls 4)).mpr hc
  · exact (classOf lit 0 (cls 4)).mpr hc
  · exact (classOf lit 4 (cls 4)).mpr (all_members _)
  · exact (MaximumRole.link n (cls 4) (prop 13)).mpr ⟨by rw [mode]; rfl,by rw [mode]; rfl⟩
  · exact (prop_edge lit 4 (cls 4) (cls 4)).mpr
      ((subC_edge _ _).mpr ⟨hc,hc,fun _ => id⟩)
  · exact (classOf lit 1 (prop 13)).mpr ((member_ip _).mpr ⟨.inl 13,rfl⟩)
  · exact (ClassList.inter lit (cls 4) (cls 13)).mpr (.inl ⟨rfl,.inr head⟩)
  · exact ClassList.first_of lit (cls 13) (cls 4) (.inl ⟨head,rfl⟩)
  · exact ClassList.rest_of lit (cls 13) (cls 14) (.inl ⟨head.1,by change 38 < 39; decide,rfl⟩)
  · exact ClassList.first_of lit (cls 14) (cls 4) (.inl ⟨tail,rfl⟩)
  · exact ClassList.rest_of lit (cls 14) Model.Expanded.nil (.inr ⟨.inl rfl,rfl⟩)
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
  let b := MinimumRole.basis o pair (MinimumRole.numbers o pair) iri tag r accept lit g.vocabulary.plain valid.2.1
  have base := MinimumRole.interpretation (MinimumRole.numbers o pair) lit (.inl rfl) b multiple
  obtain ⟨fix,fac⟩ := AliasReduction.protected_names (D := rdf o iri tag r)
    (fun _ _ h => ((entry o iri tag r).mp h).1) (plan xs).change
  have model := Rename.interpretation base fix (BasisAssignment.stable b fac) fac
  let i := MinimumRole.interp (MinimumRole.numbers o pair) lit
  let a := AliasSearch.blanks i (plan xs)
  have cover := ProjectedLiterals.covers valid read
  refine Rdf2004.consistent_singleton.mpr ⟨_,_,_,_,_,model,cover,a,?_⟩
  intro t ht
  have edge := CardinalityModelCheck.edges (numeric := numeric) (facts_hold (MinimumRole.numbers o pair) lit rfl a) verified eq
    (Model.assignment (i := i) (rdf o iri tag r) (realise o pair)) ?bound t ht
  · exact ⟨model.rdf.properties _ _ _ edge,edge⟩
  case bound =>
    intro p obj po hit
    simp only [numeric,Bool.and_eq_true,beq_iff_eq] at hit
    obtain ⟨rfl,checked⟩ := hit
    let j := Rename.rename i (plan xs).change
    have value := MaximumRole.assigned_term o iri tag r (i := j) (realise o pair)
      (a := a) (x := obj) (px := po) rfl checked
    change i.iext (i.iIri owlMinCardinality) (i.iIri owlThing)
      ((Model.assignment (i := j) (rdf o iri tag r) (realise o pair)).object a obj)
    rw [value]
    exact MinimumRole.minimum o pair iri tag r _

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

/-- The premise model omits a required edge for every assignment.
A separate model witnesses consistency of the proposed non-conclusion.
This says nothing about inputs for which either search fails. -/
theorem paired_of_consistent (pair : XmlPair o) (r : Reading) (multiple : Bool)
    (hx : SharedRestrictionCheck.resourceOnly xs = true)
    (src : AliasProjection.supported xs = true)
    (sat : Rdf2004.Consistent
      (rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r) multiple
      (· = SharedRestrictionCheck.graph2004 xs hx))
    (omits : FirstOmission.check xs ys = true) (ok : check ys = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
    (∃ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList ys) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
    ∀ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList ys →
      let D := rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r
      Rdf2004.ValidReading D multiple .negative (· = g) (· = h) := by
  obtain ⟨target,all⟩ := sound pair r multiple ok
  refine ⟨AliasProjection.exists_project src,target,?_⟩
  intro g pg eg h ph eh D
  rw [AliasProjection.unique_project src eg (SharedRestrictionCheck.project_resource hx)]
  refine Rdf2004.valid_negative_iff.mpr ⟨?_,(all h ph eh).2⟩
  intro ent
  exact FirstOmission.conflict_project hx eh omits (FirstOmission.standard
    (D := D) (fun _ _ h => ((JointDatatypes.entry o _ _ r).mp h).1)) multiple ⟨sat,ent⟩

/-- Use the executable search only to supply the premise model. -/
theorem paired (pair : XmlPair o) (r : Reading) (multiple : Bool)
    (hx : SharedRestrictionCheck.resourceOnly xs = true)
    (src : AliasProjection.supported xs = true)
    (counter : AliasJoint.projectedCounter xs ys = true) (ok : check ys = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
    (∃ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList ys) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
    ∀ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList ys →
      let D := rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r
      Rdf2004.ValidReading D multiple .negative (· = g) (· = h) := by
  obtain ⟨checked,omits⟩ := Bool.and_eq_true_iff.mp counter
  exact paired_of_consistent pair r multiple hx src
    (AliasJoint.consistent pair _ r multiple hx (Bool.and_eq_true_iff.mp checked).1) omits ok

#print axioms paired_of_consistent
#print axioms facts_hold
#print axioms consistent_valid
#print axioms sound
#print axioms paired
end L4Factoidal.OWL.RdfBased.MinimumModelCheck
