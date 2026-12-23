/-
Countermodels for paired bounds at one and for two subclasses of
a common exact restriction. The resource assignment is global.
The negative entailment test additionally needs its own consistent
non-conclusion, at the same map and with the same tuple support.
-/
import L4Factoidal.OWL.RdfBased.UnitModelCheck
import L4Factoidal.OWL.RdfBased.Model.Expanded.UnitExistence
import L4Factoidal.OWL.RdfBased.AliasJoint
import L4Factoidal.OWL.RdfBased.BasisAssignment
import L4Factoidal.OWL.RdfBased.TestInputs

namespace L4Factoidal.OWL.RdfBased.UnitModelCheck
open L4Factoidal.RDF Spec2004 RL JointDatatypes Model.Expanded
open AliasSearch (Plan)
open SharedRestrictionCheck (resourceOnly graph2004 project_resource)

section
variable {M : Family} (n : MaximumRole.Numbers M) (lit : WfLiteral → U M)
local notation "J" => MinimumRole.interp n lit

theorem facts_hold (mode : n.layout = .unit) (a : BnodeAssignment (U M)) :
    GraphDen.HoldsAll J a (.ofList facts) := by
  have hc : member (M := M) 0 (cls 4) := (member_ic _).mpr (.inl ⟨_,rfl⟩)
  have empty : member (M := M) 0 (cls 5) := (member_ic _).mpr (.inl ⟨_,rfl⟩)
  have head : ClassList.Cell (M := M) (cls 13) := ⟨by change 34 ≤ 38; decide,by change 38 ≤ 39; decide⟩
  have tail : ClassList.Cell (M := M) (cls 14) := ⟨by change 34 ≤ 39; decide,by change 39 ≤ 39; decide⟩
  intro t hit
  simp only [GraphDen.mem_ofList,facts,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (classOf lit 4 (cls 4)).mpr (all_members _)
  · exact (classOf lit 0 (cls 4)).mpr hc
  · exact (classOf lit 0 (cls 4)).mpr hc
  · exact (classOf lit 4 (cls 4)).mpr (all_members _)
  · exact (MaximumRole.link n (cls 4) (prop 11)).mpr ⟨by rw [mode]; rfl,by rw [mode]; rfl⟩
  · exact (prop_edge lit 4 (cls 4) (cls 4)).mpr
      ((subC_edge _ _).mpr ⟨hc,hc,fun _ => id⟩)
  · exact (classOf lit 1 (prop 11)).mpr ((member_ip _).mpr ⟨.inl 11,rfl⟩)
  · exact (ClassList.inter lit (cls 4) (cls 13)).mpr (.inl ⟨rfl,.inr head⟩)
  · exact ClassList.first_of lit (cls 13) (cls 4) (.inl ⟨head,rfl⟩)
  · exact ClassList.rest_of lit (cls 13) (cls 14) (.inl ⟨head.1,by change 38 < 39; decide,rfl⟩)
  · exact ClassList.first_of lit (cls 14) (cls 4) (.inl ⟨tail,rfl⟩)
  · exact ClassList.rest_of lit (cls 14) Model.Expanded.nil (.inr ⟨.inl rfl,rfl⟩)
  · exact (classOf lit 0 (cls 5)).mpr empty
  · exact (prop_edge lit 4 (cls 5) (cls 4)).mpr
      ((subC_edge _ _).mpr ⟨empty,hc,fun x _ => (type_cls 4 x).mpr (all_members x)⟩)

private theorem distinct (f : Rename.Change) (s t : WfIri)
    (sep : (Rename.target f s = owlThing ∧ Rename.target f t = owlNothing) ∨
      (Rename.target f s = owlNothing ∧ Rename.target f t = owlThing)) :
    ¬ (J).iext ((J).iIri (Rename.target f owlEquivalentClass))
      ((J).iIri (Rename.target f s)) ((J).iIri (Rename.target f t)) := by
  rw [Rename.fixed_target _ (by decide +kernel : Rename.protectedName owlEquivalentClass = true)]
  intro edge
  have eq := ((MinimumRole.relations n lit).equivalentClass _ _).mp edge
  have same := eq.2.2 (cls 4)
  have types := (MinimumRole.vocabulary n lit false).classes
  rcases sep with ⟨hs,ht⟩ | ⟨hs,ht⟩ <;> rw [hs,ht] at same
  · exact types.nothing.2 _ (same.mp (types.thing.2 _))
  · exact types.nothing.2 _ (same.mpr (types.thing.2 _))
end

private def Missing (bounds : Bool) (chosen : Plan) (h : Graph2004) : Prop :=
  (bounds = true ∧ ∃ t, h t ∧ t.p = owlCardinality) ∨
  ∃ s t, h ⟨.iri s,owlEquivalentClass,.iri t⟩ ∧
    ((Rename.target chosen.change s = owlThing ∧ Rename.target chosen.change t = owlNothing) ∨
     (Rename.target chosen.change s = owlNothing ∧ Rename.target chosen.change t = owlThing))

variable {o : Options} {r : Reading} {multiple : Bool} {xs ys : List Triple}
    {bounds : Bool} {chosen : Plan}

private theorem consistent_valid (pair : XmlPair o) {iri : WfIri → Prop} {tag : String → Prop}
    (accept : IncludesVocabulary iri)
    {g : Graph2004} {pg : g.Projectable} (eq : g.project pg = .ofList xs)
    (valid : g.Valid (rdf o iri tag r).syntaxRules) (ok : checkAs bounds chosen xs = true) :
    Rdf2004.Consistent (rdf o iri tag r) multiple (· = g) ∧
    ∀ (h : Graph2004), Missing bounds chosen h →
      ¬ Rdf2004.Entails (rdf o iri tag r) multiple (· = g) (· = h) := by
  obtain ⟨safe,verified⟩ := Bool.and_eq_true_iff.mp ok
  have read := ProjectedLiterals.readable o iri tag r (Bool.and_eq_true_iff.mp safe).2 eq
  let lit := fun _ : WfLiteral => Model.Expanded.nil (M := family o pair)
  let b := MinimumRole.basis o pair (MinimumRole.unitNumbers o pair bounds) iri tag r accept lit g.vocabulary.plain valid.2.1
  have base := MinimumRole.unitInterpretation o pair bounds iri tag r lit b multiple
  obtain ⟨fix,fac⟩ := AliasReduction.protected_names (D := rdf o iri tag r)
    (fun _ _ h => ((entry o iri tag r).mp h).1) chosen.change
  have model := Rename.interpretation base fix (BasisAssignment.stable b fac) fac
  let i := MinimumRole.interp (MinimumRole.unitNumbers o pair bounds) lit
  let a := AliasSearch.blanks i chosen
  have cover := ProjectedLiterals.covers valid read
  let l := Rename.assign (Model.assignment (i := i) (rdf o iri tag r) (realise o pair))
    chosen.change
  have holds : ∀ t, g t → Spec2004.Holds l a t := by
    intro t ht
    have edge := CardinalityModelCheck.edges (subject := owlThing) (numeric := numeric bounds)
      (facts_hold (MinimumRole.unitNumbers o pair bounds) lit rfl a) verified eq
      (Model.assignment (i := i) (rdf o iri tag r) (realise o pair)) ?bound t ht
    · exact ⟨model.rdf.properties _ _ _ edge,edge⟩
    case bound =>
      intro p obj po hit
      simp only [numeric,Bool.and_eq_true] at hit
      obtain ⟨which,checked⟩ := hit
      let j := Rename.rename i chosen.change
      have value := MaximumRole.assigned_term o iri tag r (i := j) (realise o pair)
        (a := a) (x := obj) (px := po) rfl checked
      change i.iext (i.iIri p) (i.iIri owlThing)
        ((Model.assignment (i := j) (rdf o iri tag r) (realise o pair)).object a obj)
      rw [value]
      have number := MinimumRole.unitEdge o pair bounds iri tag r
      cases bounds
      · change (p == owlCardinality) = true at which
        obtain rfl := beq_iff_eq.mp which
        exact number
      · change (p == owlMinCardinality || p == owlMaxCardinality) = true at which
        simp only [Bool.or_eq_true,beq_iff_eq] at which
        rcases which with rfl | rfl <;> exact number
  refine ⟨Rdf2004.consistent_singleton.mpr ⟨_,_,_,_,_,model,cover,a,holds⟩,?_⟩
  intro h miss ent
  obtain ⟨_,β,sat⟩ := ent _ _ _ _ _ model (by rintro _ rfl; exact ⟨cover,a,holds⟩) h rfl
  rcases miss with ⟨rfl,t,mem,kind⟩ | ⟨s,t,mem,sep⟩
  · have edge := (sat t mem).2
    have empty (u : WfIri) (hu : u = owlCardinality) (x y : i.idom) :
        ¬ i.iext (i.iIri (Rename.target chosen.change u)) x y := by
      subst u
      rw [Rename.fixed_target _ (by decide +kernel : Rename.protectedName owlCardinality = true)]
      exact no_link lit x y
    exact empty _ kind _ _ edge
  · exact distinct _ lit chosen.change s t sep (sat _ mem).2

private theorem as_sound (pair : XmlPair o) (r : Reading) (multiple : Bool)
    (ok : checkAs bounds chosen xs = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
      let D := rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r
      g.Valid D.syntaxRules ∧ Rdf2004.Consistent D multiple (· = g) ∧
      ∀ h, Missing bounds chosen h → ¬ Rdf2004.Entails D multiple (· = g) (· = h) := by
  have src := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  refine ⟨AliasProjection.exists_compatible src,?_⟩
  intro g pg eg D
  have valid : g.Valid D.syntaxRules := AliasProjection.valid_compatible
    (fun _ h => .inr h) (fun _ h => h) src eg
  exact ⟨valid,consistent_valid pair AliasJoint.vocabulary eg valid ok⟩

theorem sound (pair : XmlPair o) (r : Reading) (multiple : Bool)
    (ok : check xs = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
      let D := rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r
      g.Valid D.syntaxRules ∧ Rdf2004.Consistent D multiple (· = g) := by
  obtain ⟨_,checked⟩ := check_spec ok
  obtain ⟨someG,all⟩ := as_sound pair r multiple checked
  exact ⟨someG,fun g pg eg => ⟨(all g pg eg).1,(all g pg eg).2.1⟩⟩

/-- In the paired interpretation there are no exact-count edges. -/
theorem counter_sound (pair : XmlPair o) (r : Reading) (multiple : Bool)
    (ok : counter xs ys = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
    (∃ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList ys) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
    ∀ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList ys →
      let D := rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r
      g.Valid D.syntaxRules ∧ h.Valid D.syntaxRules ∧
      Rdf2004.Consistent D multiple (· = g) ∧
        ¬ Rdf2004.Entails D multiple (· = g) (· = h) := by
  obtain ⟨src,dst,t,mem,kind⟩ := counter_spec ok
  obtain ⟨someG,all⟩ := as_sound pair r multiple src
  refine ⟨someG,AliasProjection.exists_compatible dst,?_⟩
  intro g pg eg h ph eh D
  obtain ⟨vg,sat,omits⟩ := all g pg eg
  refine ⟨vg,AliasProjection.valid_compatible (fun _ h => .inr h) (fun _ h => h) dst eh,sat,?_⟩
  have hit : t ∈ h.project ph := by rw [eh]; exact mem
  obtain ⟨u,hu,rfl⟩ := Graph2004.mem_project_iff.mp hit
  exact omits h (.inl ⟨rfl,u,hu,kind⟩)

private theorem goal_consistent (pair : XmlPair o) (r : Reading) (multiple : Bool)
    (res : resourceOnly ys = true) (ok : checkGoal ys = true) :
    Rdf2004.Consistent (rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r)
      multiple (· = graph2004 ys res) := by
  simp only [checkGoal,Bool.and_eq_true] at ok
  obtain ⟨⟨supported,absent⟩,accepted⟩ := ok
  let tag := fun t => AliasProjection.language t = true
  have valid := AliasProjection.valid_project
    (σ := (rdf o AliasJoint.admitted tag r).syntaxRules)
    (fun _ h => .inr h) (fun _ h => h) supported (project_resource res)
  obtain ⟨_,base⟩ := Model.Expanded.interpretation o pair AliasJoint.admitted tag r
    AliasJoint.vocabulary (fun _ => Model.Expanded.nil) (fun _ => False) (fun _ h => h.elim) multiple
  have rest := AliasSearch.holdsExtended base.tables (AliasUniversal.resource res) accepted
  exact AliasReduction.of_assignment (plan := plan ys) base
    (fun _ _ h => ((JointDatatypes.entry o AliasJoint.admitted tag r).mp h).1) res valid
    absent (AliasUniversal.restore _ _ _ rest)

#print axioms goal_consistent

/-- Two distinct class extensions can be contained in the class of
subjects with exactly one successor. The second model supplies the
required consistency of the proposed non-conclusion. -/
theorem nonconclusion_sound (pair : XmlPair o) (r : Reading) (multiple : Bool)
    (ok : nonconclusion xs ys = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
    (∃ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList ys) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
    ∀ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList ys →
      let D := rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r
      Rdf2004.ValidReading D multiple .negative (· = g) (· = h) := by
  obtain ⟨resources,model,chosen,s,t,ok,mem,sep⟩ := nonconclusion_spec ok
  obtain ⟨someG,all⟩ := as_sound pair r multiple ok
  refine ⟨someG,⟨_,_,project_resource resources⟩,?_⟩
  intro g pg eg h ph eh D
  have supported := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp model).1).1
  rw [AliasProjection.unique_project supported eh (project_resource resources)]
  refine Rdf2004.valid_negative_iff.mpr ⟨?_,goal_consistent pair r multiple resources model⟩
  exact (all g pg eg).2.2 _ (.inr ⟨s,t,⟨True.intro,mem⟩,sep⟩)

#print axioms facts_hold
#print axioms consistent_valid
#print axioms sound
#print axioms counter_sound
#print axioms nonconclusion_sound
end L4Factoidal.OWL.RdfBased.UnitModelCheck
