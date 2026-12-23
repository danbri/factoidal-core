/-
OWL 2 RDF-Based Semantics, Tables 5.3 and 5.6, with the optional
comprehension assumptions left out. The universal property has
arbitrarily many distinct values at every point. Every finite
exact restriction on it can denote the same empty class. Neither
a minimum nor a maximum restriction edge is thereby required.
-/
import L4Factoidal.OWL.RdfBased.ExactModelCheck
import L4Factoidal.OWL.RdfBased.Model.Expanded.MinimumExistence
import L4Factoidal.OWL.RdfBased.AliasJoint
import L4Factoidal.OWL.RdfBased.BasisAssignment
import L4Factoidal.OWL.RdfBased.TestInputs

namespace L4Factoidal.OWL.RdfBased.ExactModelCheck
open L4Factoidal.RDF Spec2004 RL JointDatatypes Model.Expanded

section
variable {M : Family} (n : MaximumRole.Numbers M) (lit : WfLiteral → U M)
local notation "J" => MinimumRole.interp n lit

theorem facts_hold (mode : n.layout = .exactCount) (a : BnodeAssignment (U M)) :
    GraphDen.HoldsAll J a (.ofList facts) := by
  have hc : member (M := M) 0 (cls 5) := (member_ic _).mpr (.inl ⟨_,rfl⟩)
  intro t hit
  simp only [GraphDen.mem_ofList,facts,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (classOf lit 4 (cls 5)).mpr (all_members _)
  · exact (classOf lit 0 (cls 5)).mpr hc
  · exact (classOf lit 0 (cls 5)).mpr hc
  · exact (classOf lit 4 (cls 5)).mpr (all_members _)
  · exact (MaximumRole.link n (cls 5) (prop 13)).mpr ⟨by rw [mode]; rfl,by rw [mode]; rfl⟩
  · exact (prop_edge lit 4 (cls 5) (cls 5)).mpr
      ((subC_edge _ _).mpr ⟨hc,hc,fun _ => id⟩)
  · exact (classOf lit 1 (prop 13)).mpr ((member_ip _).mpr ⟨.inl 13,rfl⟩)

end

variable {o : Options} {r : Reading} {multiple : Bool} {xs ys : List Triple}

/-- Every projecting graph satisfying the selected syntax rules has
a model. Untyped strings and numbers in unrecognised datatypes cannot
supply cardinality evidence via this checker. -/
theorem consistent_valid (pair : XmlPair o) {iri : WfIri → Prop} {tag : String → Prop}
    (accept : IncludesVocabulary iri)
    {g : Graph2004} {pg : g.Projectable} (eq : g.project pg = .ofList xs)
    (valid : g.Valid (rdf o iri tag r).syntaxRules) (ok : check xs = true) :
    Rdf2004.Consistent (rdf o iri tag r) multiple (· = g) ∧
    ∀ (h : Graph2004) (t : Statement), h t →
      (t.p = owlMinCardinality ∨ t.p = owlMaxCardinality) →
      ¬ Rdf2004.Entails (rdf o iri tag r) multiple (· = g) (· = h) := by
  obtain ⟨safe,verified⟩ := Bool.and_eq_true_iff.mp ok
  have read := ProjectedLiterals.readable o iri tag r (Bool.and_eq_true_iff.mp safe).2 eq
  let lit := fun _ : WfLiteral => Model.Expanded.nil (M := family o pair)
  let b := MinimumRole.basis o pair (MinimumRole.exactNumbers o pair) iri tag r accept lit g.vocabulary.plain valid.2.1
  have base := MinimumRole.interpretation (MinimumRole.exactNumbers o pair) lit (.inr rfl) b multiple
  obtain ⟨fix,fac⟩ := AliasReduction.protected_names (D := rdf o iri tag r)
    (fun _ _ h => ((entry o iri tag r).mp h).1) (plan xs).change
  have model := Rename.interpretation base fix (BasisAssignment.stable b fac) fac
  let i := MinimumRole.interp (MinimumRole.exactNumbers o pair) lit
  let a := AliasSearch.blanks i (plan xs)
  have cover := ProjectedLiterals.covers valid read
  let l := Rename.assign (Model.assignment (i := i) (rdf o iri tag r) (realise o pair))
    (plan xs).change
  have holds : ∀ t, g t → Spec2004.Holds l a t := by
    intro t ht
    have edge := CardinalityModelCheck.edges (subject := owlNothing) (numeric := numeric)
      (facts_hold (MinimumRole.exactNumbers o pair) lit rfl a) verified eq
      (Model.assignment (i := i) (rdf o iri tag r) (realise o pair)) ?bound t ht
    · exact ⟨model.rdf.properties _ _ _ edge,edge⟩
    case bound =>
      intro p obj po hit
      simp only [numeric,Bool.and_eq_true,beq_iff_eq] at hit
      obtain ⟨rfl,checked⟩ := hit
      let j := Rename.rename i (plan xs).change
      have value := MaximumRole.assigned_term o iri tag r (i := j) (realise o pair)
        (a := a) (x := obj) (px := po) rfl checked
      change i.iext (i.iIri owlCardinality) (i.iIri owlNothing)
        ((Model.assignment (i := j) (rdf o iri tag r) (realise o pair)).object a obj)
      rw [value]
      exact MinimumRole.exactEdge o pair iri tag r _
  refine ⟨Rdf2004.consistent_singleton.mpr ⟨_,_,_,_,_,model,cover,a,holds⟩,?_⟩
  intro h t mem kind ent
  obtain ⟨_,β,sat⟩ := ent _ _ _ _ _ model (by rintro _ rfl; exact ⟨cover,a,holds⟩) h rfl
  have edge := (sat t mem).2
  have empty (u : WfIri) (hu : u = owlMinCardinality ∨ u = owlMaxCardinality)
      (x y : i.idom) : ¬ i.iext (i.iIri (Rename.target (plan xs).change u)) x y := by
    have protectedU : Rename.protectedName u = true := by
      rcases hu with rfl | rfl <;> decide +kernel
    rw [Rename.fixed_target _ protectedU]
    rcases hu with rfl | rfl <;> exact no_link lit x y
  exact empty _ kind _ _ edge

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
  exact ⟨valid,(consistent_valid pair AliasJoint.vocabulary eq valid ok).1⟩

/-- Each proposed conclusion needs an edge of a property which is empty
in the premise model. This refutes positive entailment for every pair
of valid preimages. It does not assume the conclusion is consistent. -/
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
  simp only [counter,Bool.and_eq_true,List.any_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨src,dst⟩,t,mem,kind⟩ := ok
  obtain ⟨someG,allG⟩ := sound pair r multiple src
  refine ⟨someG,AliasProjection.exists_compatible dst,?_⟩
  intro g pg eg h ph eh D
  obtain ⟨vg,sat⟩ := allG g pg eg
  refine ⟨vg,AliasProjection.valid_compatible (fun _ h => .inr h) (fun _ h => h) dst eh,sat,?_⟩
  have inGraph : t ∈ h.project ph := by rw [eh]; exact mem
  obtain ⟨u,hu,rfl⟩ := Graph2004.mem_project_iff.mp inGraph
  exact (consistent_valid pair AliasJoint.vocabulary eg vg src).2 h u hu kind

#print axioms facts_hold
#print axioms consistent_valid
#print axioms sound
#print axioms counter_sound
end L4Factoidal.OWL.RdfBased.ExactModelCheck
