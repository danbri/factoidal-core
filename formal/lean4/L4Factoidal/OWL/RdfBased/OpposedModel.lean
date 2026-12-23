/-
OWL 2 RDF-Based Semantics (2012), Definitions 4.3 to 4.5.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The resource assignment is proposed by a separate graph search.
We verify each entry of its resource table and then each numerical
edge under the same assignment. All projected readings are covered.
-/
import L4Factoidal.OWL.RdfBased.OpposedCheck
import L4Factoidal.OWL.RdfBased.OpposedConclusion
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpposedCarrier
import L4Factoidal.OWL.RdfBased.AliasJoint
import L4Factoidal.OWL.RdfBased.BasisAssignment
import L4Factoidal.OWL.RdfBased.TestInputs

namespace L4Factoidal.OWL.RdfBased.OpposedModel
open L4Factoidal.RDF Spec2004 RL JointDatatypes Model.Expanded
open OpposedCheck (check checkGraph facts plan subject)

section
variable {M : Family} (n : Opposed.Numbers M) (lit : WfLiteral → U M)
local notation "I" => Opposed.interp n lit

/-- Verification.
Says: all the proposed ground edges hold under the same interpretation.
Does not say: other interpretations have these aliases. -/
theorem facts_hold (a : BnodeAssignment (U M)) : GraphDen.HoldsAll I a (.ofList facts) := by
  have v := Opposed.vocabulary n lit false
  have r := Opposed.relations n lit
  have top := v.classes.thing.1
  have bot := v.classes.nothing.1
  have head : ClassList.Cell (M := M) (cls 13) :=
    ⟨by change 34 ≤ 38; decide,by change 38 ≤ 39; decide⟩
  have tail : ClassList.Cell (M := M) (cls 14) :=
    ⟨by change 34 ≤ 39; decide,by change 39 ≤ 39; decide⟩
  intro t hit
  simp only [GraphDen.mem_ofList,facts,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact top
  · exact top
  · exact v.classes.thing.2 (cls 4)
  · exact bot
  · exact bot
  · exact v.properties.bottomObjectProperty.1
  · exact (Opposed.link n (cls 5) (prop 24)).mpr ⟨.inr rfl,rfl⟩
  · exact (Opposed.link n (cls 4) (prop 24)).mpr ⟨.inl rfl,rfl⟩
  · exact (r.subClassOf (cls 5) (cls 5)).mpr ⟨bot,bot,fun _ => id⟩
  · exact (r.subClassOf (cls 5) (cls 4)).mpr ⟨bot,top,fun x _ => v.classes.thing.2 x⟩
  · exact (r.equivalentClass (cls 5) (cls 5)).mpr ⟨bot,bot,fun _ => Iff.rfl⟩
  · exact (r.equivalentClass (cls 4) (cls 4)).mpr ⟨top,top,fun _ => Iff.rfl⟩
  · exact (Opposed.someLink n (cls 5) (cls 4)).mpr (.inl ⟨rfl,rfl⟩)
  · exact (Opposed.allLink n (cls 4) (cls 5)).mpr (.inl ⟨rfl,rfl⟩)
  · exact (ClassList.inter lit (cls 4) (cls 13)).mpr (.inl ⟨rfl,.inr head⟩)
  · exact ClassList.first_of lit (cls 13) (cls 4) (.inl ⟨head,rfl⟩)
  · exact ClassList.rest_of lit (cls 13) (cls 14) (.inl ⟨head.1,by change 38 < 39; decide,rfl⟩)
  · exact ClassList.first_of lit (cls 14) (cls 4) (.inl ⟨tail,rfl⟩)
  · exact ClassList.rest_of lit (cls 14) Model.Expanded.nil (.inr ⟨.inl rfl,rfl⟩)
end

variable {o : Options} {r : Reading} {multiple : Bool} {xs : List Triple}

noncomputable abbrev base (pair : XmlPair o) :=
  Opposed.interp (Opposed.numbers o pair) (fun _ => Model.Expanded.nil)

noncomputable abbrev proposed (pair : XmlPair o) (xs : List Triple) :=
  Rename.rename (base pair) (plan xs).change

/-- Witness.
Says: the proposed interpretation extends to an actual model of every
valid preimage. The same interpretation is available for testing a goal.
Does not say: if no proposal works the graph is inconsistent. -/
theorem witness (pair : XmlPair o) {iri : WfIri → Prop} {tag : String → Prop}
    (accept : IncludesVocabulary iri)
    {g : Graph2004} {pg : g.Projectable} (eq : g.project pg = .ofList xs)
    (valid : g.Valid (rdf o iri tag r).syntaxRules) (ok : check xs = true) :
    ∃ v, ∃ l : Assignment (proposed pair xs), ∃ p embed,
      Rdf2004.Satisfies (rdf o iri tag r) multiple v l p embed g := by
  obtain ⟨safe,verified⟩ := Bool.and_eq_true_iff.mp ok
  have read := ProjectedLiterals.readable o iri tag r (Bool.and_eq_true_iff.mp safe).2 eq
  let lit := fun _ : WfLiteral => Model.Expanded.nil (M := family o pair)
  let n := Opposed.numbers o pair
  let i := base pair
  let j := proposed pair xs
  let a := AliasSearch.blanks i (plan xs)
  let b := Opposed.basis o pair n iri tag r accept lit g.vocabulary.plain valid.2.1
  have initial := Opposed.interpretation o pair iri tag r lit b multiple
  obtain ⟨fix,fac⟩ := AliasReduction.protected_names (D := rdf o iri tag r)
    (fun _ _ h => ((entry o iri tag r).mp h).1) (plan xs).change
  have model := Rename.interpretation initial fix (BasisAssignment.stable b fac) fac
  refine ⟨_,_,_,_,model,ProjectedLiterals.covers valid read,a,?_⟩
  intro t ht
  have edge := CardinalityModelCheck.edgesBy (subject := subject)
    (numeric := OpposedCheck.numeric) (facts_hold n lit a) verified eq
    (Model.assignment (i := i) (rdf o iri tag r) (realise o pair)) ?bound t ht
  · exact ⟨model.rdf.properties _ _ _ edge,edge⟩
  case bound =>
    intro p obj po hit
    simp only [OpposedCheck.numeric,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
      decide_eq_true_eq] at hit
    obtain ⟨kind,checked⟩ := hit
    have value := MaximumRole.assigned_term o iri tag r (i := j) (realise o pair)
      (a := a) (x := obj) (px := po) rfl checked
    change i.iext (i.iIri p) (i.iIri (subject p))
      ((Model.assignment (i := j) (rdf o iri tag r) (realise o pair)).object a obj)
    rw [value]
    rcases kind with ⟨rfl,pos⟩ | rfl
    · exact (Opposed.selected o pair iri tag r true (cls 5) _).mpr
        ⟨rfl,fun _ => Nat.ne_of_gt pos⟩
    · exact (Opposed.selected o pair iri tag r false (cls 4) _).mpr
        ⟨rfl,fun e => (Bool.false_ne_true e).elim⟩

/-- Soundness.
Says: every valid preimage of an accepted graph is consistent.
Does not say: the preimage is unique. -/
theorem consistent_valid (pair : XmlPair o) {iri : WfIri → Prop} {tag : String → Prop}
    (accept : IncludesVocabulary iri)
    {g : Graph2004} {pg : g.Projectable} (eq : g.project pg = .ofList xs)
    (valid : g.Valid (rdf o iri tag r).syntaxRules) (ok : check xs = true) :
    Rdf2004.Consistent (rdf o iri tag r) multiple (· = g) := by
  obtain ⟨v,l,p,e,sat⟩ := witness (multiple := multiple) pair accept eq valid ok
  exact Rdf2004.consistent_singleton.mpr ⟨v,_,l,p,e,sat⟩

/-- Soundness.
Says: at least one RDF 2004 preimage exists, and all preimages
are valid and consistent under these syntax and datatype parameters.
Does not say: this search is complete for cardinality constraints. -/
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

/-- Soundness.
Says: the decision on finite sets supplies the same model guarantee
independently of how the graph was enumerated.
Does not say: rejection certifies a contradiction. -/
theorem checkGraph_sound (pair : XmlPair o) (r : Reading) (multiple : Bool)
    {graph : FiniteGraph} (ok : checkGraph graph = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = graph.denote) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = graph.denote →
      let D := rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r
      g.Valid D.syntaxRules ∧ Rdf2004.Consistent D multiple (· = g) := by
  induction graph using FiniteGraph.induction with
  | each xs => exact sound pair r multiple (xs := xs) ok


/-- Joint soundness for OWL 2 Conformance §3.1.2.2.
Says: each positive answer comes with a model of the premise under
the same map and interpretation options.
Does not say: every valid positive test passes these searches. -/
theorem positive (pair : XmlPair o) (r : Reading) (multiple : Bool)
    {src dst : FiniteGraph} (ok : checkGraph src = true)
    (ent : OpposedConclusion.checkGraphs src dst = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = src.denote) ∧
    (∃ (h : Graph2004) (ph : h.Projectable), h.project ph = dst.denote) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = src.denote →
    ∀ (h : Graph2004) (ph : h.Projectable), h.project ph = dst.denote →
      let D := rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r
      Rdf2004.ValidReading D multiple .positive (· = g) (· = h) := by
  obtain ⟨premise,all⟩ := checkGraph_sound pair r multiple ok
  obtain ⟨_,conclusion,follows⟩ := OpposedConclusion.checkGraphs_sound o AliasJoint.admitted
    (fun t => AliasProjection.language t = true) r multiple ent
  exact ⟨premise,conclusion,fun g pg eg h ph eh =>
    Rdf2004.valid_positive_iff.mpr ⟨follows g pg eg h ph eh,(all g pg eg).2⟩⟩

#print axioms facts_hold
#print axioms witness
#print axioms consistent_valid
#print axioms sound
#print axioms checkGraph_sound
#print axioms positive
end L4Factoidal.OWL.RdfBased.OpposedModel
