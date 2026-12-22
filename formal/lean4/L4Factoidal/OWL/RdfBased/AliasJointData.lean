/-
OWL 2 RDF-Based Semantics, Definitions 4.2–4.4.
A verified assignment for a mixed graph gives a model at the joint
datatype map. The proof does not choose between a plain string and
an explicitly typed string with the same RDF 1.1 representation.
-/
import L4Factoidal.OWL.RdfBased.AliasData
import L4Factoidal.OWL.RdfBased.AliasJoint
import L4Factoidal.OWL.RdfBased.ProjectedLiterals

namespace L4Factoidal.OWL.RdfBased.AliasJointData
open L4Factoidal.RDF Spec2004 JointDatatypes RL
open Model.Expanded (XmlPair IncludesVocabulary)

def check (xs : List Triple) : Bool :=
  AliasProjection.compatible xs && ProjectedLiterals.check xs && (AliasData.find xs).isSome

/-- A conclusion can require a restriction resource even when
the semantic tables do not force any owl:onProperty edges. -/
def counter (xs ys : List Triple) : Bool :=
  ys.any (fun t => t.p == owlOnProperty) && AliasProjection.compatible ys && check xs

theorem check_congr {xs ys : List Triple} (same : ∀ t, t ∈ xs ↔ t ∈ ys) :
    check xs = check ys := by
  rw [check,check,AliasProjection.compatible_congr same,ProjectedLiterals.check_congr same,
    AliasData.find_congr same]

theorem counter_congr {xs ys xs' ys' : List Triple} (src : ∀ t, t ∈ xs ↔ t ∈ xs')
    (dst : ∀ t, t ∈ ys ↔ t ∈ ys') : counter xs ys = counter xs' ys' := by
  apply Bool.eq_iff_iff.mpr
  simp only [counter,Bool.and_eq_true,List.any_eq_true,dst,check_congr src,
    AliasProjection.compatible_congr dst]

variable {o : Options} {r : Reading} {multiple : Bool}
    {iri : WfIri → Prop} {tag : String → Prop} {xs : List Triple}

/-- The certificate is independent of the IRI and language standards.
All occurrences of each blank node use the same assignment. -/
theorem of_assignment (pair : XmlPair o) (accept : IncludesVocabulary iri)
    {g : Graph2004} {pg : g.Projectable} (eq : g.project pg = .ofList xs)
    (valid : g.Valid (rdf o iri tag r).syntaxRules)
    (read : Model.Carrier.Readable (rdf o iri tag r) g)
    {plan : AliasSearch.Plan} (verified : AliasData.verify plan xs = true) :
    ∃ v, ∃ i : RDF.Interp, ∃ l : Assignment i, ∃ p embed,
      Rdf2004.Satisfies (rdf o iri tag r) multiple v l p embed g ∧
      ∀ x y, ¬ i.iext (i.iIri owlOnProperty) x y := by
  obtain ⟨p,base⟩ := Model.Expanded.interpretation o pair iri tag r accept
    (fun _ => Model.Expanded.nil) g.vocabulary.plain valid.2.1 multiple
  let f : Rename.Change := ⟨plan.names,true⟩
  obtain ⟨fix,fac⟩ := AliasReduction.protected_names (D := rdf o iri tag r)
    (fun _ _ h => ((entry o iri tag r).mp h).1) f
  have stable : Rename.Stable p f := by intro h; contradiction
  have model := Rename.interpretation base fix stable fac
  have cover := ProjectedLiterals.covers valid read
  let a := AliasSearch.blanks (Model.Expanded.model (Model.Expanded.family o pair)
    (fun _ => Model.Expanded.nil)) plan
  refine ⟨_,_,_,_,_,⟨model,cover,a,?_⟩,Model.Expanded.no_link
    (M := Model.Expanded.family o pair) (fun _ => Model.Expanded.nil)⟩
  intro t ht
  have edge := AliasData.edges (AliasData.choices _) base.tables
    verified eq (Model.assignment (rdf o iri tag r) (Model.Expanded.realise o pair))
    (fun _ mem _ obj => ProjectedLiterals.literal model read cover a mem obj) t ht
  exact ⟨model.rdf.properties _ _ _ edge,edge⟩

/-- Search is one way of supplying a certificate. -/
theorem witness (pair : XmlPair o) (accept : IncludesVocabulary iri)
    {g : Graph2004} {pg : g.Projectable} (eq : g.project pg = .ofList xs)
    (valid : g.Valid (rdf o iri tag r).syntaxRules) (ok : check xs = true) :
    ∃ v, ∃ i : RDF.Interp, ∃ l : Assignment i, ∃ p embed,
      Rdf2004.Satisfies (rdf o iri tag r) multiple v l p embed g ∧
      ∀ x y, ¬ i.iext (i.iIri owlOnProperty) x y := by
  obtain ⟨safe,hit⟩ := Bool.and_eq_true_iff.mp ok
  have read := ProjectedLiterals.readable o iri tag r (Bool.and_eq_true_iff.mp safe).2 eq
  obtain ⟨plan,found⟩ := Option.isSome_iff_exists.mp hit
  exact of_assignment pair accept eq valid read (AliasData.verified found)

theorem consistent_valid (pair : XmlPair o) (accept : IncludesVocabulary iri)
    {g : Graph2004} {pg : g.Projectable} (eq : g.project pg = .ofList xs)
    (valid : g.Valid (rdf o iri tag r).syntaxRules) (ok : check xs = true) :
    Rdf2004.Consistent (rdf o iri tag r) multiple (· = g) := by
  obtain ⟨_,_,_,_,_,sat,_⟩ := witness (multiple := multiple) pair accept eq valid ok
  exact Rdf2004.consistent_singleton.mpr ⟨_,_,_,_,_,sat⟩

/-- The shared projection has at least one preimage. Each preimage
is valid at the given syntax and admits a model. -/
theorem sound (pair : XmlPair o) (r : Reading) (multiple : Bool)
    (ok : check xs = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
      let D := rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r
      g.Valid D.syntaxRules ∧ Rdf2004.Consistent D multiple (· = g) := by
  have safe := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  refine ⟨AliasProjection.exists_compatible safe,?_⟩
  intro g pg eq D
  have valid : g.Valid D.syntaxRules := AliasProjection.valid_compatible
    (fun _ h => .inr h) (fun _ h => h) safe eq
  exact ⟨valid,consistent_valid pair AliasJoint.vocabulary eq valid ok⟩

/-- Every reading of the conclusion requires the predicate edge.
This construction supplies both a premise model and non-entailment
at the very same interpretation parameters. -/
theorem counter_sound (pair : XmlPair o) (r : Reading) (multiple : Bool)
    {ys : List Triple} (ok : counter xs ys = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
    (∃ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList ys) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
    ∀ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList ys →
      let D := rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r
      Rdf2004.Consistent D multiple (· = g) ∧ ¬ Rdf2004.Entails D multiple (· = g) (· = h) := by
  simp only [counter,Bool.and_eq_true,List.any_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨t,mem,pred⟩,compatible⟩,checked⟩ := ok
  obtain ⟨existsG,all⟩ := sound pair r multiple checked
  refine ⟨existsG,AliasProjection.exists_compatible compatible,?_⟩
  intro g pg eq h ph eh D
  obtain ⟨valid,consistent⟩ := all g pg eq
  refine ⟨consistent,?_⟩
  intro ent
  obtain ⟨v,i,l,p,e,⟨model,sat⟩,empty⟩ := witness (multiple := multiple) pair
    AliasJoint.vocabulary eq valid checked
  obtain ⟨_,a,holds⟩ := ent v i l p e model (by rintro _ rfl; exact sat) h rfl
  have hit : t ∈ h.project ph := by rw [eh]; exact mem
  obtain ⟨s,hs,proj⟩ := Graph2004.mem_project_iff.mp hit
  have changePred : s.p = owlOnProperty := (congrArg Triple.p proj).trans pred
  have edge := (holds _ hs).2
  rw [changePred] at edge
  exact empty _ _ edge

#print axioms counter_congr
#print axioms counter_sound
#print axioms of_assignment
#print axioms witness
#print axioms check_congr
#print axioms consistent_valid
#print axioms sound
end L4Factoidal.OWL.RdfBased.AliasJointData
