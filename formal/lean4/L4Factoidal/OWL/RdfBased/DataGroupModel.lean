/-
OWL 2 RDF-Based Semantics (2012), Definitions 4.4–4.5 and Table 5.10.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Three disjoint data properties with different sources can share every
literal value. A model can represent the property list while omitting
every list whose first item is the source of the first property.
-/
import L4Factoidal.OWL.RdfBased.DataGroupModelCheck
import L4Factoidal.OWL.RdfBased.ClassListConsistency

namespace L4Factoidal.OWL.RdfBased.DataGroupModelCheck
open L4Factoidal.RDF Spec2004 RL JointDatatypes Model.Expanded
open SharedRestrictionCheck (resourceOnly compatible_of_resource)

section
variable {M : Family} (lit : WfLiteral → U M)
local notation "J" => ClassList.interp lit

/-- Model construction.
Says: all listed resource facts hold in the same collection interpretation.
Does not say: every OWL interpretation contains this property list. -/
theorem facts_hold (a : BnodeAssignment (U M)) : GraphDen.HoldsAll J a (.ofList facts) := by
  intro t hit
  simp only [GraphDen.mem_ofList,facts,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ClassList.universal lit Model.Expanded.nil
  · exact (classOf lit 6 (prop 34)).mpr
      (by change (Model.ext 6).testBit 64 = true; decide +kernel)
  · exact (classOf lit 6 (prop 35)).mpr
      (by change (Model.ext 6).testBit 65 = true; decide +kernel)
  · exact (classOf lit 6 (prop 17)).mpr
      (by change (Model.ext 6).testBit 17 = true; decide +kernel)
  · exact ClassList.isProperty lit 24
  · exact (ClassList.members lit (prop 24) (.base 58)).mpr (.inl ⟨rfl,by simp⟩)
  · exact (ClassList.first lit (.base 58) (prop 34)).mpr rfl
  · exact (ClassList.rest lit (.base 58) (.base 59)).mpr ⟨(by intro e; cases e),rfl⟩
  · exact (ClassList.first lit (.base 59) (prop 35)).mpr rfl
  · exact (ClassList.rest lit (.base 59) (cls 17)).mpr ⟨(by intro e; cases e),rfl⟩
  · exact ClassList.data_first lit
  · exact ClassList.data_rest lit

/-- Model construction.
Says: each designated property relates its source to every member of LV.
Does not say: every typed literal has a lexical value. -/
theorem data_hold (a : BnodeAssignment (U M)) (s : Subject) (q : WfIri)
    (ok : acceptsData s q = true) (y : U M) (hy : icext J y ((J).iIri RDFS.rdfsLiteral)) :
    (J).iext ((J).iIri q) (denotSubject J a s) y := by
  have value := (classOf lit 2 y).mp hy
  simp only [acceptsData,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  rcases ok with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | ⟨rfl,rfl⟩
  · exact (prop_edge lit 34 (cls 15) y).mpr ((data_left_link _ _).mpr ⟨rfl,value⟩)
  · exact (prop_edge lit 35 (cls 17) y).mpr ((data_right_link _ _).mpr ⟨rfl,value⟩)
  · exact (prop_edge lit 17 Model.Expanded.nil y).mpr ((data_link _ _).mpr ⟨rfl,value⟩)

/-- Model property.
Says: no resource has an rdf:first edge to the first designated source.
Does not say: the omission follows from the input graph alone. -/
theorem no_first (x : U M) :
    ¬ (J).iext ((J).iIri rdfFirst) x ((J).iIri owlTransitiveProperty) := by
  have outside : ∀ i : Model.Point, (ClassList.contents i).head? ≠ some 40 := by decide +kernel
  exact fun h => outside _ ((ClassList.first lit _ _).mp h)
end

variable {o : Options} {r : Reading} {multiple : Bool} {xs ys : List Triple}
    {iri : WfIri → Prop} {tag : String → Prop}
    {g h : Graph2004} {pg : g.Projectable} {ph : h.Projectable}

/-- Joint model witness.
Says: every valid preimage has a model with the stated missing first edge.
Does not say: different RDF 2004 preimages have identical literal assignments. -/
theorem witness (pair : XmlPair o) (accept : IncludesVocabulary iri)
    (eq : g.project pg = .ofList xs) (valid : g.Valid (rdf o iri tag r).syntaxRules)
    (ok : check xs = true) :
    ∃ v, ∃ i : RDF.Interp, ∃ l : Assignment i, ∃ p e,
      Rdf2004.Satisfies (rdf o iri tag r) multiple v l p e g ∧
      ∀ u, Rename.target (plan xs).change u = owlTransitiveProperty →
        ∀ x, ¬ i.iext (i.iIri rdfFirst) x (i.iIri u) := by
  obtain ⟨safe,verified⟩ := Bool.and_eq_true_iff.mp ok
  have read := ProjectedLiterals.readable o iri tag r (Bool.and_eq_true_iff.mp safe).2 eq
  let b := ClassList.basis o pair iri tag r accept (fun _ => Model.Expanded.nil)
    g.vocabulary.plain valid.2.1
  have base := ClassList.interpretation _ b multiple
  obtain ⟨fix,fac⟩ := AliasReduction.protected_names (D := rdf o iri tag r)
    (fun _ _ h => ((JointDatatypes.entry o iri tag r).mp h).1) (plan xs).change
  have model := Rename.interpretation base fix (BasisAssignment.stable b fac) fac
  let i := ClassList.interp (M := family o pair) (fun _ => Model.Expanded.nil)
  let a := AliasSearch.blanks i (plan xs)
  have cover := ProjectedLiterals.covers valid read
  refine ⟨_,_,_,_,_,⟨model,cover,a,?_⟩,?_⟩
  · intro t ht
    have edge := edges (data_hold _ a) (facts_hold _ a)
      verified eq (Model.assignment (i := i) (rdf o iri tag r) (realise o pair))
      (fun _ mem _ obj => ProjectedLiterals.literal model read cover a mem obj) t ht
    exact ⟨model.rdf.properties _ _ _ edge,edge⟩
  · intro u name x
    change ¬ i.iext (i.iIri rdfFirst) x (i.iIri (Rename.target (plan xs).change u))
    rw [name]
    exact no_first (M := family o pair) (fun _ => Model.Expanded.nil) x

/-- Consistency at a supplied syntax.
Says: the entire premise has a model under the joint datatype assumptions.
Does not say: all consistent groups are recognised. -/
theorem consistent_valid (pair : XmlPair o) (accept : IncludesVocabulary iri)
    (eq : g.project pg = .ofList xs) (valid : g.Valid (rdf o iri tag r).syntaxRules)
    (ok : check xs = true) :
    Rdf2004.Consistent (rdf o iri tag r) multiple (· = g) := by
  obtain ⟨_,_,_,_,_,sat,_⟩ := witness (multiple := multiple) pair accept eq valid ok
  exact Rdf2004.consistent_singleton.mpr ⟨_,_,_,_,_,sat⟩

/-- Non-entailment at a supplied syntax.
Says: one premise model defeats every blank-node assignment of the goal.
Does not say: sequence comprehension preserves this countermodel. -/
theorem nonentailment_valid (pair : XmlPair o) (accept : IncludesVocabulary iri)
    (source : g.project pg = .ofList xs) (goal : h.project ph = .ofList ys)
    (valid : g.Valid (rdf o iri tag r).syntaxRules) (ok : counter xs ys = true) :
    ¬ Rdf2004.Entails (rdf o iri tag r) multiple (· = g) (· = h) := by
  simp only [counter,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨good,resources⟩,_⟩,need⟩ := ok
  obtain ⟨v,i,l,p,e,⟨model,sat⟩,miss⟩ :=
    witness (multiple := multiple) pair accept source valid good
  intro ent
  have result := ent v i l p e model (by rintro _ rfl; exact sat) _ rfl
  have sol := ((model.rdf.toRdfs.toRdf.satisfies_project
    (compatible_of_resource resources l goal)).mp result).2
  rw [goal] at sol
  obtain ⟨a,holds⟩ := sol
  obtain ⟨⟨s,q,obj⟩,mem,hit⟩ := List.any_eq_true.mp need
  cases obj with
  | iri u =>
    simp only [missing,Bool.and_eq_true,beq_iff_eq] at hit
    obtain ⟨rfl,name⟩ := hit
    exact miss u name (denotSubject i a s) (holds _ mem)
  | _ => contradiction

/-- Projected consistency.
Says: there is an RDF 2004 reading and every reading has a model.
Does not say: a plain string can always be distinguished from a typed string. -/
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

/-- Projected countermodel.
Says: both readings exist and every pair yields consistency and non-entailment.
Does not say: this is the catalogue's expected answer. -/
theorem refutation (pair : XmlPair o) (r : Reading) (multiple : Bool)
    (ok : counter xs ys = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
    (∃ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList ys) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
    ∀ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList ys →
      let D := rdf o AliasJoint.admitted (fun t => AliasProjection.language t = true) r
      g.Valid D.syntaxRules ∧ h.Valid D.syntaxRules ∧
        Rdf2004.Consistent D multiple (· = g) ∧ ¬ Rdf2004.Entails D multiple (· = g) (· = h) := by
  have checked := ok
  simp only [counter,Bool.and_eq_true] at checked
  obtain ⟨⟨⟨good,_⟩,compatible⟩,_⟩ := checked
  obtain ⟨src,all⟩ := sound pair r multiple good
  refine ⟨src,AliasProjection.exists_compatible compatible,?_⟩
  intro g pg eg h ph eh D
  obtain ⟨valid,sat⟩ := all g pg eg
  have validGoal : h.Valid D.syntaxRules := AliasProjection.valid_compatible
    (fun _ h => .inr h) (fun _ h => h) compatible eh
  exact ⟨valid,validGoal,sat,nonentailment_valid pair AliasJoint.vocabulary eg eh valid ok⟩

#print axioms facts_hold
#print axioms data_hold
#print axioms no_first
#print axioms witness
#print axioms consistent_valid
#print axioms nonentailment_valid
#print axioms sound
#print axioms refutation
end L4Factoidal.OWL.RdfBased.DataGroupModelCheck
