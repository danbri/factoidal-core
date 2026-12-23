/-
Soundness of an OWL 2 RDF-Based consistency checker for graphs
containing owl:oneOf and a lower bound.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The open collection is a feature of the proposed interpretation. The
proof uses its actual property extensions and one global assignment.
It never infers a closed sequence from the triples in a document.
-/
import L4Factoidal.OWL.RdfBased.OpenEnumerationCheck
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpenPairBasis
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpenPairCarrier
import L4Factoidal.OWL.RdfBased.Model.Expanded.MinimumNumbers
import L4Factoidal.OWL.RdfBased.AliasJoint
import L4Factoidal.OWL.RdfBased.BasisAssignment

namespace L4Factoidal.OWL.RdfBased.OpenEnumeration
open L4Factoidal.RDF Spec2004 RL JointDatatypes Model.Expanded

/-- Verification.
Says: the facts used by the checker hold under the minimum layout.
Does not say: those facts hold under every OWL interpretation. -/
private theorem facts_hold {M : Family} (n : MaximumRole.Numbers M) (lit : WfLiteral → U M)
    (mode : n.layout = .minimum) (a : BnodeAssignment (U M)) :
    GraphDen.HoldsAll (OpenPair.interp n lit) a (.ofList facts) := by
  have cls4 := ClassList.isClass lit 4
  have head : ClassList.Cell (M := M) (cls 14) :=
    ⟨by change 34 ≤ 39; decide, by change 39 ≤ 39; decide⟩
  intro t hit
  simp only [GraphDen.mem_ofList,facts,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ClassList.universal lit (cls 4)
  · exact cls4
  · exact cls4
  · exact ClassList.universal lit (cls 4)
  · exact cls4
  · exact (MaximumRole.link n (cls 4) (prop 13)).mpr ⟨by rw [mode]; rfl,by rw [mode]; rfl⟩
  · exact ClassList.isProperty lit 13
  · exact ClassList.isProperty lit 13
  · exact ((MinimumRole.relations n lit).equivalentClass (cls 4) (cls 4)).mpr
      ⟨cls4,cls4,fun _ => Iff.rfl⟩
  · exact (ClassList.union lit (cls 4) (cls 14)).mpr (.inr (.inl ⟨rfl,.inl head⟩))
  · exact ClassList.universal lit (cls 14)
  · exact ClassList.universal lit (cls 14)
  · exact ClassList.universal lit (cls 4)
  · exact ClassList.universal lit (cls 4)

variable {xs : List Triple}

/-- Commutation.
Says: removing rdf:first statements commutes with projection.
Does not say: removing them preserves satisfiability in general. -/
private theorem remaining_project {g : Graph2004} {pg : g.Projectable}
    (eq : g.project pg = .ofList xs) :
    ∃ (h : Graph2004) (ph : h.Projectable), h.project ph = .ofList (remaining xs) ∧
      ∀ t, g t → t.p ≠ rdfFirst → h t := by
  let h : Graph2004 := fun t => g t ∧ t.p ≠ rdfFirst
  refine ⟨h,fun t ht => pg t ht.1,?_,fun _ ht ne => ⟨ht,ne⟩⟩
  apply GraphDen.ext
  intro t
  rw [GraphDen.mem_ofList,remaining,List.mem_filter,bne_iff_ne,
    ← GraphDen.mem_ofList,← eq]
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨⟨u,hu.1,rfl⟩,hu.2⟩
  · rintro ⟨⟨u,hu,rfl⟩,ne⟩
    exact ⟨u,⟨hu,ne⟩,rfl⟩

variable {o : Options} {r : Reading} {multiple : Bool}

/-- Soundness.
Says: every valid preimage of an accepted graph admits a model
with the supplied datatype semantics and tuple option.
Does not say: the projected literals have unique preimages. -/
theorem consistent_valid (pair : XmlPair o) {iri : WfIri → Prop} {tag : String → Prop}
    (accept : IncludesVocabulary iri)
    {g : Graph2004} {pg : g.Projectable} (eq : g.project pg = .ofList xs)
    (valid : g.Valid (rdf o iri tag r).syntaxRules) (ok : check xs = true) :
    Rdf2004.Consistent (rdf o iri tag r) multiple (· = g) := by
  obtain ⟨safe,verified⟩ := Bool.and_eq_true_iff.mp ok
  have read := ProjectedLiterals.readable o iri tag r (Bool.and_eq_true_iff.mp safe).2 eq
  let lit := fun _ : WfLiteral => Model.Expanded.nil (M := family o pair)
  let n := MinimumRole.numbers o pair
  let i := OpenPair.interp n lit
  let a := AliasSearch.blanks i (plan xs)
  let j := Rename.rename i (plan xs).change
  let b := OpenPair.basis o pair n iri tag r accept lit g.vocabulary.plain valid.2.1
  have base := OpenPair.interpretation n lit rfl b multiple
  obtain ⟨fix,fac⟩ := AliasReduction.protected_names (D := rdf o iri tag r)
    (fun _ _ h => ((entry o iri tag r).mp h).1) (plan xs).change
  have model := Rename.interpretation base fix (BasisAssignment.stable b fac) fac
  have cover := ProjectedLiterals.covers valid read
  obtain ⟨h,ph,projection,mem⟩ := remaining_project eq
  have edges := CardinalityModelCheck.edges (numeric := MinimumModelCheck.numeric)
    (facts_hold n lit rfl a) verified projection
    (Model.assignment (i := i) (rdf o iri tag r) (realise o pair)) ?bound
  case bound =>
    intro p obj po hit
    simp only [MinimumModelCheck.numeric,Bool.and_eq_true,beq_iff_eq] at hit
    obtain ⟨rfl,checked⟩ := hit
    have value := MaximumRole.assigned_term o iri tag r (i := j) (realise o pair)
      (a := a) (x := obj) (px := po) rfl checked
    change i.iext (i.iIri owlMinCardinality) (i.iIri owlThing)
      ((Model.assignment (i := j) (rdf o iri tag r) (realise o pair)).object a obj)
    rw [value]
    exact MinimumRole.minimum o pair iri tag r _
  refine Rdf2004.consistent_singleton.mpr ⟨_,_,_,_,_,model,cover,a,?_⟩
  intro t ht
  have edge : j.iext (j.iIri t.p) (denotSubject j a t.s)
      ((Model.assignment (i := j) (rdf o iri tag r) (realise o pair)).object a t.o) := by
    by_cases first : t.p = rdfFirst
    · rw [first]
      exact (MinimumRole.vocabulary n lit false).properties.topObjectProperty.2 _ _
    · exact edges t (mem t ht first)
  exact ⟨model.rdf.properties _ _ _ edge,edge⟩

/-- Soundness.
Says: at least one RDF 2004 preimage exists, and all preimages
are valid and consistent under these syntax and datatype parameters.
Does not say: this search is complete for open collections. -/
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

#print axioms checkGraph_sound
#print axioms facts_hold
#print axioms remaining_project
#print axioms consistent_valid
#print axioms sound
end L4Factoidal.OWL.RdfBased.OpenEnumeration
