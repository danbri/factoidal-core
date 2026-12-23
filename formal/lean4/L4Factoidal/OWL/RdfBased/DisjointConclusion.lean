/-
OWL 2 RDF-Based Semantics (Second Edition), Definitions 4.2–4.5
and Table 5.4.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/
RDF 1.1 Semantics §5.2, blank-node assignments.
https://www.w3.org/TR/2014/REC-rdf11-mt-20140225/#blank_nodes

The complete conclusion graph of DisjointClasses-003, parameterised by
the IRIs of Stewie, Girl and Dog. This concerns satisfaction in one
interpretation and requires no unique-name assumption.
-/
import L4Factoidal.OWL.RdfBased.TernaryDisjoint
import L4Factoidal.OWL.RdfBased.GroupGraph

namespace L4Factoidal.OWL.RdfBased.DisjointConclusion
open L4Factoidal.RDF RL TernaryDisjoint

/-- The complete premise with declarations and one named class assertion. -/
def premise (n : GroupGraph.Labels) (x a b c : WfIri) : GraphDen :=
  GroupGraph.graph n owlAllDisjointClasses a b c ∪
    ({⟨.iri a,rdfType,.iri owlClass⟩} ∪ {⟨.iri b,rdfType,.iri owlClass⟩} ∪
     {⟨.iri c,rdfType,.iri owlClass⟩} ∪ {⟨.iri x,rdfType,.iri a⟩})

/-- The ontology and the two anonymous classes use one blank-node scope. -/
def graph (x b c : WfIri) (o l r : BNodeId) : GraphDen :=
  ⟨fun t =>
    t = ⟨.bnode o,rdfType,.iri VocabularyTables.owlOntology⟩ ∨
    t = ⟨.iri b,rdfType,.iri owlClass⟩ ∨
    t = ⟨.iri c,rdfType,.iri owlClass⟩ ∨
    t = ⟨.bnode l,rdfType,.iri owlClass⟩ ∨
    t = ⟨.bnode l,owlComplementOf,.iri b⟩ ∨
    t = ⟨.iri x,rdfType,.bnode l⟩ ∨
    t = ⟨.bnode r,rdfType,.iri owlClass⟩ ∨
    t = ⟨.bnode r,owlComplementOf,.iri c⟩ ∨
    t = ⟨.iri x,rdfType,.bnode r⟩⟩

variable {i : RDF.Interp} {p : Parameters i} {x b c : WfIri} {o l r : BNodeId}

theorem holds_iff (a : BnodeAssignment i.idom) :
    GraphDen.HoldsAll i a (graph x b c o l r) ↔
      icext i (a o) (i.iIri VocabularyTables.owlOntology) ∧
      icext i (i.iIri b) (i.iIri owlClass) ∧ icext i (i.iIri c) (i.iIri owlClass) ∧
      icext i (a l) (i.iIri owlClass) ∧ i.iext (i.iIri owlComplementOf) (a l) (i.iIri b) ∧
      icext i (i.iIri x) (a l) ∧
      icext i (a r) (i.iIri owlClass) ∧ i.iext (i.iIri owlComplementOf) (a r) (i.iIri c) ∧
      icext i (i.iIri x) (a r) := by
  change (∀ t, (graph x b c o l r).holds t → TripleHolds i a t) ↔ _
  simp only [graph, or_imp, forall_and, forall_eq]
  rfl

/-- The assertion-level obligations with independently quantified resources. -/
def Reading (i : RDF.Interp) (x b c : WfIri) : Prop :=
  (∃ u, icext i u (i.iIri VocabularyTables.owlOntology)) ∧
  icext i (i.iIri b) (i.iIri owlClass) ∧ icext i (i.iIri c) (i.iIri owlClass) ∧
  Assertion i (i.iIri x) (i.iIri b) ∧ Assertion i (i.iIri x) (i.iIri c)

theorem reading_of_satisfies (sat : GraphDen.Satisfies i (graph x b c o l r)) :
    Reading i x b c := by
  obtain ⟨a,holds⟩ := sat
  obtain ⟨ont,bc,cc,lc,lb,xl,rc,rc',xr⟩ := (holds_iff a).mp holds
  exact ⟨⟨a o,ont⟩,bc,cc,⟨a l,lc,lb,xl⟩,⟨a r,rc,rc',xr⟩⟩

/-- Distinct labels allow a single assignment of the three witnesses.
Their values may coincide. -/
theorem satisfies_iff (i : RDF.Interp) (x b c : WfIri)
    (ol : o ≠ l) (orr : o ≠ r) (lr : l ≠ r) :
    GraphDen.Satisfies i (graph x b c o l r) ↔ Reading i x b c := by
  refine ⟨reading_of_satisfies,?_⟩
  rintro ⟨⟨u,ont⟩,bc,cc,⟨v,vc,vb,xv⟩,⟨w,wc,wc',xw⟩⟩
  let a : BnodeAssignment i.idom := fun n => if n = o then u else if n = l then v else w
  refine ⟨a,(holds_iff a).mpr ?_⟩
  simp only [a, if_pos rfl, if_neg ol.symm, if_neg orr.symm, if_neg lr.symm]
  exact ⟨ont,bc,cc,vc,vb,xv,wc,wc',xw⟩

/-- Under the premise conditions the only remaining obligations are the
two complement resources. No comprehension condition is assumed. -/
theorem witnesses_iff (h : SemanticTables i p) {u z s a : i.idom}
    (ol : o ≠ l) (orr : o ≠ r) (lr : l ≠ r)
    (ontology : icext i u (i.iIri VocabularyTables.owlOntology))
    (typed : icext i z (i.iIri owlAllDisjointClasses))
    (link : i.iext (i.iIri owlMembers) z s)
    (read : SeqIs i s [a,i.iIri b,i.iIri c]) (mem : icext i (i.iIri x) a) :
    GraphDen.Satisfies i (graph x b c o l r) ↔
      (∃ v, i.iext (i.iIri owlComplementOf) v (i.iIri b)) ∧
      (∃ w, i.iext (i.iIri owlComplementOf) w (i.iIri c)) :=
  (satisfies_iff i x b c ol orr lr).trans
    (TernaryDisjoint.conclusion_iff h ontology typed link read mem)

/-- The criterion for the complete pair of graphs. Only the conclusion
labels must be separate from one another within their own scope. -/
theorem from_premise (h : SemanticTables i p) {n : GroupGraph.Labels} {a : WfIri}
    (ol : o ≠ l) (orr : o ≠ r) (lr : l ≠ r)
    (sat : GraphDen.Satisfies i (premise n x a b c)) :
    GraphDen.Satisfies i (graph x b c o l r) ↔
      (∃ v, i.iext (i.iIri owlComplementOf) v (i.iIri b)) ∧
      (∃ w, i.iext (i.iIri owlComplementOf) w (i.iIri c)) := by
  unfold premise at sat
  obtain ⟨⟨_,header⟩,⟨_,_,typed,link,read⟩,_,rest⟩ :=
    GroupGraph.of_union n owlAllDisjointClasses a b c sat
  exact witnesses_iff h ol orr lr header typed link read (rest _ (.inr rfl))

/-- Reusing a complement label forces the two named classes to have
identical extensions. Table 5.4 makes this extra condition sufficient. -/
theorem shared_label_iff (h : SemanticTables i p) (x b c : WfIri) (ol : o ≠ l) :
    GraphDen.Satisfies i (graph x b c o l l) ↔
      Reading i x b c ∧ ∀ y, icext i y (i.iIri b) ↔ icext i y (i.iIri c) := by
  constructor
  · intro sat
    refine ⟨reading_of_satisfies sat,?_⟩
    obtain ⟨a,holds⟩ := sat
    obtain ⟨_,_,_,_,lb,_,_,lc,_⟩ := (holds_iff a).mp holds
    have left := ((h.boolean.complementOf _ _).mp lb).2.2
    have right := ((h.boolean.complementOf _ _).mp lc).2.2
    intro y
    have same := (left y).symm.trans (right y)
    exact ⟨fun byMem => Classical.byContradiction fun nc => same.mpr nc byMem,
      fun cyMem => Classical.byContradiction fun nb => same.mp nb cyMem⟩
  · rintro ⟨⟨⟨u,ont⟩,bc,cc,⟨v,vc,vb,xv⟩,_⟩,same⟩
    obtain ⟨cls,_,ext⟩ := (h.boolean.complementOf _ _).mp vb
    have second := (h.boolean.complementOf v (i.iIri c)).mpr
      ⟨cls,(h.vocabulary.classes.cls.2 _).mp cc,
        fun y => (ext y).trans (not_congr (same y))⟩
    let a : BnodeAssignment i.idom := fun n => if n = o then u else v
    refine ⟨a,(holds_iff a).mpr ?_⟩
    simp only [a, if_pos rfl, if_neg ol.symm]
    exact ⟨ont,bc,cc,vc,vb,xv,vc,second,xv⟩

#print axioms holds_iff
#print axioms reading_of_satisfies
#print axioms satisfies_iff
#print axioms witnesses_iff
#print axioms from_premise
#print axioms shared_label_iff
end L4Factoidal.OWL.RdfBased.DisjointConclusion
