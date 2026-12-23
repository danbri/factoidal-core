/-
An inconsistency client for OWL 2 RDF-Based Semantics, Table 5.6.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

An asserted edge witnesses a minimum of one. A loop also witnesses
a self restriction. Only the resulting class memberships and the
resource assertions enter the point checker. Both use the same
assignment to blank nodes, including anonymous restrictions.
-/
import L4Factoidal.OWL.RdfBased.CardinalityInput
import L4Factoidal.OWL.RdfBased.PointCheck

namespace L4Factoidal.OWL.RdfBased.AssertedMembershipCheck
open L4Factoidal.RDF Spec2004 RL RestrictionTables CardinalityInput

/-- In Table 5.6 any object of owl:hasSelf activates its condition.
For a minimum of one the edge may have a literal object. -/
def links (xs : List Triple) : List Triple :=
  (xs.filter fun t => t.p == owlHasSelf ||
    t.p == owlMinCardinality && MaximumNumerals.checkTerm t.o 1).eraseDups.flatMap fun t =>
      (xs.filter fun e => (t.p != owlHasSelf || e.o == e.s.toTerm) &&
        decide ((⟨t.s,owlOnProperty,.iri e.p⟩ : Triple) ∈ xs)).eraseDups.map fun e =>
          ⟨e.s,rdfType,t.s.toTerm⟩

def clash (xs : List Triple) : Bool :=
  let inferred := links xs
  !inferred.isEmpty && AliasProjection.compatible xs &&
    PointCheck.check (resources xs ++ inferred)

variable {xs ys : List Triple}

theorem links_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) (u : Triple) :
    u ∈ links xs ↔ u ∈ links ys := by
  simp only [links,List.mem_flatMap,List.mem_map,List.mem_eraseDups,List.mem_filter,
    Bool.and_eq_true,decide_eq_true_eq,same]

theorem clash_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) : clash xs = clash ys := by
  have empty : (links xs).isEmpty = (links ys).isEmpty := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.isEmpty_iff,List.eq_nil_iff_forall_not_mem,links_congr same]
  have both : ∀ t, t ∈ resources xs ++ links xs ↔ t ∈ resources ys ++ links ys := by
    intro t
    simp only [List.mem_append,resources_congr same,links_congr same]
  unfold clash
  dsimp only
  rw [empty,AliasProjection.compatible_congr same,PointCheck.check_congr both]

variable {o : JointDatatypes.Options} {iri : WfIri → Prop} {tag : String → Prop}
    {i : RDF.Interp} {r : Reading} {multiple : Bool} {p : Parameters i}
    {embed : JointDatatypes.Domain o → i.idom} {g : Graph2004} {pg : g.Projectable}
    {l : Assignment i} {a : BnodeAssignment i.idom} {v : Vocabulary}

theorem sound
    (sem : Rdf2004.Interpretation (JointDatatypes.rdf o iri tag r) multiple v l p embed)
    (proj : g.project pg = .ofList xs) (cover : v.Covers g) (sat : ∀ t, g t → Holds l a t) :
    GraphDen.HoldsAll i a (.ofList (resources xs ++ links xs)) := by
  intro t ht
  rw [GraphDen.mem_ofList,List.mem_append] at ht
  rcases ht with mem | extra
  · exact resources_hold proj sat _ mem
  simp only [links,List.mem_flatMap,List.mem_map,List.mem_eraseDups,List.mem_filter,
    Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at extra
  obtain ⟨⟨z,k,u⟩,⟨trigger,kind⟩,⟨x,q,w⟩,⟨edge,loop,onP⟩,rfl⟩ := extra
  have cast : denotTerm i a z.toTerm = denotSubject i a z := by cases z <;> rfl
  simp only [TripleHolds,cast]
  have prop := link proj sat (y := .iri q) onP
  rcases kind with rfl | ⟨rfl,ok⟩
  · obtain rfl : w = x.toTerm := loop.resolve_left (fun ne => ne rfl)
    rw [← GraphDen.mem_ofList,← proj] at trigger
    obtain ⟨_,_,_,self⟩ := ProjectedSequence.edge sat trigger
    exact (sem.tables.restrictions.hasSelf _ _ _ self prop _).mpr (link proj sat edge)
  · have bound := numeral proj sat sem cover trigger ok
    rw [← GraphDen.mem_ofList,← proj] at edge
    obtain ⟨_,_,_,witness⟩ := ProjectedSequence.edge sat edge
    exact (sem.tables.restrictions.cardinality .minimum _ 1 _ bound prop _).mpr
      ((minimum_one _).mpr ⟨_,witness⟩)

theorem clash_sound (o : JointDatatypes.Options) (iri : WfIri → Prop) (tag : String → Prop)
    (r : Reading) (multiple : Bool) (ok : clash xs = true) :
    (∃ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs) ∧
    ∀ (g : Graph2004) (pg : g.Projectable), g.project pg = .ofList xs →
      ¬ Rdf2004.Consistent (JointDatatypes.rdf o iri tag r) multiple (· = g) := by
  simp only [clash,Bool.and_eq_true] at ok
  refine ⟨AliasProjection.exists_compatible ok.1.2,?_⟩
  intro g pg proj consistent
  obtain ⟨v,i,l,p,embed,sem,cover,a,sat⟩ := Rdf2004.consistent_singleton.mp consistent
  exact PointCheck.sound sem.tables ok.2 ⟨a,sound sem proj cover sat⟩

#print axioms links_congr
#print axioms clash_congr
#print axioms sound
#print axioms clash_sound
end L4Factoidal.OWL.RdfBased.AssertedMembershipCheck
