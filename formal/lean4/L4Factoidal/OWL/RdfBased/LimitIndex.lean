/-
Extract sufficient conditions for a local upper bound of one from
RDF 2004 statements at the joint datatype map. The index preserves
the sign of the membership test and the property it concerns.
-/
import L4Factoidal.OWL.RdfBased.CardinalityInput

namespace L4Factoidal.OWL.RdfBased.LimitIndex
open L4Factoidal.RDF Spec2004 RL RestrictionTables CardinalityInput

structure Limit where
  node : Term
  role : Term
  positive : Bool

/-- Membership in a maximum or exact restriction of one suffices.
Failure of a minimum restriction of two has the same consequence. -/
private def matchesLimit (l : Limit) (e : Entry) : Bool :=
  l.node == e.node.toTerm && l.role == e.property.toTerm &&
  match e.kind with
  | .maximum | .exactly => l.positive && e.n == 1
  | .minimum => !l.positive && e.n == 2

/-- Enumerate candidates on the canonical resource graph. Query the
original graph only for membership, never for a preferred occurrence. -/
def limits (xs graph : List Triple) : List Limit :=
  let es := entries xs
  (graph.filter fun t => t.p == owlOnProperty).flatMap fun t =>
    [⟨t.s.toTerm,t.o,true⟩,⟨t.s.toTerm,t.o,false⟩].filter fun l => es.any (matchesLimit l)

variable {xs ys graph : List Triple}

theorem limits_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) :
    limits xs graph = limits ys graph := by
  have eq (l : Limit) : (entries xs).any (matchesLimit l) =
      (entries ys).any (matchesLimit l) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,entries_congr same]
  simp only [limits,eq]

def Sound (i : RDF.Interp) (a : BnodeAssignment i.idom) (k : Limit) : Prop :=
  ∀ x, (icext i x (denotTerm i a k.node) ↔ k.positive = true) →
    ¬ Direct.AtLeast 2 (i.iext (denotTerm i a k.role) x)

variable {o : JointDatatypes.Options} {iri : WfIri → Prop} {tag : String → Prop}
    {i : RDF.Interp} {r : Reading} {multiple : Bool} {p : Parameters i}
    {embed : JointDatatypes.Domain o → i.idom} {g : Graph2004} {pg : g.Projectable}
    {l : Assignment i} {a : BnodeAssignment i.idom} {v : Vocabulary}

theorem sound (sem : Rdf2004.Interpretation (JointDatatypes.rdf o iri tag r) multiple v l p embed)
    (proj : g.project pg = .ofList xs) (cover : v.Covers g) (sat : ∀ t, g t → Holds l a t)
    (k : Limit) (hit : k ∈ limits xs graph) : Sound i a k := by
  obtain ⟨_,_,part⟩ := List.mem_flatMap.mp hit
  obtain ⟨⟨z,q,b,n⟩,mem,matchK⟩ := List.any_eq_true.mp (List.mem_filter.mp part).2
  obtain ⟨onP,count⟩ := CardinalityInput.read proj sat sem cover mem
  obtain ⟨u,f,sign⟩ := k
  simp only [matchesLimit,Bool.and_eq_true,beq_iff_eq] at matchK
  obtain ⟨⟨rfl,rfl⟩,ok⟩ := matchK
  intro x active
  have den (y : Subject) : denotTerm i a y.toTerm = denotSubject i a y := by cases y <;> rfl
  rw [den] at active ⊢
  rw [sem.tables.restrictions.cardinality b _ n _ count onP x] at active
  cases b <;> simp only [Bool.and_eq_true,beq_iff_eq] at ok
  · obtain ⟨neg,rfl⟩ := ok
    intro many
    have yes : sign = true := active.mp many
    rw [yes] at neg
    contradiction
  · obtain ⟨rfl,rfl⟩ := ok
    exact active.mpr rfl
  · obtain ⟨rfl,rfl⟩ := ok
    exact (active.mpr rfl).2

#print axioms limits_congr
#print axioms sound
end L4Factoidal.OWL.RdfBased.LimitIndex
