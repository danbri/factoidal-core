/-
From the finite representations used in the engine to RDF graphs.
RDF 1.1 Concepts §§3–4 and RDF 1.1 Semantics §5.3.

All equalities are within one blank-node scope. Union does not implicitly
rename blank nodes. The dataset's name predicate is still required to
distinguish an absent named graph from a present empty graph.
-/
import L4Factoidal.RDF.Semantics
import L4Factoidal.RDF.EntailmentSimpleRefinement
import L4Factoidal.RDF.GraphSet
import L4Factoidal.RDF.DatasetDenotation
import L4Factoidal.RDF.Spec11Finite

namespace L4Factoidal.RDF

@[simp] theorem GraphDen.ofList_toSet (xs : Graph) :
    ofList xs.toSet = ofList xs := by
  apply ext
  intro t
  simp only [mem_ofList, ← Graph.mem_iff, Graph.mem_toSet]

theorem GraphDen.ofList_union (xs ys : Graph) :
    ofList (xs.union ys) = ofList xs ∪ ofList ys := by
  apply ext
  intro t
  simp only [mem_union, mem_ofList, ← Graph.mem_iff, Graph.union_eq_graphAddAll,
    Graph.mem_graphAddAll]

/-- A graph slice of a dataset. For a named graph, check `d.names` for
existence separately. The empty set alone does not answer that question. -/
def DatasetDen.graphAt (d : DatasetDen) (n : Option Subject) : GraphDen :=
  ⟨d.graph n⟩

theorem Dataset.default_graph (d : Dataset) :
    d.den.graphAt none = .ofList d.default :=
  GraphDen.ext fun t => Graph.mem_iff t d.default

theorem Dataset.named_graph (d : Dataset) (n : Subject) (t : Triple) :
    t ∈ d.den.graphAt (some n) ↔ ∃ ng ∈ d.named, ng.name = n ∧ t ∈ ng.graph := by
  change d.memQuad t (some n) ↔ _
  simp only [Dataset.memQuad, Graph.mem_iff]

/-- Exact contract of the substitution search, even with nested terms. -/
theorem simpleEntails_iff_instance (xs ys : Graph) :
    simpleEntails xs ys = true ↔
      GraphDen.SimpleEntailmentSpec (.ofList xs) (.ofList ys) :=
  (SimpleRefinement.simpleEntails_iff_spec xs ys).trans (spec_iff_simpleEntails xs ys).symm

/-- No `Nodup`, sorting or well-formed dataset hypothesis. -/
theorem simpleEntails_congr {xs xs' ys ys' : Graph}
    (left : GraphDen.ofList xs = .ofList xs') (right : GraphDen.ofList ys = .ofList ys') :
    simpleEntails xs ys = simpleEntails xs' ys' := by
  apply Bool.eq_iff_iff.mpr
  rw [simpleEntails_iff_instance, simpleEntails_iff_instance, left, right]

theorem Spec11.ttFree (g : Spec11.Graph11) : g.val.TtFree := by
  intro t ht
  have ok := g.property t ht
  cases h : t.o <;> simp [h, Spec11.Term11, TermTtFree] at ok ⊢

/-- The RDF 1.1 result is about all interpretations, on sets. -/
theorem simpleEntails_iff_models {xs ys : Graph}
    (hx : xs.isRdf11 = true) (hy : ys.isRdf11 = true) :
    simpleEntails xs ys = true ↔ GraphDen.SimpleEntailsMt (.ofList xs) (.ofList ys) :=
  (simpleEntails_iff_instance xs ys).trans
    (GraphDen.interpolationLemma (Spec11.ttFree (.ofList xs hx)) (Spec11.ttFree (.ofList ys hy)))

-- Duplicates can be non-adjacent and the two arguments can change independently.
example (t u v : Triple) :
    simpleEntails [t, u, t] [v,v] = simpleEntails [u,t] [v] := by
  apply simpleEntails_congr
  · apply GraphDen.ext
    intro x
    simp [or_comm]
  · exact GraphDen.ofList_duplicate v []

#print axioms GraphDen.ofList_toSet
#print axioms GraphDen.ofList_union
#print axioms Dataset.default_graph
#print axioms Dataset.named_graph
#print axioms simpleEntails_congr
#print axioms simpleEntails_iff_models

end L4Factoidal.RDF
