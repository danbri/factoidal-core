/-
Controls for OWL 2 RDF-Based Semantics, Tables 5.4, 5.9 and 5.10.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The obstructions here concern missing resources in an interpretation.
Absence of a triple in an input graph would not establish them.
-/
import L4Factoidal.OWL.RdfBased.PropertyGroupWitness
import L4Factoidal.OWL.RdfBased.TernaryDisjoint

namespace L4Factoidal.OWL.RdfBased.PropertyGroupWitness.Tests
open L4Factoidal.RDF RL TernaryDisjoint

variable {i : RDF.Interp} {p : Parameters i} {s a b c x z : i.idom}

/-- Pairwise differences still follow if there is no terminal cell
for the last target in the requested order. -/
theorem missing_last_cell (h : RelationTables i) {u v w : i.idom}
    (typed : icext i z (i.iIri owlAllDisjointProperties))
    (link : i.iext (i.iIri owlMembers) z s) (read : SeqIs i s [u,v,w])
    (first : i.iext u x a) (second : i.iext v x b) (third : i.iext w x c)
    (absent : ¬ ∃ t, i.iext (i.iIri rdfFirst) t c ∧ i.iext (i.iIri rdfRest) t (i.iIri rdfNil)) :
    i.iext (i.iIri owlDifferentFrom) a b ∧ i.iext (i.iIri owlDifferentFrom) a c ∧
    i.iext (i.iIri owlDifferentFrom) b c ∧ ¬ Members i owlAllDifferent [a,b,c] := by
  obtain ⟨ab,ac,bc,iff⟩ := three h typed link read first second third
  refine ⟨ab,ac,bc,fun group => ?_⟩
  obtain ⟨_,_,_,_,t,_,_,last⟩ := iff.mp group
  exact absent ⟨t,Comprehension.singleton_edges last⟩

/-- A witness for one complement leaves the other obligation open,
even when both negative membership facts hold. -/
theorem one_missing_complement (h : SemanticTables i p)
    (group : RelationTables.DisjointClasses i [a,b,c]) (mem : icext i x a)
    (has : i.iext (i.iIri owlComplementOf) z b)
    (missing : ¬ ∃ u, icext i u (i.iIri owlClass) ∧ ∀ y, icext i y u ↔ ¬ icext i y c) :
    Assertion i x b ∧ ¬ icext i x c ∧ ¬ Assertion i x c := by
  obtain ⟨left,right⟩ := excludes_both group mem
  refine ⟨(assertion_iff h).mpr ⟨left,z,has⟩,right,fun goal => ?_⟩
  exact missing ((represented_iff h (group.1 c (by simp))).mp ((assertion_iff h).mp goal).2)

/-- Reusing a target at positions zero and two is impossible even
without an edge for the middle property. -/
theorem repeated_target (h : RelationTables i) {u v w : i.idom}
    (first : i.iext u x a) (third : i.iext w x a) :
    ¬ Members i owlAllDisjointProperties [u,v,w] := by
  intro group
  have apart := ((members_iff h.allDisjointProperties).mp group).2
  exact apart.2 0 2 (by decide : (0 : Fin 3) ≠ 2) x a first third

/-- At the same head, a repeated empty class can occur in an
AllDisjointClasses group but the repetition rules out AllDifferent. -/
theorem repeated_class (h : RelationTables i) (read : SeqIs i s [a,b,a])
    (ha : icext i a (i.iIri RDFS.rdfsClass)) (hb : icext i b (i.iIri RDFS.rdfsClass)) :
    (Members i owlAllDisjointClasses [a,b,a] ↔ ∀ y, ¬ icext i y a) ∧
      ¬ Members i owlAllDifferent [a,b,a] := by
  refine ⟨⟨?_,?_⟩,fun group => ?_⟩
  · intro group y hy
    have apart := ((members_iff h.allDisjointClasses).mp group).2
    exact excludes_at apart (by decide : (0 : Fin 3) ≠ 2) hy hy
  · intro empty
    exact (members_iff h.allDisjointClasses).mpr ⟨⟨s,read⟩,(triple_iff h).mpr
      ⟨(h.disjointWith _ _).mpr ⟨ha,hb,fun y hy _ => empty y hy⟩,
       (h.disjointWith _ _).mpr ⟨ha,ha,fun y hy _ => empty y hy⟩,
       (h.disjointWith _ _).mpr ⟨hb,ha,fun y _ hy => empty y hy⟩⟩⟩
  · exact (List.nodup_cons.mp ((members_iff h.allDifferent).mp group).2).1 (by simp)

#print axioms missing_last_cell
#print axioms one_missing_complement
#print axioms repeated_target
#print axioms repeated_class
end L4Factoidal.OWL.RdfBased.PropertyGroupWitness.Tests
