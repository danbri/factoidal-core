/-
OWL 2 RDF-Based Semantics (2012), Tables 5.5 and 5.9.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

An enumeration fixes the class extension for every reading of its
sequence. Different positions may denote the same resource. A pair
must have distinct denotations if the class contains two resources
known to be different.
-/
import L4Factoidal.OWL.RdfBased.OneOfLaws

namespace L4Factoidal.OWL.RdfBased.NominalPair
open L4Factoidal.RDF RL OneOfLaws

variable {i : RDF.Interp} {c a b u v : i.idom}

/-- Pointwise membership through any map of operands to resources.
The empty list has no witness and repetitions have no effect. -/
theorem member_iff {α : Type} {f : α → i.idom} {es : List α}
    (e : Enumeration i c (es.map f)) (x : i.idom) :
    icext i x c ↔ ∃ t ∈ es, x = f t := by
  rw [e.member,List.mem_map]
  exact exists_congr fun t => and_congr_right fun _ => eq_comm

/-- If both positions coincided, the class would have only one member. -/
theorem distinct (pair : Enumeration i c [a,b])
    (left : icext i u c) (right : icext i v c) (ne : u ≠ v) : a ≠ b := by
  rintro rfl
  have only (x : i.idom) (hx : icext i x c) : x = a := by
    simpa using (pair.member x).mp hx
  exact ne ((only u left).trans (only v right).symm)

/-- The two readings can have different heads and need not have
the same length. Either orientation of an asserted difference works. -/
theorem distinct_of_enumeration {es : List i.idom}
    (source : Enumeration i c es) (left : u ∈ es) (right : v ∈ es)
    (ne : u ≠ v) (pair : Enumeration i c [a,b]) : a ≠ b :=
  distinct pair ((source.member u).mpr left) ((source.member v).mpr right) ne

theorem differentFrom (h : RelationTables i) (source : Enumeration i c [u,v])
    (edge : i.iext (i.iIri owlDifferentFrom) u v) (pair : Enumeration i c [a,b]) :
    i.iext (i.iIri owlDifferentFrom) a b :=
  (h.differentFrom a b).mpr (distinct_of_enumeration source List.mem_cons_self
    (List.mem_cons_of_mem _ List.mem_cons_self) ((h.differentFrom u v).mp edge) pair)

#print axioms member_iff
#print axioms distinct
#print axioms distinct_of_enumeration
#print axioms differentFrom
end L4Factoidal.OWL.RdfBased.NominalPair
