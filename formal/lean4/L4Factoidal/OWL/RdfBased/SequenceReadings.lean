/-
OWL 2 RDF-Based Semantics, Second Edition, §5, sequence expressions.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/#topic-semcond-convention-seq

The correspondence with indexed positions needs only the RDF reduct.
Additional conclusions below state their table assumptions separately.
-/
import L4Factoidal.OWL.RdfBased.SemanticTables

namespace L4Factoidal.OWL.RdfBased
open L4Factoidal.RDF RL

/-- For n values, choose the n resources z₁ through zₙ of §5 and
append I(rdf:nil) as position n+1. Lean numbers positions from zero.
There is no injectivity requirement on the choice of resources.
At length zero the initial and terminal positions coincide. -/
def IndexedSequence (i : RDF.Interp) (s : i.idom) (xs : List i.idom) : Prop :=
  ∃ cell : Fin (xs.length + 1) → i.idom,
    cell 0 = s ∧ cell (Fin.last xs.length) = i.iIri rdfNil ∧
    ∀ j : Fin xs.length,
      i.iext (i.iIri rdfFirst) (cell j.castSucc) (xs.get j) ∧
      i.iext (i.iIri rdfRest) (cell j.castSucc) (cell j.succ)

variable {i : RDF.Interp} {s t x : i.idom} {xs ys : List i.idom}

theorem indexed_iff : IndexedSequence i s xs ↔ SeqIs i s xs := by
  induction xs generalizing s with
  | nil =>
    constructor
    · rintro ⟨cell,start,finish,_⟩
      exact start.symm.trans finish
    · exact fun h => ⟨fun _ => s,rfl,h,fun j => Fin.elim0 j⟩
  | cons x xs ih =>
    constructor
    · rintro ⟨cell,rfl,finish,edges⟩
      refine ⟨cell (Fin.succ 0),(edges 0).1,(edges 0).2,ih.mp ?_⟩
      exact ⟨fun j => cell j.succ,rfl,finish,fun j => edges j.succ⟩
    · rintro ⟨t,first,rest,tail⟩
      obtain ⟨cell,rfl,finish,edges⟩ := ih.mpr tail
      let cells : Fin (xs.length + 2) → i.idom := Fin.cases (motive := fun _ => i.idom) s cell
      refine ⟨cells,rfl,finish,?_⟩
      intro j
      cases j using Fin.cases with
      | zero => exact ⟨first,rest⟩
      | succ j => exact edges j

namespace SemanticTables
variable {p : Parameters i} (h : SemanticTables i p)
include h

/-- Tables 5.2 and 5.5 force the empty class to enumerate the
empty reading at rdf:nil. A nonempty reading at that same head
would place a resource in the empty class. -/
theorem nil_only (read : SeqIs i (i.iIri rdfNil) xs) : xs = [] := by
  have edge := (h.boolean.oneOf_nil _).mpr h.vocabulary.classes.nothing
  cases xs with
  | nil => rfl
  | cons x xs =>
    exact (h.vocabulary.classes.nothing.2 x
      (h.boolean.condOneOf _ _ _ edge read x (by simp))).elim

/-- If rdf:nil has both a first edge and a rest edge, the target
of the latter cannot itself head any finite sequence. No assumption
of list well-formedness or comprehension is needed. -/
theorem nil_rest_unreadable (first : i.iext (i.iIri rdfFirst) (i.iIri rdfNil) x)
    (rest : i.iext (i.iIri rdfRest) (i.iIri rdfNil) t) : ¬ SeqIs i t xs :=
  fun tail => List.cons_ne_nil x xs (h.nil_only (xs := x :: xs) ⟨t,first,rest,tail⟩)

/-- Functionality of both predicates suffices for uniqueness of
readings. These two typings are explicit extra hypotheses. -/
theorem unique_sequence
    (first : icext i (i.iIri rdfFirst) (i.iIri owlFunctionalProperty))
    (rest : icext i (i.iIri rdfRest) (i.iIri owlFunctionalProperty))
    (left : SeqIs i s xs) (right : SeqIs i s ys) : xs = ys := by
  induction xs generalizing s ys with
  | nil =>
    have e : s = i.iIri rdfNil := left
    subst s
    exact (h.nil_only right).symm
  | cons x xs ih =>
    cases ys with
    | nil =>
      have e : s = i.iIri rdfNil := right
      subst s
      exact h.nil_only left
    | cons y ys =>
      obtain ⟨t,fx,rt,tx⟩ := left
      obtain ⟨u,fy,ru,ty⟩ := right
      have a := ((h.properties.functional _).mp first).2 _ _ _ fx fy
      have b := ((h.properties.functional _).mp rest).2 _ _ _ rt ru
      subst y u
      rw [ih tx ty]

end SemanticTables

/-- A self-loop allows the same step to be taken twice before any
finite reading. By Table 5.10 no reading there can then satisfy the
distinctness condition, even one which does not traverse the loop. -/
theorem self_loop_repeats (h : RelationTables i)
    (first : i.iext (i.iIri rdfFirst) s x) (rest : i.iext (i.iIri rdfRest) s s)
    (read : SeqIs i s xs) : ¬ xs.Nodup := by
  have twice : SeqIs i s (x :: x :: xs) := ⟨s,first,rest,s,first,rest,read⟩
  intro unique
  exact (List.nodup_cons.mp ((h.allDifferent.readings read twice).mp unique)).1 (by simp)

#print axioms indexed_iff
#print axioms SemanticTables.nil_only
#print axioms SemanticTables.nil_rest_unreadable
#print axioms SemanticTables.unique_sequence
#print axioms self_loop_repeats
end L4Factoidal.OWL.RdfBased
