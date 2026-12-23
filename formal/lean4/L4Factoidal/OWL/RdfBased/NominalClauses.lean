/-
Clause generation for OWL 2 RDF-Based Semantics (2012), Tables 5.5 and 5.9.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Evaluate enumeration assertions at one arbitrary resource. Use a
complete sequence reading for every generated clause. The object
language does not have a unique-name assumption, so a binary reading
alone gives no exclusion clause.
-/
import L4Factoidal.OWL.RdfBased.NominalPair
import L4Factoidal.OWL.RdfBased.BooleanCheck
import L4Factoidal.OWL.RdfBased.ClauseMap

namespace L4Factoidal.OWL.RdfBased.NominalClauses
open L4Factoidal.RDF RL ClauseCheck BooleanCheck OneOfLaws

/-- The same term may occur as a class and an individual. At a fixed
resource the two atoms mean membership and equality, respectively. -/
def value (i : RDF.Interp) (a : BnodeAssignment i.idom) (x : i.idom) (k : Term × Bool) : Prop :=
  if k.2 then icext i x (denotTerm i a k.1) else x = denotTerm i a k.1

/-- Find classes whose extensions contain both endpoints of an
asserted difference. The order of the endpoints in the list is immaterial. -/
private def differentClasses (xs : List Triple) (es : List Expression) : List Term :=
  let edges := xs.filter fun t => t.p == owlDifferentFrom
  (es.filter fun e => edges.any fun t =>
    decide (t.s.toTerm ∈ e.operands) && decide (t.o ∈ e.operands)).map (·.name)

private def separation (known : List Term) (e : Expression) : List (Clause (Term × Bool)) :=
  match e.operands with
  | [u,v] => if e.name ∈ known then [ClauseMap.apart (u,false) (v,false)] else []
  | _ => []

/-- Generate both directions of each enumeration equation. The
exclusion can use a different enumeration of the same class. -/
def clauses (xs : List Triple) : List (Clause (Term × Bool)) :=
  let es := expressions xs owlOneOf
  let known := differentClasses xs es
  es.flatMap fun e =>
    ClauseMap.join (e.name,true) (e.operands.map fun t => (t,false)) ++ separation known e

variable {xs : List Triple} {i : RDF.Interp} {p : Parameters i} {a : BnodeAssignment i.idom}
    (h : SemanticTables i p) (holds : GraphDen.HoldsAll i a (.ofList xs))

include h holds

private theorem reading {e : Expression} (mem : e ∈ expressions xs owlOneOf) :
    Enumeration i (denotTerm i a e.name) (e.operands.map (denotTerm i a)) := by
  obtain ⟨_,seq,edge⟩ := expression_sound holds mem
  exact enumeration h.boolean seq edge

private theorem distinct {name : Term} {u v : i.idom}
    (known : name ∈ differentClasses xs (expressions xs owlOneOf))
    (pair : Enumeration i (denotTerm i a name) [u,v]) : u ≠ v := by
  simp only [differentClasses,List.mem_map,List.mem_filter,List.any_eq_true,
    Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at known
  obtain ⟨e,⟨he,⟨s,q,o⟩,⟨edge,rfl⟩,left,right⟩,rfl⟩ := known
  have hit : i.iext (i.iIri owlDifferentFrom) (denotTerm i a s.toTerm) (denotTerm i a o) := by
    cases s <;> exact holds _ edge
  exact NominalPair.distinct_of_enumeration (reading h holds he)
    (List.mem_map_of_mem left) (List.mem_map_of_mem right)
    ((h.relations.differentFrom _ _).mp hit) pair

private theorem separation_sound (x : i.idom) {e : Expression}
    (mem : e ∈ expressions xs owlOneOf) :
    ∀ c ∈ separation (differentClasses xs (expressions xs owlOneOf)) e,
      TrueAt (value i a x) c := by
  intro c hc
  unfold separation at hc
  split at hc
  · rename_i u v eq
    split at hc
    · rename_i known
      obtain rfl := List.mem_singleton.mp hc
      have pair := reading h holds mem
      rw [eq] at pair
      have ne := distinct h holds known (u := denotTerm i a u) (v := denotTerm i a v) pair
      apply ClauseMap.apart_sound
      intro left right
      exact ne (Eq.trans (Eq.symm left) right)
    · contradiction
  · contradiction

/-- One blank-node assignment and one resource determine the truth
of every generated clause, including those from empty enumerations. -/
theorem sound (x : i.idom) : ∀ c ∈ clauses xs, TrueAt (value i a x) c := by
  intro c hc
  obtain ⟨e,mem,part⟩ := List.mem_flatMap.mp hc
  rcases List.mem_append.mp part with forward | exclusion
  · refine ClauseMap.join_sound (value i a x) ?_ c forward
    change icext i x (denotTerm i a e.name) ↔ _
    rw [NominalPair.member_iff (reading h holds mem)]
    constructor
    · rintro ⟨t,ht,eq⟩
      exact ⟨(t,false),List.mem_map_of_mem ht,eq⟩
    · rintro ⟨k,hk,eq⟩
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hk
      exact ⟨t,ht,eq⟩
  · exact separation_sound h holds x mem c exclusion

#print axioms sound
end L4Factoidal.OWL.RdfBased.NominalClauses
