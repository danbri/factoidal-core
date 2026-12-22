/-
Sufficient inconsistency check for OWL 2 Direct Semantics, Tables 4–5
and 10. Search for intersections that hold at every object because
each missing conjunct has an impossible complement. A positive and
an upper bound can name complementary classes without owl:complementOf.
No conclusion is drawn from an absent membership fact.
-/
import L4Factoidal.OWL.DirectComplementCover
import L4Factoidal.OWL.ImpliedClash

namespace L4Factoidal.OWL.ComplementCoverCheck
open Struct Struct.Structural

/-- Alternative spellings of a complement. Every entry independently
covers all nonmembers. The qualifier is kept on both restrictions. -/
private def opposite : ClassExpr → List ClassExpr
  | .complement c => [c]
  | .maxCard n p c => [.minCard (n+1) p c]
  | .exactCard 0 p c => [.minCard 1 p c]
  | .minCard 1 p c => [.maxCard 0 p c, .exactCard 0 p c]
  | .minCard (n+2) p c => [.maxCard (n+1) p c]
  | .dataMaxCard n p r => [.dataMinCard (n+1) p r]
  | .dataExactCard 0 p r => [.dataMinCard 1 p r]
  | .dataMinCard 1 p r => [.dataMaxCard 0 p r, .dataExactCard 0 p r]
  | .dataMinCard (n+2) p r => [.dataMaxCard (n+1) p r]
  | _ => []

/-- To recover membership in c, the alias must imply c. -/
private def sufficient (c : ClassExpr) : Axiom → List ClassExpr
  | .equivalentClasses _ cs => if cs.any (sameClass c) then cs else []
  | .subClassOf _ a b => if sameClass c b then [a] else []
  | _ => []

private def universal (xs : List Axiom) (c : ClassExpr) : Bool :=
  (c :: xs.flatMap (sufficient c)).any fun a =>
    (opposite a).any fun d => ImpliedClash.checkAt xs 0 [d]

private def intersections : Axiom → List ClassExpr
  | .subClassOf _ c _ => [c]
  | .equivalentClasses _ cs => cs
  | _ => []

private def conflicts (xs : List Axiom) (c : ClassExpr) : Axiom → Bool
  | .classAssertion _ d _ => ImpliedClash.checkAt xs 0 [c,d]
  | _ => false

private def cover (xs : List Axiom) : ClassExpr → Bool
  | .intersection cs =>
    cs.all (universal xs) &&
      (ImpliedClash.checkAt xs 0 [.intersection cs] || xs.any (conflicts xs (.intersection cs)))
  | _ => false

/-- Inputs enumerate one resolved axiom closure. The bounded local
refutations can miss an inconsistency. -/
def check (xs : List Axiom) : Bool := (xs.flatMap intersections).any (cover xs)

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    {I : DS.Interpretation v Obj Data} {xs : List Axiom}
    {a c d : ClassExpr} (sat : I.Satisfies fun f => f ∈ xs)

private theorem opposite_sound (h : d ∈ opposite a) (x : Obj) :
    ¬ I.expr a x → I.expr d x := by
  unfold opposite at h
  split at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  · subst d; rw [DS.Interpretation.expr]; exact Classical.byContradiction
  · subst d; rw [I.objectUpper_iff]; exact Classical.byContradiction
  · subst d; rw [I.objectExactlyZero, I.objectUpper_iff]; exact Classical.byContradiction
  · rcases h with rfl | rfl
    · exact (I.objectUpper_iff ..).mpr
    · rw [I.objectExactlyZero]; exact (I.objectUpper_iff ..).mpr
  · subst d; exact (I.objectUpper_iff ..).mpr
  · subst d; rw [I.dataUpper_iff]; exact Classical.byContradiction
  · subst d; rw [I.dataExactlyZero, I.dataUpper_iff]; exact Classical.byContradiction
  · rcases h with rfl | rfl
    · exact (I.dataUpper_iff ..).mpr
    · rw [I.dataExactlyZero]; exact (I.dataUpper_iff ..).mpr
  · subst d; exact (I.dataUpper_iff ..).mpr

include sat

private theorem sufficient_sound (h : a ∈ c :: xs.flatMap (sufficient c)) (x : Obj) :
    I.expr a x → I.expr c x := by
  rcases List.mem_cons.mp h with rfl | rest
  · exact id
  obtain ⟨f,hf,matchAx⟩ := List.mem_flatMap.mp rest
  unfold sufficient at matchAx
  split at matchAx <;> try contradiction
  · split at matchAx <;> try contradiction
    rename_i hit
    obtain ⟨b,hb,eq⟩ := List.any_eq_true.mp hit
    rw [I.expr_congr ((sameClass_iff ..).mp eq)]
    exact (sat _ hf _ matchAx _ hb x).mp
  · split at matchAx <;> try contradiction
    rename_i eq
    cases List.mem_singleton.mp matchAx
    rw [I.expr_congr ((sameClass_iff ..).mp eq)]
    exact sat _ hf x

private theorem cover_sound (h : cover xs c = true) : False := by
  unfold cover at h
  split at h <;> try contradiction
  rename_i cs
  obtain ⟨yes,fail⟩ := Bool.and_eq_true_iff.mp h
  have all : ∀ x, I.expr (.intersection cs) x := by
    apply I.intersection_of_empty_alternatives
    intro b hb
    obtain ⟨a,ha,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp yes b hb)
    obtain ⟨d,hd,bad⟩ := List.any_eq_true.mp ok
    refine ⟨d,fun x miss => opposite_sound hd x (mt (sufficient_sound sat ha x) miss),?_⟩
    exact fun x atX => ImpliedClash.checkAt_sound sat (x := x) (cs := [d]) (by simpa) bad
  rcases Bool.or_eq_true_iff.mp fail with impossible | assertion
  · obtain ⟨x⟩ := I.objNonempty
    exact ImpliedClash.checkAt_sound sat (x := x) (cs := [.intersection cs])
      (by simp [all]) impossible
  · obtain ⟨f,hf,bad⟩ := List.any_eq_true.mp assertion
    unfold conflicts at bad
    split at bad <;> try contradiction
    rename_i anns d i
    have member : I.expr d (I.individual i) := sat _ hf
    exact ImpliedClash.checkAt_sound sat (x := I.individual i) (cs := [.intersection cs,d])
      (by simp [all,member]) bad

omit sat in
theorem sound (v : DS.Vocabulary D) {xs : List Axiom} (h : check xs = true) :
    ¬ DS.Satisfiable v (fun a => a ∈ xs) := by
  rw [DS.satisfiable_iff_satisfied]
  rintro ⟨_,_,I,sat⟩
  obtain ⟨c,_,hit⟩ := List.any_eq_true.mp h
  exact cover_sound sat hit

#print axioms sound
end L4Factoidal.OWL.ComplementCoverCheck
