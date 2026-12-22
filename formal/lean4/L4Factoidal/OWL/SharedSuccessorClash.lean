/-
A sufficient refutation test for OWL 2 Direct Semantics (2012),
Tables 4–6 and 10.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Choose one required successor. Collect the restrictions that must hold
there, including those forced by a functional common superproperty.
Check consistency of that local collection before branching on unions
elsewhere. Search limits may leave an inconsistency undetected.
-/
import L4Factoidal.OWL.DirectSharedSuccessor
import L4Factoidal.OWL.ImpliedClash

namespace L4Factoidal.OWL.SharedSuccessorClash
open Struct Struct.Structural

local instance : DecidableEq ObjPropExpr := by
  intro a b
  cases a <;> cases b <;> simp <;> infer_instance

local instance : DecidableEq Individual := by
  intro a b
  cases a <;> cases b <;> simp <;> infer_instance

private def supers (xs : List Axiom) (p : ObjPropExpr) : List ObjPropExpr :=
  p :: xs.filterMap fun
    | .subObjectPropertyOf _ (.single q) r => if p = q then some r else none
    | _ => none

private def limits (p : ObjPropExpr) : ClassExpr → Bool
  | .maxCard 1 q none | .exactCard 1 q none | .complement (.minCard 2 q none) => decide (p = q)
  | _ => false

private def unique (xs : List Axiom) (cs : List ClassExpr) (p : ObjPropExpr) : Bool :=
  cs.any (limits p) || xs.any fun
    | .objectPropertyCharacteristic _ .functional q => decide (p = q)
    | _ => false

private def shared (xs : List Axiom) (cs : List ClassExpr) (p q : ObjPropExpr) : Bool :=
  (supers xs p).any fun r => decide (r ∈ supers xs q) && unique xs cs r

-- A universal applies to every qualifying edge. An existential needs
-- the additional proof of a common value.
private def transfer (xs : List Axiom) (cs : List ClassExpr) (p : ObjPropExpr) :
    ClassExpr → Option ClassExpr
  | .allValuesFrom q c => if q ∈ supers xs p then some c else none
  | .complement (.someValuesFrom q c) =>
    if q ∈ supers xs p then some (.complement c) else none
  | .someValuesFrom q c => if shared xs cs p q then some c else none
  | _ => none

private def known (cs : List ClassExpr) (c : ClassExpr) : Bool := cs.any (sameClass c)

private def denied (cs : List ClassExpr) : ClassExpr → Bool
  | .complement (.intersection ds) => ds.all (known cs)
  | _ => false

private def disjoint (cs : List ClassExpr) : Axiom → Bool
  | .disjointClasses _ ds => ds.any fun a =>
    known cs a && ds.any fun b => decide (sameClass a b ≠ true) && known cs b
  | _ => false

private def impossible (xs : List Axiom) (start : List ClassExpr) : Bool :=
  let cs := ImpliedClash.consequencesAt xs start
  cs.any (denied cs) || xs.any (disjoint cs) || ImpliedClash.checkAt xs 3 start

private def witness (xs : List Axiom) (cs : List ClassExpr) (fails : List ClassExpr → Bool) :
    ClassExpr → Bool
  | .someValuesFrom p c =>
    let ds := cs.filterMap (transfer xs cs p)
    !(ds.all (sameClass c)) && fails (c :: ds)
  | _ => false

-- A transferred restriction can itself require another shared
-- successor. Try one further transfer at that object.
private def inspect (xs : List Axiom) (start : List ClassExpr) : Bool :=
  impossible xs start ||
    let cs := ImpliedClash.consequencesAt xs start
    cs.any (witness xs cs (impossible xs))

private def atSource (i : Individual) : Axiom → Option ClassExpr
  | .classAssertion _ c j => if i = j then some c else none
  | _ => none

private def subject : Axiom → Option Individual
  | .classAssertion _ _ i => some i
  | _ => none

def check (xs : List Axiom) : Bool :=
  (xs.filterMap subject).eraseDups.any fun i =>
    let cs := ImpliedClash.consequencesAt xs (xs.filterMap (atSource i))
    cs.any (witness xs cs (inspect xs))

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    {I : DS.Interpretation v Obj Data} {xs : List Axiom}
    {x y : Obj} {cs : List ClassExpr} {p q : ObjPropExpr}
    (sat : I.Satisfies fun a => a ∈ xs) (all : ∀ c ∈ cs, I.expr c x)

include sat in
private theorem supers_sound (h : q ∈ supers xs p) : ∀ u w, I.op p u w → I.op q u w := by
  rcases List.mem_cons.mp h with rfl | rest
  · exact fun _ _ edge => edge
  obtain ⟨a,mem,hit⟩ := List.mem_filterMap.mp rest
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  cases hit
  subst_vars
  exact (I.holds_sub_single ..).mp (sat _ mem)

include sat all in
private theorem unique_sound (h : unique xs cs p = true) :
    ∀ u w, I.op p x u → I.op p x w → u = w := by
  simp only [unique, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨c,hc,hit⟩ | ⟨a,ha,hit⟩
  · apply (I.objectMaxOne_iff p x).mp
    have mem := all c hc
    unfold limits at hit
    split at hit <;> try contradiction
    all_goals rw [of_decide_eq_true hit]
    · exact mem
    · simp only [DS.Interpretation.expr] at mem ⊢
      exact mem.2
    · simp only [DS.Interpretation.expr] at mem ⊢
      exact mem
  · split at hit <;> try contradiction
    rw [of_decide_eq_true hit]
    exact sat _ ha x

include sat all in
private theorem transfer_sound (edge : I.op p x y)
    {d : ClassExpr} (h : d ∈ cs.filterMap (transfer xs cs p)) : I.expr d y := by
  obtain ⟨a,mem,hit⟩ := List.mem_filterMap.mp h
  have required := all a mem
  unfold transfer at hit
  split at hit <;> try contradiction
  all_goals
    split at hit <;> try contradiction
    rename_i matched
    cases hit
  · exact I.along_all required (supers_sound sat matched x y edge)
  · exact I.along_not_some required (supers_sound sat matched x y edge)
  · simp only [shared, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at matched
    obtain ⟨r,left,right,one⟩ := matched
    exact I.along_common_superproperty (supers_sound sat left) (supers_sound sat right)
      (unique_sound sat all one) edge required

include all in
private theorem known_sound {c : ClassExpr} (h : known cs c = true) : I.expr c x := by
  obtain ⟨a,mem,eq⟩ := List.any_eq_true.mp h
  rw [I.expr_congr ((sameClass_iff ..).mp eq)]
  exact all a mem

include sat all in
private theorem impossible_sound (h : impossible xs cs = true) : False := by
  have facts := ImpliedClash.consequencesAt_sound sat all
  simp only [impossible, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with (⟨c,mem,hit⟩ | ⟨a,ha,hit⟩) | search
  · have deniedAt := facts c mem
    unfold denied at hit
    split at hit <;> try contradiction
    simp only [DS.Interpretation.expr] at deniedAt
    exact deniedAt fun d hd => known_sound facts (List.all_eq_true.mp hit d hd)
  · unfold disjoint at hit
    split at hit <;> try contradiction
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hit
    obtain ⟨c,hc,left,d,hd,ne,right⟩ := hit
    exact sat _ ha c hc d hd (mt (sameClass_iff ..).mpr ne) x
      ⟨known_sound facts left,known_sound facts right⟩
  · exact ImpliedClash.checkAt_sound sat all search

include sat all in
private theorem witness_sound {fails : List ClassExpr → Bool}
    (valid : ∀ {y : Obj} {ds}, (∀ c ∈ ds, I.expr c y) → fails ds = true → False)
    (h : cs.any (witness xs cs fails) = true) : False := by
  obtain ⟨c,hc,hit⟩ := List.any_eq_true.mp h
  have mem := all c hc
  unfold witness at hit
  split at hit <;> try contradiction
  rw [DS.Interpretation.expr] at mem
  obtain ⟨y,edge,inside⟩ := mem
  apply valid (y := y) _ (Bool.and_eq_true_iff.mp hit).2
  exact List.forall_mem_cons.mpr ⟨inside,fun _ hd => transfer_sound sat all edge hd⟩

include sat all in
private theorem inspect_sound (h : inspect xs cs = true) : False := by
  rcases Bool.or_eq_true_iff.mp h with localClash | next
  · exact impossible_sound sat all localClash
  · exact witness_sound sat (ImpliedClash.consequencesAt_sound sat all)
      (fun valid hit => impossible_sound sat valid hit) next

theorem sound (v : DS.Vocabulary D) {xs : List Axiom} (h : check xs = true) :
    ¬ DS.Satisfiable v (fun a => a ∈ xs) := by
  intro model
  obtain ⟨U,W,J,sat⟩ := (DS.satisfiable_iff_satisfied v _).mp model
  obtain ⟨i,_,hit⟩ := List.any_eq_true.mp h
  have seed : ∀ c ∈ xs.filterMap (atSource i), J.expr c (J.individual i) := by
    intro c hc
    obtain ⟨a,ha,eq⟩ := List.mem_filterMap.mp hc
    unfold atSource at eq
    split at eq <;> try contradiction
    split at eq <;> try contradiction
    cases eq
    subst_vars
    exact sat _ ha
  exact witness_sound sat (ImpliedClash.consequencesAt_sound sat seed)
    (fun valid found => inspect_sound sat valid found) hit

#print axioms sound
end L4Factoidal.OWL.SharedSuccessorClash
