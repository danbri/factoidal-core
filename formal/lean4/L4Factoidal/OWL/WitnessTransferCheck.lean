/-
Sufficient inconsistency test for OWL 2 Direct Semantics (2012).
Keep all the conditions about a chosen successor together. Return
consequences to the source by an inverse edge, or by recognising an
existential restriction whose whole filler is now satisfied.

The rounds and size limits concern this search alone. A declining
search gives no semantic answer.
-/
import L4Factoidal.OWL.DirectWitnessTransfer
import L4Factoidal.OWL.SharedSuccessorClash
import L4Factoidal.OWL.InverseTransferClash

namespace L4Factoidal.OWL.WitnessTransferCheck
open Struct SharedSuccessorClash

local instance : DecidableEq ObjPropExpr := by
  intro a b
  cases a <;> cases b <;> simp <;> infer_instance

local instance : DecidableEq Individual := by
  intro a b
  cases a <;> cases b <;> simp <;> infer_instance

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    {I : DS.Interpretation v Obj Data} {xs : List Axiom} {x : Obj}
    {cs ds : List ClassExpr} {p q : ObjPropExpr} {c : ClassExpr}
    (sat : I.Satisfies fun a => a ∈ xs)
    (all : ∀ a ∈ cs, I.expr a x)

/-- Only prospective left-hand sides from the ontology need to be
recognised. Presence in this list alone makes no logical assertion. -/
private def patterns (xs : List Axiom) : List ClassExpr :=
  xs.flatMap fun
    | .subClassOf _ a _ => [a]
    | .equivalentClasses _ as => as
    | _ => []

private def meet (cs : List ClassExpr) : ClassExpr → Bool
  | .intersection es => es.all (known cs)
  | _ => false

private def enrich (xs : List Axiom) (start : List ClassExpr) : List ClassExpr :=
  let cs := ImpliedClash.consequencesAt xs start
  let extra := (patterns xs).filter (meet cs)
  if extra.isEmpty then cs else ImpliedClash.consequencesAt xs (extra ++ cs)

include sat all in
private theorem enrich_sound : ∀ d ∈ enrich xs cs, I.expr d x := by
  have first := ImpliedClash.consequencesAt_sound sat all
  unfold enrich
  dsimp only
  split
  · exact first
  · apply ImpliedClash.consequencesAt_sound sat
    intro d hd
    rcases List.mem_append.mp hd with hit | old
    · have ok := (List.mem_filter.mp hit).2
      unfold meet at ok
      split at ok <;> try contradiction
      rw [DS.Interpretation.expr]
      exact fun _ h => known_sound first (List.all_eq_true.mp ok _ h)
    · exact first d old

private def target (xs : List Axiom) (cs : List ClassExpr) (p : ObjPropExpr) (c : ClassExpr) :=
  enrich xs (c :: cs.filterMap (transfer xs cs p))

include sat all in
private theorem target_sound (req : I.expr (.someValuesFrom p c) x) :
    I.Together x p (· ∈ target xs cs p c) := by
  apply I.together_strengthen (I.together_single.mpr req)
  intro y edge initial
  exact enrich_sound sat (List.forall_mem_cons.mpr
    ⟨initial c rfl,fun _ h => transfer_sound sat all edge h⟩)

private def existential (p : ObjPropExpr) (ds : List ClassExpr) : ClassExpr → Bool
  | .someValuesFrom q d => decide (q = p) && known ds d
  | _ => false

private def returns (xs : List Axiom) (cs : List ClassExpr) : ClassExpr → List ClassExpr
  | .someValuesFrom p c =>
    let ds := target xs cs p c
    ((InverseTransferClash.backward xs p).flatMap fun q => ds.filterMap (transfer xs ds q)) ++
      (patterns xs).filter (existential p ds)
  | _ => []

include sat all in
private theorem returns_sound (mem : c ∈ cs) {d : ClassExpr} (hit : d ∈ returns xs cs c) :
    I.expr d x := by
  have h := all _ mem
  unfold returns at hit
  split at hit <;> try contradiction
  have together := target_sound sat all h
  rcases List.mem_append.mp hit with via | found
  · obtain ⟨q,hq,ok⟩ := List.mem_flatMap.mp via
    exact I.together_return together (fun _ edge => InverseTransferClash.backward_sound sat edge _ hq)
      (fun _ edge labels => transfer_sound sat labels edge ok)
  · have ok := (List.mem_filter.mp found).2
    unfold existential at ok
    split at ok <;> try contradiction
    obtain ⟨eq,inside⟩ := Bool.and_eq_true_iff.mp ok
    rw [of_decide_eq_true eq]
    rw [DS.Interpretation.expr]
    obtain ⟨y,edge,labels⟩ := together
    exact ⟨y,edge,known_sound labels inside⟩

private def impossible (xs : List Axiom) (cs : List ClassExpr) : ClassExpr → Bool
  | .someValuesFrom p c => ImpliedClash.checkAt xs 0 (target xs cs p c)
  | _ => false

def rounds : Nat := 2
def maxAxioms : Nat := 96
def maxLabels : Nat := 24

private def refute (xs : List Axiom) : Nat → List ClassExpr → Bool
  | k, start =>
    let cs := enrich xs start
    decide (cs.length ≤ maxLabels) &&
      (ImpliedClash.checkAt xs 0 cs || cs.any (impossible xs cs) ||
        match k with
        | 0 => false
        | n+1 =>
          let more := (cs.flatMap (returns xs cs)).filter fun d => !known cs d
          !more.isEmpty && refute xs n (more ++ cs))

include sat all in
private theorem refute_sound {k : Nat} (ok : refute xs k cs = true) : False := by
  induction k generalizing cs with
  | zero | succ k ih =>
    have facts := enrich_sound sat all
    rw [refute] at ok
    rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2 with bad | later
    · rcases Bool.or_eq_true_iff.mp bad with localBad | succBad
      · exact ImpliedClash.checkAt_sound sat facts localBad
      obtain ⟨d,hd,hit⟩ := List.any_eq_true.mp succBad
      have mem := facts _ hd
      unfold impossible at hit
      split at hit <;> try contradiction
      obtain ⟨y,_,labels⟩ := target_sound sat facts mem
      exact ImpliedClash.checkAt_sound sat labels hit
    · first
      | contradiction
      | apply ih _ (Bool.and_eq_true_iff.mp later).2
        intro d hd
        rcases List.mem_append.mp hd with new | old
        · obtain ⟨a,mem,hit⟩ := List.mem_flatMap.mp (List.mem_filter.mp new).1
          exact returns_sound sat facts mem hit
        · exact facts d old

def check (xs : List Axiom) : Bool :=
  decide (xs.length ≤ maxAxioms) &&
  (xs.filterMap subject).eraseDups.any fun i =>
    refute xs rounds (xs.filterMap (atSource i))

theorem sound (v : DS.Vocabulary D) {xs : List Axiom} (ok : check xs = true) :
    ¬ DS.Satisfiable v (fun a => a ∈ xs) := by
  rw [DS.satisfiable_iff_satisfied]
  rintro ⟨Obj,Data,J,sat⟩
  obtain ⟨i,_,hit⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp ok).2
  apply refute_sound (x := J.individual i) sat _ hit
  intro c hc
  obtain ⟨ax,ha,mem⟩ := List.mem_filterMap.mp hc
  unfold atSource at mem
  split at mem <;> try contradiction
  split at mem <;> try contradiction
  cases mem
  subst_vars
  exact sat _ ha

#print axioms sound
end L4Factoidal.OWL.WitnessTransferCheck
