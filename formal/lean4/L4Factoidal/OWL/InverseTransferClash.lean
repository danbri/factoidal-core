/-
Bounded refutation using OWL 2 Direct Semantics, Tables 1, 4–6 and 10.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Each existential is considered with its own witness. Consequences of
that witness travel back to the object at which the existential holds.
Facts about different witnesses are never combined at a single object
without evidence of uniqueness. A failed search is inconclusive.
-/
import L4Factoidal.OWL.DirectInverseTransfer
import L4Factoidal.OWL.ImpliedClash

namespace L4Factoidal.OWL.InverseTransferClash
open Struct

local instance : DecidableEq ObjPropExpr := by
  intro a b
  cases a <;> cases b <;> simp <;> infer_instance

def maxAxioms : Nat := 96
def maxRoots : Nat := 8
def maxLabels : Nat := 24
def maxExistentials : Nat := 4
def maxDepth : Nat := 3

/-! ## Consequences of an edge -/

private def opposite (p : ObjPropExpr) : Axiom → Option ObjPropExpr
  | .inverseObjectProperties _ u v =>
      if p = u then some v else if p = v then some u else none
  | _ => none

private def inverses (xs : List Axiom) (p : ObjPropExpr) : List ObjPropExpr :=
  (p.converse :: xs.filterMap (opposite p)).eraseDups

private def supers (xs : List Axiom) (p : ObjPropExpr) : List ObjPropExpr :=
  (p :: xs.filterMap fun
    | .subObjectPropertyOf _ (.single q) r => if p = q then some r else none
    | _ => none).eraseDups

/-- Inversion before or after an inclusion. -/
def backward (xs : List Axiom) (p : ObjPropExpr) : List ObjPropExpr :=
  ((inverses xs p).flatMap (supers xs) ++ (supers xs p).flatMap (inverses xs)).eraseDups

/-- In particular, if f ⊑ r, the inverse of f implies the inverse of r. -/
def forward (xs : List Axiom) (p : ObjPropExpr) : List ObjPropExpr :=
  ((backward xs p).flatMap (inverses xs)).eraseDups

private def transitive (xs : List Axiom) (p : ObjPropExpr) : Bool :=
  let ps := p :: inverses xs p
  xs.any fun
    | .objectPropertyCharacteristic _ .transitive q => ps.contains q
    | _ => false

private def limits (xs : List Axiom) : List ClassExpr :=
  xs.filterMap fun
    | .objectPropertyCharacteristic _ .functional p => some (.maxCard 1 p none)
    | _ => none

private def unique (cs : List ClassExpr) (q : ObjPropExpr) : Bool :=
  cs.any fun
    | .maxCard 1 p none => decide (p = q)
    | _ => false

private def across (xs : List Axiom) (cs : List ClassExpr) (edges : List ObjPropExpr) :
    ClassExpr → List ClassExpr
  | .allValuesFrom q c => if q ∈ edges then
      if transitive xs q then [c,.allValuesFrom q c] else [c]
    else []
  | .someValuesFrom q c => if q ∈ edges ∧ unique cs q then [c] else []
  | _ => []

def transfer (xs : List Axiom) (cs : List ClassExpr) (edges : List ObjPropExpr) :
    List ClassExpr := cs.flatMap (across xs cs edges)

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    {I : DS.Interpretation v Obj Data} {xs : List Axiom}
    {x y : Obj} {cs : List ClassExpr} {p q : ObjPropExpr}
    (sat : I.Satisfies fun a => a ∈ xs)

private abbrev At (I : DS.Interpretation v Obj Data) (x : Obj) (cs : List ClassExpr) :=
  ∀ c ∈ cs, I.expr c x

include sat

private theorem inverse_sound (h : q ∈ inverses xs p) :
    ∀ x y, I.op p x y ↔ I.op q y x := by
  rcases List.mem_cons.mp (List.mem_eraseDups.mp h) with rfl | mem
  · exact I.converse_iff _
  obtain ⟨ax,ha,hit⟩ := List.mem_filterMap.mp mem
  unfold opposite at hit
  split at hit <;> try contradiction
  split at hit
  · subst_vars
    cases hit
    exact sat _ ha
  · split at hit <;> try contradiction
    subst_vars
    cases hit
    exact fun x y => (sat _ ha y x).symm

private theorem super_sound (h : q ∈ supers xs p) :
    ∀ x y, I.op p x y → I.op q x y := by
  rcases List.mem_cons.mp (List.mem_eraseDups.mp h) with rfl | mem
  · exact fun _ _ => id
  obtain ⟨ax,ha,hit⟩ := List.mem_filterMap.mp mem
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  cases hit
  subst_vars
  exact (I.holds_sub_single ..).mp (sat _ ha)

theorem backward_sound (edge : I.op p x y) (q : ObjPropExpr) (h : q ∈ backward xs p) :
    I.op q y x := by
  rcases List.mem_append.mp (List.mem_eraseDups.mp h) with mem | mem
  · obtain ⟨r,inv,sub⟩ := List.mem_flatMap.mp mem
    exact super_sound sat sub y x ((inverse_sound sat inv x y).mp edge)
  · obtain ⟨r,sub,inv⟩ := List.mem_flatMap.mp mem
    exact (inverse_sound sat inv x y).mp (super_sound sat sub x y edge)

theorem forward_sound (edge : I.op p x y) (q : ObjPropExpr) (h : q ∈ forward xs p) :
    I.op q x y := by
  obtain ⟨r,mem,inv⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp h)
  exact (inverse_sound sat inv y x).mp (backward_sound sat edge r mem)

private theorem transitive_sound (h : transitive xs p = true) :
    I.characteristic .transitive p := by
  obtain ⟨ax,ha,hit⟩ := List.any_eq_true.mp h
  split at hit <;> try contradiction
  rcases List.mem_cons.mp (List.contains_iff_mem.mp hit) with rfl | mem
  · exact sat _ ha
  · exact I.transitive_of_converse (inverse_sound sat mem) (sat _ ha)

private theorem limits_sound (x : Obj) : At I x (limits xs) := by
  intro c hc
  obtain ⟨ax,ha,hit⟩ := List.mem_filterMap.mp hc
  split at hit <;> cases hit
  exact (I.objectMaxOne_iff _ x).mpr (sat _ ha x)

omit sat in
private theorem unique_sound (all : At I x cs) (ok : unique cs q = true) :
    I.expr (.maxCard 1 q none) x := by
  obtain ⟨a,ha,hit⟩ := List.any_eq_true.mp ok
  split at hit <;> try contradiction
  cases of_decide_eq_true hit
  exact all _ ha

theorem transfer_sound (all : ∀ c ∈ cs, I.expr c x) {edges : List ObjPropExpr}
    (known : ∀ q ∈ edges, I.op q x y) : ∀ d ∈ transfer xs cs edges, I.expr d y := by
  intro d hd
  obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hd
  unfold across at h
  split at h <;> try contradiction
  · split at h <;> try contradiction
    rename_i edge
    split at h
    · rename_i tr
      rcases List.mem_cons.mp h with rfl | tail
      · exact I.universal_filler (known _ edge) (all _ ha)
      · cases List.mem_singleton.mp tail
        exact I.transitive_universal (transitive_sound sat tr) (known _ edge) (all _ ha)
    · cases List.mem_singleton.mp h
      exact I.universal_filler (known _ edge) (all _ ha)
  · split at h <;> try contradiction
    rename_i hit
    cases List.mem_singleton.mp h
    exact I.unique_filler (unique_sound all hit.2) (known _ hit.1) (all _ ha)

/-! ## Bounded search at unnamed objects -/

-- A contradiction at any required witness makes its source impossible.
-- Otherwise only information justified along the reverse edge returns.
private def revisit (xs : List Axiom) (cs : List ClassExpr)
    (visit : List ClassExpr → List ClassExpr) : ClassExpr → List ClassExpr
  | .someValuesFrom p c =>
    let child := visit (c :: transfer xs cs (forward xs p))
    if ImpliedClash.checkAt xs 0 child then [.cls DS.nothing]
    else transfer xs child (backward xs p)
  | _ => []

private def existential : ClassExpr → Bool
  | .someValuesFrom .. => true
  | _ => false

/-- Limit both depth and branching. Each local closure uses the bounded
implication search and the global functional constraints. -/
private def visit (xs : List Axiom) : Nat → List ClassExpr → List ClassExpr
  | 0, seed => ImpliedClash.consequencesAt xs (seed ++ limits xs)
  | n+1, seed =>
    let cs := ImpliedClash.consequencesAt xs (seed ++ limits xs)
    if cs.length ≤ maxLabels ∧ (cs.filter existential).length ≤ maxExistentials then
      let returned := cs.flatMap (revisit xs cs (visit xs n))
      if returned.isEmpty then cs else ImpliedClash.consequencesAt xs (returned ++ cs)
    else cs

private theorem revisit_sound {recur : List ClassExpr → List ClassExpr}
    (safe : ∀ {y ds}, At I y ds → At I y (recur ds))
    (all : At I x cs) {c : ClassExpr} (mem : I.expr c x) :
    At I x (revisit xs cs recur c) := by
  unfold revisit
  split
  · rw [DS.Interpretation.expr] at mem
    obtain ⟨y,edge,cy⟩ := mem
    have child := safe (List.forall_mem_cons.mpr
      ⟨cy,transfer_sound sat all (forward_sound sat edge)⟩)
    dsimp only
    split
    · rename_i hit
      exact (ImpliedClash.checkAt_sound sat child hit).elim
    · exact transfer_sound sat child (backward_sound sat edge)
  · exact fun _ h => (List.not_mem_nil h).elim

private theorem visit_sound (n : Nat) (all : At I x cs) : At I x (visit xs n cs) := by
  have expanded {x : Obj} {cs} (h : At I x cs) :
      At I x (ImpliedClash.consequencesAt xs (cs ++ limits xs)) := by
    apply ImpliedClash.consequencesAt_sound sat
    intro c hc
    exact (List.mem_append.mp hc).elim (h c) (limits_sound sat x c)
  induction n generalizing x cs with
  | zero => exact expanded all
  | succ n ih =>
    have localFacts := expanded all
    rw [visit]
    dsimp only
    split <;> try exact localFacts
    split <;> try exact localFacts
    apply ImpliedClash.consequencesAt_sound sat
    intro d hd
    rcases List.mem_append.mp hd with left | right
    · obtain ⟨c,hc,mem⟩ := List.mem_flatMap.mp left
      exact revisit_sound sat (fun h => ih h) localFacts (localFacts c hc) d mem
    · exact localFacts d right

private def source : Axiom → Option ClassExpr
  | .classAssertion _ c _ => some c
  | _ => none

private def inverseAxiom : Axiom → Bool
  | .inverseObjectProperties .. => true
  | _ => false

/-- Three rounds of witness exploration followed by a local contradiction
check. The final step can use a newly derived existential alongside an
older one. No inference depends on the existence of named individuals. -/
def checkAt (xs : List Axiom) (start : List ClassExpr) : Bool :=
  ImpliedClash.checkAt xs 1 (visit xs maxDepth start)

theorem checkAt_sound (all : ∀ c ∈ cs, I.expr c x) (hit : checkAt xs cs = true) : False :=
  ImpliedClash.checkAt_sound sat (visit_sound sat maxDepth all) hit

/-- Automatic use is restricted to small closures with an explicit
inverse axiom. Each assertion is a separate nonemptiness witness. -/
def check (xs : List Axiom) : Bool :=
  xs.length ≤ maxAxioms && xs.any inverseAxiom &&
    let roots := xs.filterMap source
    roots.length ≤ maxRoots && roots.any (fun c => checkAt xs [c])

omit sat in
theorem sound (v : DS.Vocabulary D) {xs : List Axiom} (h : check xs = true) :
    ¬ DS.Satisfiable v (fun a => a ∈ xs) := by
  intro model
  obtain ⟨o,w,J,holds⟩ := (DS.satisfiable_iff_satisfied v _).mp model
  obtain ⟨c,hc,ok⟩ := List.any_eq_true.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2
  obtain ⟨a,ha,read⟩ := List.mem_filterMap.mp hc
  unfold source at read
  split at read <;> cases read
  rename_i i
  apply checkAt_sound holds (x := J.individual i) _ ok
  intro d mem
  cases List.mem_singleton.mp mem
  exact holds _ ha

#print axioms forward_sound
#print axioms backward_sound
#print axioms transfer_sound
#print axioms checkAt_sound
#print axioms sound
end L4Factoidal.OWL.InverseTransferClash
