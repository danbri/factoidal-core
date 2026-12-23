/-
A bounded propositional refutation procedure for use by OWL checkers.
The caller proves that an interpretation satisfies the generated
clauses. This module has no OWL vocabulary or interpretation rules.
-/
import Init

namespace L4Factoidal.OWL.RdfBased.ClauseCheck

abbrev Lit (α : Type) := α × Bool
abbrev Clause (α : Type) := List (Lit α)

variable {α : Type}

/-- A positive literal requires its atom and a negative literal
requires its negation. A clause needs one true literal. -/
def TrueAt (v : α → Prop) (c : Clause α) :=
  ∃ l ∈ c, (v l.1 ↔ l.2 = true)

private def shortest : Clause α → List (Clause α) → Clause α
  | best, [] => best
  | best, c :: cs => shortest (if c.length < best.length then c else best) cs

private theorem shortest_mem (best : Clause α) (cs : List (Clause α)) :
    shortest best cs ∈ best :: cs := by
  induction cs generalizing best with
  | nil => exact List.mem_cons_self
  | cons c cs ih =>
    rw [shortest]
    have hit := ih (if c.length < best.length then c else best)
    simp only [List.mem_cons] at hit ⊢
    rcases hit with eq | mem
    · rw [eq]
      split <;> simp
    · exact .inr (.inr mem)

private def flip (l : Lit α) : Lit α := (l.1,!l.2)

variable [DecidableEq α]

/-- Assign a true literal. Drop each clause containing it and remove
all occurrences of its opposite from every remaining clause. -/
private def restrict (l : Lit α) (cs : List (Clause α)) : List (Clause α) :=
  cs.filterMap fun c =>
    if l ∈ c then none else some (c.filter fun m => decide (m.1 ≠ l.1))

private theorem restrict_sat {v : α → Prop} {l : Lit α} {cs : List (Clause α)}
    (good : v l.1 ↔ l.2 = true) (sat : ∀ c ∈ cs, TrueAt v c) :
    ∀ d ∈ restrict l cs, TrueAt v d := by
  intro d mem
  obtain ⟨c,hc,kept⟩ := List.mem_filterMap.mp mem
  split at kept
  · contradiction
  rename_i absent
  obtain rfl := Option.some.inj kept
  obtain ⟨m,hm,truth⟩ := sat c hc
  refine ⟨m,List.mem_filter.mpr ⟨hm,decide_eq_true ?_⟩,truth⟩
  intro eq
  rw [eq] at truth
  have same : m = l := Prod.ext eq (Bool.eq_iff_iff.mpr (truth.symm.trans good))
  exact absent (same ▸ hm)

/-- The continuation handles a nonunit split. Each forced unit
eliminates at least its own clause, so a pass needs at most one
assignment per input clause and one final inspection. -/
private def pass (next : List (Clause α) → Bool) : Nat → List (Clause α) → Bool
  | 0, _ => false
  | _ + 1, [] => false
  | n + 1, c :: cs =>
    match shortest c cs with
    | [] => true
    | [l] => pass next n (restrict l (c :: cs))
    | l :: _ :: _ => next (restrict l (c :: cs)) && next (restrict (flip l) (c :: cs))

private theorem pass_sound {next : List (Clause α) → Bool} {v : α → Prop}
    (sound : ∀ {ds}, next ds = true → (∀ d ∈ ds, TrueAt v d) → False)
    {n : Nat} {cs : List (Clause α)} (ok : pass next n cs = true)
    (sat : ∀ c ∈ cs, TrueAt v c) : False := by
  induction n generalizing cs with
  | zero => contradiction
  | succ n ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      rw [pass] at ok
      have hit := sat _ (shortest_mem c cs)
      generalize shortest c cs = best at ok hit
      cases best with
      | nil => simp [TrueAt] at hit
      | cons l tail =>
        cases tail with
        | nil =>
          obtain ⟨m,hm,truth⟩ := hit
          obtain rfl := List.mem_singleton.mp hm
          exact ih ok (restrict_sat truth sat)
        | cons k ds =>
          obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
          by_cases good : v l.1 ↔ l.2 = true
          · exact sound left (restrict_sat good sat)
          have opposite : v (flip l).1 ↔ (flip l).2 = true := by
            by_cases hv : v l.1 <;> cases hb : l.2 <;> simp [flip,hv,hb] at good ⊢
          exact sound right (restrict_sat opposite sat)

/-- Fuel bounds nonunit decisions along each branch. Unit propagation
also runs at zero fuel. Failure may mean the budget was exhausted. -/
def refute : Nat → List (Clause α) → Bool
  | 0, cs => pass (fun _ => false) (cs.length + 1) cs
  | n + 1, cs => pass (refute n) (cs.length + 1) cs

/-- A successful check excludes every valuation satisfying all clauses.
No satisfiability claim follows from a failed check. -/
theorem refute_sound {fuel : Nat} {cs : List (Clause α)}
    (ok : refute fuel cs = true) (v : α → Prop) (sat : ∀ c ∈ cs, TrueAt v c) : False := by
  induction fuel generalizing cs with
  | zero => exact pass_sound (by intros; contradiction) ok sat
  | succ n ih => exact pass_sound ih ok sat

#print axioms refute_sound
end L4Factoidal.OWL.RdfBased.ClauseCheck
