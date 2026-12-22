/-!
A propositional search used by Direct Semantics clients.

Each clause needs at least one member satisfying a predicate. A
forbidden pair cannot have both members satisfying it. At each step
one of the two members can therefore be excluded, possibly both.
A clause with no remaining candidate closes that branch immediately.
-/

namespace L4Factoidal.OWL.DisjointClauses

variable {α : Type} [DecidableEq α]

private def closed (clauses : List (List α)) (excluded : List α) : Bool :=
  clauses.any fun cs => cs.all excluded.contains

private def search (clauses : List (List α)) : List (α × α) → List α → Bool
  | [], excluded => closed clauses excluded
  | p :: ps, excluded =>
    closed clauses excluded ||
      (search clauses ps (p.1 :: excluded) && search clauses ps (p.2 :: excluded))

private theorem closed_iff {clauses : List (List α)} {excluded : List α} :
    closed clauses excluded = true ↔ ∃ cs ∈ clauses, ∀ x ∈ cs, x ∈ excluded := by
  simp only [closed, List.any_eq_true, List.all_eq_true, List.contains_iff_mem]

/-- Search exactly decides this propositional problem. Applications to
richer languages may project only some of their constraints into it. -/
private theorem search_iff (clauses : List (List α)) (pairs : List (α × α))
    (excluded : List α) :
    search clauses pairs excluded = true ↔
      ∀ P : α → Prop, (∀ cs ∈ clauses, ∃ x ∈ cs, P x) →
        (∀ p ∈ pairs, P p.1 → P p.2 → False) → (∀ x ∈ excluded, ¬ P x) → False := by
  have cut {excluded : List α} (hit : closed clauses excluded = true)
      (P : α → Prop) (yes : ∀ cs ∈ clauses, ∃ x ∈ cs, P x)
      (out : ∀ x ∈ excluded, ¬ P x) : False := by
    obtain ⟨cs,hcs,all⟩ := closed_iff.mp hit
    obtain ⟨x,hx,px⟩ := yes cs hcs
    exact out x (all x hx) px
  induction pairs generalizing excluded with
  | nil =>
    rw [search]
    constructor
    · exact fun hit P yes _ out => cut hit P yes out
    · intro h
      apply Classical.byContradiction
      intro openBranch
      apply h (fun x => x ∉ excluded) _ (by simp) (by simp)
      intro cs hcs
      apply Classical.byContradiction
      intro none
      exact openBranch (closed_iff.mpr ⟨cs,hcs,fun x hx => Classical.byContradiction
        (fun miss => none ⟨x,hx,miss⟩)⟩)
  | cons p ps ih =>
    rw [search, Bool.or_eq_true, Bool.and_eq_true]
    constructor
    · rintro (hit | ⟨l,r⟩) P yes no out
      · exact cut hit P yes out
      have tail : ∀ q ∈ ps, P q.1 → P q.2 → False :=
        fun q hq => no q (List.mem_cons_of_mem p hq)
      by_cases hp : P p.1
      · apply (ih _).mp r P yes tail
        intro x hx
        rcases List.mem_cons.mp hx with rfl | mem
        · exact no p (by simp) hp
        · exact out x mem
      · apply (ih _).mp l P yes tail
        intro x hx
        rcases List.mem_cons.mp hx with rfl | mem
        · exact hp
        · exact out x mem
    · intro h
      right
      constructor <;> apply (ih _).mpr <;> intro P yes no out
      · apply h P yes _ (fun x hx => out x (List.mem_cons_of_mem _ hx))
        intro q hq
        rcases List.mem_cons.mp hq with rfl | mem
        · exact fun hp _ => out _ (by simp) hp
        · exact no q mem
      · apply h P yes _ (fun x hx => out x (List.mem_cons_of_mem _ hx))
        intro q hq
        rcases List.mem_cons.mp hq with rfl | mem
        · exact fun _ hp => out _ (by simp) hp
        · exact no q mem

/-- Repeated constraints need no additional branches. -/
def check (clauses : List (List α)) (pairs : List (α × α)) : Bool :=
  search clauses pairs.eraseDups []

theorem check_iff {clauses : List (List α)} {pairs : List (α × α)} :
    check clauses pairs = true ↔
      ∀ P : α → Prop, (∀ cs ∈ clauses, ∃ x ∈ cs, P x) →
        (∀ p ∈ pairs, P p.1 → P p.2 → False) → False := by
  simp only [check, search_iff, List.mem_eraseDups, List.not_mem_nil, false_implies,
    implies_true, true_implies]

theorem sound {clauses : List (List α)} {pairs : List (α × α)}
    (h : check clauses pairs = true) (P : α → Prop)
    (yes : ∀ cs ∈ clauses, ∃ x ∈ cs, P x)
    (no : ∀ p ∈ pairs, P p.1 → P p.2 → False) : False :=
  check_iff.mp h P yes no

theorem check_congr {clauses clauses' : List (List α)} {pairs pairs' : List (α × α)}
    (left : ∀ cs, cs ∈ clauses ↔ cs ∈ clauses') (right : ∀ p, p ∈ pairs ↔ p ∈ pairs') :
    check clauses pairs = check clauses' pairs' := by
  apply Bool.eq_iff_iff.mpr
  simp only [check_iff, left, right]

/-- Bound on branching in automatic clients. The search tree has at
most 2^maxPairs leaves. The bound does not limit the logic. -/
def maxPairs : Nat := 12

/-- Refuse larger problems before search. Count distinct written
pairs, so repetitions have no impact on the budget. -/
def bounded (clauses : List (List α)) (pairs : List (α × α)) : Bool :=
  decide (pairs.eraseDups.length ≤ maxPairs) && check clauses pairs

theorem bounded_sound {clauses : List (List α)} {pairs : List (α × α)}
    (h : bounded clauses pairs = true) (P : α → Prop)
    (yes : ∀ cs ∈ clauses, ∃ x ∈ cs, P x)
    (no : ∀ p ∈ pairs, P p.1 → P p.2 → False) : False :=
  sound (Bool.and_eq_true_iff.mp h).2 P yes no

private theorem unique (xs : List (α × α)) : xs.eraseDups.Nodup := by
  match xs with
  | [] => simp
  | x :: rest =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp, unique (rest.filter fun y => !y == x)⟩
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem bounded_congr {clauses clauses' : List (List α)} {pairs pairs' : List (α × α)}
    (left : ∀ cs, cs ∈ clauses ↔ cs ∈ clauses') (right : ∀ p, p ∈ pairs ↔ p ∈ pairs') :
    bounded clauses pairs = bounded clauses' pairs' := by
  have perm : pairs.eraseDups.Perm pairs'.eraseDups := by
    apply (List.perm_ext_iff_of_nodup (unique _) (unique _)).mpr
    intro p
    simp only [List.mem_eraseDups, right]
  unfold bounded
  rw [perm.length_eq, check_congr left right]

#print axioms check_iff
#print axioms sound
#print axioms check_congr
#print axioms bounded_sound
#print axioms bounded_congr

end L4Factoidal.OWL.DisjointClauses
