/-
OWL 2 Profiles, second edition, §2.2.6.
https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/#Global_Restrictions

The executable EL range check follows inclusions between two named
object properties in the supplied axiom closure. This proves the exact
reachability criterion for that traversal, allowing cycles, repeated
edges and isolated starting properties.
-/
import L4Factoidal.OWL.Profiles

namespace L4Factoidal.OWL.Profiles
open Struct L4Factoidal.RDF

section Reach
variable (subs : List (String × String)) (p : String)

private theorem loop_succ (n : Nat) (ps : List String) :
    supersLoop subs (n+1) ps = supersStep subs (supersLoop subs n ps) := by
  induction n generalizing ps with
  | zero => rfl
  | succ n ih => exact ih (supersStep subs ps)

private theorem reaches_succ (n : Nat) (q : String) :
    q ∈ supersOf subs p (n+1) ↔
      q ∈ supersOf subs p n ∨ ∃ a, (a,q) ∈ subs ∧ a ∈ supersOf subs p n := by
  unfold supersOf
  rw [loop_succ, supersStep, List.mem_eraseDups, List.mem_append, List.mem_map]
  apply or_congr_right
  constructor
  · rintro ⟨⟨a,b⟩, mem, eq⟩
    change b = q at eq
    subst b
    obtain ⟨edge, hit⟩ := List.mem_filter.mp mem
    exact ⟨a, edge, List.contains_iff_mem.mp hit⟩
  · rintro ⟨a, edge, hit⟩
    exact ⟨(a,q), List.mem_filter.mpr ⟨edge, List.contains_iff_mem.mpr hit⟩, rfl⟩

private theorem retained (n : Nat) : supersOf subs p n ⊆ supersOf subs p (n+1) :=
  fun q hq => (reaches_succ subs p n q).mpr (.inl hq)

private theorem seed (n : Nat) : p ∈ supersOf subs p n := by
  induction n with
  | zero => exact List.mem_cons_self ..
  | succ n ih => exact retained subs p n ih

/-- Any predicate true of the start and preserved by a stated
inclusion holds at every reached property. -/
private theorem invariant (P : String → Prop) (start : P p)
    (step : ∀ a b, (a,b) ∈ subs → P a → P b)
    (n : Nat) (q : String) (h : q ∈ supersOf subs p n) : P q := by
  induction n generalizing q with
  | zero =>
    have eq : q = p := List.mem_singleton.mp h
    exact eq.symm ▸ start
  | succ n ih =>
    rcases (reaches_succ subs p n q).mp h with old | ⟨a, edge, ha⟩
    · exact ih _ old
    · exact step a q edge (ih a ha)

/-- Each property first reached on step n+1 has a predecessor first
reached on step n. Tracing those steps back produces n+2 distinct
properties even if other paths go round cycles. -/
private theorem fresh (n : Nat) (q : String)
    (arrived : q ∈ supersOf subs p (n+1)) (new : q ∉ supersOf subs p n) :
    ∃ xs : List String, xs.Nodup ∧ xs.length = n+2 ∧ xs ⊆ supersOf subs p (n+1) := by
  induction n generalizing q with
  | zero =>
    refine ⟨[q,p], List.nodup_cons.mpr ⟨new, by simp⟩, rfl, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | tail
    · exact arrived
    · exact retained subs p 0 tail
  | succ n ih =>
    obtain ⟨a, edge, reached⟩ :=
      ((reaches_succ subs p (n+1) q).mp arrived).resolve_left new
    have later : a ∉ supersOf subs p n := fun earlier =>
      new ((reaches_succ subs p n q).mpr (.inr ⟨a, edge, earlier⟩))
    obtain ⟨xs, nd, len, within⟩ := ih a reached later
    refine ⟨q :: xs, List.nodup_cons.mpr ⟨fun mem => new (within mem), nd⟩, ?_, ?_⟩
    · rw [List.length_cons, len]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | tail
      · exact arrived
      · exact retained subs p (n+1) (within tail)

/-- The start and one target per inclusion cover every possible
result. Hence a new property after the stated bound is impossible. -/
private theorem saturated (n : Nat) (bound : subs.length ≤ n) :
    supersOf subs p (n+1) ⊆ supersOf subs p n := by
  intro q arrived
  by_cases old : q ∈ supersOf subs p n
  · exact old
  obtain ⟨xs, nd, len, within⟩ := fresh subs p n q arrived old
  have cover : xs ⊆ p :: subs.map Prod.snd := by
    intro x hx
    refine invariant subs p (fun y => y ∈ p :: subs.map Prod.snd) (List.mem_cons_self ..)
      ?_ (n+1) x (within hx)
    exact fun a b edge _ => List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨(a,b), edge, rfl⟩))
  have tooMany := nd.length_le_of_subset cover
  rw [len, List.length_cons, List.length_map] at tooMany
  omega

/-- Any iteration count at least the number of input edges computes
the least reflexive, inclusion-closed set of properties above p. -/
theorem supersOf_iff_of_length (n : Nat) (bound : subs.length ≤ n) (q : String) :
    q ∈ supersOf subs p n ↔
      ∀ P : String → Prop, P p → (∀ a b, (a,b) ∈ subs → P a → P b) → P q := by
  constructor
  · exact fun reached P start step => invariant subs p P start step n q reached
  · intro universal
    apply universal (fun x => x ∈ supersOf subs p n) (seed subs p n)
    intro a b edge ha
    exact saturated subs p n bound ((reaches_succ subs p n b).mpr (.inr ⟨a, edge, ha⟩))

end Reach

/-- The number of supplied axioms is always sufficient since each
axiom contributes at most one named-property inclusion. -/
theorem supersOf_iff (axs : List Axiom) (p q : String) :
    q ∈ supersOf (simpleSubProps axs) p axs.length ↔
      ∀ P : String → Prop, P p →
        (∀ a b, (a,b) ∈ simpleSubProps axs → P a → P b) → P q :=
  supersOf_iff_of_length _ _ _ (List.length_filterMap_le _ _) _

#print axioms supersOf_iff_of_length
#print axioms supersOf_iff

namespace ReachTests

private def a : WfIri := ⟨"urn:a", rfl⟩
private def b : WfIri := ⟨"urn:b", rfl⟩
private def c : WfIri := ⟨"urn:c", rfl⟩
private def d : WfIri := ⟨"urn:d", rfl⟩
private def edge (x y : WfIri) : Axiom :=
  .subObjectPropertyOf [] (.single (.prop x)) (.prop y)

private def result (axs : List Axiom) (p : WfIri) :=
  supersOf (simpleSubProps axs) p.val axs.length

-- A reversed presentation of a three-edge path still needs three
-- steps. Two steps would give a false negative on the last target.
private def path := [edge c d, edge b c, edge a b]
example : d.val ∈ result path a ∧ d.val ∉ supersOf (simpleSubProps path) a.val 2 := by
  decide +kernel

-- A cycle and a repeated inclusion cannot introduce an unrelated
-- target. A vertex with no outgoing edge always reaches itself.
private def cycle := [edge b c, edge c a, edge a b, edge a b]
example : a.val ∈ result cycle b ∧ b.val ∈ result cycle b ∧ c.val ∈ result cycle b ∧
    d.val ∉ result cycle b ∧ d.val ∈ result [] d := by decide +kernel
example : a.val ∉ result path d := by decide +kernel

-- A property chain is not an inclusion of any one chain element.
example : d.val ∉ result
    [.subObjectPropertyOf [] (.chain [.prop a, .prop b]) (.prop d)] a := by
  decide +kernel

end ReachTests
end L4Factoidal.OWL.Profiles
