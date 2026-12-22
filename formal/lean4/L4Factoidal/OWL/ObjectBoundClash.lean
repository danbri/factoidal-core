/-
A sufficient inconsistency check for object cardinality assertions.
OWL 2 Direct Semantics (2012), Tables 4 and 10.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

The input enumerates a resolved axiom closure in one scope. A witness
requires asserted links, qualifying class membership when applicable,
and DifferentIndividuals evidence for every pair of distinct fillers.
-/
import L4Factoidal.OWL.DirectDistinctSuccessors
import L4Factoidal.OWL.StructuralComparison

namespace L4Factoidal.OWL.ObjectBoundClash
open Struct Struct.Structural

local instance : DecidableEq Individual := by
  intro a b
  cases a <;> cases b <;> simp <;> infer_instance

local instance : DecidableEq ObjPropExpr := by
  intro a b
  cases a <;> cases b <;> simp <;> infer_instance

private def inverse : ObjPropExpr → ObjPropExpr
  | .prop p => .inverse p
  | .inverse p => .prop p

private def target (p : ObjPropExpr) (x : Individual) : Axiom → Option Individual
  | .objectPropertyAssertion _ r a b =>
    if p = r ∧ x = a then some b
    else if inverse p = r ∧ x = b then some a else none
  | _ => none

private def qualifies (xs : List Axiom) (q : Option ClassExpr) (y : Individual) : Bool :=
  q.all fun c => sameClass c (.cls DS.thing) || xs.any fun
    | .classAssertion _ d z => decide (y = z) && sameClass c d
    | _ => false

private def successors (xs : List Axiom) (p : ObjPropExpr) (x : Individual)
    (q : Option ClassExpr) : List Individual :=
  (xs.filterMap (target p x)).eraseDups.filter (qualifies xs q)

private def group : Axiom → Option (List Individual)
  | .differentIndividuals _ is => some is
  | _ => none

private def apart (gs : List (List Individual)) (a b : Individual) : Bool :=
  decide (a ≠ b) && gs.any fun g => g.contains a && g.contains b

/-- A single inequality group can supply a subset of successors. For
separate pairwise evidence, drop any candidate known different from
fewer than n others, then verify all remaining pairs. This avoids
enumerating arbitrary subsets and can miss a smaller sufficient subset. -/
private def exceeds (gs : List (List Individual)) (n : Nat) (ys : List Individual) : Bool :=
  decide (n < ys.length) && (decide (n = 0) ||
    gs.any (fun g => decide (n < (ys.filter g.contains).length)) ||
    let zs := ys.filter fun a => decide (n ≤ (ys.filter (apart gs a)).length)
    decide (n < zs.length) && zs.all fun a => zs.all fun b => decide (a = b) || apart gs a b)

private def clash (xs : List Axiom) : Axiom → Bool
  | .classAssertion _ (.maxCard n p q) x
  | .classAssertion _ (.exactCard n p q) x =>
    exceeds (xs.filterMap group) n (successors xs p x q)
  | _ => false

/-- Failure to find a contradiction leaves satisfiability open. -/
def check (xs : List Axiom) : Bool := xs.any (clash xs)

private theorem unique (ys : List Individual) : ys.eraseDups.Nodup := by
  match ys with
  | [] => simp
  | y :: rest =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp, unique (rest.filter fun z => !z == y)⟩
termination_by ys.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem exceeds_congr {gs hs : List (List Individual)} (same : ∀ g, g ∈ gs ↔ g ∈ hs)
    (n : Nat) {ys zs : List Individual} (perm : ys.Perm zs) :
    exceeds gs n ys = exceeds hs n zs := by
  have eq : apart gs = apart hs := by
    funext a b
    apply Bool.eq_iff_iff.mpr
    simp only [apart, Bool.and_eq_true, List.any_eq_true, same]
  have size (f : Individual → Bool) := (perm.filter f).length_eq
  have mem (f : Individual → Bool) (a : Individual) : a ∈ ys.filter f ↔ a ∈ zs.filter f := (perm.filter f).mem_iff
  apply Bool.eq_iff_iff.mpr
  simp only [exceeds, eq, size, perm.length_eq, Bool.and_eq_true, Bool.or_eq_true,
    List.any_eq_true, List.all_eq_true, same, mem]

/-- Reordering or repeating axioms cannot create witnesses. -/
theorem check_congr {xs ys : List Axiom} (same : ∀ a, a ∈ xs ↔ a ∈ ys) :
    check xs = check ys := by
  have groups (g : List Individual) : g ∈ xs.filterMap group ↔ g ∈ ys.filterMap group := by
    simp only [List.mem_filterMap, same]
  have eq : qualifies xs = qualifies ys := by
    funext q a
    apply Bool.eq_iff_iff.mpr
    cases q <;> simp [qualifies, List.any_eq_true, same]
  have perm (p : ObjPropExpr) (x : Individual) (q : Option ClassExpr) :
      (successors xs p x q).Perm (successors ys p x q) := by
    unfold successors
    rw [eq]
    apply List.Perm.filter
    apply (List.perm_ext_iff_of_nodup (unique _) (unique _)).mpr
    intro a
    simp only [List.mem_eraseDups, List.mem_filterMap, same]
  have test : clash xs = clash ys := by
    funext a
    unfold clash
    split <;> first | rfl | exact exceeds_congr groups _ (perm _ _ _)
  apply Bool.eq_iff_iff.mpr
  simp only [check, test, List.any_eq_true, same]

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    {I : DS.Interpretation v Obj Data} {xs : List Axiom}
    (sat : I.Satisfies fun a => a ∈ xs)
    {p : ObjPropExpr} {q : Option ClassExpr} {x y : Individual}

include sat

private theorem successors_sound (hy : y ∈ successors xs p x q) :
    I.op p (I.individual x) (I.individual y) ∧ ∀ c ∈ q, I.expr c (I.individual y) := by
  obtain ⟨edge, qualified⟩ := List.mem_filter.mp hy
  constructor
  · obtain ⟨a, ha, h⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp edge)
    unfold target at h
    split at h <;> try contradiction
    split at h
    · rename_i eq
      obtain ⟨rfl, rfl⟩ := eq
      cases h
      exact sat _ ha
    · split at h <;> try contradiction
      rename_i eq
      obtain ⟨rfl, rfl⟩ := eq
      cases h
      cases p <;> exact sat _ ha
  · intro c hc
    subst q
    simp only [qualifies, Option.all_some, Bool.or_eq_true, List.any_eq_true] at qualified
    rcases qualified with top | ⟨a, ha, h⟩
    · rw [I.expr_congr ((sameClass_iff _ _).mp top), DS.Interpretation.expr]
      exact I.thing _
    · split at h <;> try contradiction
      simp only [Bool.and_eq_true, decide_eq_true_eq, sameClass_iff] at h
      obtain ⟨rfl, same⟩ := h
      rw [I.expr_congr same]
      exact sat _ ha

private theorem distinct {g : List Individual} (hg : g ∈ xs.filterMap group)
    {a b : Individual} (ha : a ∈ g) (hb : b ∈ g) (ne : a ≠ b) :
    I.individual a ≠ I.individual b := by
  obtain ⟨ax, mem, h⟩ := List.mem_filterMap.mp hg
  unfold group at h
  split at h <;> cases h
  exact sat _ mem a ha b hb ne

private theorem exceeds_sound {n : Nat}
    (h : exceeds (xs.filterMap group) n (successors xs p x q) = true) :
    I.expr (.minCard (n+1) p q) (I.individual x) := by
  let ys := successors xs p x q
  have nodup : ys.Nodup := (unique _).filter _
  have useSubset (zs : List Individual) (sub : zs.Sublist ys) (size : n < zs.length)
      (sep : ∀ a ∈ zs, ∀ b ∈ zs, a ≠ b → I.individual a ≠ I.individual b) :
      I.expr (.minCard (n+1) p q) (I.individual x) :=
    I.minCard_of_distinct_successors size (nodup.sublist sub) sep
      (fun _ hy => successors_sound sat (sub.subset hy))
  simp only [exceeds, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨count, (rfl | one) | ⟨size, pairs⟩⟩
  · apply useSubset (ys.take 1) (List.take_sublist ..) (by simp [ys]; omega)
    intro a ha b hb ne
    cases e : ys <;> simp [e] at ha hb
    exact (ne (ha.trans hb.symm)).elim
  · obtain ⟨g, hg, size⟩ := List.any_eq_true.mp one
    apply useSubset (ys.filter g.contains) List.filter_sublist (of_decide_eq_true size)
    intro a ha b hb
    exact distinct sat hg (List.contains_iff_mem.mp (List.mem_filter.mp ha).2)
      (List.contains_iff_mem.mp (List.mem_filter.mp hb).2)
  · apply useSubset _ List.filter_sublist size
    intro a ha b hb ne
    have hit := List.all_eq_true.mp (List.all_eq_true.mp pairs a ha) b hb
    simp only [apart, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ne,
      false_or, List.any_eq_true, List.contains_iff_mem] at hit
    obtain ⟨_, g, hg, first, second⟩ := hit
    exact distinct sat hg first second ne

omit sat in
theorem sound (v : DS.Vocabulary D) {xs : List Axiom} (h : check xs = true) :
    ¬ DS.Satisfiable v (fun a => a ∈ xs) := by
  intro model
  obtain ⟨U, W, J, sat⟩ := (DS.satisfiable_iff_satisfied v _).mp model
  obtain ⟨a, ha, hit⟩ := List.any_eq_true.mp h
  unfold clash at hit
  split at hit <;> try contradiction
  · exact J.incompatible_bounds (Nat.lt_succ_self _) (exceeds_sound sat hit) (sat _ ha)
  · exact J.incompatible_bounds (Nat.lt_succ_self _) (exceeds_sound sat hit)
      ((J.exact_iff_bounds ..).mp (sat _ ha)).2

#print axioms check_congr
#print axioms sound

end L4Factoidal.OWL.ObjectBoundClash
