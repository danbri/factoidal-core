/-
A sufficient inconsistency check for OWL 2 Direct Semantics Tables 4,
5 and 10. For one subject, ask which individuals denote that subject.
Each ObjectOneOf assertion requires at least one match. An explicit or
derived inequality forbids two matches at once. No other names are
assumed to denote different objects.
-/
import L4Factoidal.OWL.DirectNominalClauses
import L4Factoidal.OWL.DirectExpressionLaws
import L4Factoidal.OWL.StructuralComparison
import L4Factoidal.OWL.DisjointClauses

namespace L4Factoidal.OWL.NominalClauseClash
open Struct Struct.Structural

local instance : DecidableEq Individual := by
  intro i j
  cases i <;> cases j <;> simp <;> infer_instance

private abbrev Pair := Individual × Individual

private def pair (is : List Individual) : Option Pair :=
  match is.eraseDups with
  | [a,b] => some (a,b)
  | _ => none

private def nominal : ClassExpr → Option Pair
  | .oneOf is => pair is
  | _ => none

private def distinct (xs : List Axiom) (a b : Individual) : Bool :=
  decide (a ≠ b) && xs.any fun
    | .differentIndividuals _ is => decide (a ∈ is ∧ b ∈ is)
    | _ => false

private def two (xs : List Axiom) : ClassExpr → Bool
  | .oneOf is => is.any fun a => is.any (distinct xs a)
  | _ => false

-- A class containing an enumeration with two different denotations.
private def large (xs : List Axiom) (c : ClassExpr) : Bool :=
  xs.any fun
    | .subClassOf _ d e => sameClass c e && two xs d
    | .equivalentClasses _ cs => cs.any (sameClass c) && cs.any (two xs)
    | _ => false

-- Conversely a binary enumeration covering such a class must be separated.
private def constraints (xs : List Axiom) : Axiom → List Pair
  | .differentIndividuals _ is => (pair is).toList
  | .subClassOf _ c (.oneOf is) => if large xs c then (pair is).toList else []
  | .equivalentClasses _ cs =>
    let ps := cs.filterMap nominal
    if !ps.isEmpty && cs.any (large xs) then ps else []
  | _ => []

private def subject : Axiom → Option Individual
  | .classAssertion _ (.oneOf _) i => some i
  | _ => none

private def clause (i : Individual) : Axiom → Option (List Individual)
  | .classAssertion _ (.oneOf is) j => if i = j then some is else none
  | _ => none

/-- The input enumerates a resolved axiom closure. Search at most
twelve distinct pair constraints. Failure is inconclusive. -/
def check (xs : List Axiom) : Bool :=
  let subjects := (xs.filterMap subject).eraseDups
  if subjects.isEmpty then false else
    let pairs := xs.flatMap (constraints xs)
    subjects.any fun i => DisjointClauses.bounded (xs.filterMap (clause i)) pairs

theorem check_congr {xs ys : List Axiom} (same : ∀ a, a ∈ xs ↔ a ∈ ys) :
    check xs = check ys := by
  have diff : distinct xs = distinct ys := by
    funext i j
    apply Bool.eq_iff_iff.mpr
    simp only [distinct, Bool.and_eq_true, List.any_eq_true, same]
  have both : two xs = two ys := by
    funext c
    unfold two
    split <;> first | rfl | simp only [diff]
  have big : large xs = large ys := by
    funext c
    apply Bool.eq_iff_iff.mpr
    simp only [large, both, List.any_eq_true, same]
  have cs : constraints xs = constraints ys := by
    funext a
    unfold constraints
    split <;> first | rfl | simp only [big]
  have test (i : Individual) : DisjointClauses.bounded (xs.filterMap (clause i))
      (xs.flatMap (constraints xs)) = DisjointClauses.bounded (ys.filterMap (clause i))
      (ys.flatMap (constraints ys)) := by
    apply DisjointClauses.bounded_congr
    · intro zs
      simp only [List.mem_filterMap, same]
    · intro p
      simp only [List.mem_flatMap, cs, same]
  have empty : (xs.filterMap subject).eraseDups.isEmpty = (ys.filterMap subject).eraseDups.isEmpty := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem, List.mem_eraseDups,
      List.mem_filterMap, same]
  apply Bool.eq_iff_iff.mpr
  simp only [check, empty, apply_ite (· = true), List.any_eq_true,
    test, List.mem_eraseDups, List.mem_filterMap, same]

private theorem unique (xs : List Individual) : xs.eraseDups.Nodup := by
  match xs with
  | [] => simp
  | x :: rest =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp, unique (rest.filter fun y => !y == x)⟩
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem pair_members {is : List Individual} {p : Pair} (h : pair is = some p) :
    p.1 ∈ is ∧ p.2 ∈ is ∧ p.1 ≠ p.2 ∧ ∀ i ∈ is, i = p.1 ∨ i = p.2 := by
  unfold pair at h
  split at h <;> try contradiction
  rename_i a b eq
  cases h
  have nd := unique is
  rw [eq] at nd
  simp only [← List.mem_eraseDups (l := is), eq, List.mem_cons, List.not_mem_nil, or_false]
  simp_all

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    {I : DS.Interpretation v Obj Data} {xs : List Axiom}
    (sat : I.Satisfies fun a => a ∈ xs)

include sat in
private theorem distinct_sound {a b : Individual} (h : distinct xs a b = true) :
    I.individual a ≠ I.individual b := by
  simp only [distinct, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  obtain ⟨ne, ax, ha, hit⟩ := h
  split at hit <;> try contradiction
  obtain ⟨left, right⟩ := of_decide_eq_true hit
  exact sat _ ha a left b right ne

include sat in
private theorem two_sound {c d : ClassExpr} (h : two xs d = true)
    (sub : ∀ x, I.expr d x → I.expr c x) : Direct.AtLeast 2 (I.expr c) := by
  unfold two at h
  split at h <;> try contradiction
  simp only [List.any_eq_true] at h
  obtain ⟨a, ha, b, hb, apart⟩ := h
  exact I.two_of_distinct_nominals ha hb (distinct_sound sat apart) sub

include sat in
private theorem large_sound {c : ClassExpr} (h : large xs c = true) :
    Direct.AtLeast 2 (I.expr c) := by
  obtain ⟨ax, ha, hit⟩ := List.any_eq_true.mp h
  split at hit
  · obtain ⟨same, both⟩ := Bool.and_eq_true_iff.mp hit
    rw [I.expr_congr ((sameClass_iff ..).mp same)]
    exact two_sound sat both (sat _ ha)
  · simp only [Bool.and_eq_true, List.any_eq_true] at hit
    obtain ⟨⟨e, he, same⟩, d, hd, both⟩ := hit
    rw [I.expr_congr ((sameClass_iff ..).mp same)]
    exact two_sound sat both (fun x => (sat _ ha d hd e he x).mp)
  · contradiction

include sat in
private theorem constraint_sound {p : Pair} (h : p ∈ xs.flatMap (constraints xs)) :
    I.individual p.1 ≠ I.individual p.2 := by
  obtain ⟨ax, ha, hit⟩ := List.mem_flatMap.mp h
  unfold constraints at hit
  split at hit
  · obtain ⟨l,r,ne,_⟩ := pair_members (Option.mem_toList.mp hit)
    exact sat _ ha _ l _ r ne
  · split at hit <;> try contradiction
    rename_i big
    have mem := pair_members (Option.mem_toList.mp hit)
    exact I.distinct_of_nominal_cover (large_sound sat big) (sat _ ha) mem.2.2.2
  · dsimp only at hit
    split at hit <;> try contradiction
    rename_i ok
    obtain ⟨c,hc,big⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp ok).2
    obtain ⟨d,hd,pairHit⟩ := List.mem_filterMap.mp hit
    unfold nominal at pairHit
    split at pairHit <;> try contradiction
    exact I.distinct_of_nominal_cover (large_sound sat big)
      (fun x => (sat _ ha c hc _ hd x).mp) (pair_members pairHit).2.2.2
  · contradiction

theorem sound (v : DS.Vocabulary D) {xs : List Axiom} (h : check xs = true) :
    ¬ DS.Satisfiable v (fun a => a ∈ xs) := by
  intro model
  obtain ⟨U, W, J, sat⟩ := (DS.satisfiable_iff_satisfied v _).mp model
  unfold check at h
  dsimp only at h
  split at h <;> try contradiction
  obtain ⟨i, _, test⟩ := List.any_eq_true.mp h
  apply DisjointClauses.bounded_sound test (fun x => J.individual x = J.individual i)
  · intro is mem
    obtain ⟨ax, ha, hit⟩ := List.mem_filterMap.mp mem
    unfold clause at hit
    split at hit <;> try contradiction
    split at hit <;> try contradiction
    subst_vars
    cases hit
    have fact := sat _ ha
    rwa [DS.Interpretation.holds, DS.Interpretation.expr] at fact
  · intro p hp left right
    exact constraint_sound sat hp (left.trans right.symm)

#print axioms check_congr
#print axioms sound

end L4Factoidal.OWL.NominalClauseClash
