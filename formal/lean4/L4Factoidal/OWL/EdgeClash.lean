/-
A sufficient inconsistency test for existential restrictions under
OWL 2 Direct Semantics (2012), Tables 4, 5, 6 and 10.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

An asserted edge and a qualifying target justify membership in an
existential restriction. Follow an inclusion or class equivalence to
a class explicitly denied at that subject. Every axiom uses the same
assignment of individuals. Different names may denote the same object.
-/
import L4Factoidal.OWL.DirectImplications
import L4Factoidal.OWL.StructuralComparison

namespace L4Factoidal.OWL.EdgeClash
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

-- If a and b are inverses, a subject of a is an object of b.
private def translate (p a b : ObjPropExpr) : List ObjPropExpr :=
  if p = a then [inverse b] else if p = inverse a then [b] else []

private def alternatives (p : ObjPropExpr) : Axiom → List ObjPropExpr
  | .inverseObjectProperties _ a b => translate p a b ++ translate p b a
  | _ => []

private def target (p : ObjPropExpr) (x : Individual) : Axiom → Option Individual
  | .objectPropertyAssertion _ q a b =>
    if p = q ∧ x = a then some b
    else if p = inverse q ∧ x = b then some a else none
  | _ => none

private def qualifies (xs : List Axiom) (c : ClassExpr) (y : Individual) : Bool :=
  sameClass c (.cls DS.thing) || xs.any fun
    | .classAssertion _ d z => decide (y = z) && sameClass c d
    | _ => false

private def witnessed (xs : List Axiom) (x : Individual) : ClassExpr → Bool
  | .someValuesFrom p c =>
    (p :: xs.flatMap (alternatives p)).any fun q =>
      (xs.filterMap (target q x)).any (qualifies xs c)
  | _ => false

private def implies (xs : List Axiom) (x : Individual) (c : ClassExpr) : Axiom → Bool
  | .subClassOf _ a b => sameClass c b && witnessed xs x a
  | .equivalentClasses _ cs => cs.any (sameClass c) && cs.any (witnessed xs x)
  | _ => false

private def clash (xs : List Axiom) : Axiom → Bool
  | .classAssertion _ (.complement c) x =>
    witnessed xs x c || xs.any (implies xs x c)
  | _ => false

/-- The input presents one resolved axiom closure. Failure leaves consistency open. -/
def check (xs : List Axiom) : Bool := xs.any (clash xs)

theorem check_congr {xs ys : List Axiom} (same : ∀ a, a ∈ xs ↔ a ∈ ys) :
    check xs = check ys := by
  have q : qualifies xs = qualifies ys := by
    funext c y
    rw [Bool.eq_iff_iff]
    simp only [qualifies, Bool.or_eq_true, List.any_eq_true, same]
  have w : witnessed xs = witnessed ys := by
    funext x c
    unfold witnessed
    split
    · rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true, List.mem_cons, List.mem_filterMap, List.mem_flatMap, same, q]
    · rfl
  have im : implies xs = implies ys := by
    funext x c a
    unfold implies
    split <;> first | rfl | simp only [w]
  have cl : clash xs = clash ys := by
    funext a
    unfold clash
    split
    · rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, List.any_eq_true, same, im, w]
    · rfl
  rw [Bool.eq_iff_iff]
  simp only [check, List.any_eq_true, same, cl]

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    {I : DS.Interpretation v Obj Data} {p q : ObjPropExpr}
    {x y : Individual} {c : ClassExpr} {xs : List Axiom}

private theorem flip (I : DS.Interpretation v Obj Data) (p : ObjPropExpr) (s t : Obj) :
    I.op (inverse p) s t ↔ I.op p t s := by
  cases p <;> rfl

private theorem translate_sound {a b : ObjPropExpr}
    (inv : ∀ s t, I.op a s t ↔ I.op b t s)
    (mem : q ∈ translate p a b) {s t : Obj} (edge : I.op q s t) : I.op p s t := by
  unfold translate at mem
  split at mem
  · cases List.mem_singleton.mp mem
    subst_vars
    exact (inv _ _).mpr ((flip I ..).mp edge)
  · split at mem
    · cases List.mem_singleton.mp mem
      subst_vars
      exact (flip I ..).mpr ((inv _ _).mpr edge)
    · contradiction

variable (sat : I.Satisfies fun a => a ∈ xs)
include sat

private theorem alternatives_sound (mem : q ∈ p :: xs.flatMap (alternatives p))
    {s t : Obj} (edge : I.op q s t) : I.op p s t := by
  rcases List.mem_cons.mp mem with rfl | via
  · exact edge
  obtain ⟨ax,ha,hit⟩ := List.mem_flatMap.mp via
  unfold alternatives at hit
  split at hit
  · rcases List.mem_append.mp hit with left | right
    · exact translate_sound (sat _ ha) left edge
    · exact translate_sound (fun s t => (sat _ ha t s).symm) right edge
  · contradiction

private theorem target_sound (mem : y ∈ xs.filterMap (target p x)) :
    I.op p (I.individual x) (I.individual y) := by
  obtain ⟨ax,ha,hit⟩ := List.mem_filterMap.mp mem
  unfold target at hit
  split at hit <;> try contradiction
  split at hit
  · rename_i eq
    obtain ⟨rfl,rfl⟩ := eq
    cases hit
    exact sat _ ha
  · split at hit <;> try contradiction
    rename_i eq
    obtain ⟨rfl,rfl⟩ := eq
    cases hit
    exact (flip I ..).mpr (sat _ ha)

private theorem qualifies_sound (h : qualifies xs c y = true) :
    I.expr c (I.individual y) := by
  simp only [qualifies, Bool.or_eq_true, sameClass_iff, List.any_eq_true] at h
  rcases h with top | ⟨a,ha,hit⟩
  · rw [I.expr_congr top, DS.Interpretation.expr]
    exact I.thing _
  · split at hit <;> try contradiction
    simp only [Bool.and_eq_true, decide_eq_true_eq, sameClass_iff] at hit
    rw [I.expr_congr hit.2, hit.1]
    exact sat _ ha

private theorem witnessed_sound (h : witnessed xs x c = true) :
    I.expr c (I.individual x) := by
  unfold witnessed at h
  split at h
  · obtain ⟨q,hq,hit⟩ := List.any_eq_true.mp h
    obtain ⟨y,hy,ok⟩ := List.any_eq_true.mp hit
    rw [DS.Interpretation.expr]
    exact ⟨I.individual y, alternatives_sound sat hq (target_sound sat hy), qualifies_sound sat ok⟩
  · contradiction

private theorem implies_sound {a : Axiom} (mem : a ∈ xs) (h : implies xs x c a = true) :
    I.expr c (I.individual x) := by
  unfold implies at h
  split at h
  · obtain ⟨eq,hit⟩ := Bool.and_eq_true_iff.mp h
    rw [I.expr_congr ((sameClass_iff ..).mp eq)]
    exact (DS.Implies.sub mem).preserves sat (witnessed_sound sat hit)
  · simp only [Bool.and_eq_true, List.any_eq_true, sameClass_iff] at h
    obtain ⟨⟨b,hb,eq⟩, d,hd,hit⟩ := h
    rw [I.expr_congr eq]
    exact (DS.Implies.equivalent mem hd hb).preserves sat (witnessed_sound sat hit)
  · contradiction

omit sat in
theorem sound (v : DS.Vocabulary D) {xs : List Axiom} (h : check xs = true) :
    ¬ DS.Satisfiable v (fun a => a ∈ xs) := by
  intro model
  obtain ⟨U,W,J,sat⟩ := (DS.satisfiable_iff_satisfied v _).mp model
  obtain ⟨a,mem,hit⟩ := List.any_eq_true.mp h
  unfold clash at hit
  split at hit
  · have denied := sat _ mem
    rw [DS.Interpretation.holds, DS.Interpretation.expr] at denied
    apply denied
    rcases Bool.or_eq_true_iff.mp hit with direct | via
    · exact witnessed_sound sat direct
    · obtain ⟨ax,ha,ok⟩ := List.any_eq_true.mp via
      exact implies_sound sat ha ok
  · contradiction

#print axioms check_congr
#print axioms sound
end L4Factoidal.OWL.EdgeClash
