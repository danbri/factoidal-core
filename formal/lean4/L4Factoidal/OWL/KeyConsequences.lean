/-
A sufficient test for OWL 2 Direct Semantics consequences of HasKey.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/#Keys

Table 9 applies only to NAMED subjects and shared NAMED object values.
We look for explicit witnesses in the supplied axiom closure. The class
must be owl:Thing or a named class asserted on both subjects. The search
uses forward properties and structurally identical data literals.
-/
import L4Factoidal.OWL.DirectModels

namespace L4Factoidal.OWL.KeyConsequences
open L4Factoidal.RDF Struct

private def member (xs : List Axiom) (c a : WfIri) : Bool :=
  c == DS.thing || xs.any fun
    | .classAssertion _ (.cls d) (.named i) => d == c && i == a
    | _ => false

private def commonObject (xs : List Axiom) (a b : WfIri) : ObjPropExpr → Bool
  | .inverse _ => false
  | .prop p => xs.any fun
    | .objectPropertyAssertion _ (.prop q) (.named i) (.named x) =>
      q == p && i == a && xs.any fun
        | .objectPropertyAssertion _ (.prop r) (.named j) (.named y) =>
          r == p && j == b && x == y
        | _ => false
    | _ => false

private def commonData (xs : List Axiom) (a b p : WfIri) : Bool :=
  xs.any fun
    | .dataPropertyAssertion _ q (.named i) l =>
      q == p && i == a && xs.any fun
        | .dataPropertyAssertion _ r (.named j) m =>
          r == p && j == b && Structural.literalId l == Structural.literalId m
        | _ => false
    | _ => false

/-- One common value per property is enough. The values can be different
for different properties and there can be other, unshared values. -/
private def matchesKey (xs : List Axiom) (a b : WfIri) : Bool :=
  xs.any fun
    | .hasKey _ (.cls c) ps ds =>
      !(ps.isEmpty && ds.isEmpty) && member xs c a && member xs c b &&
        ps.all (commonObject xs a b) && ds.all (commonData xs a b)
    | _ => false

private def supported (xs : List Axiom) : Axiom → Bool
  | .declaration .. => true
  | .sameIndividual _ is =>
    is.all fun i => is.all fun j => match i, j with
      | .named a, .named b => a == b || matchesKey xs a b
      | _, _ => false
  | _ => false

/-- A positive test certifies all supplied SameIndividual axioms. -/
def check (xs ys : List Axiom) : Bool := ys.all (supported xs)

/-- A positive test identifies a key that contradicts a pair in
DifferentIndividuals. Neither test draws conclusions from failure. -/
def clash (xs : List Axiom) : Bool :=
  xs.any fun
    | .differentIndividuals _ is =>
      is.any fun i => is.any fun j => match i, j with
        | .named a, .named b => a != b && matchesKey xs a b
        | _, _ => false
    | _ => false

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    {I : DS.Interpretation v Obj Data} {xs : List Axiom}
    (scope : ∀ a ∈ xs, DS.Scope.axiom v a) (sat : ∀ a ∈ xs, I.holds a)

include sat in
private theorem member_sound {c a : WfIri} (h : member xs c a = true) :
    I.expr (.cls c) (I.named a) := by
  rcases Bool.or_eq_true_iff.mp h with top | fact
  · rw [DS.Interpretation.expr, eq_of_beq top]
    exact I.thing _
  obtain ⟨f, hf, h⟩ := List.any_eq_true.mp fact
  have hsat := sat f hf
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hsat
  · contradiction

section
include scope sat

private theorem object_sound {a b : WfIri} {p : ObjPropExpr}
    (h : commonObject xs a b p = true) :
    I.isNamed (I.named a) ∧ I.isNamed (I.named b) ∧
      ∃ z, I.op p (I.named a) z ∧ I.op p (I.named b) z ∧ I.isNamed z := by
  cases p with
  | inverse _ => contradiction
  | prop p =>
    obtain ⟨e, he, left⟩ := List.any_eq_true.mp h
    have le := sat e he
    have se := scope e he
    split at left
    · simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at left
      obtain ⟨⟨rfl, rfl⟩, f, hf, right⟩ := left
      have rt := sat f hf
      have sf := scope f hf
      split at right
      · simp only [Bool.and_eq_true, beq_iff_eq] at right
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := right
        exact ⟨I.named_mem _ se.2.1, I.named_mem _ sf.2.1,
          _, le, rt, I.named_mem _ se.2.2⟩
      · contradiction
    · contradiction

private theorem data_sound {a b p : WfIri} (h : commonData xs a b p = true) :
    I.isNamed (I.named a) ∧ I.isNamed (I.named b) ∧
      ∃ z, I.dp p (I.named a) z ∧ I.dp p (I.named b) z := by
  obtain ⟨e, he, left⟩ := List.any_eq_true.mp h
  have le := sat e he
  have se := scope e he
  split at left
  · simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at left
    obtain ⟨⟨rfl, rfl⟩, f, hf, right⟩ := left
    have rt := sat f hf
    have sf := scope f hf
    split at right
    · simp only [Bool.and_eq_true, beq_iff_eq] at right
      obtain ⟨⟨rfl, rfl⟩, same⟩ := right
      have lit := I.literal_congr (congrArg Prod.fst same)
      refine ⟨I.named_mem _ se.2.1, I.named_mem _ sf.2.1, _, le, ?_⟩
      simpa only [DS.Interpretation.holds, DS.Interpretation.individual, lit] using rt
    · contradiction
  · contradiction

private theorem matches_sound {a b : WfIri} (h : matchesKey xs a b = true) :
    I.named a = I.named b := by
  obtain ⟨k, hk, h⟩ := List.any_eq_true.mp h
  have key := sat k hk
  split at h
  · rename_i _ c ps ds
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨nonempty, left⟩, right⟩, ho⟩, hd⟩ := h
    have named : I.isNamed (I.named a) ∧ I.isNamed (I.named b) := by
      cases ps with
      | cons p _ =>
        have pair := object_sound scope sat (ho p (by simp))
        exact ⟨pair.1, pair.2.1⟩
      | nil =>
        cases ds with
        | nil => contradiction
        | cons d _ =>
          have pair := data_sound scope sat (hd d (by simp))
          exact ⟨pair.1, pair.2.1⟩
    exact key _ _ (member_sound sat left) named.1 (member_sound sat right) named.2
      (fun p hp => (object_sound scope sat (ho p hp)).2.2)
      (fun p hp => (data_sound scope sat (hd p hp)).2.2)
  · contradiction

end

theorem sound (v : DS.Vocabulary D) {xs ys : List Axiom}
    (scope : ∀ a ∈ xs, DS.Scope.axiom v a) (h : check xs ys = true) :
    DS.Entails v (fun a => a ∈ xs) (fun a => a ∈ ys) := by
  apply (DS.entails_iff_satisfaction v _ _).mpr
  intro o d I sat
  apply I.satisfies_model
  intro g hg
  have goal := List.all_eq_true.mp h g hg
  unfold supported at goal
  split at goal
  · trivial
  · intro i hi j hj
    have pair := List.all_eq_true.mp (List.all_eq_true.mp goal i hi) j hj
    split at pair
    · rcases Bool.or_eq_true_iff.mp pair with eq | hkey
      · exact congrArg I.named (eq_of_beq eq)
      · exact matches_sound scope sat hkey
    · contradiction
  · contradiction

theorem clash_sound (v : DS.Vocabulary D) {xs : List Axiom}
    (scope : ∀ a ∈ xs, DS.Scope.axiom v a) (h : clash xs = true) :
    ¬ DS.Satisfiable v (fun a => a ∈ xs) := by
  rw [DS.satisfiable_iff_satisfied]
  rintro ⟨o, d, I, sat⟩
  obtain ⟨g, hg, goal⟩ := List.any_eq_true.mp h
  have diff := sat g hg
  split at goal
  · simp only [List.any_eq_true] at goal
    obtain ⟨i, hi, j, hj, pair⟩ := goal
    split at pair
    · simp only [Bool.and_eq_true, bne_iff_ne] at pair
      exact diff _ hi _ hj (fun e => pair.1 (Individual.named.inj e))
        (matches_sound scope sat pair.2)
    · contradiction
  · contradiction

#print axioms sound
#print axioms clash_sound

namespace Tests
private def c : WfIri := ⟨"urn:C", rfl⟩
private def p : WfIri := ⟨"urn:p", rfl⟩
private def q : WfIri := ⟨"urn:q", rfl⟩
private def d : WfIri := ⟨"urn:d", rfl⟩
private def f : WfIri := ⟨"urn:f", rfl⟩
private def a : Individual := .named ⟨"urn:a", rfl⟩
private def b : Individual := .named ⟨"urn:b", rfl⟩
private def x : Individual := .named ⟨"urn:x", rfl⟩
private def y : Individual := .named ⟨"urn:y", rfl⟩
private def typed := Axiom.classAssertion [] (.cls c)
private def edge (r : WfIri) := Axiom.objectPropertyAssertion [] (.prop r)
private def dataAt (r : WfIri) (i : Individual) (s : String) :=
  Axiom.dataPropertyAssertion [] r i (Literal.string s)
private def goal := Axiom.sameIndividual [] [a, b]
private def diff := Axiom.differentIndividuals [] [b, a]
private def key := Axiom.hasKey [] (.cls DS.thing) [] [d]
private def shared := [dataAt d a "v", dataAt d b "v"]

#guard check (key :: shared) [goal]
#guard !clash (key :: shared)
#guard clash (diff :: key :: shared)
#guard !clash (diff :: shared)
#guard !check [key, dataAt d a "v", dataAt d b "w"] [goal]
#guard !check [key, dataAt d a "v", dataAt f b "v"] [goal]
#guard !check [.hasKey [] (.cls DS.thing) [] []] [goal]

private def classKey := Axiom.hasKey [] (.cls c) [] [d]
#guard check (classKey :: typed a :: typed b :: shared) [goal]
#guard !check (classKey :: typed a :: shared) [goal]
#guard !clash (diff :: classKey :: typed b :: shared)

private def objectKey := Axiom.hasKey [] (.cls DS.thing) [.prop p] []
#guard check [objectKey, edge p a x, edge p b x] [goal]
#guard !check [objectKey, edge p a (.anon "u"), edge p b (.anon "u")] [goal]
#guard !check [objectKey, edge p a x, edge p b y] [goal]

private def mixed := Axiom.hasKey [] (.cls c) [.prop p, .prop q] [d, f]
private def base := mixed :: typed a :: typed b :: edge p a x :: edge p b x ::
  edge q a y :: dataAt f a "w" :: dataAt f b "extra" :: shared

#guard !check (edge q b y :: base) [goal]
#guard !check (dataAt f b "w" :: base) [goal]
#guard check (edge q b y :: dataAt f b "w" :: base) [goal]
#guard clash (diff :: edge q b y :: dataAt f b "w" :: base)
end Tests

end L4Factoidal.OWL.KeyConsequences
