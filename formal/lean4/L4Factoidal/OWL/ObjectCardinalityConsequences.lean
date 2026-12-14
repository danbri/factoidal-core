/-
Sufficient evidence for OWL 2 Direct Semantics consequences, Tables 4, 5 and 10.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

The search uses named classes, forward properties and named individuals
in resolved axiom closures. DisjointUnion supplies a covering union.
Counting uses distinct successors in the interpretation. Different names
alone do not establish distinct successors.
-/
import L4Factoidal.OWL.DirectModels

namespace L4Factoidal.OWL.ObjectCardinalityConsequences
open L4Factoidal.RDF Struct

private def asserted (xs : List Axiom) (c a : WfIri) : Bool :=
  xs.any fun
    | .classAssertion _ (.cls d) (.named b) => c == d && a == b
    | _ => false

private def excluded (xs : List Axiom) (c a : WfIri) : Bool :=
  xs.any fun
    | .classAssertion _ (.complement (.cls d)) (.named b) => c == d && a == b
    | _ => false

/-- Every remaining possibility must be the requested class. -/
private def byUnion (xs : List Axiom) (c a : WfIri) : Bool :=
  xs.any fun
    | .disjointUnion _ parent cs => asserted xs parent a && cs.all fun
        | .cls d => d == c || excluded xs d a
        | _ => false
    | _ => false

private def named : Individual → Option WfIri
  | .named a => some a
  | _ => none

private def differences : Axiom → Option (List WfIri)
  | .differentIndividuals _ is => some (is.filterMap named)
  | _ => none

/-- Each pair can have a separate proof of inequality. A single n-ary
axiom also allows us to select a subset among additional successors. -/
private def enough (xs : List Axiom) (n : Nat) (ys : List WfIri) : Bool :=
  let groups := xs.filterMap differences
  let count := fun zs : List WfIri => decide (n ≤ zs.eraseDups.length)
  groups.any (fun g => count (ys.filter g.contains)) ||
    (count ys && (decide (n ≤ 1) || ys.all fun a => ys.all fun b =>
      a == b || groups.any fun g => g.contains a && g.contains b))

/-- For an upper bound, temporarily assume that one extra individual
belongs to the class. Its property assertion is still required. -/
private def successors (xs : List Axiom) (p a c : WfIri) (extra : Option WfIri) : List WfIri :=
  xs.filterMap fun
    | .objectPropertyAssertion _ (.prop q) (.named x) (.named y) =>
      if p == q && a == x && (extra == some y || asserted xs c y) then some y else none
    | _ => none

private def byMaximum (xs : List Axiom) (c b : WfIri) : Bool :=
  xs.any fun
    | .classAssertion _ (.maxCard n (.prop p) (some (.cls d))) (.named a) =>
      c == d && enough xs (n+1) (successors xs p a d (some b))
    | _ => false

private def follows (xs : List Axiom) : Axiom → Bool
  | .declaration .. => true
  | .classAssertion _ (.cls c) (.named a) => asserted xs c a || byUnion xs c a
  | .classAssertion _ (.complement (.cls c)) (.named a) =>
    excluded xs c a || byMaximum xs c a
  | .classAssertion _ (.minCard n (.prop p) (some (.cls c))) (.named a) =>
    enough xs n (successors xs p a c none)
  | _ => false

/-- A positive result certifies entailment. Failure to find enough
evidence is inconclusive. -/
def check (xs ys : List Axiom) : Bool := ys.all (follows xs)

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    {I : DS.Interpretation v Obj Data} {xs : List Axiom}

private theorem asserted_sound (sat : ∀ a ∈ xs, I.holds a) {c a : WfIri}
    (h : asserted xs c a = true) : I.expr (.cls c) (I.named a) := by
  obtain ⟨f, hf, ok⟩ := List.any_eq_true.mp h
  have hit := sat f hf
  split at ok
  · simp only [Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact hit
  · contradiction

private theorem excluded_sound (sat : ∀ a ∈ xs, I.holds a) {c a : WfIri}
    (h : excluded xs c a = true) : ¬ I.expr (.cls c) (I.named a) := by
  obtain ⟨f, hf, ok⟩ := List.any_eq_true.mp h
  have hit := sat f hf
  split at ok
  · simp only [Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    rw [DS.Interpretation.holds, DS.Interpretation.expr] at hit
    exact hit
  · contradiction

private theorem byUnion_sound (sat : ∀ a ∈ xs, I.holds a) {c a : WfIri}
    (h : byUnion xs c a = true) : I.expr (.cls c) (I.named a) := by
  obtain ⟨f, hf, ok⟩ := List.any_eq_true.mp h
  have hit := sat f hf
  split at ok
  · obtain ⟨parent, rest⟩ := Bool.and_eq_true_iff.mp ok
    have belongs := asserted_sound sat parent
    rw [DS.Interpretation.expr] at belongs
    obtain ⟨d, hd, holds⟩ := (hit.1 _).mp belongs
    have step := List.all_eq_true.mp rest d hd
    split at step
    · rcases Bool.or_eq_true_iff.mp step with same | neg
      · cases eq_of_beq same
        exact holds
      · exact False.elim (excluded_sound sat neg holds)
    · contradiction
  · contradiction

private theorem distinct (sat : ∀ a ∈ xs, I.holds a) {g : List WfIri}
    (hg : g ∈ xs.filterMap differences) {a b : WfIri} (ha : a ∈ g) (hb : b ∈ g)
    (ne : a ≠ b) : I.named a ≠ I.named b := by
  obtain ⟨f, hf, ok⟩ := List.mem_filterMap.mp hg
  have hit := sat f hf
  unfold differences at ok
  split at ok <;> cases ok
  obtain ⟨i, hi, ei⟩ := List.mem_filterMap.mp ha
  obtain ⟨j, hj, ej⟩ := List.mem_filterMap.mp hb
  cases i <;> cases ei
  cases j <;> cases ej
  exact hit _ hi _ hj (fun eq => ne (Individual.named.inj eq))

private theorem unique (ys : List WfIri) : ys.eraseDups.Nodup := by
  match ys with
  | [] => simp
  | y :: rest =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp, unique (rest.filter fun z => !z == y)⟩
termination_by ys.length
decreasing_by
  have := List.length_filter_le (fun z => !z == y) rest
  simp only [List.length_cons]
  omega

/-- The witness family is indexed by the requested cardinality, even
if there are more than n known qualifying names. -/
private theorem count_sound {n : Nat} {ys : List WfIri} {P : Obj → Prop}
    (count : n ≤ ys.eraseDups.length)
    (sep : n ≤ 1 ∨ ∀ a ∈ ys, ∀ b ∈ ys, a ≠ b → I.named a ≠ I.named b)
    (valid : ∀ y ∈ ys, P (I.named y)) : Direct.AtLeast n P := by
  let pick (i : Fin n) := ys.eraseDups[i.val]'(Nat.lt_of_lt_of_le i.isLt count)
  have mem (i : Fin n) : pick i ∈ ys :=
    List.mem_eraseDups.mp (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt count))
  refine ⟨fun i => I.named (pick i), ?_, fun i => valid _ (mem i)⟩
  intro i j eq
  rcases sep with small | sep
  · exact Fin.ext (by omega)
  have same : pick i = pick j := by
    by_cases same : pick i = pick j
    · exact same
    · exact False.elim (sep _ (mem i) _ (mem j) same eq)
  exact Fin.ext ((List.getElem_inj (unique ys)).mp same)

private theorem enough_sound (sat : ∀ a ∈ xs, I.holds a) {n : Nat} {ys : List WfIri}
    {P : Obj → Prop} (h : enough xs n ys = true) (valid : ∀ y ∈ ys, P (I.named y)) :
    Direct.AtLeast n P := by
  rcases Bool.or_eq_true_iff.mp h with group | all
  · obtain ⟨g, hg, count⟩ := List.any_eq_true.mp group
    apply count_sound (I := I) (of_decide_eq_true count)
    · right
      intro a ha b hb
      exact distinct sat hg (List.contains_iff_mem.mp (List.mem_filter.mp ha).2)
        (List.contains_iff_mem.mp (List.mem_filter.mp hb).2)
    · exact fun y hy => valid y (List.mem_filter.mp hy).1
  · obtain ⟨count, pairs⟩ := Bool.and_eq_true_iff.mp all
    refine count_sound (I := I) (of_decide_eq_true count) ?_ valid
    rcases Bool.or_eq_true_iff.mp pairs with small | pairs
    · exact .inl (of_decide_eq_true small)
    right
    intro a ha b hb ne
    have step := List.all_eq_true.mp (List.all_eq_true.mp pairs a ha) b hb
    simp only [Bool.or_eq_true, beq_iff_eq, ne, false_or, List.any_eq_true,
      Bool.and_eq_true, List.contains_iff_mem] at step
    obtain ⟨g, hg, ai, bi⟩ := step
    exact distinct sat hg ai bi ne

private theorem successors_sound (sat : ∀ a ∈ xs, I.holds a) {n : Nat} {p a c : WfIri}
    {extra : Option WfIri} (assumeExtra : ∀ y ∈ extra, I.expr (.cls c) (I.named y))
    (h : enough xs n (successors xs p a c extra) = true) :
    Direct.AtLeast n (fun y =>
      I.op (.prop p) (I.named a) y ∧ ∀ d ∈ some (ClassExpr.cls c), I.expr d y) := by
  apply enough_sound sat h
  intro y hy
  obtain ⟨f, hf, ok⟩ := List.mem_filterMap.mp hy
  have hit := sat f hf
  split at ok
  · split at ok
    · rename_i test
      cases ok
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at test
      obtain ⟨⟨rfl, rfl⟩, yes⟩ := test
      refine ⟨hit, ?_⟩
      intro d hd
      cases Option.some.inj hd
      exact yes.elim (fun e => assumeExtra _ e) (asserted_sound sat)
    · contradiction
  · contradiction

private theorem byMaximum_sound (sat : ∀ a ∈ xs, I.holds a) {c b : WfIri}
    (h : byMaximum xs c b = true) : ¬ I.expr (.cls c) (I.named b) := by
  intro extra
  obtain ⟨f, hf, ok⟩ := List.any_eq_true.mp h
  have hit := sat f hf
  split at ok
  · obtain ⟨same, many⟩ := Bool.and_eq_true_iff.mp ok
    cases eq_of_beq same
    rw [DS.Interpretation.holds, DS.Interpretation.expr] at hit
    apply hit
    apply successors_sound sat _ many
    intro y hy
    cases Option.some.inj hy
    exact extra
  · contradiction

/-- All conclusion axioms hold under one assignment of anonymous
individuals. The premises may contain additional unsupported axioms. -/
theorem sound (v : DS.Vocabulary D) {xs ys : List Axiom} (h : check xs ys = true) :
    DS.Entails v (fun a => a ∈ xs) (fun a => a ∈ ys) := by
  apply (DS.entails_iff_satisfaction v _ _).mpr
  intro o d J sat
  apply J.satisfies_model
  intro f hf
  have ok := List.all_eq_true.mp h f hf
  unfold follows at ok
  split at ok
  · trivial
  · exact (Bool.or_eq_true_iff.mp ok).elim (asserted_sound sat) (byUnion_sound sat)
  · rw [DS.Interpretation.holds, DS.Interpretation.expr]
    exact (Bool.or_eq_true_iff.mp ok).elim (excluded_sound sat) (byMaximum_sound sat)
  · rw [DS.Interpretation.holds, DS.Interpretation.expr]
    exact successors_sound sat (by simp) ok
  · contradiction

#print axioms sound

namespace Tests
private def a : Individual := .named ⟨"urn:a", rfl⟩
private def b : Individual := .named ⟨"urn:b", rfl⟩
private def c : Individual := .named ⟨"urn:c", rfl⟩
private def s : Individual := .named ⟨"urn:s", rfl⟩
private def p : ObjPropExpr := .prop ⟨"urn:p", rfl⟩
private def q : ObjPropExpr := .prop ⟨"urn:q", rfl⟩
private def u : WfIri := ⟨"urn:U", rfl⟩
private def x : ClassExpr := .cls ⟨"urn:X", rfl⟩
private def y : ClassExpr := .cls ⟨"urn:Y", rfl⟩
private def z : ClassExpr := .cls ⟨"urn:Z", rfl⟩
private def fact := Axiom.classAssertion []
private def edge := Axiom.objectPropertyAssertion []
private def diff := Axiom.differentIndividuals []
private def cover := Axiom.disjointUnion [] u
private def lower (n : Nat) := fact (.minCard n p (some x)) s
private def upper (n : Nat) := fact (.maxCard n p (some x)) s
private def notX := fact (.complement x)

-- Membership in a covering union and exclusion from every alternative.
private def inU := fact (.cls u) a
private def notY := fact (.complement y) a
#guard check [cover [x, y], inU, notY] [fact x a]
#guard check [cover [z, y, x], inU, notY, fact (.complement z) a] [fact x a]
#guard !check [cover [z, y, x], inU, notY] [fact x a]
#guard !check [cover [x, y], notY] [fact x a]
#guard !check [.disjointClasses [] [x, y], inU, notY] [fact x a]
#guard !check [cover [x, y], inU, fact (.complement y) b] [fact x a]

-- Repeating an assertion or an individual does not add a witness.
private def two := [edge p s a, edge p s b, fact x a, fact x b]
#guard check (diff [b, a] :: two) [lower 2]
#guard !check two [lower 2]
#guard !check (diff [a, a] :: two) [lower 2]
#guard !check (diff [b, a, b] :: two ++ two) [lower 3]
#guard !check [diff [a, b], edge p s a, edge q s b, fact x a, fact x b] [lower 2]
#guard !check [diff [a, b], edge p s a, edge p s b, fact x a, fact y b] [lower 2]
#guard check [] [lower 0]
#guard check two [lower 1]

-- Distinct successor names may be justified together or pair by pair.
private def three := edge p s c :: fact x c :: two
#guard check (diff [a, b] :: three) [lower 2]
#guard check (diff [a, b, c] :: three) [lower 3]
#guard check (diff [a, b] :: diff [a, c] :: diff [c, b] :: three) [lower 3]
#guard !check (diff [a, b] :: diff [a, c] :: three) [lower 3]

-- An extra qualifying successor would contradict the asserted maximum.
private def bounded := [edge p s a, edge p s b, fact x b, upper 1]
#guard check (diff [a, b] :: bounded) [notX a]
#guard !check bounded [notX a]
#guard !check (diff [a, b] :: bounded) [notX b]
#guard !check (diff [a, b] :: bounded) [notX a, notX b]
#guard !check [upper 1, edge p s a, edge p s b, diff [a, b]] [notX a]
#guard !check [upper 1, edge q s a, edge p s b, fact x b, diff [a, b]] [notX a]
#guard check [upper 0, edge p s a] [notX a]
#guard check (upper 2 :: edge p s c :: diff [b, c, a] :: two) [notX c]
#guard !check (upper 2 :: edge p s c :: diff [b, c] :: two) [notX c]
end Tests

end L4Factoidal.OWL.ObjectCardinalityConsequences
