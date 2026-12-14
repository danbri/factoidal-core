/-
XML Schema 1.1 Part 2, Appendix G, regular expressions.
https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/#regexs

A language is a set of whole character sequences. Composition splits
the entire input. There is no implicit search for a substring. Character
classes can be supplied separately from the language operations.
-/
import L4Factoidal.OWL.StringSemantics

namespace L4Factoidal.OWL.DS.Pattern

abbrev Language := List Char → Prop

/-- Production [73], Normal Character. -/
def normal (c : Char) : Prop :=
  Strings.XmlChar c ∧ c ∉ ['.', '\\', '?', '*', '+', '{', '}', '(', ')', '|', '[', ']']

instance (c : Char) : Decidable (normal c) := by unfold normal; infer_instance

def literal (ds : List Char) : Language := fun w => w = ds

def seq (x y : Language) : Language :=
  fun w => ∃ a b, x a ∧ y b ∧ w = a ++ b

def union (x y : Language) : Language := fun w => x w ∨ y w

def alternatives (xs : List Language) : Language := fun w => ∃ x ∈ xs, x w

/-! ## G.1, branches and alternatives -/

/-- Production [65]. An empty branch matches just the empty word. -/
def branch : List Language → Language
  | [] => literal []
  | x :: xs => seq x (branch xs)

/-- Production [64] always supplies a first branch, which may itself
be empty. This distinguishes an empty regular expression from the
union of an empty family of languages. -/
def regExp (first : Language) (rest : List Language) : Language :=
  alternatives (first :: rest)

theorem seq_literal (a b : List Char) :
    seq (literal a) (literal b) = literal (a ++ b) := by
  funext w
  simp [seq, literal]

theorem seq_left_id (x : Language) : seq (literal []) x = x := by
  funext w
  simp [seq, literal]

theorem seq_right_id (x : Language) : seq x (literal []) = x := by
  funext w
  simp [seq, literal]

theorem seq_assoc (x y z : Language) : seq (seq x y) z = seq x (seq y z) := by
  funext w
  apply propext
  constructor
  · rintro ⟨_, c, ⟨a, b, ha, hb, rfl⟩, hc, rfl⟩
    exact ⟨a, b ++ c, ha, ⟨b, c, hb, hc, rfl⟩, List.append_assoc ..⟩
  · rintro ⟨a, _, ha, ⟨b, c, hb, hc, rfl⟩, rfl⟩
    exact ⟨a ++ b, c, ⟨a, b, ha, hb, rfl⟩, hc, (List.append_assoc ..).symm⟩

theorem branch_append (xs ys : List Language) :
    branch (xs ++ ys) = seq (branch xs) (branch ys) := by
  induction xs with
  | nil => simp [branch, seq_left_id]
  | cons x xs ih => simp only [List.cons_append, branch, ih, seq_assoc]

theorem alternatives_cons (x : Language) (xs : List Language) :
    alternatives (x :: xs) = union x (alternatives xs) := by
  funext w
  simp [alternatives, union]

theorem alternatives_congr {xs ys : List Language} (h : ∀ x, x ∈ xs ↔ x ∈ ys) :
    alternatives xs = alternatives ys := by
  funext w
  simp only [alternatives, h]

theorem regExp_single (x : Language) : regExp x [] = x := by
  funext w
  simp [regExp, alternatives]

theorem empty_expression : regExp (branch []) [] = literal [] := regExp_single _

/-! ## G.2, finite concatenations and quantifiers -/

/-- The count is a number of factors. A factor may itself be empty. -/
def repetitions (x : Language) : Nat → Language
  | 0 => literal []
  | n+1 => seq x (repetitions x n)

def optional (x : Language) : Language := union (literal []) x

def star (x : Language) : Language := fun w => ∃ n, repetitions x n w

def plus (x : Language) : Language := seq x (star x)

def bounded (x : Language) (lo hi : Nat) : Language :=
  fun w => ∃ n, lo ≤ n ∧ n ≤ hi ∧ repetitions x n w

def atLeast (x : Language) (lo : Nat) : Language :=
  fun w => ∃ n, lo ≤ n ∧ repetitions x n w

/-- Quantities are natural numbers after reading production [71].
The order condition on the two endpoints is part of the syntax. -/
inductive Quantifier where
  | optional
  | star
  | plus
  | exactly (n : Nat)
  | atLeast (n : Nat)
  | between (lo hi : Nat) (ordered : lo ≤ hi)

def Quantifier.apply (q : Quantifier) (x : Language) : Language :=
  match q with
  | .optional => Pattern.optional x
  | .star => Pattern.star x
  | .plus => Pattern.plus x
  | .exactly n => repetitions x n
  | .atLeast n => Pattern.atLeast x n
  | .between lo hi _ => bounded x lo hi

theorem repetitions_one (x : Language) : repetitions x 1 = x :=
  seq_right_id x

theorem repetitions_add (x : Language) (n m : Nat) :
    repetitions x (n + m) = seq (repetitions x n) (repetitions x m) := by
  induction n with
  | zero => simp [repetitions, seq_left_id]
  | succ n ih => simp only [Nat.succ_add, repetitions, ih, seq_assoc]

theorem repetitions_iff (x : Language) (n : Nat) (w : List Char) :
    repetitions x n w ↔ ∃ parts : List (List Char),
      parts.length = n ∧ (∀ a ∈ parts, x a) ∧ w = parts.flatten := by
  induction n generalizing w with
  | zero => simp [repetitions, literal]
  | succ n ih =>
    constructor
    · rintro ⟨a, b, ha, hb, rfl⟩
      obtain ⟨ps, len, all, rfl⟩ := (ih b).mp hb
      exact ⟨a :: ps, by simp [len], by simpa [ha] using all, rfl⟩
    · rintro ⟨parts, len, all, rfl⟩
      cases parts with
      | nil => contradiction
      | cons a ps =>
        exact ⟨a, ps.flatten, all a (.head _),
          (ih _).mpr ⟨ps, Nat.succ.inj len, fun b hb => all b (.tail _ hb), rfl⟩, rfl⟩

theorem atLeast_eq (x : Language) (n : Nat) :
    atLeast x n = seq (repetitions x n) (star x) := by
  funext w
  apply propext
  constructor
  · rintro ⟨m, le, h⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [repetitions_add] at h
    obtain ⟨a, b, ha, hb, eq⟩ := h
    exact ⟨a, b, ha, ⟨k, hb⟩, eq⟩
  · rintro ⟨a, b, ha, ⟨k, hb⟩, eq⟩
    refine ⟨n+k, Nat.le_add_right _ _, ?_⟩
    rw [repetitions_add]
    exact ⟨a, b, ha, hb, eq⟩

theorem plus_eq (x : Language) : plus x = atLeast x 1 := by
  rw [atLeast_eq, repetitions_one, plus]

/-- G.2 describes star by appending another occurrence to a finite
concatenation. The definition by counts fixes the least such language
even for an atom whose language contains the empty word. -/
theorem star_eq (x : Language) :
    star x = union (optional x) (seq (star x) x) := by
  funext w
  apply propext
  constructor
  · rintro ⟨n, h⟩
    cases n with
    | zero => exact .inl (.inl h)
    | succ n =>
      rw [repetitions_add, repetitions_one] at h
      obtain ⟨a, b, ha, hb, eq⟩ := h
      exact .inr ⟨a, b, ⟨n, ha⟩, hb, eq⟩
  · rintro ((h | h) | ⟨a, b, ⟨n, ha⟩, hb, eq⟩)
    · exact ⟨0, h⟩
    · exact ⟨1, by rwa [repetitions_one]⟩
    · exact ⟨n+1, by rw [repetitions_add, repetitions_one]; exact ⟨a, b, ha, hb, eq⟩⟩

theorem bounded_exact (x : Language) (n : Nat) :
    bounded x n n = repetitions x n := by
  funext w
  apply propext
  constructor
  · rintro ⟨k, lo, hi, h⟩
    exact Nat.le_antisymm hi lo ▸ h
  · exact fun h => ⟨n, Nat.le_refl _, Nat.le_refl _, h⟩

theorem bounded_succ (x : Language) (lo hi : Nat) :
    bounded x (lo+1) (hi+1) = seq x (bounded x lo hi) := by
  funext w
  apply propext
  constructor
  · rintro ⟨n, l, u, h⟩
    cases n with
    | zero => omega
    | succ k =>
      obtain ⟨a, b, ha, hb, eq⟩ := h
      exact ⟨a, b, ha, ⟨k, by omega, by omega, hb⟩, eq⟩
  · rintro ⟨a, b, ha, ⟨k, l, u, hb⟩, eq⟩
    exact ⟨k+1, by omega, by omega, ⟨a, b, ha, hb, eq⟩⟩

theorem bounded_zero_succ (x : Language) (hi : Nat) :
    bounded x 0 (hi+1) = seq (optional x) (bounded x 0 hi) := by
  funext w
  apply propext
  constructor
  · rintro ⟨n, _, u, h⟩
    cases n with
    | zero => exact ⟨[], w, .inl rfl, ⟨0, Nat.le_refl _, Nat.zero_le _, h⟩, rfl⟩
    | succ k =>
      obtain ⟨a, b, ha, hb, eq⟩ := h
      exact ⟨a, b, .inr ha, ⟨k, Nat.zero_le _, by omega, hb⟩, eq⟩
  · rintro ⟨a, b, (empty | ha), ⟨k, _, u, hb⟩, rfl⟩
    · change a = [] at empty
      subst a
      exact ⟨k, Nat.zero_le _, by omega, hb⟩
    · exact ⟨k+1, Nat.zero_le _, by omega, ⟨a, b, ha, hb, rfl⟩⟩

/-! ## G.2–3, atoms, with character classes from G.4 -/

abbrev CharacterClass := Char → Prop

def character (c : Char) : Language := literal [c]

def charClass (C : CharacterClass) : Language :=
  fun w => ∃ c, Strings.XmlChar c ∧ C c ∧ w = [c]

/-- G.4.2.5 [98]. The dot excludes carriage return and line feed. -/
def wildcard : Language := charClass (fun c => c ≠ '\n' ∧ c ≠ '\r')

/-- Production [72]. Supply the character predicate for a class or
escape, and the language of the nested expression for a group.
Unicode category and block tables are separate parameters. -/
inductive Atom where
  | plain (c : Char) (h : normal c)
  | classOf (C : CharacterClass)
  | group (x : Language)

def Atom.denote : Atom → Language
  | .plain c _ => character c
  | .classOf C => charClass C
  | .group x => x

/-- Production [66]. Omission of the quantifier preserves the atom. -/
def piece (a : Atom) : Option Quantifier → Language
  | none => a.denote
  | some q => q.apply a.denote

theorem class_singleton {c : Char} (h : Strings.XmlChar c) :
    charClass (· = c) = character c := by
  funext w
  apply propext
  constructor
  · rintro ⟨_, _, rfl, e⟩
    exact e
  · exact fun e => ⟨c, h, rfl, e⟩

theorem character_branch (cs : List Char) :
    branch (cs.map character) = literal cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [List.map_cons, branch, ih, character, seq_literal]; rfl

#print axioms branch_append
#print axioms repetitions_iff
#print axioms atLeast_eq
#print axioms star_eq
#print axioms bounded_succ
#print axioms bounded_zero_succ
#print axioms character_branch

end L4Factoidal.OWL.DS.Pattern
