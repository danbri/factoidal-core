/-
XSD 1.1 Part 2 Appendix G. Controls at the language level, with no
dependency on a reader or matcher.
-/
import L4Factoidal.OWL.PatternLanguage

namespace L4Factoidal.OWL.DS.Pattern.Tests

/-- Even when the atom accepts the empty word, induction over the
finite factor count proves the least-closure property of star. -/
theorem star_least (x y : Language) (base : y [])
    (step : ∀ a b, x a → y b → y (a ++ b)) (w : List Char) :
    star x w → y w := by
  rintro ⟨n, h⟩
  induction n generalizing w with
  | zero =>
    change w = [] at h
    exact h ▸ base
  | succ n ih =>
    obtain ⟨a, b, ha, hb, rfl⟩ := h
    exact step _ _ ha (ih b hb)

theorem empty_repetitions (n : Nat) : repetitions (literal []) n = literal [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [repetitions, ih, seq_left_id]

theorem star_empty : star (literal []) = literal [] := by
  funext w
  simp [star, empty_repetitions]

theorem empty_branch :
    regExp (branch []) [character 'a'] [] ∧
    regExp (branch []) [character 'a'] ['a'] ∧
    ¬ alternatives [] [] := by
  simp [regExp, branch, character, literal, alternatives]

/-- A class atom consumes exactly one XML character. -/
theorem class_repetitions (C : CharacterClass) (n : Nat) (w : List Char) :
    repetitions (charClass C) n w ↔
      w.length = n ∧ ∀ c ∈ w, Strings.XmlChar c ∧ C c := by
  induction n generalizing w with
  | zero => cases w <;> simp [repetitions, literal]
  | succ n ih =>
    constructor
    · rintro ⟨_, b, ⟨c, hc, cls, rfl⟩, tail, rfl⟩
      obtain ⟨len, rest⟩ := (ih _).mp tail
      exact ⟨congrArg Nat.succ len, by simpa [hc, cls] using rest⟩
    · rintro ⟨len, all⟩
      cases w with
      | nil => contradiction
      | cons c cs =>
        obtain ⟨hc, cls⟩ := all c (.head _)
        exact ⟨[c], cs, ⟨c, hc, cls, rfl⟩,
          (ih cs).mpr ⟨Nat.succ.inj len, fun y hy => all y (.tail _ hy)⟩, rfl⟩

theorem class_star (C : CharacterClass) (w : List Char) :
    star (charClass C) w ↔ ∀ c ∈ w, Strings.XmlChar c ∧ C c := by
  simp [star, class_repetitions]

theorem class_bounded (C : CharacterClass) (lo hi : Nat) (w : List Char) :
    bounded (charClass C) lo hi w ↔ lo ≤ w.length ∧ w.length ≤ hi ∧
      ∀ c ∈ w, Strings.XmlChar c ∧ C c := by
  constructor
  · rintro ⟨n, l, u, h⟩
    obtain ⟨rfl, rest⟩ := (class_repetitions _ _ _).mp h
    exact ⟨l, u, rest⟩
  · rintro ⟨l, u, rest⟩
    exact ⟨_, l, u, (class_repetitions _ _ _).mpr ⟨rfl, rest⟩⟩

/-- The XML repertoire excludes NUL. Dot also excludes LF and CR, but
includes tab and non-ASCII characters. -/
theorem dot :
    star wildcard ['\t', '😀'] ∧ ¬ star wildcard ['\n'] ∧
    ¬ star wildcard ['\r'] ∧ ¬ star wildcard ['\u0000'] := by
  simp only [wildcard, class_star]
  decide

theorem metacharacters :
    normal '^' ∧ normal '$' ∧ normal '-' ∧ ¬ normal '.' ∧ ¬ normal '\\' ∧
    ¬ normal '|' ∧ ¬ normal '(' ∧ ¬ normal ']' ∧ ¬ normal '\u0000' := by
  decide

/-- XSD's example A.*Z requires the initial A and final Z. -/
theorem anchored (w : List Char) :
    branch [character 'A', star wildcard, character 'Z'] w ↔
      ∃ inner, w = ['A'] ++ inner ++ ['Z'] ∧
        ∀ c ∈ inner, Strings.XmlChar c ∧ c ≠ '\n' ∧ c ≠ '\r' := by
  simp only [branch, seq_right_id]
  constructor
  · rintro ⟨a, _, ha, ⟨inner, z, body, hz, rfl⟩, rfl⟩
    change a = ['A'] at ha
    change z = ['Z'] at hz
    subst a z
    exact ⟨inner, rfl, (class_star _ _).mp body⟩
  · rintro ⟨inner, rfl, h⟩
    exact ⟨['A'], inner ++ ['Z'], rfl,
      ⟨inner, ['Z'], (class_star _ _).mpr h, rfl, rfl⟩, rfl⟩

/-- A group of two alternatives, with no quantifier. -/
theorem group (w : List Char) :
    branch [piece (.plain 'a' (by decide)) none,
      piece (.group (regExp (character 'b') [character 'c'])) none] w ↔
    w = ['a','b'] ∨ w = ['a','c'] := by
  simp only [piece, Atom.denote, branch, seq_right_id]
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    change a = ['a'] at ha
    subst a
    have choices : b = ['b'] ∨ b = ['c'] := by
      simpa [regExp, alternatives_cons, union, alternatives, character, literal] using hb
    rcases choices with rfl | rfl <;> decide
  · rintro (rfl | rfl)
    · exact ⟨['a'], ['b'], rfl, ⟨character 'b', .head _, rfl⟩, rfl⟩
    · exact ⟨['a'], ['c'], rfl, ⟨character 'c', .tail _ (.head _), rfl⟩, rfl⟩

/-- Three different quantity forms. -/
theorem quantities :
    let a := Atom.classOf (· = 'x')
    piece a (some (.between 1 2 (by decide))) ['x','x'] ∧
    ¬ piece a (some (.between 1 2 (by decide))) ['x','x','x'] ∧
    piece a (some (.exactly 0)) [] ∧
    piece a (some (.atLeast 3)) ['x','x','x'] := by
  simp only [piece, Quantifier.apply, Atom.denote, class_bounded, class_repetitions]
  refine ⟨by decide, by decide, by decide, 3, by decide, ?_⟩
  rw [class_repetitions]
  decide

/-- A nullable group makes one-or-more nullable as well. Repetition
counts factors, even if they consume no characters. -/
theorem nullable :
    ¬ plus (character 'x') [] ∧ plus (optional (character 'x')) [] := by
  constructor
  · rintro ⟨a, b, ha, _, eq⟩
    change a = ['x'] at ha
    subst a
    contradiction
  · exact ⟨[], [], .inl rfl, ⟨0, rfl⟩, rfl⟩

theorem escaped_dot : charClass (· = '.') = literal ['.'] :=
  class_singleton (by decide)

#print axioms star_least
#print axioms star_empty
#print axioms class_repetitions
#print axioms class_bounded
#print axioms anchored
#print axioms group
#print axioms quantities

end L4Factoidal.OWL.DS.Pattern.Tests
