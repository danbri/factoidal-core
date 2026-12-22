/-
BCP 47, RFC 4646 and RFC 5646 §2.1.
https://www.rfc-editor.org/rfc/rfc4646#section-2.1
https://www.rfc-editor.org/rfc/rfc5646#section-2.1

In an admissible decomposition, each of the optional or repeated
productions stops before a subtag belonging to a later production.
Lengths distinguish most cases. The two overlaps require the
distinction between an ASCII letter and an ASCII digit.
-/
import L4Factoidal.RDF.Bcp47

namespace L4Factoidal.RDF.Bcp47.Check

private theorem front {xs ys : Words} {w : Subtag} {ws : Words}
    (eq : xs ++ ys = w :: ws) : w ∈ xs ∨ ys = w :: ws := by
  cases xs with
  | nil => exact .inr eq
  | cons u us =>
    cases (List.cons.inj eq).1
    exact .inl (.head _)

private theorem not_digit {c : Char} (letter : alpha c) (number : digit c) : False :=
  (by decide : ¬ 'a' ≤ '9') (Char.le_trans letter.1 number.2)

private theorem initial {w : Subtag} {P : Char → Prop} {n m : Nat}
    (h : token P (n + 1) m w) : P (w.headD ' ') := by
  cases w with
  | nil => exact (Nat.not_succ_le_zero n h.1).elim
  | cons c cs => exact h.2.2 c (.head _)

/-- Every extension and the private-use suffix start with a singleton.
This says nothing about the length of a subtag inside either suffix. -/
private theorem singleton {es : List Words} {p : Words}
    (he : ∀ e ∈ es, extension e) (hp : p = [] ∨ privateUse p)
    {w : Subtag} {ws : Words} (eq : es.flatten ++ p = w :: ws) : w.length = 1 := by
  cases es with
  | nil =>
    change p = w :: ws at eq
    subst p
    rcases hp with empty | use
    · contradiction
    unfold privateUse at use
    split at use
    · rename_i _ _ shape
      rw [(List.cons.inj shape).1]
      rfl
    · contradiction
  | cons e es =>
    have ext := he e (.head _)
    unfold extension at ext
    split at ext
    · cases (List.cons.inj eq).1
      rfl
    · contradiction

theorem variants_stop {es : List Words} {p : Words}
    (he : ∀ e ∈ es, extension e) (hp : p = [] ∨ privateUse p) :
    ∀ w ws, es.flatten ++ p = w :: ws → ¬ variant w := by
  intro w ws eq h
  have one := singleton he hp eq
  unfold variant token at h
  omega

private theorem after_region (t : Tail) (ht : t.allowed) {w : Subtag} {ws : Words}
    (eq : t.variants ++ t.extensions.flatten ++ t.privatePart = w :: ws) :
    variant w ∨ w.length = 1 := by
  rw [List.append_assoc] at eq
  rcases front eq with mem | rest
  · exact .inl (ht.2.2.1 w mem)
  · exact .inr (singleton ht.2.2.2.1 ht.2.2.2.2 rest)

theorem region_stop (t : Tail) (ht : t.allowed) :
    ∀ w ws, t.variants ++ t.extensions.flatten ++ t.privatePart = w :: ws → ¬ region w := by
  intro w ws eq h
  have later := after_region t ht eq
  unfold region token at h
  unfold variant token at later
  omega

private theorem after_script (t : Tail) (ht : t.allowed) {w : Subtag} {ws : Words}
    (eq : t.area.toList ++ t.variants ++ t.extensions.flatten ++ t.privatePart = w :: ws) :
    region w ∨ variant w ∨ w.length = 1 := by
  rw [List.append_assoc _ _ t.privatePart, List.append_assoc] at eq
  rcases front eq with mem | rest
  · exact .inl (ht.2.1 w (Option.mem_toList.mp mem))
  · exact .inr (after_region t ht (by rwa [List.append_assoc]))

theorem script_stop (t : Tail) (ht : t.allowed) :
    ∀ w ws, t.area.toList ++ t.variants ++ t.extensions.flatten ++ t.privatePart = w :: ws →
      ¬ token alpha 4 4 w := by
  intro w ws eq h
  rcases after_script t ht eq with (two | three) | (long | four) | one
  · exact (by decide : ¬ 4 ≤ 2) (Nat.le_trans h.1 two.2.1)
  · exact (by decide : ¬ 4 ≤ 3) (Nat.le_trans h.1 three.2.1)
  · exact (by decide : ¬ 5 ≤ 4) (Nat.le_trans long.1 h.2.1)
  · exact not_digit (initial h) four.2
  · exact (by decide : ¬ 4 ≤ 1) (one ▸ h.1)

theorem extlang_stop (t : Tail) (ht : t.allowed) :
    ∀ w ws, t.script.toList ++ t.area.toList ++ t.variants ++ t.extensions.flatten ++
      t.privatePart = w :: ws → ¬ token alpha 3 3 w := by
  intro w ws eq h
  simp only [List.append_assoc] at eq
  rcases front eq with mem | rest
  · have script := ht.1 w (Option.mem_toList.mp mem)
    exact (by decide : ¬ 4 ≤ 3) (Nat.le_trans script.1 h.2.1)
  · have later := after_script t ht (w := w) (ws := ws)
      (by simpa only [List.append_assoc] using rest)
    rcases later with (two | digits) | variantOrOne
    · exact (by decide : ¬ 3 ≤ 2) (Nat.le_trans h.1 two.2.1)
    · exact not_digit (initial h) (initial digits)
    · unfold variant token at variantOrOne
      unfold token at h
      omega

#print axioms variants_stop
#print axioms region_stop
#print axioms script_stop
#print axioms extlang_stop
end L4Factoidal.RDF.Bcp47.Check
