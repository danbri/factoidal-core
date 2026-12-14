/-
Reader for XSD 1.1 Part 2 §§3.3.7.2, 3.4.28.2 and D.2.2.
https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/#dateTime

This client decodes the common spelling after whitespace processing.
Calendar validity, clock bounds, midnight rollover and the requirement
of an offset for dateTimeStamp are separate conditions.
-/
import L4Factoidal.OWL.TimeSpelling

namespace L4Factoidal.OWL.DS.Time.Reader

private def sign : List Char → Bool × List Char
  | '-' :: ds => (true, ds)
  | ds => (false, ds)

private def zone : List Char → Option Suffix
  | [] => some .absent
  | ['Z'] => some .zulu
  | ['+', a,b, ':', c,d] => some (.offset false (a,b) (c,d))
  | ['-', a,b, ':', c,d] => some (.offset true (a,b) (c,d))
  | _ => none

private def ending : List Char → Option (List Char × Suffix)
  | '.' :: ds =>
    (zone (ds.dropWhile Char.isDigit)).map fun z => (ds.takeWhile Char.isDigit, z)
  | ds => (zone ds).map fun z => ([], z)

private def fields (neg : Bool) (year : List Char) : List Char → Option Spelling
  | '-' :: m₁ :: m₂ :: '-' :: d₁ :: d₂ :: 'T' :: h₁ :: h₂ :: ':' :: i₁ :: i₂ ::
      ':' :: s₁ :: s₂ :: rest =>
    (ending rest).map fun (frac,z) =>
      ⟨neg, year, (m₁,m₂), (d₁,d₂), (h₁,h₂), (i₁,i₂), (s₁,s₂), frac, z⟩
  | _ => none

private def extract (xs : List Char) : Option Spelling :=
  let (neg, ds) := sign xs
  fields neg (ds.takeWhile Char.isDigit) (ds.dropWhile Char.isDigit)

/-- Requiring the spelling to reproduce the input prevents a point
with no following digits from disappearing as an omitted fraction. -/
def decode (xs : List Char) : Option Spelling :=
  match extract xs with
  | none => none
  | some p => if p.shape ∧ p.render = xs then some p else none

/-! ## Inversion of each variable-width field -/

private theorem sign_ok (minus : Bool) {ys : List Char}
    (digits : Numeric.digits ys) (len : 4 ≤ ys.length) (rest : List Char) :
    sign ((if minus then ['-'] else []) ++ ys ++ rest) = (minus, ys ++ rest) := by
  cases minus with
  | true => rfl
  | false =>
    cases ys with
    | nil => contradiction
    | cons c cs =>
      have ne : c ≠ '-' := by
        intro eq
        subst c
        exact (by decide : ¬ '-'.isDigit) (digits _ (List.mem_cons_self ..))
      simp [sign, ne]

private theorem zone_ok (z : Suffix) :
    zone z.render = some z ∧
    z.render.takeWhile Char.isDigit = [] ∧ z.render.dropWhile Char.isDigit = z.render ∧
    ending z.render = some ([], z) := by
  cases z with
  | absent | zulu => exact ⟨rfl, rfl, rfl, rfl⟩
  | offset neg h m => cases neg <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem ending_ok {ds : List Char} (digits : Numeric.digits ds) (z : Suffix) :
    ending ((if ds = [] then [] else '.' :: ds) ++ z.render) = some (ds, z) := by
  obtain ⟨hz, take, drop, empty⟩ := zone_ok z
  by_cases e : ds = []
  · subst ds
    exact empty
  · rw [if_neg e, List.cons_append, ending, List.dropWhile_append_of_pos digits,
      List.takeWhile_append_of_pos digits, take, drop, List.append_nil, hz]
    rfl

private theorem extract_render {p : Spelling} (h : p.shape) :
    extract p.render = some p := by
  obtain ⟨year, len, _, _, _, _, _, _, frac, _⟩ := h
  unfold extract Spelling.render
  rw [List.append_assoc (_ ++ p.year) _ _, List.append_assoc (_ ++ p.year) _ _,
    sign_ok p.minus year len]
  dsimp only
  rw [List.takeWhile_append_of_pos year, List.dropWhile_append_of_pos year]
  simp only [List.cons_append, List.nil_append, List.takeWhile_cons_of_neg
    (by decide : ¬ '-'.isDigit), List.dropWhile_cons_of_neg (by decide : ¬ '-'.isDigit),
    List.append_nil, fields, ending_ok frac]
  rfl

/-- Acceptance is exactly the image under rendering of the specified
spellings. Distinct spelling records cannot explain one accepted input. -/
theorem decode_iff {xs : List Char} {p : Spelling} :
    decode xs = some p ↔ p.shape ∧ p.render = xs := by
  constructor
  · intro h
    unfold decode at h
    split at h
    · contradiction
    · split at h
      next ok => cases h; exact ok
      next => contradiction
  · rintro ⟨shape, rfl⟩
    rw [decode, extract_render shape]
    simp [shape]

theorem decode_render {p : Spelling} (h : p.shape) : decode p.render = some p :=
  decode_iff.mpr ⟨h, rfl⟩

theorem render_injective {p q : Spelling} (hp : p.shape) (hq : q.shape)
    (h : p.render = q.render) : p = q := by
  have eq := decode_render hp
  rw [h, decode_render hq] at eq
  exact Option.some.inj eq.symm

#print axioms decode_iff
#print axioms render_injective

end L4Factoidal.OWL.DS.Time.Reader
