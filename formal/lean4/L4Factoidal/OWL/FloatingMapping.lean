/-
XSD 1.1 Part 2 §§3.3.4.2, 3.3.5.2 and Appendix E.
https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/

The syntax is independent of the chosen rounding rule. We exhibit
the reference mapping, and isolate the external IEEE obligation on
alternative rules. Each rule preserves exactly representable values.
-/
import L4Factoidal.OWL.FloatingLexical
import L4Factoidal.OWL.FloatingRounding
import L4Factoidal.OWL.FloatingScale

namespace L4Factoidal.OWL.DS.Floating
open L4Factoidal.RDF

theorem round_fixed {f : Format} {t : Int} (mem : space f (.finite t))
    (nz : t ≠ 0) (sign : Bool) : round f (magnitude t f) sign = .finite t := by
  obtain ⟨k, hk, m, hm, eq⟩ := mem
  have ticks : t.natAbs = m.natAbs * 2^k := by
    rw [eq, Int.natAbs_mul, Int.natAbs_natCast]
  have ratio := magnitude_eq (t := t) (f := f)
  rw [ticks] at ratio
  rw [round, if_neg (mt magnitude_eq_zero.mp nz),
    fromRatio_exact (magnitude t f).den_pos hk hm ratio, ← ticks, signed]
  split
  · next h =>
    have neg := magnitude_neg.mp (of_decide_eq_true h)
    rw [if_neg (by omega), show -(t.natAbs : Int) = t by omega]
  · next h =>
    have pos : ¬ t < 0 := fun lt => h (decide_eq_true (magnitude_neg.mpr lt))
    rw [show (t.natAbs : Int) = t by omega]

/-- Core obligations shared by the reference rule and alternatives.
These laws alone do not characterise IEEE 754 conformance. -/
structure Rule where
  apply : Format → Rat → Bool → Value
  mem : ∀ f q s, space f (apply f q s)
  zero : ∀ f s, apply f 0 s = signed 0 s
  fixed : ∀ {f t}, space f (.finite t) → t ≠ 0 →
    ∀ sign, apply f (magnitude t f) sign = .finite t

def reference : Rule := ⟨round, round_mem, round_zero, round_fixed⟩

/-- XSD allows alternatives subject to IEEE 754-2008. The external
conformance judgement is an explicit parameter for each format. -/
def Permitted (ieee : Format → Rule → Prop) (f : Format) (rule : Rule) : Prop :=
  rule = reference ∨ ieee f rule

def Rule.interpret (rule : Rule) (f : Format) : Input → Value
  | .number q neg => rule.apply f q neg
  | .negInf => .negInf
  | .posInf => .posInf
  | .nan => .nan

noncomputable def Rule.lexical (rule : Rule) (f : Format) (s : String) : Option Value :=
  (parse s).map (rule.interpret f)

namespace Rule
variable (R : Rule) (f : Format)

theorem interpret_mem (i : Input) : space f (R.interpret f i) := by
  cases i
  · exact R.mem _ _ _
  all_goals trivial

theorem lexical_mem {s : String} {x : Value} (h : R.lexical f s = some x) :
    space f x := by
  obtain ⟨i, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact R.interpret_mem f i

theorem domain (s : String) :
    (∃ x, R.lexical f s = some x) ↔ ∃ i, Form s.toList i := by
  simp [lexical, Option.map_eq_some_iff, parse_iff]
  exact ⟨fun ⟨_, i, h, _⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨_, i, h, rfl⟩⟩

theorem image (x : Value) : (∃ s, R.lexical f s = some x) ↔ space f x := by
  refine ⟨fun h => h.elim fun _ v => R.lexical_mem f v, ?_⟩
  intro hx
  cases x with
  | finite t =>
    by_cases z : t = 0
    · subst t
      obtain ⟨s, hs⟩ := zero_witness false
      exact ⟨s, by simp [lexical, hs, interpret, R.zero, signed]⟩
    · obtain ⟨b, s, hs⟩ := number_witness (magnitude_decimal t f)
      exact ⟨s, by simp [lexical, hs, interpret, R.fixed hx z b]⟩
  | negativeZero =>
    obtain ⟨s, hs⟩ := zero_witness true
    exact ⟨s, by simp [lexical, hs, interpret, R.zero, signed]⟩
  | posInf => exact ⟨"INF", by simp [lexical, parse_inf, interpret]⟩
  | negInf => exact ⟨"-INF", by simp [lexical, parse_neg_inf, interpret]⟩
  | nan => exact ⟨"NaN", by simp [lexical, parse_nan, interpret]⟩

end Rule

noncomputable def code (l : WfLiteral) : Option (Format × Value) := do
  if l.val.direction ≠ none then none
  else
    let f ← format (literalTerm l).1
    let x ← reference.lexical f (literalTerm l).2
    return (f, x)

theorem code_iff {l : WfLiteral} {f : Format} {x : Value} :
    code l = some (f,x) ↔ l.val.direction = none ∧
      (literalTerm l).1 = f.iri ∧ reference.lexical f (literalTerm l).2 = some x := by
  by_cases h : l.val.direction = none
  · simp [code, h, Option.bind_eq_some_iff, format_eq_some]
  · simp [code, h]

theorem code_mem {l : WfLiteral} {f : Format} {x : Value} (h : code l = some (f,x)) :
    space f x := reference.lexical_mem f (code_iff.mp h).2.2

#print axioms round_fixed
#print axioms Rule.domain
#print axioms Rule.image
#print axioms code_iff

end L4Factoidal.OWL.DS.Floating
