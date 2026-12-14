/-
A sufficient test for empty intersections of OWL 2 floating-point
restrictions. Structural Specification §4.2, Direct Semantics Tables
3 and 4, XSD 1.1 Part 2 §§3.3.4.1 and 3.3.5.1.

Each bounding facet specifies a range of tick counts. Consecutive
integers need not both be representable. Use the precision-specific
spacing to rule out gaps even away from zero. An empty intersection
certifies inconsistency only when at least one filler is required.
-/
import L4Factoidal.OWL.FloatingCode
import L4Factoidal.OWL.FloatingGrid
import L4Factoidal.OWL.FloatingSemantics
import L4Factoidal.OWL.NumericClashes

namespace L4Factoidal.OWL.FloatingFacetCheck
open L4Factoidal.RDF Struct Struct.DL.DatatypeVocabulary DS.Floating

private def limit (f : Format) : Int := ↑f.maxTicks + 1

/-- Infinities are one step beyond the finite extrema. Facets reject
NaN outright, so its placeholder rank has no semantic significance.
The two zeros share a rank, which may only be used for comparison. -/
private def rank (f : Format) : Value → Int
  | .finite t => t
  | .negativeZero | .nan => 0
  | .posInf => limit f
  | .negInf => -limit f

private theorem interior {f : Format} {x : Value} (hx : space f x) :
    x = .negInf ∨ x = .posInf ∨ (-limit f < rank f x ∧ rank f x < limit f) := by
  cases x
  case finite =>
    have h := finite_bound hx
    simp [rank, limit]
    omega
  all_goals simp [rank, limit] <;> omega

private theorem rank_lt {f : Format} {a b : Value} (ha : space f a) (hb : space f b)
    (h : less a b) : rank f a < rank f b := by
  have left := interior ha
  have right := interior hb
  cases a <;> cases b <;> simp [rank, less] at h left right ⊢ <;> unfold limit at * <;> omega

private theorem rank_le {f : Format} {a b : Value} (ha : space f a) (hb : space f b)
    (h : less a b ∨ equal a b) : rank f a ≤ rank f b := by
  rcases h with lt | eq
  · exact Int.le_of_lt (rank_lt ha hb lt)
  rcases ((equal_iff a b).mp eq).2 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals exact Int.le_refl _

private abbrev Interval := Int × Int

private def interval (f : Format) (g : WfIri) (b : Value) : Interval :=
  if b = .nan then (1, 0)
  else if g.val = xsd "minInclusive" then (rank f b, limit f)
  else if g.val = xsd "maxInclusive" then (-limit f, rank f b)
  else if g.val = xsd "minExclusive" then (rank f b + 1, limit f)
  else (-limit f, rank f b - 1)

private def contains (t : Int) (c : Interval) : Prop := c.1 ≤ t ∧ t ≤ c.2

private theorem interval_ok {f : Format} {g : WfIri} {b x : Value}
    (hb : space f b) (hx : space f x) (h : facet g b x) :
    contains (rank f x) (interval f g b) := by
  have ne : b ≠ .nan := by rintro rfl; exact nan_bound g x h
  have bounds : -limit f ≤ rank f x ∧ rank f x ≤ limit f := by
    rcases interior hx with rfl | rfl | pair
    · simp [rank, limit]; omega
    · simp [rank, limit]; omega
    · exact ⟨Int.le_of_lt pair.1, Int.le_of_lt pair.2⟩
  rcases h with ⟨name, cmp⟩ | ⟨name, cmp⟩ | ⟨name, cmp⟩ | ⟨name, cmp⟩
  all_goals simp (config := { decide := true }) [contains, interval, ne, name]
  · exact ⟨rank_le hb hx cmp, bounds.2⟩
  · exact ⟨bounds.1, rank_le hx hb cmp⟩
  · exact ⟨rank_lt hb hx cmp, bounds.2⟩
  · have := rank_lt hx hb cmp
    omega

/-- Compare bounds only within one format. Unreadable lexical forms
and unsupported facets never contribute an interval. -/
private def readBound (f : Format) (p : WfIri × WfLiteral) : Option Interval := do
  let (u, b) ← readCode p.2
  if u = f ∧ Bound p.1.val then some (interval f p.1 b) else none

private def windows (f : Format) : DataRange → List Interval
  | .restriction dt fs => if dt = f.iri then fs.filterMap (readBound f) else []
  | _ => []

/-- A finite interval on one side of zero can miss the grid.
Work with absolute values on the negative side. Infinities occupy
separate endpoint ranks outside the finite grid. -/
private def noPoint (f : Format) (lo hi : Int) : Bool :=
  decide (hi < lo) ||
  (decide (0 < lo ∧ hi < limit f) && decide (hi.toNat < nextTick f lo.toNat)) ||
  (decide (hi < 0 ∧ -limit f < lo) && decide ((-lo).toNat < nextTick f (-hi).toNat))

private theorem point {f : Format} {x : Value} {lo hi : Int} (hx : space f x)
    (low : lo ≤ rank f x) (high : rank f x ≤ hi) (h : noPoint f lo hi = true) : False := by
  simp only [noPoint, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have pos : 0 < limit f := by unfold limit; omega
  cases x with
  | finite t =>
    simp only [rank] at low high
    rcases h with (lt | ⟨⟨l, _⟩, gap⟩) | ⟨⟨u, _⟩, gap⟩
    · omega
    · have := nextTick_le (n := lo.toNat) hx (by omega)
      omega
    · have := nextTick_le (n := (-hi).toNat) hx (by omega)
      omega
  | _ => simp only [rank] at low high; omega

private def empty (f : Format) (rs : List DataRange) : Bool :=
  let cs := rs.flatMap (windows f)
  cs.any fun a => cs.any fun b => noPoint f b.1 a.2

private def reject (n : Nat) (rs : List DataRange) : Bool :=
  decide (0 < n) && (empty .single rs || empty .double rs)

def check (xs : List Axiom) : Bool := NumericClashes.checkWhere reject xs

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    {I : DS.Interpretation v Obj Data} {e : Format → Value → V}
    {r : DS.Numeric.RealValue → V} (laws : Agrees D e r)

include laws

private theorem required {f : Format} {c : Interval} {d : DataRange} {y : Data}
    (hc : c ∈ windows f d) (hy : I.range d y) :
    I.datatype f.iri y ∧ ∀ x, space f x → I.embed (e f x) = y → contains (rank f x) c := by
  cases d <;> simp only [windows, List.not_mem_nil] at hc <;> try contradiction
  split at hc
  · next dt =>
    subst_vars
    rw [DS.Interpretation.range] at hy
    refine ⟨hy.1, fun x hx eq => ?_⟩
    obtain ⟨p, hp, h⟩ := List.mem_filterMap.mp hc
    obtain ⟨⟨u, b⟩, val, h⟩ := Option.bind_eq_some_iff.mp h
    change (if u = f ∧ Bound p.1.val then some (interval f p.1 b) else none) = some c at h
    split at h
    · next same =>
      obtain ⟨rfl, kind⟩ := same
      cases h
      have fac := hy.2 p hp
      rw [← eq] at fac
      have hb := readCode_sound val
      exact interval_ok (code_mem hb) hx ((laws.facet_iff I hb kind x hx).mp fac)
    · contradiction
  · contradiction

private theorem empty_sound {f : Format} {rs : List DataRange} {y : Data}
    (hy : ∀ d ∈ rs, I.range d y) (h : empty f rs = true) : False := by
  obtain ⟨a, ha, h⟩ := List.any_eq_true.mp h
  obtain ⟨b, hb, lt⟩ := List.any_eq_true.mp h
  obtain ⟨d, hd, ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨s, hs, hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨mem, left⟩ := required laws ha (hy d hd)
  obtain ⟨x, hx, eq⟩ := (laws.datatype_iff I f y).mp mem
  have right := (required laws hb (hy s hs)).2 x hx eq
  exact point hx right.1 (left x hx eq).2 lt

private theorem impossible {n : Nat} {rs : List DataRange} {P : Data → Prop}
    (many : Direct.AtLeast n P) (valid : ∀ y, P y → ∀ d ∈ rs, I.range d y)
    (h : reject n rs = true) : False := by
  obtain ⟨pos, problem⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ys, _, ok⟩ := many
  have hy := valid _ (ok ⟨0, of_decide_eq_true pos⟩)
  exact (Bool.or_eq_true_iff.mp problem).elim (empty_sound laws hy) (empty_sound laws hy)

omit laws in
theorem sound (v : DS.Vocabulary D) {e : Format → Value → V}
    {r : DS.Numeric.RealValue → V} (laws : Agrees D e r)
    {xs : List Axiom} (h : check xs = true) : ¬ DS.Satisfiable v (fun a => a ∈ xs) :=
  NumericClashes.soundWhere v (reject := reject) (impossible laws) h

#print axioms sound

section Controls

private def p : WfIri := ⟨"urn:p", rfl⟩
private def a := Individual.named ⟨"urn:a", rfl⟩
private def lo : WfIri := ⟨xsd "minExclusive", rfl⟩
private def hi : WfIri := ⟨xsd "maxExclusive", rfl⟩
private def fromVal : WfIri := ⟨xsd "minInclusive", rfl⟩
private def through : WfIri := ⟨xsd "maxInclusive", rfl⟩
private def lit (f : Format) (s : String) : WfLiteral :=
  ⟨⟨s, f.iri, none, none⟩, by cases f <;> rfl⟩
private def bounds (f : Format) (bs : List (WfIri × String)) :=
  DataRange.restriction f.iri (bs.map fun (g,s) => (g, lit f s))
private def someValue (d : DataRange) :=
  Axiom.classAssertion [] (.dataSomeValuesFrom [p] d) a
private def allValues (d : DataRange) :=
  Axiom.classAssertion [] (.dataAllValuesFrom [p] d) a
private def gap (f : Format) (s t : String) :=
  someValue (bounds f [(lo, s), (hi, t)])

#guard check [gap .single "0.0" "1.401298464324817e-45"]
#guard check [gap .single "-1.4e-45" "-0"]
#guard check [gap .single "1.4e-45" "2.8e-45"]
#guard check [gap .single "-2.8e-45" "-1.4e-45"]
#guard check [gap .double "-0" "4.94e-324"]
#guard !check [gap .single "0" "2.8e-45"]
#guard !check [gap .double "0" "1.4e-45"]
#guard !check [gap .single "-1.4e-45" "1.4e-45"]
#guard check [someValue (bounds .single [(through, "0"), (lo, "-0")])]
#guard !check [someValue (bounds .single [(fromVal, "0"), (through, "-0")])]
#guard check [someValue (bounds .single [(lo, "INF")])]
#guard check [someValue (bounds .double [(hi, "-INF")])]
#guard !check [someValue (bounds .double [(through, "-INF")])]
#guard check [someValue (bounds .double [(fromVal, "NaN")])]
#guard !check [allValues (bounds .double [(fromVal, "NaN")])]
#guard !check [someValue (bounds .single [(hi, "invalid")])]
#guard check [someValue (bounds .single [(lo, "0")]), allValues (bounds .single [(hi, "1.4e-45")])]
#guard !check [someValue (bounds .single [(lo, "0")]), allValues (bounds .double [(hi, "4.94e-324")])]
#guard !check [someValue (.restriction Format.single.iri [(lo, lit .double "NaN")])]

-- Gaps between adjacent normal numbers, with integer counts between
-- the endpoints that do not correspond to any value at this precision.
#guard check [gap .single "16777216" "16777218"]
#guard check [gap .single "-16777218" "-16777216"]
#guard !check [gap .single "16777216" "16777220"]
#guard !check [gap .double "16777216" "16777218"]
#guard check [gap .double "9007199254740992" "9007199254740994"]
#guard !check [gap .double "9007199254740992" "9007199254740996"]
#guard check [gap .single "1" "1.00000011920928955078125"]
#guard !check [gap .single "1" "1.0000002384185791015625"]

end Controls
end L4Factoidal.OWL.FloatingFacetCheck
