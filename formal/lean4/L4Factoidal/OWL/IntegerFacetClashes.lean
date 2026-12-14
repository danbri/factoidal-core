/-
A sufficient inconsistency check for intersections of data ranges.
Only xsd:integer inclusive bounds and explicit enumerations are used.
Unsupported bounds and unknown literal values cannot exclude a candidate.
-/
import L4Factoidal.OWL.NumericClashes
import L4Factoidal.OWL.NumericRestrictions
import L4Factoidal.OWL.IntegerCode

namespace L4Factoidal.OWL.IntegerFacetClashes
open L4Factoidal.RDF Struct DS.Numeric RealValue

private def bounds (f : WfIri) : DataRange → List Int
  | .restriction dt fs =>
    if dt = xsdInteger then
      fs.filterMap fun (g,l) => if f = g then IntegerCode.read l else none
    else []
  | _ => []

private def omitted (z : Int) : DataRange → Bool
  | .complement (.oneOf ls) => ls.any (fun l => IntegerCode.read l == some z)
  | _ => false

private def below (z : Int) : DataRange → Bool
  | .oneOf ls => ls.all fun l => (IntegerCode.read l).any fun k => decide (k < z)
  | _ => false

private def impossible (n : Nat) (rs : List DataRange) : Bool :=
  decide (0 < n) && (rs.flatMap (bounds minInclusive)).any fun lo =>
    rs.any (below lo) || (rs.flatMap (bounds maxInclusive)).any fun hi =>
      decide (hi < lo) || (hi == lo && rs.any (omitted lo))

def check := NumericClashes.checkWhere impossible

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {v : DS.Vocabulary D}
    {e : RealValue → V} (laws : Agrees D e) {I : DS.Interpretation v Obj Data}

include laws

private theorem bound_sound {rs : List DataRange} {y : Data}
    (sat : ∀ r ∈ rs, I.range r y) {f : WfIri} (hf : Struct.DL.DatatypeVocabulary.Bound f.val)
    {b : Int} (hb : b ∈ rs.flatMap (bounds f)) :
    ∃ z : Int, I.embed (e (ofRat ↑z)) = y ∧ facet f (ofRat ↑b) (ofRat ↑z) := by
  obtain ⟨r, hr, h⟩ := List.mem_flatMap.mp hb
  have hit := sat r hr
  unfold bounds at h
  split at h
  · split at h
    · next eq =>
      subst eq
      obtain ⟨⟨g, l⟩, mem, read⟩ := List.mem_filterMap.mp h
      change (if f = g then IntegerCode.read l else none) = some b at read
      split at read
      · next hfg =>
        subst g
        rw [DS.Interpretation.range] at hit
        obtain ⟨z, rfl⟩ := (laws.integer_range I _).mp hit.1
        have fs : facetSpace xsdInteger f (ofRat ↑b) :=
          ⟨by decide, hf, .inr (integer_mem b)⟩
        exact ⟨z, rfl, ((laws.facet_iff I fs (IntegerCode.sound read) _).mp
          (hit.2 (f, l) mem)).2⟩
      · contradiction
    · contradiction
  · contradiction

private theorem no_smaller {z lo : Int} (hz : lo ≤ z) {r : DataRange}
    (hr : I.range r (I.embed (e (ofRat ↑z)))) (test : below lo r = true) : False := by
  unfold below at test
  split at test
  · rw [DS.Interpretation.range] at hr
    obtain ⟨l, hl, eq⟩ := hr
    have t := List.all_eq_true.mp test l hl
    simp only [Option.any_eq_true] at t
    obtain ⟨k, hk, lt⟩ := t
    rw [laws.literal I (IntegerCode.sound hk)] at eq
    have := (laws.embed_int I).mp eq
    have := of_decide_eq_true lt
    omega
  · contradiction

private theorem not_omitted {z : Int} {r : DataRange}
    (hr : I.range r (I.embed (e (ofRat ↑z)))) (test : omitted z r = true) : False := by
  unfold omitted at test
  split at test
  · rw [DS.Interpretation.range, DS.Interpretation.range] at hr
    obtain ⟨l, hl, eq⟩ := List.any_eq_true.mp test
    exact hr ⟨l, hl, laws.literal I (IntegerCode.sound (eq_of_beq eq))⟩
  · contradiction

private theorem impossible_sound {n : Nat} {rs : List DataRange} {P : Data → Prop}
    (many : Direct.AtLeast n P) (valid : ∀ y, P y → ∀ r ∈ rs, I.range r y)
    (h : impossible n rs = true) : False := by
  simp only [impossible, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨pos, lo, low, rest⟩ := h
  obtain ⟨f, _, ok⟩ := many
  have sat := valid _ (ok ⟨0, pos⟩)
  obtain ⟨z, ez, hz⟩ := bound_sound laws sat (by decide) low
  have lz : lo ≤ z := by simpa [Rat.intCast_le_intCast] using hz
  rcases rest with ⟨r, hr, test⟩ | ⟨hi, upper, test⟩
  · exact no_smaller laws lz (I := I) (ez.symm ▸ sat r hr) test
  · obtain ⟨k, ek, hk⟩ := bound_sound laws sat (by decide) upper
    have kh : k ≤ hi := by simpa [Rat.intCast_le_intCast] using hk
    have zk := (laws.embed_int I).mp (ez.trans ek.symm)
    rcases test with lt | ⟨eq, r, hr, test⟩
    · omega
    · have eqz : lo = z := by omega
      rw [eqz] at test
      exact not_omitted laws (I := I) (ez.symm ▸ sat r hr) test

omit laws in
theorem sound (v : DS.Vocabulary D) (a : Agrees D e) {xs : List Axiom} (h : check xs = true) :
    ¬ DS.Satisfiable v (fun z => z ∈ xs) :=
  NumericClashes.soundWhere v (fun many valid hit => impossible_sound a many valid hit) h

section
private def lit (s : String) : WfLiteral := ⟨⟨s, xsdInteger, none, none⟩, rfl⟩
private def bound (f : WfIri) (s : String) : DataRange := .restriction xsdInteger [(f, lit s)]

#guard impossible 1 [bound minInclusive "4", bound maxInclusive "3"]
#guard !impossible 0 [bound minInclusive "4", bound maxInclusive "3"]
#guard !impossible 1 [bound minInclusive "3", bound maxInclusive "3"]
#guard impossible 1 [bound minInclusive "4", .oneOf [lit "2", lit "3"]]
#guard !impossible 1 [bound minInclusive "4", .oneOf [lit "2", lit "04"]]
#guard !impossible 1 [bound minInclusive "4", .oneOf [lit "2", lit "malformed"]]
#guard impossible 1 [interval (lit "04") (lit "+4"), .complement (.oneOf [lit "4"])]
#guard !impossible 1 [interval (lit "04") (lit "5"), .complement (.oneOf [lit "4"])]
end

#print axioms sound

end L4Factoidal.OWL.IntegerFacetClashes
