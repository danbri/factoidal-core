/-
A checked client of OWL 2 Structural Specification §4.7. Decide
membership of a known time value in selected data ranges. A mismatch
can refute a required filler. A match can certify a proposed model.
Unsupported syntax and non-time literals give no evidence.
-/
import L4Factoidal.OWL.TimeSemantics
import L4Factoidal.OWL.TimeCode
import L4Factoidal.OWL.RangeWitness
import L4Factoidal.OWL.NumericClashes

namespace L4Factoidal.OWL.TimeCheck
open L4Factoidal.RDF Struct Struct.DL.DatatypeVocabulary DS.Time

private def ready (t : WfIri) (p : WfIri × WfLiteral) : Bool :=
  decide (Bound p.1.val) && (readCode p.2).any fun b => decide (accepts t b.zone)

private def passes (x : Value) (p : WfIri × WfLiteral) : Bool :=
  (readCode p.2).any fun b => decide (facet p.1 b x)

/-- Reuse a known value's zone to check membership in dateTimeStamp.
A restriction uses the same four bounds for both time datatypes. -/
private def inspect (x : Value) : DataRange → Option Bool
  | .datatype t =>
    if Instant t.val then some (decide (accepts t x.zone)) else none
  | .oneOf ls =>
    if ls.all (fun l => (readCode l).isSome) then some (decide (x ∈ ls.filterMap readCode))
    else none
  | .restriction t fs =>
    if Instant t.val ∧ fs.all (ready t) then
      some (decide (accepts t x.zone) && fs.all (passes x))
    else none
  | _ => none

def test (l : WfLiteral) (r : DataRange) : Option Bool := (readCode l).bind fun x => inspect x r

private def reject (n : Nat) (rs : List DataRange) : Bool :=
  decide (0 < n) && rs.any fun
    | .oneOf ls => ls.all fun l => rs.any fun r => test l r == some false
    | _ => false

def model (xs : List Axiom) : Bool :=
  RangeWitness.check (fun l r => test l r == some true) xs

def clash (xs : List Axiom) : Bool := NumericClashes.checkWhere reject xs

variable {V Obj Data : Type} {D : DS.DatatypeMap V} {e : Value → V}
  {v : DS.Vocabulary D} (laws : Agrees D e) (I : DS.Interpretation v Obj Data)

include laws

private theorem passes_iff {t : WfIri} {p : WfIri × WfLiteral} {x : Value}
    (hx : space t x) (h : ready t p = true) :
    passes x p = true ↔ I.facet t p.1 p.2 (I.embed (e x)) := by
  simp only [ready, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true, readCode_eq] at h
  obtain ⟨hg, b, hb, z⟩ := h
  rw [laws.facet_iff I hb ⟨(code_mem hb).1, z⟩ hg hx]
  simp [passes, readCode_eq, hb]

theorem test_iff {l : WfLiteral} {r : DataRange} {b : Bool} (h : test l r = some b) :
    b = true ↔ I.range r (I.literal l) := by
  obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
  rw [readCode_eq] at hx
  have ok := (code_mem hx).1
  cases r <;> simp only [inspect] at h <;> try contradiction
  all_goals split at h <;> try contradiction
  all_goals cases h; rw [DS.Interpretation.range]
  case datatype.isTrue ht =>
    rw [laws.literal I hx, laws.datatype_iff I ht ok, decide_eq_true_eq]
  case oneOf.isTrue all =>
    simp only [decide_eq_true_eq, List.mem_filterMap]
    constructor
    · rintro ⟨m, hm, val⟩
      rw [readCode_eq] at val
      exact ⟨m, hm, (laws.same_value I val hx).mpr rfl⟩
    · rintro ⟨m, hm, eq⟩
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp all m hm)
      refine ⟨m, hm, ?_⟩
      rw [readCode_eq] at hy ⊢
      rw [hy, (laws.same_value I hy hx).mp eq]
  case restriction.isTrue readyAll =>
    rw [laws.literal I hx, laws.datatype_iff I readyAll.1 ok, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true]
    exact and_congr_right fun z => forall_congr' fun p => forall_congr' fun hp =>
      passes_iff laws I ⟨ok, z⟩ (List.all_eq_true.mp readyAll.2 p hp)

omit laws in
theorem model_sound (v : DS.Vocabulary D) {e : Value → V} (laws : Agrees D e)
    {xs : List Axiom} (h : model xs = true) : DS.Satisfiable v (fun a => a ∈ xs) := by
  refine RangeWitness.sound v (test := fun l r => test l r == some true) ?_ h
  intro _ _ J _ _ eq
  exact (test_iff laws J (beq_iff_eq.mp eq)).mp rfl

omit laws in
theorem clash_sound (v : DS.Vocabulary D) {e : Value → V} (laws : Agrees D e)
    {xs : List Axiom} (h : clash xs = true) : ¬ DS.Satisfiable v (fun a => a ∈ xs) := by
  refine NumericClashes.soundWhere v (reject := reject) ?_ h
  intro _ _ J n rs P many required bad
  obtain ⟨pos, hit⟩ := Bool.and_eq_true_iff.mp bad
  obtain ⟨_, _, values⟩ := many
  have member := required _ (values ⟨0, of_decide_eq_true pos⟩)
  obtain ⟨r, hr, no⟩ := List.any_eq_true.mp hit
  split at no
  · have hr' := member _ hr
    rw [DS.Interpretation.range] at hr'
    obtain ⟨l, hl, eq⟩ := hr'
    obtain ⟨d, hd, fail⟩ := List.any_eq_true.mp (List.all_eq_true.mp no l hl)
    have inside := member d hd
    rw [← eq] at inside
    exact Bool.false_ne_true ((test_iff laws J (beq_iff_eq.mp fail)).mpr inside)
  · contradiction

#print axioms test_iff
#print axioms model_sound
#print axioms clash_sound

end L4Factoidal.OWL.TimeCheck
