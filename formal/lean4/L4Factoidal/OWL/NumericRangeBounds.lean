/-
OWL 2 Structural Specification §4.1, Direct Semantics Tables 3, 4, 7.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Real_Numbers.2C_Decimal_Numbers.2C_and_Integers
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

An integer value can belong to several datatypes. Intersect constraints
on the value in one common domain. The cover of qualifying data values
may be finite even when the domain and property extension are infinite.
-/
import L4Factoidal.OWL.NumericRestrictions
import L4Factoidal.OWL.FiniteCardinality

namespace L4Factoidal.OWL.DS.Numeric
open L4Factoidal.RDF Struct.DL.DatatypeVocabulary RealValue

/-- Integer datatypes in the OWL 2 datatype map are order convex. -/
theorem inBounds_between {dt : WfIri} {lo hi z : Int}
    (low : inBounds dt lo) (high : inBounds dt hi) (a : lo ≤ z) (b : z ≤ hi) :
    inBounds dt z := by
  rcases inBounds_type low with h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals simp +decide [inBounds,h] at low high ⊢ <;> omega

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}
    {e : RealValue → V} {I : Interpretation v Obj Data}
    {P : Data → Prop} {n : Nat} {lo hi : Int}

/-- Only inclusion in the closed integer interval is required. -/
def IntegerCover (I : Interpretation v Obj Data) (e : RealValue → V)
    (P : Data → Prop) (lo hi : Int) : Prop :=
  ∀ y, P y → ∃ z : Int, lo ≤ z ∧ z ≤ hi ∧ I.embed (e (ofRat ↑z)) = y

namespace Agrees
variable (laws : Agrees D e) (I : Interpretation v Obj Data)
include laws

theorem integer_datatype_iff {dt : WfIri} (t : integerType dt) (y : Data) :
    I.datatype dt y ↔ ∃ z : Int, inBounds dt z ∧ I.embed (e (ofRat ↑z)) = y := by
  have valid : RealFamily dt.val := (realFamily_iff dt).mpr (.inr (.inr (.inr t)))
  rw [I.agrees _ (laws.name valid)]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (laws.space_iff valid a).mp ha
    obtain ⟨z, hz, rfl⟩ := (space_integer t _).mp hx
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, laws.mem ((integer_space_iff t z).mpr hz), rfl⟩

/-- Different range constraints can supply the two bounds. Injectivity
of the numeric embedding ensures they constrain the same integer. -/
theorem integer_cover {left right : WfIri} (l : integerType left) (r : integerType right)
    (low : ∀ z, inBounds left z → lo ≤ z) (high : ∀ z, inBounds right z → z ≤ hi)
    (a : ∀ y, P y → I.datatype left y) (b : ∀ y, P y → I.datatype right y) :
    IntegerCover I e P lo hi := by
  intro y hy
  obtain ⟨z, hz, rfl⟩ := (laws.integer_datatype_iff I l _).mp (a y hy)
  obtain ⟨w, hw, eq⟩ := (laws.integer_datatype_iff I r _).mp (b _ hy)
  cases (laws.embed_int I).mp eq
  exact ⟨_, low _ hz, high _ hw, rfl⟩

theorem range_of_cover {dt : WfIri} (cover : IntegerCover I e P lo hi)
    (low : inBounds dt lo) (high : inBounds dt hi) (y : Data) (hy : P y) :
    I.datatype dt y := by
  obtain ⟨z, a, b, eq⟩ := cover y hy
  exact (laws.integer_datatype_iff I (inBounds_type low) y).mpr
    ⟨z, inBounds_between low high a b, eq⟩

end Agrees

namespace IntegerCover

private def point (I : Interpretation v Obj Data) (e : RealValue → V) (lo : Int)
    (i : Fin n) : Data := I.embed (e (ofRat ↑(lo + i.val)))

private theorem index (size : n = (hi - lo + 1).toNat) {z : Int}
    (a : lo ≤ z) (b : z ≤ hi) : ∃ i : Fin n, lo + i.val = z :=
  ⟨⟨(z - lo).toNat, by omega⟩, by simp; omega⟩

private theorem enumerate (cover : IntegerCover I e P lo hi)
    (size : n = (hi - lo + 1).toNat) (y : Data) (hy : P y) :
    ∃ i : Fin n, point I e lo i = y := by
  obtain ⟨z, a, b, rfl⟩ := cover y hy
  obtain ⟨i, eq⟩ := index size a b
  exact ⟨i, by rw [point, eq]⟩

/-- This also handles disjoint ranges, whose intersection has size zero. -/
theorem capacity (cover : IntegerCover I e P lo hi) (many : Direct.AtLeast n P) :
    n ≤ (hi - lo + 1).toNat := by
  have le := Direct.atLeast_le_length (List.ofFn (point I e lo (n := (hi - lo + 1).toNat)))
    (fun y hy => List.mem_ofFn.mpr (cover.enumerate rfl y hy)) many
  rwa [List.length_ofFn] at le

/-- A lower bound attaining the capacity forces every integer in the
cover, regardless of the datatype or spelling of a literal naming it. -/
theorem saturated (cover : IntegerCover I e P lo hi) (laws : Agrees D e)
    (many : Direct.AtLeast n P) (size : n = (hi - lo + 1).toNat)
    {a : WfLiteral} {z : Int} (ha : code a = some ↑z) (low : lo ≤ z) (high : z ≤ hi) :
    P (I.literal a) := by
  obtain ⟨i, eq⟩ := index size low high
  have hit := Direct.atLeast_exhausts _ (cover.enumerate size) many i
  rw [point, eq] at hit
  rwa [laws.literal I ha]

end IntegerCover

#print axioms inBounds_between
#print axioms Agrees.integer_datatype_iff
#print axioms Agrees.integer_cover
#print axioms Agrees.range_of_cover
#print axioms IntegerCover.capacity
#print axioms IntegerCover.saturated

end L4Factoidal.OWL.DS.Numeric
