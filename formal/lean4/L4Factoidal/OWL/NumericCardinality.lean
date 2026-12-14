/-
OWL 2 Direct Semantics §2.2.3, Table 4. Exact data cardinality on
integer intervals. The only finiteness here is that of the qualifying
range. The interpretation and the property may be infinite.
-/
import L4Factoidal.OWL.NumericRestrictions
import L4Factoidal.OWL.FiniteCardinality

namespace L4Factoidal.OWL.DS.Numeric.Agrees
open L4Factoidal.RDF RealValue

variable {V Obj Data : Type} {D : DatatypeMap V} {e : RealValue → V}
  (laws : Agrees D e) {v : Vocabulary D} (I : Interpretation v Obj Data)
  {p : WfIri} {x : Obj} {l u : WfLiteral} {lo hi : Int} {n : Nat}

private def point (I : Interpretation v Obj Data) (e : RealValue → V)
    (lo : Int) (i : Fin n) : Data := I.embed (e (ofRat ↑(lo + i.val)))

private theorem index (size : n = (hi - lo + 1).toNat)
    {z : Int} (a : lo ≤ z) (b : z ≤ hi) : ∃ i : Fin n, lo + i.val = z :=
  ⟨⟨(z - lo).toNat, by omega⟩, by simp; omega⟩

include laws

private theorem covers (hl : code l = some ↑lo) (hu : code u = some ↑hi)
    (size : n = (hi - lo + 1).toNat) (y : Data)
    (hy : I.dataFillers x p (some (interval l u)) y) :
    ∃ i : Fin n, point I e lo i = y := by
  obtain ⟨z, a, b, rfl⟩ :=
    (laws.interval_iff I hl hu _).mp (hy.2 _ rfl)
  obtain ⟨i, eq⟩ := index size a b
  exact ⟨i, by rw [point, eq]⟩

/-- A total data property witnesses the qualified count. -/
theorem exact_interval (hl : code l = some ↑lo) (hu : code u = some ↑hi)
    (size : n = (hi - lo + 1).toNat) (total : ∀ y, I.dp p x y) :
    I.expr (.dataExactCard n p (some (interval l u))) x := by
  rw [Interpretation.expr]
  refine ⟨⟨point I e lo, ?_, ?_⟩, Direct.not_atLeast_succ _ (covers laws I hl hu size)⟩
  · intro i j eq
    have h : lo + i.val = lo + j.val := (laws.embed_int I).mp eq
    omega
  · intro i
    refine ⟨total _, ?_⟩
    intro r hr
    cases hr
    exact (laws.interval_iff I hl hu _).mpr ⟨lo + i.val, by omega, by omega, rfl⟩

/-- An interval filled to capacity leaves no qualifying integer out.
No constraint on unqualified successors is needed. -/
theorem saturated_interval (hl : code l = some ↑lo) (hu : code u = some ↑hi)
    (size : n = (hi - lo + 1).toNat)
    (h : I.expr (.dataExactCard n p (some (interval l u))) x)
    {a : WfLiteral} {z : Int} (ha : code a = some ↑z) (low : lo ≤ z) (high : z ≤ hi) :
    I.dp p x (I.literal a) := by
  rw [Interpretation.expr] at h
  obtain ⟨i, eq⟩ := index size low high
  have dp := (Direct.atLeast_exhausts _ (covers laws I hl hu size) h.1 i).1
  rw [point, eq] at dp
  rwa [laws.literal I ha]

#print axioms exact_interval
#print axioms saturated_interval

end L4Factoidal.OWL.DS.Numeric.Agrees
