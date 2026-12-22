/-
OWL 2 Direct Semantics (2012), Tables 3, 4 and 7.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

If a predicate on the data domain picks out exactly the values of a
finite injection of integers, its cardinality, integer range inclusion
and literal membership can be read off from that injection. The ambient
object and data domains remain arbitrary.
-/
import L4Factoidal.OWL.NumericRangeBounds

namespace L4Factoidal.OWL.DS.Numeric
open L4Factoidal.RDF RealValue

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}
    {I : Interpretation v Obj Data} {e : RealValue → V}
    {n : Nat} {f : Fin n → Int} {P : Data → Prop}

structure IntegerEnumeration (I : Interpretation v Obj Data) (e : RealValue → V)
    (P : Data → Prop) {n : Nat} (f : Fin n → Int) : Prop where
  distinct : ∀ i j, f i = f j → i = j
  membership : ∀ y, P y ↔ ∃ i, I.embed (e (ofRat ↑(f i))) = y

namespace IntegerEnumeration
variable (s : IntegerEnumeration I e P f) (laws : Agrees D e)
include s laws

theorem count (k : Nat) : Direct.AtLeast k P ↔ k ≤ n := by
  let value := fun i => I.embed (e (ofRat ↑(f i)))
  constructor
  · intro many
    have bound := Direct.atLeast_le_length (List.ofFn value)
      (fun y hy => List.mem_ofFn.mpr ((s.membership y).mp hy)) many
    rwa [List.length_ofFn] at bound
  · intro le
    let index := fun i : Fin k => i.castLE le
    refine ⟨fun i => value (index i), ?_, fun i => (s.membership _).mpr ⟨index i,rfl⟩⟩
    intro i j eq
    have same := congrArg Fin.val (s.distinct (index i) (index j) ((laws.embed_int I).mp eq))
    exact Fin.ext same

theorem literal_mem {l : WfLiteral} {z : Int} (h : code l = some ↑z) :
    P (I.literal l) ↔ ∃ i, f i = z := by
  rw [laws.literal I h, s.membership]
  exact exists_congr fun _ => laws.embed_int I

theorem subset_iff {t : WfIri} (ht : integerType t) :
    (∀ y, P y → I.datatype t y) ↔ ∀ i, inBounds t (f i) := by
  constructor
  · intro sub i
    obtain ⟨z, hz, eq⟩ := (laws.integer_datatype_iff I ht _).mp
      (sub _ ((s.membership _).mpr ⟨i, rfl⟩))
    rwa [← (laws.embed_int I).mp eq]
  · intro all y hy
    obtain ⟨i,eq⟩ := (s.membership y).mp hy
    exact (laws.integer_datatype_iff I ht _).mpr ⟨f i, all i, eq⟩

#print axioms count
#print axioms literal_mem
#print axioms subset_iff

end IntegerEnumeration
end L4Factoidal.OWL.DS.Numeric
