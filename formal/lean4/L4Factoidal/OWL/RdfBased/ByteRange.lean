/-
OWL 2 RDF-Based Semantics (2012), Tables 5.6 and 5.8.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/
OWL 2 Structural Specification §4.1 and XSD 1.1 Part 2 §§3.4.13–3.4.25.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Real_Numbers.2C_Decimal_Numbers.2C_and_Integers
https://www.w3.org/TR/2012/REC-xmlschema11-2-20120405/#integer

Two range axioms can impose a finite interval on the targets of one
property. Cardinalities count distinct values independently of their
lexical forms. The overall domain can be infinite.
-/
import L4Factoidal.OWL.RdfBased.JointRange
import L4Factoidal.OWL.FiniteCardinality

namespace L4Factoidal.OWL.RdfBased.ByteRange
open L4Factoidal.RDF Spec2004 RL JointDatatypes DS.Numeric

variable {o : Options} {iri : WfIri → Prop} {tag : String → Prop} {r : Reading}
  {multiple : Bool} {v : Vocabulary} {i : RDF.Interp} {l : Assignment i}
  {p : Parameters i} {e : Domain o → i.idom}
  (sem : Rdf2004.Interpretation (rdf o iri tag r) multiple v l p e)
  {x z q : i.idom} {n : Nat}

include sem

/-- The lower and upper endpoints can come from different range
axioms. At capacity every nonnegative integer in the interval must
occur among the targets, even if the graph has no name for it. -/
theorem interval {a b : WfIri} {lo hi : Int}
    (ha : integerType a) (hb : integerType b)
    (bounds : ∀ t, inBounds a t → inBounds b t → lo ≤ t ∧ t ≤ hi)
    (left : i.iext (i.iIri rdfsRange) q (i.iIri a))
    (right : i.iext (i.iIri rdfsRange) q (i.iIri b))
    (many : Direct.AtLeast n (i.iext q x)) :
    n ≤ (hi - lo + 1).toNat ∧ (n = (hi - lo + 1).toNat →
      ∀ k : Nat, lo ≤ k → (k : Int) ≤ hi → i.iext q x (p.numbers.value k)) := by
  let value := fun t : Int => e ((Assembly.Input.embed o.xml ∘ real) (RealValue.ofRat ↑t))
  let point := fun j : Fin (hi - lo + 1).toNat => value (lo + j.val)
  have cover (y : i.idom) (edge : i.iext q x y) : ∃ j, point j = y := by
    obtain ⟨u,au,bu,rfl⟩ := JointRange.common sem
      (JointRange.real_named o (JointRange.integer_real ha))
      (JointRange.real_named o (JointRange.integer_real hb)) left right edge
    obtain ⟨s,as',rfl⟩ := ((numeric o).space_iff (JointRange.integer_real ha) _).mp au
    obtain ⟨t,bt,eq⟩ := ((numeric o).space_iff (JointRange.integer_real hb) _).mp bu
    cases (numeric o).injective eq
    obtain ⟨z,az,rfl⟩ := (space_integer ha _).mp as'
    obtain ⟨lower,upper⟩ := bounds z az ((integer_space_iff hb z).mp bt)
    refine ⟨⟨(z - lo).toNat,by omega⟩,?_⟩
    change value (lo + ↑(z - lo).toNat) = value z
    exact congrArg value (by omega)
  constructor
  · have le := Direct.atLeast_le_length (List.ofFn point)
      (fun y hy => List.mem_ofFn.mpr (cover y hy)) many
    rwa [List.length_ofFn] at le
  · rintro rfl k lk kh
    have hit := Direct.atLeast_exhausts point cover many ⟨((k : Int) - lo).toNat,by omega⟩
    rw [sem.values.numbers]
    change i.iext q x (value k)
    change i.iext q x (value (lo + ↑((k : Int) - lo).toNat)) at hit
    rwa [show lo + ↑((k : Int) - lo).toNat = (k : Int) by omega] at hit

theorem atLeast (member : icext i x z)
    (onP : i.iext (i.iIri owlOnProperty) z q)
    (count : i.iext (i.iIri owlCardinality) z (p.numbers.value n) ∨
      i.iext (i.iIri owlMinCardinality) z (p.numbers.value n)) :
    Direct.AtLeast n (i.iext q x) := by
  rcases count with count | count
  · exact ((sem.tables.restrictions.cardinality .exactly z n q count onP x).mp member).1
  · exact (sem.tables.restrictions.cardinality .minimum z n q count onP x).mp member

/-- Both minimum and exact cardinalities impose a lower bound.
The two range assertions may be identical. -/
theorem cardinality {a b : WfIri} {lo hi : Int}
    (ha : integerType a) (hb : integerType b)
    (bounds : ∀ t, inBounds a t → inBounds b t → lo ≤ t ∧ t ≤ hi)
    (left : i.iext (i.iIri rdfsRange) q (i.iIri a))
    (right : i.iext (i.iIri rdfsRange) q (i.iIri b))
    (member : icext i x z) (onP : i.iext (i.iIri owlOnProperty) z q)
    (count : i.iext (i.iIri owlCardinality) z (p.numbers.value n) ∨
      i.iext (i.iIri owlMinCardinality) z (p.numbers.value n)) :
    n ≤ (hi - lo + 1).toNat ∧ (n = (hi - lo + 1).toNat →
      ∀ k : Nat, lo ≤ k → (k : Int) ≤ hi → i.iext q x (p.numbers.value k)) :=
  interval sem ha hb bounds left right (atLeast sem member onP count)

variable (member : icext i x z) (onP : i.iext (i.iIri owlOnProperty) z q)
    (count : i.iext (i.iIri owlCardinality) z (p.numbers.value n))
    (byteRange : i.iext (i.iIri rdfsRange) q (i.iIri xsdByte))
include member onP count byteRange

/-- The inclusive byte interval runs from −128 through 127. -/
theorem byte : n ≤ 256 := by
  have bound := (cardinality sem (lo := -128) (hi := 127) (a := xsdByte) (b := xsdByte)
    (by decide) (by decide) (by intro t h _; simpa +decide [inBounds] using h)
    byteRange byteRange member onP (.inl count)).1
  rwa [show ((127 : Int) - -128 + 1).toNat = 256 by decide] at bound

/-- Intersecting with a nonnegative integer type leaves at most
128 byte values. Smaller or disjoint intervals are permitted. -/
theorem byte_nonnegative {a : WfIri} (ha : integerType a)
    (low : ∀ t, inBounds a t → 0 ≤ t)
    (other : i.iext (i.iIri rdfsRange) q (i.iIri a)) :
    n ≤ 128 ∧ (n = 128 → ∀ k : Nat, k ≤ 127 → i.iext q x (p.numbers.value k)) := by
  obtain ⟨le,all⟩ := cardinality sem (lo := 0) (hi := 127) (b := xsdByte)
    ha (by decide) (by intro t ht h; simp +decide [inBounds] at h; exact ⟨low t ht,h.2⟩)
    other byteRange member onP (.inl count)
  exact ⟨le,fun size k hk => all size k (by omega) (by omega)⟩

variable (unsignedRange : i.iext (i.iIri rdfsRange) q (i.iIri xsdUnsignedInt))
include unsignedRange

theorem byte_unsignedInt : n ≤ 128 :=
  (byte_nonnegative sem member onP count byteRange (a := xsdUnsignedInt)
    (by decide) (by intro t h; simp +decide [inBounds] at h; exact h.1) unsignedRange).1

theorem saturated_unsignedInt {k : Nat} (size : n = 128) (inside : k ≤ 127) :
    i.iext q x (p.numbers.value k) :=
  (byte_nonnegative sem member onP count byteRange (a := xsdUnsignedInt)
    (by decide) (by intro t h; simp +decide [inBounds] at h; exact h.1) unsignedRange).2
    size k inside

#print axioms interval
#print axioms atLeast
#print axioms cardinality
#print axioms byte
#print axioms byte_nonnegative
#print axioms byte_unsignedInt
#print axioms saturated_unsignedInt
end L4Factoidal.OWL.RdfBased.ByteRange
