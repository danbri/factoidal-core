/-
OWL 2 Structural Specification §4.1 and Direct Semantics §2.2.2, Table 3.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Transfer of numeric facet semantics to arbitrary Direct interpretations.
In particular a closed integer interval contains every integer between
its endpoints and no other data values.
-/
import L4Factoidal.OWL.NumericSemantics

namespace L4Factoidal.OWL.DS.Numeric
open L4Factoidal.RDF Struct.DL.DatatypeVocabulary RealValue

def minInclusive : WfIri := ⟨xsd "minInclusive", rfl⟩
def maxInclusive : WfIri := ⟨xsd "maxInclusive", rfl⟩
def minExclusive : WfIri := ⟨xsd "minExclusive", rfl⟩
def maxExclusive : WfIri := ⟨xsd "maxExclusive", rfl⟩

@[simp] theorem min_inc (b x : RealValue) : facet minInclusive b x ↔ b ≤ x := by
  simp (config := { decide := true }) [facet]
@[simp] theorem max_inc (b x : RealValue) : facet maxInclusive b x ↔ x ≤ b := by
  simp (config := { decide := true }) [facet]
@[simp] theorem min_exc (b x : RealValue) : facet minExclusive b x ↔ b < x := by
  simp (config := { decide := true }) [facet]
@[simp] theorem max_exc (b x : RealValue) : facet maxExclusive b x ↔ x < b := by
  simp (config := { decide := true }) [facet]

theorem integer_mem (z : Int) : space xsdInteger (ofRat ↑z) :=
  (integer_space_iff (by decide) z).mpr (integer_unbounded z)

def interval (l u : WfLiteral) : Struct.DataRange :=
  .restriction xsdInteger [(minInclusive, l), (maxInclusive, u)]

namespace Agrees
variable {V Obj Data : Type} {D : DatatypeMap V} {e : RealValue → V}
  (laws : Agrees D e) {v : Vocabulary D} (I : Interpretation v Obj Data)

include laws

theorem facet_space {dt f : WfIri} {b : RealValue} (h : facetSpace dt f b) :
    D.facetSpace dt f (e b) := by
  rw [(laws.agreement _ (laws.name h.1) h.1).2.2.1]
  exact ⟨b, h, rfl⟩

theorem facet_extension {dt f : WfIri} {b : RealValue} (h : facetSpace dt f b)
    (x : RealValue) :
    D.facetExtension dt f (e b) (e x) ↔ space dt x ∧ facet f b x := by
  rw [(laws.agreement _ (laws.name h.1) h.1).2.2.2 f _ (laws.facet_space h)]
  constructor
  · rintro ⟨⟨z, hz, eq⟩, b', x', test, eb, ex⟩
    cases laws.injective eq
    cases laws.injective eb
    cases laws.injective ex
    exact ⟨hz, test⟩
  · rintro ⟨hx, test⟩
    exact ⟨⟨x, hx, rfl⟩, b, x, test, rfl, rfl⟩

theorem facet_iff {dt f : WfIri} {l : WfLiteral} {b : Rat}
    (h : facetSpace dt f (ofRat b)) (val : code l = some b) (x : RealValue) :
    I.facet dt f l (I.embed (e x)) ↔ space dt x ∧ facet f (ofRat b) x := by
  rw [← laws.facet_extension h]
  constructor
  · rintro ⟨a, z, ha, hz, he, test⟩
    cases Option.some.inj (ha.symm.trans (laws.value val))
    cases I.injective hz (laws.mem (space_real x)) he
    exact ⟨hz, test⟩
  · exact fun h => ⟨_, _, laws.value val, h.1, rfl, h.2⟩

theorem integer_range (y : Data) :
    I.datatype xsdInteger y ↔ ∃ z : Int, I.embed (e (ofRat ↑z)) = y := by
  have t : RealFamily xsdInteger.val := by decide
  rw [I.agrees _ (laws.name t)]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (laws.space_iff t a).mp ha
    obtain ⟨z, _, rfl⟩ := (space_integer (by decide) _).mp hx
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨_, laws.mem (integer_mem z), rfl⟩

theorem embed_int {z w : Int} :
    I.embed (e (ofRat ↑z)) = I.embed (e (ofRat ↑w)) ↔ z = w :=
  ⟨fun h => Rat.intCast_inj.mp (ofRat_eq.mp (laws.injective
    (I.injective (laws.mem (integer_mem z)) (laws.mem (integer_mem w)) h))),
   fun h => by rw [h]⟩

theorem interval_iff {l u : WfLiteral} {lo hi : Int}
    (hl : code l = some ↑lo) (hu : code u = some ↑hi) (y : Data) :
    I.range (interval l u) y ↔
      ∃ z : Int, lo ≤ z ∧ z ≤ hi ∧ I.embed (e (ofRat ↑z)) = y := by
  have ml : facetSpace xsdInteger minInclusive (ofRat ↑lo) :=
    ⟨by decide, by decide, .inr (integer_mem lo)⟩
  have mu : facetSpace xsdInteger maxInclusive (ofRat ↑hi) :=
    ⟨by decide, by decide, .inr (integer_mem hi)⟩
  simp only [interval, Interpretation.range, List.forall_mem_cons,
    laws.integer_range I]
  constructor
  · rintro ⟨⟨z, rfl⟩, low, high, _⟩
    refine ⟨z, ?_, ?_, rfl⟩
    · simpa [Rat.intCast_le_intCast] using ((laws.facet_iff I ml hl _).mp low).2
    · simpa [Rat.intCast_le_intCast] using ((laws.facet_iff I mu hu _).mp high).2
  · rintro ⟨z, hz, hz', rfl⟩
    refine ⟨⟨z, rfl⟩, (laws.facet_iff I ml hl _).mpr ⟨integer_mem z, ?_⟩,
      (laws.facet_iff I mu hu _).mpr ⟨integer_mem z, ?_⟩, by simp⟩
    · simpa [Rat.intCast_le_intCast] using hz
    · simpa [Rat.intCast_le_intCast] using hz'

end Agrees

#print axioms Agrees.facet_iff
#print axioms Agrees.interval_iff

end L4Factoidal.OWL.DS.Numeric
