/- RDF 1.2 Semantics §5.3. Facts and propositions. -/
import L4Factoidal.RDF.Spec12

namespace L4Factoidal.RDF.Spec12

theorem fact_iff {i : Model} {s p o v : i.Carrier} (h : i.IT s p o = some v) :
    Fact i v ↔ i.IEXT p s o := by
  constructor
  · rintro ⟨s', p', o', eq, ext⟩
    obtain ⟨rfl, rfl, rfl⟩ := i.injective h eq
    exact ext
  · exact fun ext => ⟨s, p, o, h, ext⟩

theorem denotes_iff (i : Model) (a : Assignment i) (t : Triple) (v : i.Carrier) :
    denotesTriple i a t = some v ↔
      ∃ o, value i a t.o = some o ∧ i.IT (subject i a t.s) (i.IS t.p) o = some v := by
  simp only [denotesTriple, value, Option.bind_eq_some_iff]

theorem holds_iff_fact (i : Model) (a : Assignment i) (t : Triple) :
    Holds i a t ↔ ∃ v, denotesTriple i a t = some v ∧ Fact i v := by
  constructor
  · rintro ⟨o, ho, ext⟩
    obtain ⟨v, hv⟩ := (i.domain _ _ _).mpr (i.extension ext)
    exact ⟨v, (denotes_iff i a t v).mpr ⟨o, ho, hv⟩, (fact_iff hv).mpr ext⟩
  · rintro ⟨v, hv, fact⟩
    obtain ⟨o, ho, ht⟩ := (denotes_iff i a t v).mp hv
    exact ⟨o, ho, (fact_iff ht).mp fact⟩

theorem satisfies_iff_facts (i : Model) (g : GraphDen) :
    Satisfies i g ↔ ∃ a, AssertsFacts i a g := by
  simp only [Satisfies, AssertsFacts, holds_iff_fact]

#print axioms satisfies_iff_facts

end L4Factoidal.RDF.Spec12
